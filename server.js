'use strict';
/*
 * PickleLadder Server Edition
 * Node.js + Express + JSON-file persistence (zero native deps).
 * - Club organizers (PIN-protected) create sessions, generate rounds, enter scores.
 * - Members open a share URL (/s/:token) and watch pairings / scores / standings
 *   update automatically (polling). They can also enter the score of an
 *   unplayed match in the latest round; corrections are organizer-only.
 *   Plus "find my court" by tapping a name.
 */
const express = require('express');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const QRCode = require('qrcode');

const PORT = process.env.PORT || 3000;
const DATA_FILE = process.env.DATA_FILE || path.join(__dirname, 'data', 'db.json');
const RATING_MIN = 2.0;
const RATING_MAX = 6.0;
const RATING_START = 3.0;
const MAX_RATING_DELTA = 0.15; // per match cap

// ---------- persistence ----------
function loadDb() {
  try {
    const raw = fs.readFileSync(DATA_FILE, 'utf8');
    const db = JSON.parse(raw);
    if (db && Array.isArray(db.clubs)) return db;
  } catch (e) { /* fall through to fresh db */ }
  return { clubs: [], players: [], sessions: [], nextPlayerSeq: 1, nextClubSeq: 1, nextSessionSeq: 1 };
}
let db = loadDb();
function saveDb() {
  fs.mkdirSync(path.dirname(DATA_FILE), { recursive: true });
  const tmp = DATA_FILE + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(db, null, 2));
  fs.renameSync(tmp, DATA_FILE);
}

// ---------- helpers ----------
const esc = (s) => String(s == null ? '' : s)
  .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
  .replace(/"/g, '&quot;').replace(/'/g, '&#39;');
const clampRating = (r) => Math.min(RATING_MAX, Math.max(RATING_MIN, Math.round(r * 100) / 100));
const fmtR = (r) => Number(r).toFixed(2);
function levelBand(r) {
  if (r < 2.5) return '初心者';
  if (r < 3.0) return '初級';
  if (r < 3.5) return '初中級';
  if (r < 4.0) return '中級';
  if (r < 4.5) return '中上級';
  if (r < 5.0) return '上級';
  return '最上級';
}
const clubById = (id) => db.clubs.find((c) => c.id === id);
const clubByCode = (code) => db.clubs.find((c) => c.code === String(code).toLowerCase());
const playerById = (id) => db.players.find((p) => p.id === id);
const sessionById = (id) => db.sessions.find((s) => s.id === Number(id));
const sessionByToken = (t) => db.sessions.find((s) => s.token === t);
function newToken() { return crypto.randomBytes(9).toString('base64url'); } // ~12 chars, hard to guess
function makeClubCode(name) {
  const base = name.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-+|-+$/g, '').slice(0, 16) || 'club';
  let code = base + '-' + Math.floor(1000 + Math.random() * 9000);
  while (clubByCode(code)) code = base + '-' + Math.floor(1000 + Math.random() * 9000);
  return code;
}
function findOrCreatePlayer(clubId, rawName) {
  const name = String(rawName || '').trim();
  if (!name) return null;
  const norm = name.toLowerCase().replace(/\s+/g, ' ');
  let p = db.players.find((x) => x.clubId === clubId &&
    x.name.toLowerCase().replace(/\s+/g, ' ') === norm);
  if (!p) {
    p = {
      id: 'PL-' + String(db.nextPlayerSeq++).padStart(6, '0'),
      clubId, name, rating: RATING_START,
      games: 0, wins: 0, losses: 0, pointsFor: 0, pointsAgainst: 0,
    };
    db.players.push(p);
  }
  return p;
}

// ---------- day stats / standings ----------
function dayStats(session) {
  const stats = {}; // playerId -> {games,wins,losses,pf,pa}
  const ensure = (id) => stats[id] || (stats[id] = { games: 0, wins: 0, losses: 0, pf: 0, pa: 0 });
  for (const round of session.rounds) {
    for (const m of round.matches) {
      if (m.scoreA == null || m.scoreB == null) continue;
      const aWin = m.scoreA > m.scoreB;
      for (const id of m.teamA) { const s = ensure(id); s.games++; s.pf += m.scoreA; s.pa += m.scoreB; if (aWin) s.wins++; else if (m.scoreA !== m.scoreB) s.losses++; }
      for (const id of m.teamB) { const s = ensure(id); s.games++; s.pf += m.scoreB; s.pa += m.scoreA; if (!aWin && m.scoreA !== m.scoreB) s.wins++; else if (aWin) s.losses++; }
    }
  }
  return stats;
}
function standings(session) {
  const stats = dayStats(session);
  return session.players
    .filter((sp) => sp.status === 'present')
    .map((sp) => {
      const p = playerById(sp.playerId);
      const s = stats[sp.playerId] || { games: 0, wins: 0, losses: 0, pf: 0, pa: 0 };
      return { player: p, ...s, winRate: s.games ? s.wins / s.games : 0, diff: s.pf - s.pa };
    })
    .sort((a, b) => b.winRate - a.winRate || b.diff - a.diff || b.pf - a.pf ||
      (b.player ? b.player.rating : 0) - (a.player ? a.player.rating : 0));
}

// ---------- rating recompute (deterministic, from all scored matches) ----------
function recomputeRatings() {
  for (const p of db.players) {
    p.rating = RATING_START; p.games = 0; p.wins = 0; p.losses = 0; p.pointsFor = 0; p.pointsAgainst = 0;
  }
  const sessions = [...db.sessions].sort((a, b) => (a.date < b.date ? -1 : a.date > b.date ? 1 : a.id - b.id));
  for (const session of sessions) {
    for (const round of session.rounds) {
      for (const m of round.matches) {
        if (m.scoreA == null || m.scoreB == null || m.scoreA === m.scoreB) continue;
        const teamA = m.teamA.map(playerById).filter(Boolean);
        const teamB = m.teamB.map(playerById).filter(Boolean);
        if (teamA.length !== 2 || teamB.length !== 2) continue;
        const avg = (t) => t.reduce((s, p) => s + p.rating, 0) / t.length;
        const expA = 1 / (1 + Math.pow(10, -(avg(teamA) - avg(teamB)) / 1.5));
        const actA = m.scoreA > m.scoreB ? 1 : 0;
        const margin = 1 + Math.min(Math.abs(m.scoreA - m.scoreB), 10) / 20; // up to 1.5x
        const apply = (team, exp, act, pf, pa) => {
          for (const p of team) {
            const k = p.games < 5 ? 0.30 : 0.18; // provisional players move faster
            let d = k * (act - exp) * margin;
            d = Math.max(-MAX_RATING_DELTA, Math.min(MAX_RATING_DELTA, d));
            p.rating = clampRating(p.rating + d);
            p.games++; p.pointsFor += pf; p.pointsAgainst += pa;
            if (act === 1) p.wins++; else p.losses++;
          }
        };
        apply(teamA, expA, actA, m.scoreA, m.scoreB);
        apply(teamB, 1 - expA, 1 - actA, m.scoreB, m.scoreA);
      }
    }
  }
}

// ---------- warm-up split ----------
function buildWarmup(session) {
  const present = session.players.filter((sp) => sp.status === 'present')
    .map((sp) => playerById(sp.playerId)).filter(Boolean)
    .sort((a, b) => b.rating - a.rating);
  const courts = Math.max(1, session.courts);
  const chunk = Math.max(1, Math.ceil(present.length / courts));
  session.warmup = [];
  for (let c = 0; c < courts; c++) {
    const group = present.slice(c * chunk, (c + 1) * chunk);
    if (group.length) session.warmup.push({ court: c + 1, playerIds: group.map((p) => p.id) });
  }
}

// ---------- round generation ----------
function generateRound(session) {
  const stats = dayStats(session);
  const gamesOf = (id) => (stats[id] ? stats[id].games : 0);
  const present = session.players.filter((sp) => sp.status === 'present')
    .map((sp) => sp.playerId);
  if (present.length < 4) return null;
  const prevBench = session.rounds.length
    ? new Set(session.rounds[session.rounds.length - 1].bench) : new Set();
  const slots = Math.min(session.courts * 4, Math.floor(present.length / 4) * 4);
  // who plays: fewest games first; previous bench gets priority; then rating (lower first keeps spread fair)
  const sortedForPlay = [...present].sort((a, b) =>
    gamesOf(a) - gamesOf(b) ||
    (prevBench.has(b) ? 1 : 0) - (prevBench.has(a) ? 1 : 0) ||
    (playerById(a)?.rating || 0) - (playerById(b)?.rating || 0));
  const playing = sortedForPlay.slice(0, slots);
  const bench = sortedForPlay.slice(slots);
  const roundNo = session.rounds.length + 1;

  // partner / opponent history for repeat avoidance
  const partnerCount = {}, oppCount = {};
  const key = (a, b) => [a, b].sort().join('|');
  for (const r of session.rounds) for (const m of r.matches) {
    partnerCount[key(m.teamA[0], m.teamA[1])] = (partnerCount[key(m.teamA[0], m.teamA[1])] || 0) + 1;
    partnerCount[key(m.teamB[0], m.teamB[1])] = (partnerCount[key(m.teamB[0], m.teamB[1])] || 0) + 1;
    for (const a of m.teamA) for (const b of m.teamB) oppCount[key(a, b)] = (oppCount[key(a, b)] || 0) + 1;
  }
  function bestSplit(four) {
    const splits = [
      [[four[0], four[1]], [four[2], four[3]]],
      [[four[0], four[2]], [four[1], four[3]]],
      [[four[0], four[3]], [four[1], four[2]]],
    ];
    let best = null, bestScore = Infinity;
    for (const [tA, tB] of splits) {
      let score = (partnerCount[key(tA[0], tA[1])] || 0) * 10 + (partnerCount[key(tB[0], tB[1])] || 0) * 10;
      for (const a of tA) for (const b of tB) score += (oppCount[key(a, b)] || 0) * 2;
      const bal = Math.abs(tA.reduce((s, id) => s + (playerById(id)?.rating || 0), 0) -
                           tB.reduce((s, id) => s + (playerById(id)?.rating || 0), 0));
      score += bal; // prefer balanced teams on ties
      if (score < bestScore) { bestScore = score; best = { teamA: tA, teamB: tB }; }
    }
    return best;
  }

  let groups = [];
  if (roundNo <= 2) {
    // mixed: shuffle, then chunk into courts
    const shuffled = [...playing];
    for (let i = shuffled.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [shuffled[i], shuffled[j]] = [shuffled[j], shuffled[i]];
    }
    for (let i = 0; i < shuffled.length; i += 4) groups.push(shuffled.slice(i, i + 4));
  } else {
    // ladder: by today's win rate, top group on court 1
    const ranked = [...playing].sort((a, b) => {
      const sa = stats[a] || { wins: 0, games: 0, pf: 0, pa: 0 };
      const sb = stats[b] || { wins: 0, games: 0, pf: 0, pa: 0 };
      const wra = sa.games ? sa.wins / sa.games : 0;
      const wrb = sb.games ? sb.wins / sb.games : 0;
      return wrb - wra || (sb.pf - sb.pa) - (sa.pf - sa.pa) ||
        (playerById(b)?.rating || 0) - (playerById(a)?.rating || 0);
    });
    for (let i = 0; i < ranked.length; i += 4) groups.push(ranked.slice(i, i + 4));
  }
  const matches = groups.map((four, idx) => {
    const { teamA, teamB } = bestSplit(four);
    return { court: idx + 1, teamA, teamB, scoreA: null, scoreB: null };
  });
  const round = { number: roundNo, matches, bench };
  session.rounds.push(round);
  return round;
}

// ---------- seed ----------
function seedIfEmpty() {
  if (db.clubs.length > 0) return;
  const club = {
    id: db.nextClubSeq++, name: '東京港区ピックルボールクラブ（TMPC）',
    region: '東京都港区', venue: '港区スポーツセンター', organizer: '長瀬博之',
    code: 'tmpc-9541', pin: process.env.SEED_PIN || '1234',
  };
  db.clubs.push(club);
  const names = ['Chieko Azuma', 'ETSUKO SAKAI', 'Naomi Matsumoto', 'Hirokazu Matsumoto',
    'Noriko Nishimura', 'miki hongo', 'k nakazato', 'SUSUMU TERASAKI', 'Shin Matsuoka',
    'Kaoru Shimizu', 'Toshiharu Kodate', 'Soichi Nose', 'T Nakazato', 'Ryutaro Hirai',
    'Eiko Nagase', 'Yumi Kadowaki', 'Madoka S', 'Andy Wu', 'emiko usui', 'miyuki uematsu'];
  const players = names.map((n) => findOrCreatePlayer(club.id, n));
  const session = {
    id: db.nextSessionSeq++, clubId: club.id, date: '2026-12-16', courts: 4,
    token: newToken(), status: 'active',
    players: players.map((p) => ({ playerId: p.id, status: 'present' })),
    warmup: [], rounds: [],
  };
  db.sessions.push(session);
  buildWarmup(session);
  saveDb();
  console.log('[seed] TMPC club + 2026-12-16 session created. Share token:', session.token);
}
seedIfEmpty();

// ---------- views ----------
const CSS = `
:root{--green:#0b6e3f;--dark:#123;--bg:#f4f7f5;--card:#fff;--muted:#667}
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,"Hiragino Sans","Noto Sans JP",sans-serif;background:var(--bg);color:#122}
header{background:var(--green);color:#fff;padding:14px 16px}header h1{margin:0;font-size:20px}
header .sub{opacity:.85;font-size:13px;margin-top:2px}
main{max-width:860px;margin:0 auto;padding:16px}
.card{background:var(--card);border-radius:14px;padding:16px;margin:0 0 14px;box-shadow:0 1px 4px rgba(0,0,0,.08)}
h2{font-size:18px;margin:4px 0 10px}h3{font-size:16px;margin:12px 0 6px}
.court{border:2px solid var(--green);border-radius:12px;padding:10px 12px;margin:8px 0}
.court .no{font-weight:700;color:var(--green)}
.vs{text-align:center;color:var(--muted);font-weight:700;margin:2px 0}
.team{font-size:17px;padding:2px 0}.team.win{font-weight:800}
.score{font-size:20px;font-weight:800}
table{width:100%;border-collapse:collapse}th,td{padding:7px 6px;border-bottom:1px solid #e5eae7;text-align:left;font-size:15px}
th{color:var(--muted);font-weight:600}
button,.btn{display:inline-block;background:var(--green);color:#fff;border:0;border-radius:10px;padding:12px 16px;font-size:16px;cursor:pointer;text-decoration:none}
button.sub,.btn.sub{background:#e8efec;color:#123}
button.danger{background:#b3261e}
input,select,textarea{font-size:16px;padding:10px;border:1px solid #c9d4cd;border-radius:8px;width:100%;margin:4px 0 10px}
input[type=number]{width:80px;text-align:center}
label{font-size:13px;color:var(--muted)}
.chip{display:inline-block;background:#e8efec;border-radius:999px;padding:4px 10px;margin:2px;font-size:14px}
.chip.me{background:var(--green);color:#fff;font-weight:700}
.name-tap{cursor:pointer}
.muted{color:var(--muted);font-size:13px}
.sharebox{background:#eef6f1;border:1px dashed var(--green);border-radius:12px;padding:12px;word-break:break-all}
.notice{background:#fff7e0;border:1px solid #e6c860;border-radius:10px;padding:10px 12px;font-size:14px}
footer{color:var(--muted);font-size:12px;text-align:center;padding:18px}
`;
function page(title, sub, body) {
  return `<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} | PickleLadder</title><style>${CSS}</style></head>
<body><header><h1>🏓 PickleLadder</h1><div class="sub">${esc(sub || '')}</div></header>
<main>${body}</main><footer>PickleLadder — ピックルボールのラダー練習アプリ</footer></body></html>`;
}
const nameOf = (id) => { const p = playerById(id); return p ? p.name : '(不明)'; };
const ratingOf = (id) => { const p = playerById(id); return p ? fmtR(p.rating) : '-'; };

function warmupHtml(session) {
  if (!session.warmup.length) return '<p class="muted">練習分けはまだありません。</p>';
  return session.warmup.map((w) =>
    `<div class="court"><span class="no">コート${w.court}</span><br>` +
    w.playerIds.map((id) => `<span class="chip name-tap" data-name="${esc(nameOf(id))}">${esc(nameOf(id))}</span>`).join('') +
    `</div>`).join('');
}
// member-entered scores: strict validation (integers 0..99, no empty / negative / huge values)
function parseScoreValue(v) {
  if (v == null || String(v).trim() === '') return null;
  const n = Number(v);
  if (!Number.isInteger(n) || n < 0 || n > 99) return null;
  return n;
}
function roundHtml(session, round, memberToken) {
  const stats = dayStats(session);
  return `<h3>ラウンド ${round.number}</h3>` + round.matches.map((m, mi) => {
    const played = m.scoreA != null && m.scoreB != null;
    const aWin = played && m.scoreA > m.scoreB, bWin = played && m.scoreB > m.scoreA;
    const team = (ids, win) => `<div class="team${win ? ' win' : ''}">` +
      ids.map((id) => `<span class="name-tap" data-name="${esc(nameOf(id))}">${esc(nameOf(id))}</span>`).join(' ・ ') + `</div>`;
    const form = (!played && memberToken)
      ? `<form method="post" action="/s/${memberToken}/score" style="text-align:center;margin-top:6px">
         <input type="hidden" name="matchId" value="${round.number}:${mi}">
         <input type="number" name="scoreA" min="0" max="99" inputmode="numeric" required> -
         <input type="number" name="scoreB" min="0" max="99" inputmode="numeric" required>
         <button class="sub">スコアを送信</button></form>`
      : '';
    return `<div class="court"><span class="no">コート${m.court}</span>
      ${team(m.teamA, aWin)}<div class="vs">${played ? `<span class="score">${m.scoreA} - ${m.scoreB}</span>` : 'vs'}</div>${team(m.teamB, bWin)}${form}</div>`;
  }).join('') +
  (memberToken ? '<p class="muted">自分の試合のスコアはこのページから入力できます。入力済みのスコアの修正は運営者にお願いしてください。</p>' : '') +
  (round.bench.length ? `<p><strong>待機（次のラウンド優先）:</strong> ` +
    round.bench.map((id) => `<span class="chip name-tap" data-name="${esc(nameOf(id))}">${esc(nameOf(id))}</span>`).join('') + `</p>` : '');
}
function standingsHtml(session) {
  const rows = standings(session);
  if (!rows.length) return '<p class="muted">まだ順位がありません。</p>';
  return `<table><tr><th>順位</th><th>名前</th><th>勝-敗</th><th>勝率</th><th>得失</th><th>PL</th></tr>` +
    rows.map((r, i) => `<tr><td>${i + 1}</td><td><span class="name-tap" data-name="${esc(r.player.name)}">${esc(r.player.name)}</span></td>
      <td>${r.wins}-${r.losses}</td><td>${r.games ? Math.round(r.winRate * 100) + '%' : '-'}</td>
      <td>${r.diff > 0 ? '+' : ''}${r.diff}</td><td>${fmtR(r.player.rating)}</td></tr>`).join('') + `</table>`;
}
const FIND_MY_COURT_JS = `
<script>
(function(){
  var me = localStorage.getItem('pl_myname') || '';
  function highlight(){
    document.querySelectorAll('.name-tap').forEach(function(el){
      el.classList.toggle('me', !!me && el.dataset.name === me);
    });
    var banner = document.getElementById('mybanner');
    if(banner){
      if(!me){ banner.textContent = '自分の名前をタップすると、自分のコートが目立つようになります。'; }
      else {
        var el = document.querySelector('.name-tap.me');
        var court = el ? el.closest('.court') : null;
        var no = court ? court.querySelector('.no').textContent : '';
        banner.textContent = no ? ('あなた（' + me + '）は ' + no + ' です') : ('あなた（' + me + '）は待機または未割当です');
      }
    }
  }
  document.addEventListener('click', function(e){
    var t = e.target.closest('.name-tap'); if(!t) return;
    me = (me === t.dataset.name) ? '' : t.dataset.name;
    localStorage.setItem('pl_myname', me); highlight();
  });
  highlight();
  // auto refresh (polling) - keep scroll position roughly
  setInterval(function(){
    if (document.hidden) return;
    var ae = document.activeElement;
    if (ae && (ae.tagName === 'INPUT' || ae.tagName === 'TEXTAREA')) return; // don't reload while entering a score
    var y = window.scrollY;
    fetch(location.pathname + '/data').then(function(r){return r.json();}).then(function(d){
      if (d.hash !== window.__plHash) { window.__plHash = d.hash; location.reload(); }
    }).catch(function(){});
  }, 10000);
})();
</script>`;
function sessionHash(session) {
  return crypto.createHash('md5').update(JSON.stringify({
    r: session.rounds, w: session.warmup, p: session.players,
    pl: db.players.map((p) => [p.id, p.rating, p.games]),
  })).digest('hex');
}

// ---------- app ----------
const app = express();
app.use(express.urlencoded({ extended: true }));
app.use((req, res, next) => { // tiny cookie parser
  req.cookies = {};
  (req.headers.cookie || '').split(';').forEach((kv) => {
    const i = kv.indexOf('='); if (i > 0) req.cookies[kv.slice(0, i).trim()] = decodeURIComponent(kv.slice(i + 1).trim());
  });
  next();
});
const isAdmin = (req, club) => req.cookies['plpin_' + club.id] === club.pin;
function requireAdmin(req, res, club) {
  if (isAdmin(req, club)) return true;
  res.status(403).send(page('運営者PINが必要です', club.name,
    `<div class="card"><h2>運営者ログイン</h2>
     <form method="post" action="/club/${esc(club.code)}/login">
     <label>運営者PIN（4桁）</label><input name="pin" inputmode="numeric" autocomplete="off" required>
     <button>ログイン</button></form>
     <p class="muted">組み合わせの作成・スコア入力・ステータス変更は運営者だけができます。</p></div>`));
  return false;
}
function baseUrl(req) { return req.protocol + '://' + req.get('host'); }

// home
app.get('/', (req, res) => {
  const clubCards = db.clubs.map((c) => {
    const members = db.players.filter((p) => p.clubId === c.id).length;
    const sessions = db.sessions.filter((s) => s.clubId === c.id);
    return `<div class="card"><h2>${esc(c.name)}</h2>
      <p class="muted">クラブコード: ${esc(c.code)} ／ ${esc(c.region || '')} ／ ${esc(c.venue || '')} ／ 選手 ${members}名 ／ 練習 ${sessions.length}件</p>
      <a class="btn" href="/club/${esc(c.code)}">クラブページを開く</a></div>`;
  }).join('');
  res.send(page('クラブ一覧', 'どのクラブの代表でも、登録してすぐ使えます',
    clubCards +
    `<div class="card"><h2>クラブを登録して始める</h2>
     <form method="post" action="/clubs">
     <label>クラブ名</label><input name="name" required>
     <label>地域</label><input name="region" placeholder="例：東京都港区">
     <label>活動場所</label><input name="venue" placeholder="例：港区スポーツセンター">
     <label>代表者</label><input name="organizer">
     <label>運営者PIN（4桁・運営操作の保護用）</label><input name="pin" inputmode="numeric" pattern="[0-9]{4}" placeholder="例：1234" required>
     <button>クラブを登録する</button></form></div>
     <div class="card"><h2>料金</h2>
     <p>選手1人あたり <strong>月額980円</strong> のサブスクリプションです（今後、AIピックルボールコーチと大会パッケージアプリの利用を含みます）。</p>
     <p class="muted">TMPC（東京港区ピックルボールクラブ）と、アンバサダーとして紹介で参加するクラブ／チームは無料でスタートできます。現在は料金案内のみで、アプリ内での課金は行いません。</p></div>`));
});
app.post('/clubs', (req, res) => {
  const { name, region, venue, organizer, pin } = req.body;
  if (!name || !/^\d{4}$/.test(pin || '')) return res.status(400).send('クラブ名と4桁のPINが必要です。');
  const club = { id: db.nextClubSeq++, name: name.trim(), region: (region || '').trim(),
    venue: (venue || '').trim(), organizer: (organizer || '').trim(), code: makeClubCode(name), pin };
  db.clubs.push(club); saveDb();
  res.setHeader('Set-Cookie', `plpin_${club.id}=${encodeURIComponent(pin)}; Path=/; Max-Age=2592000`);
  res.redirect('/club/' + club.code);
});
app.post('/club/:code/login', (req, res) => {
  const club = clubByCode(req.params.code);
  if (!club) return res.status(404).send('クラブが見つかりません。');
  if (req.body.pin !== club.pin) return res.status(403).send('PINが違います。');
  res.setHeader('Set-Cookie', `plpin_${club.id}=${encodeURIComponent(club.pin)}; Path=/; Max-Age=2592000`);
  res.redirect('/club/' + club.code);
});

// club page
app.get('/club/:code', (req, res) => {
  const club = clubByCode(req.params.code);
  if (!club) return res.status(404).send('クラブが見つかりません。');
  const admin = isAdmin(req, club);
  const players = db.players.filter((p) => p.clubId === club.id)
    .sort((a, b) => b.rating - a.rating);
  const sessions = db.sessions.filter((s) => s.clubId === club.id)
    .sort((a, b) => (a.date < b.date ? 1 : -1));
  const sessionRows = sessions.map((s) =>
    `<div class="court"><strong>${esc(s.date)}</strong>（${s.courts}コート／参加 ${s.players.filter((x) => x.status === 'present').length}名）
     <br><a href="/s/${s.token}">メンバー共有ページ</a>
     ${admin ? ` ／ <a href="/admin/s/${s.id}">運営画面</a>` : ''}</div>`).join('') || '<p class="muted">まだ練習がありません。</p>';
  const playerRows = players.map((p, i) =>
    `<tr><td>${i + 1}</td><td>${esc(p.name)}</td><td>${p.id}</td><td>${fmtR(p.rating)}</td>
     <td>${levelBand(p.rating)}</td><td>${p.wins}-${p.losses}</td></tr>`).join('');
  res.send(page(club.name, `クラブコード: ${club.code}`,
    `<div class="card"><h2>${esc(club.name)}</h2>
     <p class="muted">${esc(club.region || '')} ／ ${esc(club.venue || '')} ／ 代表：${esc(club.organizer || '')}</p>
     ${admin ? '<p><span class="chip">運営者としてログイン中</span></p>' :
       `<form method="post" action="/club/${esc(club.code)}/login"><label>運営者PIN</label>
        <input name="pin" inputmode="numeric" style="max-width:160px"> <button class="sub">運営者ログイン</button></form>`}
     </div>
     <div class="card"><h2>練習セッション</h2>${sessionRows}
     ${admin ? `<h3>新しい練習を作る</h3>
       <form method="post" action="/club/${esc(club.code)}/sessions">
       <label>日付</label><input type="date" name="date" required>
       <label>コート数</label><input type="number" name="courts" value="4" min="1" max="8">
       <label>参加者リスト（1行に1名、そのまま貼り付け）</label>
       <textarea name="names" rows="8" required></textarea>
       <button>セッションを作成</button></form>` : '<p class="muted">セッションの作成は運営者がログインすると表示されます。</p>'}
     </div>
     <div class="card"><h2>選手ランキング（クラブ内）</h2>
     <table><tr><th>#</th><th>名前</th><th>PL-ID</th><th>PL</th><th>レベル</th><th>通算 勝-敗</th></tr>${playerRows}</table></div>`));
});
app.post('/club/:code/sessions', (req, res) => {
  const club = clubByCode(req.params.code);
  if (!club || !requireAdmin(req, res, club)) return;
  const names = String(req.body.names || '').split(/\r?\n/).map((s) => s.trim()).filter(Boolean);
  if (!names.length) return res.status(400).send('参加者が空です。');
  const players = names.map((n) => findOrCreatePlayer(club.id, n)).filter(Boolean);
  const session = {
    id: db.nextSessionSeq++, clubId: club.id,
    date: req.body.date || new Date().toISOString().slice(0, 10),
    courts: Math.min(8, Math.max(1, Number(req.body.courts) || 4)),
    token: newToken(), status: 'active',
    players: players.map((p) => ({ playerId: p.id, status: 'present' })),
    warmup: [], rounds: [],
  };
  db.sessions.push(session);
  buildWarmup(session);
  saveDb();
  res.redirect('/admin/s/' + session.id);
});

// member share page (read-only, auto-refresh)
app.get('/s/:token', (req, res) => {
  const session = sessionByToken(req.params.token);
  if (!session) return res.status(404).send('セッションが見つかりません。');
  const club = clubById(session.clubId);
  const latest = session.rounds[session.rounds.length - 1];
  const shareUrl = baseUrl(req) + '/s/' + session.token;
  const staff = session.players.filter((x) => x.status === 'hold')
    .map((x) => playerById(x.playerId)).filter(Boolean);
  const staffHtml = staff.length
    ? `<div class="card"><h2>スタッフ</h2>` +
      staff.map((p) => `<span class="chip">${esc(p.name)}</span>`).join('') +
      `<p class="muted">スタッフは当日の運営担当です。組み合わせ・順位には含まれません。</p></div>`
    : '';
  res.send(page(`${club ? club.name : ''} ${session.date} の練習`,
    'メンバー共有ページ（自動更新・自分の試合のスコア入力可）',
    `<div class="card"><div class="notice" id="mybanner">自分の名前をタップすると、自分のコートが目立つようになります。</div>
     <h2>${esc(session.date)} の練習｜${esc(club ? club.name : '')}</h2>
     <p class="muted">${session.courts}コート ／ 参加 ${session.players.filter((x) => x.status === 'present').length}名 ／ スタッフ ${staff.length}名</p>
     <h3>試合前の練習分け（レベル順）</h3>${warmupHtml(session)}</div>
     ${staffHtml}
     <div class="card"><h2>組み合わせ</h2>
     ${latest ? roundHtml(session, latest, session.token) : '<p class="muted">組み合わせはまだ作られていません。運営者が作成すると、ここに自動で表示されます。</p>'}
     ${session.rounds.length > 1 ? '<p class="muted">過去のラウンドは運営画面で確認できます。</p>' : ''}
     </div>
     <div class="card"><h2>今日の順位</h2>${standingsHtml(session)}</div>
     <div class="card"><h2>このページを共有</h2><div class="sharebox">${esc(shareUrl)}</div>
     <p><img src="/s/${session.token}/qr" alt="QRコード" width="180" height="180"></p>
     <p class="muted">このQRコードを読み取ると、このページが開きます。</p></div>
     <script>window.__plHash=${JSON.stringify(sessionHash(session))};</script>
     ${FIND_MY_COURT_JS}`));
});
// member score entry (share-token protected; only for matches without a score yet)
app.post('/s/:token/score', (req, res) => {
  const session = sessionByToken(req.params.token);
  if (!session) return res.status(404).send('セッションが見つかりません。');
  const parts = String(req.body.matchId || '').split(':');
  const round = session.rounds.find((r) => r.number === Number(parts[0]));
  const m = round && round.matches[Number(parts[1])];
  if (!m) return res.status(400).send('試合が見つかりません。');
  if (m.scoreA != null && m.scoreB != null) {
    return res.status(409).send('この試合のスコアは入力済みです。修正は運営者にお願いしてください。');
  }
  const a = parseScoreValue(req.body.scoreA);
  const b = parseScoreValue(req.body.scoreB);
  if (a == null || b == null) return res.status(400).send('スコアは0〜99の整数で入力してください。');
  m.scoreA = a; m.scoreB = b;
  recomputeRatings(); saveDb();
  res.redirect('/s/' + session.token);
});
app.get('/s/:token/data', (req, res) => {
  const session = sessionByToken(req.params.token);
  if (!session) return res.status(404).json({ error: 'not found' });
  res.json({ hash: sessionHash(session) });
});
app.get('/s/:token/qr', async (req, res) => {
  const session = sessionByToken(req.params.token);
  if (!session) return res.status(404).send('not found');
  try {
    const png = await QRCode.toBuffer(baseUrl(req) + '/s/' + session.token, { width: 360, margin: 2 });
    res.type('png').send(png);
  } catch (e) { res.status(500).send('qr error'); }
});

// admin session page
app.get('/admin/s/:id', (req, res) => {
  const session = sessionById(req.params.id);
  if (!session) return res.status(404).send('セッションが見つかりません。');
  const club = clubById(session.clubId);
  if (!requireAdmin(req, res, club)) return;
  const shareUrl = baseUrl(req) + '/s/' + session.token;
  const statusLabel = { present: '参加', hold: '保留', absent: '不参加' };
  const rosterRows = session.players.map((sp) => {
    const p = playerById(sp.playerId);
    return `<tr><td>${esc(p ? p.name : sp.playerId)}</td><td>${p ? fmtR(p.rating) : ''}</td>
     <td>${statusLabel[sp.status] || sp.status}</td>
     <td><form method="post" action="/admin/s/${session.id}/status" style="display:flex;gap:4px">
       <input type="hidden" name="playerId" value="${sp.playerId}">
       <select name="status" style="width:auto;margin:0">
         ${['present', 'hold', 'absent'].map((v) => `<option value="${v}"${v === sp.status ? ' selected' : ''}>${statusLabel[v]}</option>`).join('')}
       </select><button class="sub">変更</button></form></td></tr>`;
  }).join('');
  const roundsHtml = session.rounds.map((r) => {
    const forms = r.matches.map((m, mi) =>
      `<div class="court"><span class="no">コート${m.court}</span><br>
       ${m.teamA.map(nameOf).map(esc).join(' ・ ')} <span class="muted">vs</span> ${m.teamB.map(nameOf).map(esc).join(' ・ ')}
       <form method="post" action="/admin/s/${session.id}/score">
       <input type="hidden" name="round" value="${r.number}"><input type="hidden" name="match" value="${mi}">
       <input type="number" name="scoreA" min="0" max="99" value="${m.scoreA == null ? '' : m.scoreA}"> -
       <input type="number" name="scoreB" min="0" max="99" value="${m.scoreB == null ? '' : m.scoreB}">
       <button class="sub">スコアを記録</button></form></div>`).join('');
    return `<h3>ラウンド ${r.number}</h3>${forms}` +
      (r.bench.length ? `<p><strong>待機:</strong> ${r.bench.map(nameOf).map(esc).join('、')}</p>` : '');
  }).join('') || '<p class="muted">まだラウンドがありません。</p>';
  res.send(page(`運営画面 ${session.date}`, club.name,
    `<div class="card"><h2>${esc(session.date)} の練習（運営）</h2>
     <div class="sharebox"><strong>メンバー共有URL:</strong><br>${esc(shareUrl)}<br>
     <img src="/s/${session.token}/qr" alt="QR" width="160" height="160">
     <p class="muted">このQRコードをメンバーに見せると、組み合わせ・スコア・順位が各自のスマホで見られます（自動更新）。</p></div>
     <p><a class="btn sub" href="/club/${esc(club.code)}">クラブページへ</a>
        <a class="btn sub" href="/s/${session.token}">メンバー画面を確認</a></p></div>
     <div class="card"><h2>試合前の練習分け</h2>${warmupHtml(session)}
     <form method="post" action="/admin/s/${session.id}/warmup"><button class="sub">練習分けを作り直す</button></form></div>
     <div class="card"><h2>組み合わせ・スコア</h2>
     <form method="post" action="/admin/s/${session.id}/round"><button>次のラウンドを作る</button></form>
     ${roundsHtml}</div>
     <div class="card"><h2>今日の順位</h2>${standingsHtml(session)}</div>
     <div class="card"><h2>参加者とステータス</h2>
     <table><tr><th>名前</th><th>PL</th><th>状態</th><th></th></tr>${rosterRows}</table>
     <h3>参加者を追加</h3>
     <form method="post" action="/admin/s/${session.id}/addplayer">
     <label>名前（1行に1名）</label><textarea name="names" rows="3"></textarea>
     <button class="sub">追加する</button></form></div>`));
});
app.post('/admin/s/:id/round', (req, res) => {
  const session = sessionById(req.params.id); if (!session) return res.status(404).send('not found');
  if (!requireAdmin(req, res, clubById(session.clubId))) return;
  const r = generateRound(session);
  if (!r) return res.status(400).send('参加が4名未満のためラウンドを作れません。');
  saveDb(); res.redirect('/admin/s/' + session.id);
});
app.post('/admin/s/:id/score', (req, res) => {
  const session = sessionById(req.params.id); if (!session) return res.status(404).send('not found');
  if (!requireAdmin(req, res, clubById(session.clubId))) return;
  const round = session.rounds.find((r) => r.number === Number(req.body.round));
  const m = round && round.matches[Number(req.body.match)];
  if (!m) return res.status(400).send('試合が見つかりません。');
  const a = req.body.scoreA === '' ? null : Number(req.body.scoreA);
  const b = req.body.scoreB === '' ? null : Number(req.body.scoreB);
  m.scoreA = a; m.scoreB = b;
  recomputeRatings(); saveDb();
  res.redirect('/admin/s/' + session.id);
});
app.post('/admin/s/:id/status', (req, res) => {
  const session = sessionById(req.params.id); if (!session) return res.status(404).send('not found');
  if (!requireAdmin(req, res, clubById(session.clubId))) return;
  const sp = session.players.find((x) => x.playerId === req.body.playerId);
  if (sp && ['present', 'hold', 'absent'].includes(req.body.status)) {
    sp.status = req.body.status; buildWarmup(session); saveDb();
  }
  res.redirect('/admin/s/' + session.id);
});
app.post('/admin/s/:id/addplayer', (req, res) => {
  const session = sessionById(req.params.id); if (!session) return res.status(404).send('not found');
  const club = clubById(session.clubId);
  if (!requireAdmin(req, res, club)) return;
  const names = String(req.body.names || '').split(/\r?\n/).map((s) => s.trim()).filter(Boolean);
  for (const n of names) {
    const p = findOrCreatePlayer(club.id, n);
    if (p && !session.players.some((x) => x.playerId === p.id)) {
      session.players.push({ playerId: p.id, status: 'present' });
    }
  }
  buildWarmup(session); saveDb();
  res.redirect('/admin/s/' + session.id);
});
app.post('/admin/s/:id/warmup', (req, res) => {
  const session = sessionById(req.params.id); if (!session) return res.status(404).send('not found');
  if (!requireAdmin(req, res, clubById(session.clubId))) return;
  buildWarmup(session); saveDb();
  res.redirect('/admin/s/' + session.id);
});

app.listen(PORT, () => {
  console.log(`PickleLadder server listening on port ${PORT}`);
});
