/* 中国象棋 · 人机对战 —— 界面与交互 */
(function () {
  const E = window.XiangqiEngine;

  const NAME = {
    r: { 1: '帅', 2: '仕', 3: '相', 4: '马', 5: '车', 6: '炮', 7: '兵' },
    b: { 1: '将', 2: '士', 3: '象', 4: '马', 5: '车', 6: '炮', 7: '卒' }
  };

  const LEVELS = {
    beginner: { name: '初级', depth: 1, time: 120, blunder: 0.42, noise: 150, wide: true, qs: 0, desc: '刚学会走子，经常送子——欺负它没压力' },
    easy:     { name: '中级', depth: 2, time: 300, blunder: 0.09, noise: 55, wide: true, qs: 2, desc: '看得懂吃子，偶尔走漏，适合练手' },
    normal:   { name: '高级', depth: 4, time: 700, blunder: 0.03, noise: 16, wide: true, qs: 3, desc: '会算四五步，懂布局，能抓你的失误' },
    hard:     { name: '资深', depth: 6, time: 1500, blunder: 0, noise: 0, wide: false, qs: 4, desc: '算得深、防守稳，随便走会吃亏' },
    expert:   { name: '专家', depth: 8, time: 2600, blunder: 0, noise: 0, wide: false, qs: 4, desc: '全力思考、招招见血，认真下才有机会' }
  };
  const LEVEL_KEYS = ['beginner', 'easy', 'normal', 'hard', 'expert'];

  /* ---------- 状态 ---------- */
  let board = null;
  let humanRed = true;
  let turnRed = true;
  let selected = -1;
  let selMoves = [];
  let cachedLegal = null;
  let history = [];
  let gameOver = false;
  let thinking = false;
  let lastMove = null;
  let checkSq = -1;
  let lastInfo = null;
  let flip = false;   // 棋盘翻转（玩家执黑时黑方在下）
  let posHashes = []; // 局面哈希序列（重复局面判断）
  let lastCapPly = 0; // 最近一次吃子的手数（60 回合规则）
  let gen = 0;        // 局面代号，用于丢弃过期的 AI 计算

  const prefs = {
    level: 'easy',
    sound: true,
    hint: true
  };
  try {
    const s = JSON.parse(localStorage.getItem('xq-prefs') || '{}');
    if (s.level && LEVELS[s.level]) prefs.level = s.level;
    if (typeof s.sound === 'boolean') prefs.sound = s.sound;
    if (typeof s.hint === 'boolean') prefs.hint = s.hint;
  } catch (e) { }
  function savePrefs() {
    try { localStorage.setItem('xq-prefs', JSON.stringify(prefs)); } catch (e) { }
  }

  /* ---------- DOM ---------- */
  const canvas = document.getElementById('board');
  const ctx = canvas.getContext('2d');
  const statusEl = document.getElementById('status');
  const movesEl = document.getElementById('moves');
  const statsEl = document.getElementById('stats');
  const levelsEl = document.getElementById('levels');
  const levelDescEl = document.getElementById('levelDesc');
  const chkSound = document.getElementById('chkSound');
  const chkHint = document.getElementById('chkHint');

  let cell = 52, marginPx = 42, dpr = 1;

  function X(c) { return marginPx + (flip ? 8 - c : c) * cell; }
  function Y(r) { return marginPx + (flip ? 9 - r : r) * cell; }

  /* ---------- 棋盘绘制 ---------- */
  function roundRect(x, y, w, h, r) {
    ctx.beginPath();
    ctx.moveTo(x + r, y);
    ctx.arcTo(x + w, y, x + w, y + h, r);
    ctx.arcTo(x + w, y + h, x, y + h, r);
    ctx.arcTo(x, y + h, x, y, r);
    ctx.arcTo(x, y, x + w, y, r);
    ctx.closePath();
  }

  function layout() {
    const maxW = Math.min(window.innerWidth - 34, 520);
    const maxH = Math.min(Math.max(window.innerHeight - 210, 330), 660);
    cell = Math.floor(Math.min(maxW / 9.6, maxH / 10.6));
    cell = Math.max(26, Math.min(56, cell));
    marginPx = Math.round(cell * 0.8);
    const W = marginPx * 2 + cell * 8;
    const H = marginPx * 2 + cell * 9;
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
    canvas.style.width = W + 'px';
    canvas.style.height = H + 'px';
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    render();
  }

  function line(x1, y1, x2, y2) {
    ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x2, y2); ctx.stroke();
  }

  function markPoint(r, c) {
    const x = X(c), y = Y(r), g = cell * 0.085, d = cell * 0.13;
    ctx.strokeStyle = 'rgba(96,64,32,.5)';
    ctx.lineWidth = Math.max(1, cell * 0.022);
    const pts = [[-1, -1], [1, -1], [-1, 1], [1, 1]];
    for (let i = 0; i < 4; i++) {
      const sx = pts[i][0], sy = pts[i][1];
      if (c === 0 && sx < 0) continue;
      if (c === 8 && sx > 0) continue;
      ctx.beginPath();
      ctx.moveTo(x + sx * g, y + sy * (g + d));
      ctx.lineTo(x + sx * g, y + sy * g);
      ctx.lineTo(x + sx * (g + d), y + sy * g);
      ctx.stroke();
    }
  }

  function brackets(sq, color, lw) {
    const r = (sq / 9) | 0, c = sq % 9;
    const x = X(c), y = Y(r), s = cell * 0.45, d = cell * 0.16;
    ctx.strokeStyle = color;
    ctx.lineWidth = lw || Math.max(1.5, cell * 0.05);
    const pts = [[-1, -1], [1, -1], [-1, 1], [1, 1]];
    for (let i = 0; i < 4; i++) {
      const sx = pts[i][0], sy = pts[i][1];
      ctx.beginPath();
      ctx.moveTo(x + sx * s, y + sy * (s - d));
      ctx.lineTo(x + sx * s, y + sy * s);
      ctx.lineTo(x + sx * (s - d), y + sy * s);
      ctx.stroke();
    }
  }

  function drawPiece(r, c, p) {
    const x = X(c), y = Y(r), rad = cell * 0.435;
    const isRed = p > 0;
    ctx.save();
    ctx.shadowColor = 'rgba(60,35,10,.45)';
    ctx.shadowBlur = cell * 0.12;
    ctx.shadowOffsetY = cell * 0.05;
    const g = ctx.createRadialGradient(x - rad * 0.35, y - rad * 0.45, rad * 0.12, x, y, rad * 1.05);
    g.addColorStop(0, '#fffaf0');
    g.addColorStop(0.55, '#f5e6c8');
    g.addColorStop(1, '#dcbf8e');
    ctx.fillStyle = g;
    ctx.beginPath(); ctx.arc(x, y, rad, 0, Math.PI * 2); ctx.fill();
    ctx.restore();

    ctx.beginPath(); ctx.arc(x, y, rad, 0, Math.PI * 2);
    ctx.strokeStyle = isRed ? 'rgba(150,45,35,.85)' : 'rgba(35,45,60,.85)';
    ctx.lineWidth = Math.max(1.2, cell * 0.035);
    ctx.stroke();

    ctx.beginPath(); ctx.arc(x, y, rad * 0.84, 0, Math.PI * 2);
    ctx.strokeStyle = isRed ? 'rgba(180,70,55,.35)' : 'rgba(60,75,95,.35)';
    ctx.lineWidth = Math.max(1, cell * 0.018);
    ctx.stroke();

    const t = p > 0 ? p : -p;
    ctx.fillStyle = isRed ? '#b8342a' : '#1c2836';
    ctx.font = 'bold ' + Math.round(rad * 1.12) + 'px "KaiTi","STKaiti","Kaiti SC","Songti SC",serif';
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.fillText(isRed ? NAME.r[t] : NAME.b[t], x, y + rad * 0.05);
  }

  function render() {
    if (!board) return;
    const W = marginPx * 2 + cell * 8, H = marginPx * 2 + cell * 9;

    const bg = ctx.createLinearGradient(0, 0, W, H);
    bg.addColorStop(0, '#f3ddb5');
    bg.addColorStop(0.45, '#ecd2a0');
    bg.addColorStop(1, '#dfbd88');
    ctx.fillStyle = bg;
    ctx.fillRect(0, 0, W, H);

    const rg = ctx.createRadialGradient(W * 0.5, H * 0.42, Math.min(W, H) * 0.18, W * 0.5, H * 0.5, Math.max(W, H) * 0.78);
    rg.addColorStop(0, 'rgba(255,255,255,.22)');
    rg.addColorStop(1, 'rgba(110,70,30,.16)');
    ctx.fillStyle = rg;
    ctx.fillRect(0, 0, W, H);

    // 外框
    const pad = cell * 0.3;
    ctx.strokeStyle = 'rgba(108,70,34,.85)';
    ctx.lineWidth = Math.max(1.5, cell * 0.045);
    roundRect(marginPx - pad, marginPx - pad, cell * 8 + pad * 2, cell * 9 + pad * 2, cell * 0.2);
    ctx.stroke();

    // 网格
    ctx.strokeStyle = 'rgba(96,64,32,.8)';
    ctx.lineWidth = Math.max(1, cell * 0.022);
    for (let r = 0; r < 10; r++) line(X(0), Y(r), X(8), Y(r));
    for (let c = 0; c < 9; c++) {
      if (c === 0 || c === 8) line(X(c), Y(0), X(c), Y(9));
      else { line(X(c), Y(0), X(c), Y(4)); line(X(c), Y(5), X(c), Y(9)); }
    }
    // 九宫
    line(X(3), Y(0), X(5), Y(2));
    line(X(5), Y(0), X(3), Y(2));
    line(X(3), Y(7), X(5), Y(9));
    line(X(5), Y(7), X(3), Y(9));

    // 炮位/兵位记号
    markPoint(2, 1); markPoint(2, 7); markPoint(7, 1); markPoint(7, 7);
    for (let c = 0; c < 9; c += 2) { markPoint(3, c); markPoint(6, c); }

    // 楚河汉界
    ctx.fillStyle = 'rgba(96,64,32,.55)';
    ctx.font = 'bold ' + Math.round(cell * 0.52) + 'px "KaiTi","STKaiti","Songti SC",serif';
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    const my = (Y(4) + Y(5)) / 2;
    ctx.fillText('楚  河', X(2), my);
    ctx.fillText('汉  界', X(6), my);

    // 最近一步
    if (lastMove != null) {
      brackets(E.mFrom(lastMove), 'rgba(70,120,200,.75)', Math.max(1.5, cell * 0.045));
      brackets(E.mTo(lastMove), 'rgba(220,150,60,.9)', Math.max(1.5, cell * 0.055));
    }

    // 被将军的将/帅
    if (checkSq >= 0) {
      const x = X(checkSq % 9), y = Y((checkSq / 9) | 0);
      const glow = ctx.createRadialGradient(x, y, cell * 0.1, x, y, cell * 0.62);
      glow.addColorStop(0, 'rgba(230,60,50,.55)');
      glow.addColorStop(1, 'rgba(230,60,50,0)');
      ctx.fillStyle = glow;
      ctx.beginPath(); ctx.arc(x, y, cell * 0.62, 0, Math.PI * 2); ctx.fill();
    }

    // 提示落点
    if (prefs.hint && selected >= 0) {
      for (let i = 0; i < selMoves.length; i++) {
        const t = E.mTo(selMoves[i]);
        const r = (t / 9) | 0, c = t % 9;
        if (board[t]) {
          ctx.beginPath();
          ctx.arc(X(c), Y(r), cell * 0.46, 0, Math.PI * 2);
          ctx.strokeStyle = 'rgba(40,170,110,.9)';
          ctx.lineWidth = Math.max(2, cell * 0.06);
          ctx.stroke();
        } else {
          ctx.beginPath();
          ctx.arc(X(c), Y(r), cell * 0.135, 0, Math.PI * 2);
          ctx.fillStyle = 'rgba(40,160,105,.55)';
          ctx.fill();
        }
      }
    }

    // 棋子
    const order = [];
    for (let i = 0; i < 90; i++) if (board[i]) order.push(i);
    order.sort(function (a, b) { return (a === selected ? 1 : 0) - (b === selected ? 1 : 0); });
    for (let i = 0; i < order.length; i++) {
      const sq = order[i];
      drawPiece((sq / 9) | 0, sq % 9, board[sq]);
    }

    // 选中金圈
    if (selected >= 0) {
      const x = X(selected % 9), y = Y((selected / 9) | 0);
      ctx.beginPath();
      ctx.arc(x, y, cell * 0.47, 0, Math.PI * 2);
      ctx.strokeStyle = 'rgba(230,170,60,.95)';
      ctx.lineWidth = Math.max(2, cell * 0.06);
      ctx.stroke();
    }
  }

  /* ---------- 中文棋谱 ---------- */
  const CN = ['', '一', '二', '三', '四', '五', '六', '七', '八', '九'];
  // 红方从右往左数（红方右侧 = 屏幕右侧 col8），黑方从其右侧（屏幕左侧 col0）数
  function fileNum(col, red) { return red ? 9 - col : col + 1; }
  function numStr(n, red) { return red ? CN[n] : String(n); }

  function moveToChinese(b, m, red) {
    const from = E.mFrom(m), to = E.mTo(m);
    const p = b[from];
    if (!p) return '';
    const t = p > 0 ? p : -p;
    const r1 = (from / 9) | 0, c1 = from % 9, r2 = (to / 9) | 0, c2 = to % 9;
    const name = p > 0 ? NAME.r[t] : NAME.b[t];

    const same = [];
    for (let r = 0; r < 10; r++) {
      const q = b[r * 9 + c1];
      if (q && (q > 0) === (p > 0) && (q > 0 ? q : -q) === t) same.push(r);
    }
    let head;
    if (same.length > 1) {
      same.sort(function (a, b2) { return red ? a - b2 : b2 - a; });
      const idx = same.indexOf(r1);
      let pre = '';
      if (same.length === 2) pre = idx === 0 ? '前' : '后';
      else if (same.length === 3) pre = ['前', '中', '后'][idx];
      else pre = idx === 0 ? '前' : (idx === same.length - 1 ? '后' : numStr(idx + 1, true));
      head = pre + name;
    } else {
      head = name + numStr(fileNum(c1, red), red);
    }

    let act;
    if (r1 === r2) {
      act = '平' + numStr(fileNum(c2, red), red);
    } else {
      const forward = red ? (r2 < r1) : (r2 > r1);
      act = forward ? '进' : '退';
      if (t === E.R || t === E.C || t === E.P || t === E.K) act += numStr(Math.abs(r2 - r1), red);
      else act += numStr(fileNum(c2, red), red);
    }
    return head + act;
  }

  /* ---------- 音效 ---------- */
  let audioCtx = null;
  function sound(kind) {
    if (!prefs.sound) return;
    try {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return;
      if (!audioCtx) audioCtx = new AC();
      if (audioCtx.state === 'suspended') audioCtx.resume();
      const t = audioCtx.currentTime;
      const o = audioCtx.createOscillator(), g = audioCtx.createGain();
      o.connect(g); g.connect(audioCtx.destination);
      if (kind === 'cap') {
        o.type = 'square';
        o.frequency.setValueAtTime(230, t);
        o.frequency.exponentialRampToValueAtTime(85, t + 0.13);
        g.gain.setValueAtTime(0.085, t);
        g.gain.exponentialRampToValueAtTime(0.001, t + 0.16);
        o.start(t); o.stop(t + 0.17);
      } else if (kind === 'check') {
        o.type = 'sine';
        o.frequency.setValueAtTime(920, t);
        o.frequency.setValueAtTime(1180, t + 0.1);
        g.gain.setValueAtTime(0.06, t);
        g.gain.exponentialRampToValueAtTime(0.001, t + 0.3);
        o.start(t); o.stop(t + 0.31);
      } else {
        o.type = 'triangle';
        o.frequency.setValueAtTime(780, t);
        o.frequency.exponentialRampToValueAtTime(430, t + 0.07);
        g.gain.setValueAtTime(0.055, t);
        g.gain.exponentialRampToValueAtTime(0.001, t + 0.1);
        o.start(t); o.stop(t + 0.11);
      }
    } catch (e) { }
  }

  /* ---------- 界面辅助 ---------- */
  function setStatus(text, cls) {
    statusEl.textContent = text;
    statusEl.className = 'status' + (cls ? ' ' + cls : '');
  }

  function updateMoves() {
    let html = '';
    for (let i = 0; i < history.length; i += 2) {
      const a = history[i] ? history[i].notation : '';
      const b = history[i + 1] ? history[i + 1].notation : '';
      html += '<div class="mv"><span class="no">' + (i / 2 + 1) + '.</span><span class="r">' + a + '</span><span class="b">' + b + '</span></div>';
    }
    movesEl.innerHTML = html || '<div class="empty">还没有走棋</div>';
    movesEl.scrollTop = movesEl.scrollHeight;
  }

  function updateStats() {
    if (!lastInfo) { statsEl.textContent = ''; return; }
    if (lastInfo.blunder) { statsEl.textContent = 'AI 随手走了一步…'; return; }
    const k = lastInfo.nodes >= 1000 ? (lastInfo.nodes / 1000).toFixed(0) + 'k' : String(lastInfo.nodes);
    statsEl.textContent = 'AI：深度 ' + lastInfo.depth + ' · ' + k + ' 节点 · ' + (lastInfo.elapsed / 1000).toFixed(2) + 's';
  }

  function buildLevels() {
    levelsEl.innerHTML = '';
    LEVEL_KEYS.forEach(function (key) {
      const btn = document.createElement('button');
      btn.className = 'level-btn' + (prefs.level === key ? ' active' : '');
      btn.textContent = LEVELS[key].name;
      btn.dataset.level = key;
      btn.addEventListener('click', function () {
        prefs.level = key;
        savePrefs();
        Array.prototype.forEach.call(levelsEl.children, function (b) {
          b.classList.toggle('active', b === btn);
        });
        levelDescEl.textContent = LEVELS[key].desc;
      });
      levelsEl.appendChild(btn);
    });
    levelDescEl.textContent = LEVELS[prefs.level].desc;
  }

  /* ---------- 游戏流程 ---------- */
  // 重复局面 / 60 回合规则：防止“来回捉子”无限循环
  function detectLoop() {
    if (history.length - lastCapPly >= 120) return { type: 'draw', text: '60 回合无吃子，和棋' };
    const cur = posHashes[posHashes.length - 1];
    const idxs = [];
    for (let i = 0; i < posHashes.length; i++) if (posHashes[i] === cur) idxs.push(i);
    if (idxs.length < 3) return null;
    const start = idxs[0];
    let redM = 0, redC = 0, blkM = 0, blkC = 0;
    for (let i = start; i < history.length; i++) {
      const h = history[i];
      if (h.red) { redM++; if (h.check) redC++; } else { blkM++; if (h.check) blkC++; }
    }
    const redAll = redM > 0 && redC === redM;
    const blkAll = blkM > 0 && blkC === blkM;
    if (redAll && !blkAll) return { type: 'lose', side: 'red', text: '红方长将，判负' };
    if (blkAll && !redAll) return { type: 'lose', side: 'black', text: '黑方长将，判负' };
    return { type: 'draw', text: '三次重复局面，和棋' };
  }

  function checkState() {
    const loop = detectLoop();
    if (loop) {
      gameOver = true;
      if (loop.type === 'draw') {
        setStatus(loop.text + '（无胜负）', 'bad');
      } else {
        const humanLost = (loop.side === 'red') === humanRed;
        setStatus(loop.text + '，' + (humanLost ? 'AI 获胜 😵' : '你赢了 🎉'), humanLost ? 'bad' : 'good');
      }
      sound('check');
      render();
      return;
    }
    cachedLegal = E.legalMoves(board, turnRed);
    const inChk = E.inCheck(board, turnRed);
    const ks = E.findKing(board, turnRed);
    checkSq = inChk ? ks : -1;

    if (cachedLegal.length === 0) {
      gameOver = true;
      const humanLost = (turnRed === humanRed);
      setStatus(humanLost ? '被将死了，AI 获胜 😵' : '绝杀！你赢了 🎉', humanLost ? 'bad' : 'good');
      sound('check');
      render();
      return;
    }
    if (inChk) {
      setStatus((turnRed === humanRed ? '你被将军了！' : 'AI 被将军！'), turnRed === humanRed ? 'bad' : 'good');
      sound('check');
    } else {
      setStatus(turnRed === humanRed ? '轮到你走棋' : 'AI 思考中…', turnRed === humanRed ? '' : 'think');
    }
    render();
    if (turnRed !== humanRed && !gameOver) scheduleAI();
  }

  function applyMove(m, isAI) {
    const notation = moveToChinese(board, m, turnRed);
    const cap = E.mCap(m);
    E.doMove(board, m);
    const moverRed = turnRed;
    turnRed = !turnRed;
    const gaveCheck = E.inCheck(board, turnRed);
    history.push({ move: m, notation: notation, red: moverRed, cap: cap, check: gaveCheck });
    posHashes.push(E.hashOf(board, turnRed));
    if (cap) lastCapPly = history.length;
    lastMove = m;
    selected = -1;
    selMoves = [];
    cachedLegal = null;
    checkSq = -1;
    if (cap) sound('cap'); else sound('move');
    updateMoves();
    checkState();
  }

  function scheduleAI() {
    if (gameOver) return;
    thinking = true;
    setStatus('AI 思考中…', 'think');
    const key = prefs.level;
    const cfg = LEVELS[key];
    const myGen = gen;
    setTimeout(function () {
      if (myGen !== gen) return;   // 已重开/换手，丢弃旧计算
      let res = null;
      try {
        res = E.chooseMove(board, turnRed, Object.assign({ recent: posHashes.slice(-30) }, cfg));
      } catch (err) {
        res = null;
      }
      thinking = false;
      if (!res || !res.move) { checkState(); return; }
      if (!res.blunder) lastInfo = res; else lastInfo = res;
      applyMove(res.move, true);
      updateStats();
    }, 50);
  }

  function select(sq) {
    selected = sq;
    const all = cachedLegal || (cachedLegal = E.legalMoves(board, turnRed));
    selMoves = all.filter(function (m) { return E.mFrom(m) === sq; });
    render();
  }

  function onSquare(sq) {
    if (gameOver || thinking) return;
    if (turnRed !== humanRed) return;
    const p = board[sq];
    if (selected >= 0) {
      for (let i = 0; i < selMoves.length; i++) {
        if (E.mTo(selMoves[i]) === sq) { applyMove(selMoves[i], false); return; }
      }
      if (p && (p > 0) === humanRed) { select(sq); return; }
      selected = -1; selMoves = []; render(); return;
    }
    if (p && (p > 0) === humanRed) select(sq);
  }

  function newGame() {
    gen++;
    board = E.initBoard();
    flip = !humanRed;
    turnRed = true;
    selected = -1;
    selMoves = [];
    cachedLegal = null;
    history = [];
    gameOver = false;
    thinking = false;
    lastMove = null;
    checkSq = -1;
    lastInfo = null;
    posHashes = [E.hashOf(board, true)];
    lastCapPly = 0;
    updateMoves();
    updateStats();
    render();
    setStatus(turnRed === humanRed ? '轮到你走棋' : 'AI 思考中…', turnRed === humanRed ? '' : 'think');
    if (turnRed !== humanRed) scheduleAI();
  }

  function undo() {
    if (thinking || !history.length) return;
    gameOver = false;
    let h = history.pop();
    E.undoMove(board, h.move);
    turnRed = h.red;
    if (turnRed !== humanRed && history.length) {
      h = history.pop();
      E.undoMove(board, h.move);
      turnRed = h.red;
    }
    posHashes.length = history.length + 1;
    lastCapPly = 0;
    for (let i = history.length - 1; i >= 0; i--) { if (history[i].cap) { lastCapPly = i + 1; break; } }
    selected = -1; selMoves = []; cachedLegal = null; checkSq = -1;
    lastMove = history.length ? history[history.length - 1].move : null;
    lastInfo = null;
    updateMoves(); updateStats(); render();
    setStatus(turnRed === humanRed ? '轮到你走棋' : 'AI 思考中…', turnRed === humanRed ? '' : 'think');
    if (turnRed !== humanRed) scheduleAI();
  }

  /* ---------- 事件 ---------- */
  canvas.addEventListener('click', function (ev) {
    const rect = canvas.getBoundingClientRect();
    const x = ev.clientX - rect.left;
    const y = ev.clientY - rect.top;
    let c = Math.round((x - marginPx) / cell);
    let r = Math.round((y - marginPx) / cell);
    if (r < 0 || r > 9 || c < 0 || c > 8) return;
    if (flip) { c = 8 - c; r = 9 - r; }
    const dx = x - X(c), dy = y - Y(r);
    if (Math.sqrt(dx * dx + dy * dy) > cell * 0.6) return;
    onSquare(r * 9 + c);
  });

  document.getElementById('btnNew').addEventListener('click', function () { newGame(); });
  document.getElementById('btnUndo').addEventListener('click', function () { undo(); });
  document.getElementById('btnFlip').addEventListener('click', function () {
    humanRed = !humanRed;
    newGame();
  });
  chkSound.checked = prefs.sound;
  chkSound.addEventListener('change', function () { prefs.sound = chkSound.checked; savePrefs(); });
  chkHint.checked = prefs.hint;
  chkHint.addEventListener('change', function () { prefs.hint = chkHint.checked; savePrefs(); render(); });

  let rt = null;
  window.addEventListener('resize', function () {
    clearTimeout(rt);
    rt = setTimeout(layout, 120);
  });

  buildLevels();
  layout();
  newGame();

  // 调试/自动化测试钩子（不影响正常使用）
  window.__xq = {
    state: function () {
      return { board: board, turnRed: turnRed, humanRed: humanRed, gameOver: gameOver, thinking: thinking, history: history };
    },
    square: onSquare,
    restart: newGame,
    undo: undo,
    setLevel: function (k) { if (LEVELS[k]) prefs.level = k; },
    hashes: function () { return posHashes; },
    loopNow: function () { return detectLoop(); },
    checkState: function () { checkState(); },
    note: function (from, to) { return moveToChinese(board, E.mk(from, to, board[to]), turnRed); }
  };
})();
