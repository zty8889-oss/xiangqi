'use strict';
/* 中国象棋引擎 —— 走法生成 / 合法性 / 局面评估 / Alpha-Beta 搜索
 * 棋种编码：正数=红方，负数=黑方；1帅 2仕 3相 4马 5车 6炮 7兵
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.XiangqiEngine = factory();
})(typeof self !== 'undefined' ? self : this, function () {

  const K = 1, A = 2, B = 3, N = 4, R = 5, C = 6, P = 7;
  const MATE = 30000, INF = 1e9;

  const DR = [-1, 1, 0, 0], DC = [0, 0, -1, 1];
  const DD = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
  // dr, dc, 马腿 dr, 马腿 dc
  const ND = [
    [-2, -1, -1, 0], [-2, 1, -1, 0], [2, -1, 1, 0], [2, 1, 1, 0],
    [-1, -2, 0, -1], [1, -2, 0, -1], [-1, 2, 0, 1], [1, 2, 0, 1]
  ];

  const VAL = [0, 6000, 220, 220, 420, 900, 460, 110];

  // 行镜像（红黑共用一张表）
  const MIR = new Int8Array(90);
  for (let r = 0; r < 10; r++) for (let c = 0; c < 9; c++) MIR[r * 9 + c] = (9 - r) * 9 + c;

  const now = (typeof performance !== 'undefined' && performance.now)
    ? function () { return performance.now(); }
    : function () { return Date.now(); };

  function mkPST(fn) {
    const t = new Int16Array(90);
    for (let r = 0; r < 10; r++) for (let c = 0; c < 9; c++) t[r * 9 + c] = Math.round(fn(r, c));
    return t;
  }

  // 兵：越靠敌方底线越值钱（红方视角，r0 = 敌方底线）
  const PST_P = new Int16Array([
    30, 40, 50, 60, 66, 60, 50, 40, 30,
    30, 38, 48, 58, 64, 58, 48, 38, 30,
    26, 34, 44, 52, 58, 52, 44, 34, 26,
    22, 30, 38, 46, 50, 46, 38, 30, 22,
    18, 24, 32, 38, 42, 38, 32, 24, 18,
    12, 16, 24, 28, 32, 28, 24, 16, 12,
    6, 4, 12, 14, 18, 14, 12, 4, 6,
    2, 0, 6, 0, 10, 0, 6, 0, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0
  ]);

  const PST_N = mkPST(function (r, c) {
    const cen = 4 - Math.abs(c - 4);
    let v = cen * 7 + (r <= 4 ? (4 - r) * 2 : 0);
    if (c === 0 || c === 8) v -= 8;
    return v;
  });
  const PST_C = mkPST(function (r, c) { return (4 - Math.abs(c - 4)) * 4; });
  const PST_R = mkPST(function (r, c) { return (4 - Math.abs(c - 4)) * 3 + (r <= 4 ? Math.max(0, 4 - r) : 0); });
  const PST_Z = new Int16Array(90);
  const PST = [null, PST_Z, PST_Z, PST_Z, PST_N, PST_R, PST_C, PST_P];

  /* ---------------- 基础 ---------------- */

  function inB(r, c) { return r >= 0 && r < 10 && c >= 0 && c < 9; }
  function inPalace(r, c, red) { return c >= 3 && c <= 5 && (red ? (r >= 7 && r <= 9) : (r >= 0 && r <= 2)); }

  function initBoard() {
    const b = new Int8Array(90);
    const back = [R, N, B, A, K, A, B, N, R];
    for (let c = 0; c < 9; c++) { b[c] = -back[c]; b[81 + c] = back[c]; }
    b[19] = -C; b[25] = -C;
    b[64] = C; b[70] = C;
    for (let c = 0; c < 9; c += 2) { b[27 + c] = -P; b[54 + c] = P; }
    return b;
  }

  function cloneBoard(b) { return Int8Array.from(b); }

  // 走法打包：from | to<<8 | (吃子+8)<<16
  function mk(from, to, cap) { return from | (to << 8) | ((cap + 8) << 16); }
  function mFrom(m) { return m & 255; }
  function mTo(m) { return (m >> 8) & 255; }
  function mCap(m) { return ((m >> 16) & 15) - 8; }

  function doMove(b, m) {
    const f = m & 255, t = (m >> 8) & 255;
    b[t] = b[f]; b[f] = 0;
  }
  function undoMove(b, m) {
    const f = m & 255, t = (m >> 8) & 255, cap = ((m >> 16) & 15) - 8;
    b[f] = b[t]; b[t] = cap;
  }

  /* ---------------- 走法生成 ---------------- */

  function genMoves(b, red, out) {
    out = out || [];
    for (let from = 0; from < 90; from++) {
      const p = b[from];
      if (!p) continue;
      if ((p > 0) !== red) continue;
      const t = p > 0 ? p : -p;
      const r = (from / 9) | 0, c = from % 9;

      if (t === K) {
        for (let k = 0; k < 4; k++) {
          const nr = r + DR[k], nc = c + DC[k];
          if (!inPalace(nr, nc, red)) continue;
          const to = nr * 9 + nc, q = b[to];
          if (q && (q > 0) === red) continue;
          out.push(mk(from, to, q));
        }
      } else if (t === A) {
        for (let k = 0; k < 4; k++) {
          const nr = r + DD[k][0], nc = c + DD[k][1];
          if (!inPalace(nr, nc, red)) continue;
          const to = nr * 9 + nc, q = b[to];
          if (q && (q > 0) === red) continue;
          out.push(mk(from, to, q));
        }
      } else if (t === B) {
        for (let k = 0; k < 4; k++) {
          const dr = DD[k][0], dc = DD[k][1];
          const nr = r + dr * 2, nc = c + dc * 2;
          if (!inB(nr, nc)) continue;
          if (red ? nr < 5 : nr > 4) continue;     // 不过河
          if (b[(r + dr) * 9 + (c + dc)]) continue; // 塞象眼
          const to = nr * 9 + nc, q = b[to];
          if (q && (q > 0) === red) continue;
          out.push(mk(from, to, q));
        }
      } else if (t === N) {
        for (let k = 0; k < 8; k++) {
          const nr = r + ND[k][0], nc = c + ND[k][1];
          if (!inB(nr, nc)) continue;
          if (b[(r + ND[k][2]) * 9 + (c + ND[k][3])]) continue; // 蹩马腿
          const to = nr * 9 + nc, q = b[to];
          if (q && (q > 0) === red) continue;
          out.push(mk(from, to, q));
        }
      } else if (t === R) {
        for (let k = 0; k < 4; k++) {
          let nr = r + DR[k], nc = c + DC[k];
          while (inB(nr, nc)) {
            const to = nr * 9 + nc, q = b[to];
            if (!q) out.push(mk(from, to, 0));
            else { if ((q > 0) !== red) out.push(mk(from, to, q)); break; }
            nr += DR[k]; nc += DC[k];
          }
        }
      } else if (t === C) {
        for (let k = 0; k < 4; k++) {
          let nr = r + DR[k], nc = c + DC[k], screen = false;
          while (inB(nr, nc)) {
            const to = nr * 9 + nc, q = b[to];
            if (!screen) {
              if (!q) out.push(mk(from, to, 0));
              else screen = true;
            } else if (q) {
              if ((q > 0) !== red) out.push(mk(from, to, q));
              break;
            }
            nr += DR[k]; nc += DC[k];
          }
        }
      } else { // 兵/卒
        const fr = r + (red ? -1 : 1);
        if (fr >= 0 && fr < 10) {
          const to = fr * 9 + c, q = b[to];
          if (!q || (q > 0) !== red) out.push(mk(from, to, q));
        }
        const crossed = red ? r <= 4 : r >= 5;
        if (crossed) {
          for (let s = -1; s <= 1; s += 2) {
            const nc = c + s;
            if (nc < 0 || nc > 8) continue;
            const to = r * 9 + nc, q = b[to];
            if (!q || (q > 0) !== red) out.push(mk(from, to, q));
          }
        }
      }
    }
    return out;
  }

  function findKing(b, red) {
    const rows = red ? [7, 8, 9] : [0, 1, 2];
    for (let i = 0; i < 3; i++) {
      const base = rows[i] * 9;
      for (let c = 3; c <= 5; c++) {
        const p = b[base + c];
        if (p && (red ? p === K : p === -K)) return base + c;
      }
    }
    return -1;
  }

  // sq 是否被 byRed 方攻击（含飞将）
  function isAttacked(b, sq, byRed) {
    const r = (sq / 9) | 0, c = sq % 9;
    for (let k = 0; k < 4; k++) {
      let nr = r + DR[k], nc = c + DC[k], count = 0, dist = 0;
      while (inB(nr, nc)) {
        dist++;
        const p = b[nr * 9 + nc];
        if (p) {
          const same = byRed ? p > 0 : p < 0;
          if (count === 0) {
            if (same) {
              const t = p > 0 ? p : -p;
              if (t === R) return true;
              if (t === K && (dist === 1 || DC[k] === 0)) return true; // 贴身 / 飞将
            }
            count = 1;
          } else {
            if (same && (p > 0 ? p : -p) === C) return true;
            break;
          }
        }
        nr += DR[k]; nc += DC[k];
      }
    }
    // 马
    for (let k = 0; k < 8; k++) {
      const nr = r + ND[k][0], nc = c + ND[k][1];
      if (!inB(nr, nc)) continue;
      const p = b[nr * 9 + nc];
      if (!p) continue;
      if ((byRed ? p > 0 : p < 0) && (p > 0 ? p : -p) === N) {
        let lr, lc;
        if (Math.abs(ND[k][0]) === 2) { lr = r + ND[k][0] / 2; lc = c + ND[k][1]; }
        else { lr = r + ND[k][0]; lc = c + ND[k][1] / 2; }
        if (!b[lr * 9 + lc]) return true;
      }
    }
    // 兵/卒
    const pr = byRed ? r + 1 : r - 1;
    if (pr >= 0 && pr < 10) {
      const p = b[pr * 9 + c];
      if (p && (byRed ? p > 0 : p < 0) && (p > 0 ? p : -p) === P) return true;
    }
    for (let s = -1; s <= 1; s += 2) {
      const nc = c + s;
      if (nc < 0 || nc > 8) continue;
      const p = b[r * 9 + nc];
      if (!p) continue;
      if ((byRed ? p > 0 : p < 0) && (p > 0 ? p : -p) === P) {
        const crossed = byRed ? r <= 4 : r >= 5;
        if (crossed) return true;
      }
    }
    // 仕/士
    for (let k = 0; k < 4; k++) {
      const nr = r + DD[k][0], nc = c + DD[k][1];
      if (!inB(nr, nc)) continue;
      const p = b[nr * 9 + nc];
      if (p && (byRed ? p > 0 : p < 0) && (p > 0 ? p : -p) === A) return true;
    }
    // 相/象（理论需要，正常打不到将）
    for (let k = 0; k < 4; k++) {
      const nr = r + DD[k][0] * 2, nc = c + DD[k][1] * 2;
      if (!inB(nr, nc)) continue;
      const p = b[nr * 9 + nc];
      if (p && (byRed ? p > 0 : p < 0) && (p > 0 ? p : -p) === B && !b[(r + DD[k][0]) * 9 + (c + DD[k][1])]) return true;
    }
    return false;
  }

  function inCheck(b, red) {
    const ks = findKing(b, red);
    if (ks < 0) return true;
    return isAttacked(b, ks, !red);
  }

  function legalMoves(b, red) {
    const pseudo = genMoves(b, red, []);
    const out = [];
    for (let i = 0; i < pseudo.length; i++) {
      const m = pseudo[i];
      doMove(b, m);
      const ks = findKing(b, red);
      if (ks >= 0 && !isAttacked(b, ks, !red)) out.push(m);
      undoMove(b, m);
    }
    return out;
  }

  /* ---------------- 局面哈希（用于重复局面/循环判断） ---------------- */

  const Z = [];
  (function () {
    let seed = 0x2545F491 | 0;
    function rnd() {
      seed ^= seed << 13; seed |= 0;
      seed ^= seed >>> 17;
      seed ^= seed << 5; seed |= 0;
      return seed | 0;
    }
    for (let p = 0; p < 15; p++) {
      const arr = new Int32Array(90);
      for (let i = 0; i < 90; i++) arr[i] = rnd();
      Z.push(arr);
    }
  })();
  const ZSIDE = 0x5f3a7c21 | 0;

  function hashOf(b, red) {
    let h = 0;
    for (let i = 0; i < 90; i++) { const p = b[i]; if (p) h ^= Z[p + 7][i]; }
    if (!red) h ^= ZSIDE;
    return h | 0;
  }

  // 走一步后的哈希（b 为走之前的棋盘，含换边）
  function stepHash(h, b, m) {
    const f = m & 255, t = (m >> 8) & 255;
    const p = b[f], cap = b[t];
    let h2 = h ^ Z[p + 7][f] ^ Z[p + 7][t];
    if (cap) h2 ^= Z[cap + 7][t];
    return (h2 ^ ZSIDE) | 0;
  }

  /* ---------------- 评估 ---------------- */

  function evaluate(b) {
    let s = 0;
    for (let i = 0; i < 90; i++) {
      const p = b[i];
      if (!p) continue;
      if (p > 0) s += VAL[p] + PST[p][i];
      else { const t = -p; s -= VAL[t] + PST[t][MIR[i]]; }
    }
    return s;
  }

  /* ---------------- 搜索 ---------------- */

  let nodes = 0, deadline = 0, aborted = false, QS_MAX = 3;
  let killers = [];

  function orderMoves(b, moves, ply) {
    const n = moves.length;
    if (n < 2) return moves;
    const k1 = (ply != null && ply >= 0 && killers[ply]) ? killers[ply][0] : 0;
    const k2 = (ply != null && ply >= 0 && killers[ply]) ? killers[ply][1] : 0;
    const sc = new Int32Array(n);
    for (let i = 0; i < n; i++) {
      const m = moves[i], cap = mCap(m);
      if (cap) {
        const atk = b[mFrom(m)]; const at = atk > 0 ? atk : -atk;
        sc[i] = 100000 + VAL[cap > 0 ? cap : -cap] * 16 - (at > 0 ? VAL[at] : 0);
      } else if (m === k1) sc[i] = 90000;
      else if (m === k2) sc[i] = 80000;
      else sc[i] = 0;
    }
    for (let i = 1; i < n; i++) {
      const m = moves[i], s = sc[i];
      let j = i - 1;
      while (j >= 0 && sc[j] < s) { moves[j + 1] = moves[j]; sc[j + 1] = sc[j]; j--; }
      moves[j + 1] = m; sc[j + 1] = s;
    }
    return moves;
  }

  function quiesce(b, red, alpha, beta, qd) {
    if (aborted) return 0;
    if ((++nodes & 1023) === 0 && now() > deadline) { aborted = true; return 0; }
    const stand = red ? evaluate(b) : -evaluate(b);
    if (qd >= QS_MAX) return stand;
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    const all = genMoves(b, red, []);
    const caps = [];
    for (let i = 0; i < all.length; i++) if (mCap(all[i]) !== 0) caps.push(all[i]);
    orderMoves(b, caps);
    for (let i = 0; i < caps.length; i++) {
      const m = caps[i];
      const c = mCap(m); const gain = VAL[c > 0 ? c : -c];
      if (stand + gain + 120 < alpha) continue;
      doMove(b, m);
      const ks = findKing(b, red);
      if (ks < 0 || isAttacked(b, ks, !red)) { undoMove(b, m); continue; }
      const v = -quiesce(b, !red, -beta, -alpha, qd + 1);
      undoMove(b, m);
      if (aborted) return 0;
      if (v >= beta) return beta;
      if (v > alpha) alpha = v;
    }
    return alpha;
  }

  const path = new Int32Array(64);

  function negamax(b, red, depth, alpha, beta, ply, h) {
    if (aborted) return 0;
    if ((++nodes & 1023) === 0 && now() > deadline) { aborted = true; return 0; }
    // 搜索路径内出现重复局面 → 按和棋处理，避免“来回捉子”式循环
    if (h != null) {
      for (let k = 0; k < ply; k++) if (path[k] === h) return 0;
      path[ply] = h;
    }
    if (depth <= 0) {
      if (QS_MAX <= 0) return red ? evaluate(b) : -evaluate(b);
      return quiesce(b, red, alpha, beta, 0);
    }
    const moves = genMoves(b, red, []);
    orderMoves(b, moves, ply);
    let best = -INF, any = false;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const h2 = h == null ? null : stepHash(h, b, m);
      doMove(b, m);
      const ks = findKing(b, red);
      if (ks < 0 || isAttacked(b, ks, !red)) { undoMove(b, m); continue; }
      any = true;
      const v = -negamax(b, !red, depth - 1, -beta, -alpha, ply + 1, h2);
      undoMove(b, m);
      if (aborted) return 0;
      if (v > best) best = v;
      if (v > alpha) alpha = v;
      if (alpha >= beta) {
        if (!mCap(m)) {   // 杀手着法：让同一层的安静着法优先尝试
          const k = killers[ply] || (killers[ply] = [-1, -1]);
          if (k[0] !== m) { k[1] = k[0]; k[0] = m; }
        }
        break;
      }
    }
    if (!any) return -MATE + ply;   // 被将死 / 困毙
    return best;
  }

  /* cfg: {depth, time, blunder, noise, wide, qs} */
  function chooseMove(b, red, cfg) {
    const t0 = now();
    deadline = t0 + (cfg.time || 500);
    aborted = false;
    nodes = 0;
    killers = [];
    QS_MAX = cfg.qs == null ? 3 : cfg.qs;

    const roots = legalMoves(b, red);
    if (roots.length === 0) return { move: null, depth: 0, nodes: 0, elapsed: 0 };

    const h0 = hashOf(b, red);
    path[0] = h0;
    const recent = cfg.recent && cfg.recent.length ? cfg.recent : null;
    if (cfg.blunder && Math.random() < cfg.blunder) {
      return {
        move: roots[(Math.random() * roots.length) | 0],
        depth: 0, nodes: 0, elapsed: now() - t0, blunder: true
      };
    }

    let ordered = orderMoves(b, roots.slice(), -1);
    let bestMove = ordered[0], bestScore = -INF, reached = 0;

    for (let d = 1; d <= cfg.depth; d++) {
      if (bestMove) {
        const idx = ordered.indexOf(bestMove);
        if (idx > 0) { ordered.splice(idx, 1); ordered.unshift(bestMove); }
      }
      let alpha = -INF, localBest = null, localScore = -INF;
      const scored = [];
      for (let i = 0; i < ordered.length; i++) {
        const m = ordered[i];
        const h1 = stepHash(h0, b, m);
        let rep = 0;
        if (recent) for (let r = 0; r < recent.length; r++) if (recent[r] === h1) rep++;
        doMove(b, m);
        let v = (cfg.wide || i === 0)
          ? -negamax(b, !red, d - 1, -INF, INF, 1, h1)
          : -negamax(b, !red, d - 1, -INF, -alpha, 1, h1);
        undoMove(b, m);
        if (aborted) break;
        // 重复局面：再来一次就是三次重复（判和/判负），按和棋估；重复过一次扣分，避免来回磨
        if (rep >= 2) v = Math.min(v, 0);
        else if (rep === 1) v -= 120;
        scored.push([m, v]);
        if (v > localScore) { localScore = v; localBest = m; }
        if (v > alpha) alpha = v;
      }
      if (aborted || !localBest) break;

      bestMove = localBest; bestScore = localScore; reached = d;

      if (cfg.noise > 0 && scored.length > 1) {
        let top = -INF;
        for (let i = 0; i < scored.length; i++) if (scored[i][1] > top) top = scored[i][1];
        const pool = scored.filter(function (s) { return s[1] >= top - cfg.noise; });
        const pick = pool[(Math.random() * pool.length) | 0];
        bestMove = pick[0]; bestScore = pick[1];
      }

      scored.sort(function (x, y) { return y[1] - x[1]; });
      ordered = scored.map(function (s) { return s[0]; });

      if (bestScore > MATE - 500) break;
      if (now() > deadline - 25) break;
    }

    return { move: bestMove, depth: reached, nodes: nodes, score: bestScore, elapsed: now() - t0 };
  }

  // 调试：列出根节点每个走法的分数（无限窗，精确）
  function rootScores(b, red, cfg) {
    deadline = now() + (cfg.time || 4000);
    aborted = false; nodes = 0; QS_MAX = cfg.qs == null ? 3 : cfg.qs;
    const roots = legalMoves(b, red);
    const res = [];
    const h0 = hashOf(b, red);
    path[0] = h0;
    for (let i = 0; i < roots.length; i++) {
      const h1 = stepHash(h0, b, roots[i]);
      doMove(b, roots[i]);
      const v = -negamax(b, !red, (cfg.depth || 3) - 1, -INF, INF, 1, h1);
      undoMove(b, roots[i]);
      if (aborted) break;
      res.push({ m: roots[i], v: v });
    }
    res.sort(function (x, y) { return y.v - x.v; });
    return { res: res, aborted: aborted, nodes: nodes };
  }

  function perft(b, red, depth) {
    if (depth === 0) return 1;
    const moves = legalMoves(b, red);
    if (depth === 1) return moves.length;
    let n = 0;
    for (let i = 0; i < moves.length; i++) {
      doMove(b, moves[i]);
      n += perft(b, !red, depth - 1);
      undoMove(b, moves[i]);
    }
    return n;
  }

  return {
    K: K, A: A, B: B, N: N, R: R, C: C, P: P,
    MATE: MATE,
    initBoard: initBoard,
    cloneBoard: cloneBoard,
    genMoves: genMoves,
    legalMoves: legalMoves,
    doMove: doMove,
    undoMove: undoMove,
    findKing: findKing,
    isAttacked: isAttacked,
    inCheck: inCheck,
    evaluate: evaluate,
    chooseMove: chooseMove,
    perft: perft,
    rootScores: rootScores,
    hashOf: hashOf,
    stepHash: stepHash,
    mk: mk,
    mFrom: mFrom,
    mTo: mTo,
    mCap: mCap,
    VAL: VAL
  };
});
