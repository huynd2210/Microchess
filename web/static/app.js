/* 4x5 Microchess Perfect-Play Lichess-Style Analysis Board */
(() => {
  "use strict";

  function pieceSvg(ch) {
    const isWhite = ch === ch.toLowerCase();
    const fill = isWhite ? "#f8fafc" : "#141b26";
    const stroke = isWhite ? "#1e293b" : "#cbd5e1";
    const strokeW = isWhite ? "1.9" : "1.35";
    const detail = isWhite ? "#334155" : "#94a3b8";
    const t = ch.toLowerCase();

    const shapes = {
      k: `
        <path d="M22.5 6v6M19.5 9h6" stroke="${stroke}" stroke-width="2.2" stroke-linecap="round"/>
        <path d="M22.5 25s4.5-7.5 3-10.5c0 0-1-2.5-3-2.5s-3 2.5-3 2.5c-1.5 3 3 10.5 3 10.5" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}"/>
        <path d="M11.5 37c5.5 3.5 15.5 3.5 21 0v-7s9-4.5 6-10.5c-4-6.5-13.5-3.5-16 4V27v-3.5c-2.5-7.5-12-10.5-16-4-3 6 5 10 5 10V37z" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <path d="M11.5 30c5.5-3 15.5-3 21 0M11.5 33.5c5.5-3 15.5-3 21 0" fill="none" stroke="${detail}" stroke-width="1.3"/>
      `,
      r: `
        <path d="M9 39h27v-3H9v3zM12 36v-4h21v4H12zM11 14V9h4v2h5V9h5v2h5V9h4v5" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <path d="M34 14l-3 3H14l-3-3" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <path d="M31 17v12.5H14V17" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}"/>
        <path d="M31 29.5l1.5 2.5h-20l1.5-2.5" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
      `,
      b: `
        <path d="M9 36c3.39-.97 10.11.43 13.5-2 3.39 2.43 10.11 1.03 13.5 2 0 0 1.65.54 3 2-.68.97-1.65.99-3 .5-3.39-.97-10.11.46-13.5-1-3.39 1.46-10.11.03-13.5 1-1.35.49-2.32.47-3-.5 1.35-1.46 3-2 3-2z" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <path d="M15 32c2.5 2.5 12.5 2.5 15 0 .5-1.5 0-2 0-2 0-2.5-2.5-4-2.5-4 5.5-1.5 6-11.5-5-15.5-11 4-10.5 14-5 15.5 0 0-2.5 1.5-2.5 4 0 0-.5.5 0 2z" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <circle cx="22.5" cy="8" r="2.7" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}"/>
        <path d="M17.5 26h10M15 30h15M22.5 15.5v5M20 18h5" fill="none" stroke="${detail}" stroke-width="1.35" stroke-linecap="round"/>
      `,
      n: `
        <path d="M22 10c10.5 1 16.5 8 16 29H15c0-9 10-6.5 8-21" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <path d="M24 18c.38 2.91-5.55 7.37-8 9-3 2-2.82 4.34-5 4-1.042-.94 1.41-3.04 0-3-1 0 .19 1.23-1 2-1 0-4.003 1-4-4 0-2 6-12 6-12s1.89-1.9 2-3.5c-.73-.994-.5-2-.5-3 1-1 3 2.5 3 2.5h2s.78-1.992 2.5-3c1 0 1 3 1 3" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
        <circle cx="15" cy="15.5" r="1.2" fill="${detail}"/>
      `,
      p: `
        <path d="M22.5 9c-2.21 0-4 1.79-4 4 0 .89.29 1.71.78 2.38C17.33 16.5 16 18.59 16 21c0 2.03.94 3.84 2.41 5.03-3 1.06-7.41 5.55-7.41 13.47h23c0-7.92-4.41-12.41-7.41-13.47 1.47-1.19 2.41-3 2.41-5.03 0-2.41-1.33-4.5-3.28-5.62.49-.67.78-1.49.78-2.38 0-2.21-1.79-4-4-4z" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW}" stroke-linejoin="round"/>
      `,
    };
    return `<svg class="piece" viewBox="0 0 45 45" aria-hidden="true">${shapes[t] || ""}</svg>`;
  }

  const state = {
    humanSide: "white",
    aiSide: "black",
    moves: [],           // full game line (for redo / move-table scrubbing)
    moveBadges: [],      // badge recorded after each ply (shown right-aligned in Lichess table!)
    cursor: 0,           // current ply index shown on board (0..moves.length)
    serverData: null,
    selectedSq: null,
    hoverMove: null,
    showEval: true,
    pvCollapsed: false,
    busy: false,
  };

  // DOM refs
  const elBoard = document.getElementById("board");
  const elBtnWhite = document.getElementById("btnPlayWhite");
  const elBtnBlack = document.getElementById("btnPlayBlack");
  const elBtnFlipRole = document.getElementById("btnFlipRole");
  const elBtnNewGame = document.getElementById("btnNewGame");
  const elBtnFirst = document.getElementById("btnFirst");
  const elBtnUndo = document.getElementById("btnUndo");
  const elBtnRedo = document.getElementById("btnRedo");
  const elBtnLast = document.getElementById("btnLast");
  const elChkEval = document.getElementById("chkEval");
  const elEngineHeader = document.getElementById("engineHeader");
  const elExpectedScore = document.getElementById("expectedScore");
  const elExpectedSub = document.getElementById("expectedSub");
  const elExpectedDetail = document.getElementById("expectedDetail");
  const elCloudBadge = document.getElementById("cloudBadge");
  const elBtnInfoToggle = document.getElementById("btnInfoToggle");
  const elCertDrawer = document.getElementById("certDrawer");
  const elCertName = document.getElementById("certName");
  const elCertStats = document.getElementById("certStats");
  const elPvSection = document.getElementById("pvSection");
  const elPvHeader = document.getElementById("pvHeader");
  const elPvSummary = document.getElementById("pvSummary");
  const elBtnPvCollapse = document.getElementById("btnPvCollapse");
  const elEvalList = document.getElementById("evalList");
  const elEvalSpinner = document.getElementById("evalSpinner");
  const elMoveTable = document.getElementById("moveTable");
  const elMoveTableWrap = document.getElementById("moveTableWrap");
  const elStatusStrip = document.getElementById("statusStrip");
  const elTopPlayer = document.getElementById("topPlayer");
  const elBottomPlayer = document.getElementById("bottomPlayer");
  const elTopDot = document.getElementById("topDot");
  const elBottomDot = document.getElementById("bottomDot");
  const elTopName = document.getElementById("topName");
  const elBottomName = document.getElementById("bottomName");
  const elTopMeta = document.getElementById("topMeta");
  const elBottomMeta = document.getElementById("bottomMeta");
  const elGaugeBlack = document.getElementById("gaugeBlack");
  const elGaugeLabel = document.getElementById("gaugeLabel");
  const elPromoModal = document.getElementById("promoModal");
  const elPromoChoices = document.getElementById("promoChoices");
  const elPromoCancel = document.getElementById("promoCancel");

  async function postJson(url, payload) {
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    const data = await res.json();
    if (!res.ok) throw new Error(data.error || `HTTP ${res.status}`);
    return data;
  }

  function setBusy(flag) {
    state.busy = flag;
    elEvalSpinner.classList.toggle("hidden", !flag);
    updateNavButtons();
  }

  function activeMoves() {
    return state.moves.slice(0, state.cursor);
  }

  function updateNavButtons() {
    const minHumanPly = state.humanSide === "white" ? 0 : 1;
    elBtnFirst.disabled = state.busy || state.cursor <= minHumanPly;
    elBtnUndo.disabled  = state.busy || state.cursor <= minHumanPly;
    elBtnRedo.disabled  = state.busy || state.cursor >= state.moves.length;
    elBtnLast.disabled  = state.busy || state.cursor >= state.moves.length;
  }

  // Analyze current cursor position (no AI move triggered unless autoAi=true)
  async function loadCursor(autoAi = false, budgetMs = 80) {
    setBusy(true);
    state.selectedSq = null;
    state.hoverMove = null;
    closePromoModal();
    try {
      const url = autoAi ? "/api/ai-move" : "/api/analyze";
      const data = await postJson(url, {
        ai_side: state.aiSide,
        moves: activeMoves(),
        include_eval: state.showEval,
        budget_ms: budgetMs,
      });
      if (autoAi && data.played_ai_move) {
        state.moves = data.moves;
        state.cursor = data.moves.length;
        // Record badge for the AI's move
        if (data.expected_result) {
          state.moveBadges[state.cursor - 1] = {
            badge: data.expected_result.badge,
            result: data.expected_result.result,
          };
        }
      } else if (state.cursor > 0 && data.expected_result) {
        state.moveBadges[state.cursor - 1] = {
          badge: data.expected_result.badge,
          result: data.expected_result.result,
        };
      }
      state.serverData = data;
      render();
    } catch (err) {
      elStatusStrip.textContent = `Error: ${err.message}`;
      elStatusStrip.className = "status-strip win";
    } finally {
      setBusy(false);
    }
  }

  // Single-roundtrip human move + instant AI reply!
  async function playHumanMove(notation) {
    if (state.busy) return;
    // Truncate redo history if playing from an earlier ply
    const nextLine = state.moves.slice(0, state.cursor);
    const prevMoveObj = state.serverData?.legal_moves?.find((m) => m.notation === notation);
    nextLine.push(notation);
    state.moves = nextLine;
    state.moveBadges = state.moveBadges.slice(0, state.cursor);
    if (prevMoveObj?.eval) {
      state.moveBadges.push({ badge: prevMoveObj.eval.badge, result: prevMoveObj.eval.result });
    } else {
      state.moveBadges.push(null);
    }
    state.cursor = state.moves.length;

    // Single fast call: server replays human's move, plays AI's reply immediately, and analyzes!
    await loadCursor(true, 80);
  }

  function stepToPly(targetPly) {
    if (state.busy) return;
    const minPly = state.humanSide === "white" ? 0 : Math.min(1, state.moves.length);
    const clamped = Math.max(minPly, Math.min(state.moves.length, targetPly));
    if (clamped === state.cursor) return;
    state.cursor = clamped;
    loadCursor(false, 80);
  }

  function handleUndo() {
    if (state.busy || !state.serverData) return;
    // Step back cleanly to human's previous turn (2 plies if it's currently human's turn, else 1 ply)
    const isHumanTurnNow = state.serverData.turn === state.humanSide;
    const step = isHumanTurnNow ? 2 : 1;
    stepToPly(state.cursor - step);
  }

  function handleRedo() {
    if (state.busy || state.cursor >= state.moves.length) return;
    // Step forward 2 plies (or 1 if at end) so we land on human's turn
    const step = Math.min(2, state.moves.length - state.cursor);
    stepToPly(state.cursor + step);
  }

  function startNewGame(humanSide) {
    state.humanSide = humanSide;
    state.aiSide = humanSide === "white" ? "black" : "white";
    state.moves = [];
    state.moveBadges = [];
    state.cursor = 0;
    elBtnWhite.classList.toggle("active", humanSide === "white");
    elBtnBlack.classList.toggle("active", humanSide === "black");
    // If human plays Black, AI (White) immediately plays 1. c1b3 in one call!
    loadCursor(humanSide === "black", 80);
  }

  function isOwnPiece(ch, side) {
    if (!ch || ch === ".") return false;
    return side === "white" ? ch === ch.toLowerCase() : ch === ch.toUpperCase();
  }

  function legalFrom(sq) {
    if (!state.serverData || state.serverData.is_ai_turn || state.serverData.status !== "ongoing") return [];
    return state.serverData.legal_moves.filter((m) => m.from === sq);
  }

  function onSquareClick(sq) {
    if (state.busy || !state.serverData) return;
    const d = state.serverData;
    if (d.status !== "ongoing" || d.is_ai_turn) return;

    if (state.selectedSq !== null) {
      const matching = legalFrom(state.selectedSq).filter((m) => m.to === sq);
      if (matching.length === 1) {
        playHumanMove(matching[0].notation);
        return;
      }
      if (matching.length > 1) {
        openPromoModal(matching);
        return;
      }
    }

    if (isOwnPiece(d.board[sq], state.humanSide) && legalFrom(sq).length > 0) {
      state.selectedSq = state.selectedSq === sq ? null : sq;
    } else {
      state.selectedSq = null;
    }
    renderBoard();
  }

  function openPromoModal(promoMoves) {
    const labels = { r: "Rook", b: "Bishop", n: "Knight" };
    elPromoChoices.innerHTML = "";
    for (const m of promoMoves) {
      const btn = document.createElement("button");
      btn.className = "promo-btn";
      const ch = state.humanSide === "white" ? m.promo : m.promo.toUpperCase();
      const badge = m.eval ? `<span class="pill ${pillClass(m.eval)}">${m.eval.badge}</span>` : "";
      btn.innerHTML = `${pieceSvg(ch)}<span>${labels[m.promo] || m.promo}</span>${badge}`;
      btn.addEventListener("click", () => {
        closePromoModal();
        playHumanMove(m.notation);
      });
      elPromoChoices.appendChild(btn);
    }
    elPromoModal.classList.remove("hidden");
  }

  function closePromoModal() {
    elPromoModal.classList.add("hidden");
  }

  function isLosingEval(ev) {
    return ev && (ev.result === "AI_WIN" || ev.result === "LIKELY_AI_WIN");
  }

  function pillClass(ev) {
    if (!ev) return "pill-warn";
    if (ev.result === "AI_WIN") return "pill-loss";
    if (ev.result === "LIKELY_AI_WIN") return "pill-warn";
    return "pill-safe";
  }

  function sqBadgeClass(ev) {
    if (!ev) return "";
    if (ev.result === "AI_WIN") return "loss";
    if (ev.result === "LIKELY_AI_WIN") return "warn";
    return "draw";
  }

  function renderBoard() {
    const d = state.serverData;
    if (!d) return;
    const flipped = state.humanSide === "black";
    const legalSelected = state.selectedSq !== null ? legalFrom(state.selectedSq) : [];

    const targetMap = new Map();
    for (const m of legalSelected) {
      const prev = targetMap.get(m.to);
      if (!prev || ((m.eval?.rank ?? 999999) < (prev.eval?.rank ?? 999999))) {
        targetMap.set(m.to, m);
      }
    }

    const kingCh = d.turn === "white" ? "k" : "K";
    const checkSq = d.in_check ? d.board.indexOf(kingCh) : -1;

    elBoard.innerHTML = "";
    for (let vr = 0; vr < 5; vr++) {
      for (let vc = 0; vc < 4; vc++) {
        const r = flipped ? 4 - vr : vr;
        const c = flipped ? 3 - vc : vc;
        const sq = r * 4 + c;
        const ch = d.board[sq];

        const cell = document.createElement("div");
        cell.className = `square ${(r + c) % 2 === 0 ? "light" : "dark"}`;
        if (d.last_move && (sq === d.last_move.from || sq === d.last_move.to)) cell.classList.add("last-move");
        if (sq === state.selectedSq) cell.classList.add("selected");
        if (state.hoverMove && (sq === state.hoverMove.from || sq === state.hoverMove.to)) cell.classList.add("hover-move");
        if (sq === checkSq) cell.classList.add("in-check");

        if (vc === 0) {
          const rankEl = document.createElement("span");
          rankEl.className = "coord-rank";
          rankEl.textContent = String(5 - r);
          cell.appendChild(rankEl);
        }
        if (vr === 4) {
          const fileEl = document.createElement("span");
          fileEl.className = "coord-file";
          fileEl.textContent = String.fromCharCode(97 + c);
          cell.appendChild(fileEl);
        }

        if (ch !== ".") cell.insertAdjacentHTML("beforeend", pieceSvg(ch));

        const tgtMove = targetMap.get(sq);
        if (tgtMove) {
          const ev = state.showEval ? tgtMove.eval : null;
          const marker = document.createElement("div");
          if (ch === ".") {
            marker.className = "move-dot" + (ev ? (isLosingEval(ev) ? " dot-loss" : " dot-draw") : "");
          } else {
            marker.className = "capture-ring" + (ev ? (isLosingEval(ev) ? " ring-loss" : " ring-draw") : "");
          }
          cell.appendChild(marker);
          if (ev) {
            const b = document.createElement("span");
            b.className = `sq-badge ${sqBadgeClass(ev)}`;
            b.textContent = ev.badge;
            cell.appendChild(b);
          }
        }

        cell.addEventListener("click", () => onSquareClick(sq));
        elBoard.appendChild(cell);
      }
    }
  }

  function renderPanels() {
    const d = state.serverData;
    if (!d) return;

    const aiIsWhite = state.aiSide === "white";
    elTopDot.className = `dot ${aiIsWhite ? "dot-white" : "dot-black"}`;
    elBottomDot.className = `dot ${aiIsWhite ? "dot-black" : "dot-white"}`;
    elTopName.textContent = `AO* Perfect AI (${aiIsWhite ? "White" : "Black"})`;
    elBottomName.textContent = `You (${aiIsWhite ? "Black" : "White"})`;
    elTopMeta.textContent = d.status === "ongoing" && d.is_ai_turn ? "Thinking…" : "";
    elBottomMeta.textContent = d.status === "ongoing" && !d.is_ai_turn ? "Your turn" : "";
    elTopPlayer.classList.toggle("active-turn", d.status === "ongoing" && d.is_ai_turn);
    elBottomPlayer.classList.toggle("active-turn", d.status === "ongoing" && !d.is_ai_turn);

    // Engine header + vertical eval gauge
    const er = d.expected_result || { result: "DRAW", proven: false, badge: "DRAW", short: "Draw", detail: "" };
    const aiLbl = aiIsWhite ? "White" : "Black";
    elEngineHeader.className = "engine-header";
    let topShare = 50; // % of gauge filled by top player (AI)
    if (er.result === "AI_WIN") {
      elEngineHeader.classList.add("state-loss");
      elExpectedScore.textContent = er.badge || "LOSS";
      elExpectedSub.textContent = er.dist != null && er.dist > 0 ? `${aiLbl} mates in ${er.dist}p` : `${aiLbl} wins`;
      elCloudBadge.textContent = "PROVEN";
      elCloudBadge.className = "cloud-badge loss";
      topShare = 95;
      elGaugeLabel.textContent = er.badge || "W";
    } else if (er.result === "LIKELY_AI_WIN") {
      elEngineHeader.classList.add("state-warn");
      elExpectedScore.textContent = "LOSS*";
      elExpectedSub.textContent = `${aiLbl} winning`;
      elCloudBadge.textContent = "EST";
      elCloudBadge.className = "cloud-badge warn";
      topShare = 84;
      elGaugeLabel.textContent = "+";
    } else {
      elExpectedScore.textContent = er.badge || "D∞";
      elExpectedSub.textContent = er.short || "Draw (Proven)";
      elCloudBadge.textContent = "PROVEN";
      elCloudBadge.className = "cloud-badge safe";
      topShare = 50;
      elGaugeLabel.textContent = "=";
    }
    // Gauge top half is Black when playing White, White when playing Black
    elGaugeBlack.style.background = aiIsWhite ? "#e2e8f0" : "#1f2937";
    elGaugeBlack.nextElementSibling.style.background = aiIsWhite ? "#1f2937" : "#e2e8f0";
    elGaugeBlack.style.height = `${topShare}%`;

    elExpectedDetail.textContent = er.detail || "";

    // Certificate drawer info
    const pi = d.proof_info || {};
    elCertName.textContent = pi.certificate || "—";
    elCertStats.textContent =
      pi.proof_states != null
        ? `${pi.proof_states.toLocaleString()} >=7m draw · ${(pi.mate_states ?? 0).toLocaleString()} >=7m mate + 578.9M TB6`
        : "11 opening branches + 578.9M TB6";

    // PV / Legal Moves strip
    if (!state.showEval) {
      elPvSummary.textContent = "Move outcomes hidden (toggle green switch above)";
      elEvalList.classList.add("hidden");
    } else if (d.status !== "ongoing") {
      elPvSummary.textContent = `Game over — ${d.status_text}`;
      elEvalList.classList.add("hidden");
    } else if (d.is_ai_turn) {
      elPvSummary.textContent = "AI's turn (press ▶ or click Play)";
      elEvalList.classList.add("hidden");
    } else {
      let drawCnt = 0;
      let loseCnt = 0;
      for (const m of d.legal_moves) {
        if (m.eval && isLosingEval(m.eval)) loseCnt++;
        else drawCnt++;
      }
      elPvSummary.innerHTML =
        `Your moves: <span style="color:#34d399">${drawCnt} draw</span> · <span style="color:#f87171">${loseCnt} losing</span>`;
      elEvalList.classList.toggle("hidden", state.pvCollapsed);
      elBtnPvCollapse.textContent = state.pvCollapsed ? "▸" : "▾";
      elEvalList.innerHTML = "";
      for (const m of d.legal_moves) {
        const ev = m.eval;
        const row = document.createElement("div");
        const extra = ev
          ? (ev.result === "AI_WIN" ? " row-loss" : ev.result === "LIKELY_AI_WIN" ? " row-warn" : "")
          : "";
        row.className = "pv-row" + extra;
        row.title = ev ? ev.detail : "";
        row.innerHTML = `
          <span class="pv-move">${m.notation}${m.gives_check ? "+" : ""}</span>
          <span class="pill ${pillClass(ev)}">${ev ? ev.badge : "?"}</span>
          <span class="pv-desc">${ev ? ev.short : "—"}</span>
        `;
        row.addEventListener("mouseenter", () => {
          state.hoverMove = { from: m.from, to: m.to };
          renderBoard();
        });
        row.addEventListener("mouseleave", () => {
          state.hoverMove = null;
          renderBoard();
        });
        row.addEventListener("click", () => playHumanMove(m.notation));
        elEvalList.appendChild(row);
      }
    }

    // Lichess 2-column Move Table
    if (state.moves.length === 0) {
      elMoveTable.innerHTML = `<div class="movetable-empty">Play a move on the board or click a move above.</div>`;
    } else {
      elMoveTable.innerHTML = "";
      for (let i = 0; i < state.moves.length; i += 2) {
        const row = document.createElement("div");
        row.className = "mt-row";

        const numEl = document.createElement("div");
        numEl.className = "mt-num";
        numEl.textContent = String(Math.floor(i / 2) + 1);
        row.appendChild(numEl);

        for (let side = 0; side < 2; side++) {
          const plyIdx = i + side;
          const cell = document.createElement("div");
          if (plyIdx < state.moves.length) {
            cell.className = "mt-cell" + (state.cursor === plyIdx + 1 ? " active" : "");
            const b = state.moveBadges[plyIdx];
            const evCls = !b ? "" : b.result === "AI_WIN" ? "ev-loss" : b.result === "LIKELY_AI_WIN" ? "ev-warn" : "ev-draw";
            cell.innerHTML = `
              <span class="mt-mv">${state.moves[plyIdx]}</span>
              <span class="mt-eval ${evCls}">${b ? b.badge : ""}</span>
            `;
            cell.addEventListener("click", () => stepToPly(plyIdx + 1));
          } else {
            cell.className = "mt-cell empty";
          }
          row.appendChild(cell);
        }
        elMoveTable.appendChild(row);
      }
      elMoveTableWrap.scrollTop = elMoveTableWrap.scrollHeight;
    }

    // Status strip
    elStatusStrip.textContent = d.status_text + (d.status === "ongoing" && d.in_check ? " — Check!" : "");
    elStatusStrip.className = "status-strip";
    if (d.status === "white_wins" || d.status === "black_wins") elStatusStrip.classList.add("win");
    else if (d.status.startsWith("draw")) elStatusStrip.classList.add("draw");

    updateNavButtons();
  }

  function render() {
    renderBoard();
    renderPanels();
  }

  // Controls & keyboard shortcuts (← Undo, → Redo, Home, End)
  elBtnWhite.addEventListener("click", () => startNewGame("white"));
  elBtnBlack.addEventListener("click", () => startNewGame("black"));
  elBtnFlipRole.addEventListener("click", () => startNewGame(state.humanSide === "white" ? "black" : "white"));
  elBtnNewGame.addEventListener("click", () => startNewGame(state.humanSide));
  elBtnFirst.addEventListener("click", () => stepToPly(state.humanSide === "white" ? 0 : 1));
  elBtnUndo.addEventListener("click", handleUndo);
  elBtnRedo.addEventListener("click", handleRedo);
  elBtnLast.addEventListener("click", () => stepToPly(state.moves.length));
  elPromoCancel.addEventListener("click", closePromoModal);
  elBtnInfoToggle.addEventListener("click", () => elCertDrawer.classList.toggle("hidden"));
  elPvHeader.addEventListener("click", () => {
    state.pvCollapsed = !state.pvCollapsed;
    renderPanels();
  });
  elChkEval.addEventListener("change", () => {
    state.showEval = elChkEval.checked;
    loadCursor(false, 80);
  });

  document.addEventListener("keydown", (e) => {
    if (e.target && (e.target.tagName === "INPUT" || e.target.tagName === "TEXTAREA")) return;
    if (e.key === "ArrowLeft") { e.preventDefault(); handleUndo(); }
    else if (e.key === "ArrowRight") { e.preventDefault(); handleRedo(); }
    else if (e.key === "Home") { e.preventDefault(); stepToPly(state.humanSide === "white" ? 0 : 1); }
    else if (e.key === "End") { e.preventDefault(); stepToPly(state.moves.length); }
  });

  // Initial load
  loadCursor(false, 80);
})();
