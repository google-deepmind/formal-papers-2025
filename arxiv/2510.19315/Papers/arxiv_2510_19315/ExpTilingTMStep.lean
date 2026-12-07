module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.ExpTilingTMGadgets

/-!
# Single-Step TM Row Completeness and Uniqueness

Proves single-row completeness (`stepTileOutQ_expected`) and uniqueness/soundness
(`stepRow_unique`) for the multi-tape Turing machine Wang-tile transition row used in
`ExpTilingHardness.lean`.
-/

public section

namespace Papers.arxiv_2510_19315.ExpTilingTM

open Cslib Turing Turing.MultiTapeTM

/-! ### Helper Lemmas on `foldPos`, `colKindOfCol`, `seen`, and `expectedHStep` -/

private theorem encodeCfgCol_workHead_pos {k Q : ℕ} {x : List Bool} {W : ℕ}
    (cfg : Cfg k Bool (Fin Q) x) {c : ℕ} {i : Fin k} (hp : cfg.workTapePos i = (c : ℤ)) :
    (encodeCfgCol W cfg c).workHead i = .pos := by
  simp [hp]

private theorem encodeCfgCol_workHead_neg {k Q : ℕ} {x : List Bool} {W : ℕ}
    (cfg : Cfg k Bool (Fin Q) x) {c : ℕ} {i : Fin k} (hn : cfg.workTapePos i = -(c : ℤ) - 1) :
    (encodeCfgCol W cfg c).workHead i = .neg := by
  have hne : -(c : ℤ) - 1 ≠ (c : ℤ) := by omega
  simp [hn, hne]

private theorem seen_hit_true {pos c W : ℕ} (hpos : pos = c) :
    (!(if c = 0 then false else decide (pos ≤ c - 1)) &&
      (if c + 1 = W then true else decide (pos ≤ c))) = true := by
  subst hpos
  by_cases h0 : pos = 0 <;> by_cases hR : pos + 1 = W <;> simp [h0, hR] <;> omega

private theorem seen_miss_true {pos c W : ℕ} (hposLt : pos < W) (hne : pos ≠ c) :
    decide ((if c + 1 = W then true else decide (pos ≤ c)) =
      (if c = 0 then false else decide (pos ≤ c - 1))) = true := by
  rw [decide_eq_true_eq, Bool.eq_iff_iff]
  by_cases h0 : c = 0 <;> by_cases hR : c + 1 = W <;> simp [h0, hR] <;> omega

private theorem expectedHStep_inCross_moveRight_iff {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) :
    (expectedHStep tr cfg q c).inCross = .moveRight ↔
      cfg.inputPos.val = c ∧ (tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape = .pos ∧
      c ≠ x.length + 1 := by
  rw [expectedHStep_inCross]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

private theorem expectedHStep_inCross_moveLeft_iff {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) :
    (expectedHStep tr cfg q c).inCross = .moveLeft ↔
      cfg.inputPos.val = c + 1 ∧ (tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape = .neg := by
  rw [expectedHStep_inCross]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩

private theorem expectedHStep_wCross_rightPos_iff {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) (i : Fin k) :
    (expectedHStep tr cfg q c).wCross i = .rightPos ↔
      cfg.workTapePos i = (c : ℤ) ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 = .pos := by
  rw [expectedHStep_wCross]; dsimp only
  have hp := foldPos_eq_pos_iff (cfg.workTapePos i) c
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ ↦ ⟨hp.mpr (Prod.ext h1.1 h1.2.1), h1.2.2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hp.mp hpos), congrArg Prod.snd (hp.mp hpos), hdir⟩ h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hp.mp hpos), congrArg Prod.snd (hp.mp hpos), hdir⟩ h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hp.mp hpos), congrArg Prod.snd (hp.mp hpos), hdir⟩ h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hp.mp hpos), congrArg Prod.snd (hp.mp hpos), hdir⟩ h1⟩

private theorem expectedHStep_wCross_rightNeg_iff {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) (i : Fin k) :
    (expectedHStep tr cfg q c).wCross i = .rightNeg ↔
      cfg.workTapePos i = -(c : ℤ) - 1 ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 = .neg := by
  rw [expectedHStep_wCross]; dsimp only
  have hn := foldPos_eq_neg_iff (cfg.workTapePos i) c
  split_ifs with h1 h2 h3 h4
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, _⟩ ↦ ?_⟩
    have hfp := hn.mp hpos; simp [hfp] at h1
  · exact ⟨fun _ ↦ ⟨hn.mpr (Prod.ext h2.1 h2.2.1), h2.2.2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hn.mp hpos), congrArg Prod.snd (hn.mp hpos), hdir⟩ h2⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hn.mp hpos), congrArg Prod.snd (hn.mp hpos), hdir⟩ h2⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hn.mp hpos), congrArg Prod.snd (hn.mp hpos), hdir⟩ h2⟩

private theorem expectedHStep_wCross_leftPos_iff {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) (i : Fin k) :
    (expectedHStep tr cfg q c).wCross i = .leftPos ↔
      cfg.workTapePos i = ((c + 1 : ℕ) : ℤ) ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 = .neg := by
  rw [expectedHStep_wCross]; dsimp only
  have hp := foldPos_eq_pos_iff (cfg.workTapePos i) (c + 1)
  split_ifs with h1 h2 h3 h4
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, _⟩ ↦ ?_⟩
    have hfp := hp.mp hpos; rw [hfp] at h1; omega
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, _⟩ ↦ ?_⟩
    have hfp := hp.mp hpos; rw [hfp] at h2; omega
  · exact ⟨fun _ ↦ ⟨hp.mpr (Prod.ext h3.1 h3.2.1), h3.2.2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hp.mp hpos), congrArg Prod.snd (hp.mp hpos), hdir⟩ h3⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hp.mp hpos), congrArg Prod.snd (hp.mp hpos), hdir⟩ h3⟩

private theorem expectedHStep_wCross_leftNeg_iff {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) (i : Fin k) :
    (expectedHStep tr cfg q c).wCross i = .leftNeg ↔
      cfg.workTapePos i = -((c + 1 : ℕ) : ℤ) - 1 ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 = .pos := by
  rw [expectedHStep_wCross]; dsimp only
  have hn := foldPos_eq_neg_iff (cfg.workTapePos i) (c + 1)
  split_ifs with h1 h2 h3 h4
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, _⟩ ↦ ?_⟩
    have hfp := hn.mp hpos; rw [hfp] at h1; omega
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, _⟩ ↦ ?_⟩
    have hfp := hn.mp hpos; rw [hfp] at h2; omega
  · refine ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, _⟩ ↦ ?_⟩
    have hfp := hn.mp hpos; simp [hfp] at h3
  · exact ⟨fun _ ↦ ⟨hn.mpr (Prod.ext h4.1 h4.2.1), h4.2.2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hpos, hdir⟩ ↦
      absurd ⟨congrArg Prod.fst (hn.mp hpos), congrArg Prod.snd (hn.mp hpos), hdir⟩ h4⟩

/-! ### Part 1: Forward Lemmas for `expectedHStep` -/

private theorem stepRef_expected {k Q : ℕ} {x : List Bool} {W : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : 2 ≤ W) (q : Fin Q) {c : ℕ} (hc : c < W) :
    let hL := if c = 0 then none else some (expectedHStep tr cfg q (c - 1))
    let hR := if c + 1 = W then none else some (expectedHStep tr cfg q c)
    (stepRef q₀ hL hR).q = q ∧
    (stepRef q₀ hL hR).out = outClassOfList cfg.output ∧
    (stepRef q₀ hL hR).rIn = cfg.inputSymbol ∧
    (stepRef q₀ hL hR).rWork = cfg.workTapeSymbols := by
  dsimp only
  by_cases h0 : c = 0
  · subst h0; have h1W : 1 ≠ W := by omega
    simp only [↓reduceIte, h1W, stepRef_none_some, expectedHStep_q, expectedHStep_out,
      expectedHStep_rIn, true_and]
    rfl
  · simp only [h0, ↓reduceIte, stepRef_some, expectedHStep_q, expectedHStep_out,
      expectedHStep_rIn, true_and]
    rfl

private theorem stepWallOk_expected {k Q : ℕ} {x : List Bool} {W : ℕ}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : 2 ≤ W) (q : Fin Q) {c : ℕ} (hc : c < W) :
    stepWallOk (encodeCfgCol W cfg c).colKind
      (if c = 0 then none else some (expectedHStep tr cfg q (c - 1)))
      (if c + 1 = W then none else some (expectedHStep tr cfg q c)) = true := by
  rw [encodeCfgCol_colKind]
  by_cases h0 : c = 0
  · subst h0; have h1W : 1 ≠ W := by omega
    rw [colKindOfCol_zero]; simp [h1W]
  · by_cases hR : c + 1 = W
    · rw [colKindOfCol_right h0 hR]; simp [h0, hR]
    · rw [colKindOfCol_mid h0 hR]; simp [h0, hR]

private theorem stepBcastOk_expected {k Q : ℕ} {x : List Bool} {W : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : 2 ≤ W) (q : Fin Q) (hq : cfg.state = some q)
    {c : ℕ} (hc : c < W) :
    let hL := if c = 0 then none else some (expectedHStep tr cfg q (c - 1))
    let hR := if c + 1 = W then none else some (expectedHStep tr cfg q c)
    stepBcastOk (encodeCfgCol W cfg c) hL hR (stepRef q₀ hL hR) = true := by
  obtain ⟨hq', hout', -, -⟩ := stepRef_expected q₀ tr cfg hW q hc
  dsimp only
  rw [stepBcastOk_eq_true_iff, hq', hout']
  refine ⟨by simp [hq], by simp, fun a b ha hb ↦ ?_⟩
  by_cases h0 : c = 0
  · simp [h0] at ha
  · by_cases hR : c + 1 = W
    · simp [hR] at hb
    · simp only [h0, hR, ↓reduceIte, Option.some.injEq] at ha hb
      subst ha; subst hb; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem stepInOk_expected {k Q : ℕ} {x : List Bool} {W : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : x.length + 2 < W) (q : Fin Q) {c : ℕ} (hc : c < W) :
    let hL := if c = 0 then none else some (expectedHStep tr cfg q (c - 1))
    let hR := if c + 1 = W then none else some (expectedHStep tr cfg q c)
    let sRef := stepRef q₀ hL hR
    stepInOk (encodeCfgCol W cfg c) hL hR sRef
      (tr sRef.q sRef.rIn sRef.rWork).inputTape = true := by
  obtain ⟨hq', -, hrIn', hrW'⟩ := stepRef_expected q₀ tr cfg (by omega) q hc
  set act := tr q cfg.inputSymbol cfg.workTapeSymbols
  have hInLt : cfg.inputPos.val < W := by have := cfg.inputPos.isLt; omega
  have hinTagL : ((encodeCfgCol W cfg c).inTag = .leftBlank) ↔ c = 0 := by
    rw [encodeCfgCol_inTag]; split_ifs <;> simp_all
  have hinTagR : ((encodeCfgCol W cfg c).inTag = .rightBlank) ↔ c = x.length + 1 := by
    rw [encodeCfgCol_inTag]; split_ifs <;> simp_all; omega
  dsimp only
  rw [stepInOk_eq_true_iff]
  dsimp only
  rw [hq', hrIn', hrW']
  have hSL : (if c = 0 then none else some (expectedHStep tr cfg q (c - 1))).elim false (·.inSeen) =
      if c = 0 then false else decide (cfg.inputPos.val ≤ c - 1) := by
    by_cases h0 : c = 0 <;> simp [h0]
  have hSR : (if c + 1 = W then none else some (expectedHStep tr cfg q c)).elim true (·.inSeen) =
      if c + 1 = W then true else decide (cfg.inputPos.val ≤ c) := by
    by_cases hR : c + 1 = W <;> simp [hR]
  have hCL : (if c = 0 then none else some (expectedHStep tr cfg q (c - 1))).elim CrossMove.none
      (·.inCross) = if c = 0 then CrossMove.none else (expectedHStep tr cfg q (c - 1)).inCross := by
    by_cases h0 : c = 0 <;> simp [h0]
  have hCR : (if c + 1 = W then none else some (expectedHStep tr cfg q c)).elim CrossMove.none
      (·.inCross) = if c + 1 = W then CrossMove.none else (expectedHStep tr cfg q c).inCross := by
    by_cases hR : c + 1 = W <;> simp [hR]
  rw [hSL, hSR, hCL, hCR]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hih : cfg.inputPos.val = c
    · have hhd : (encodeCfgCol W cfg c).inHead = true := by simp [hih]
      rw [hhd, inputSymbol_eq_encodeCfgCol (W := W) cfg hih]
      simp only [↓reduceIte, decide_true, Bool.and_true]
      exact seen_hit_true hih
    · have hhd : (encodeCfgCol W cfg c).inHead = false := by simp [hih]
      rw [hhd]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact seen_miss_true hInLt hih
  · by_cases hmL : cfg.inputPos.val = c ∧ act.inputTape = .neg ∧ c ≠ 0
    · have hne : (encodeCfgCol W cfg c).inTag ≠ .leftBlank := fun h ↦ hmL.2.2 (hinTagL.mp h)
      have hcond : ((encodeCfgCol W cfg c).inHead && decide (act.inputTape = .neg) &&
          decide ((encodeCfgCol W cfg c).inTag ≠ .leftBlank)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp [hmL.1], hmL.2.1⟩, hne⟩
      rw [hcond]
      have hckNL : (encodeCfgCol W cfg c).colKind ≠ .L := mt colKindOfCol_eq_L_iff.mp hmL.2.2
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hmL.2.2]
      refine ⟨hckNL, ?_⟩
      rw [expectedHStep_inCross_moveLeft_iff]
      exact ⟨by omega, hmL.2.1⟩
    · have hcond : ((encodeCfgCol W cfg c).inHead && decide (act.inputTape = .neg) &&
          decide ((encodeCfgCol W cfg c).inTag ≠ .leftBlank)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hmL ⟨by simpa using h.1.1, h.1.2, fun h0 ↦ h.2 (hinTagL.mpr h0)⟩
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      by_cases h0 : c = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        intro hml
        obtain ⟨h1, h2⟩ := (expectedHStep_inCross_moveLeft_iff tr cfg q (c - 1)).mp hml
        exact hmL ⟨by omega, h2, h0⟩
  · by_cases hmR : cfg.inputPos.val = c ∧ act.inputTape = .pos ∧ c ≠ x.length + 1
    · have hcNR : c + 1 ≠ W := by omega
      have hne : (encodeCfgCol W cfg c).inTag ≠ .rightBlank := fun h ↦ hmR.2.2 (hinTagR.mp h)
      have hcond : ((encodeCfgCol W cfg c).inHead && decide (act.inputTape = .pos) &&
          decide ((encodeCfgCol W cfg c).inTag ≠ .rightBlank)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp [hmR.1], hmR.2.1⟩, hne⟩
      have hckNR : (encodeCfgCol W cfg c).colKind ≠ .R :=
        mt (colKindOfCol_eq_R_iff (by omega)).mp hcNR
      rw [hcond]
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hcNR]
      exact ⟨hckNR, (expectedHStep_inCross_moveRight_iff tr cfg q c).mpr hmR⟩
    · have hcond : ((encodeCfgCol W cfg c).inHead && decide (act.inputTape = .pos) &&
          decide ((encodeCfgCol W cfg c).inTag ≠ .rightBlank)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hmR ⟨by simpa using h.1.1, h.1.2, fun hR ↦ h.2 (hinTagR.mpr hR)⟩
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      by_cases hR : c + 1 = W
      · simp [hR]
      · simp only [hR, ↓reduceIte]
        intro hmr
        exact hmR ((expectedHStep_inCross_moveRight_iff tr cfg q c).mp hmr)

private theorem stepWorkTapeOk_expected {k Q : ℕ} {x : List Bool} {W : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : 2 ≤ W)
    (hWork : ∀ i, -(W : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i < (W : ℤ))
    (q : Fin Q)
    (hWork' : ∀ i,
      -(W : ℤ) ≤ ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapePos i ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapePos i < (W : ℤ))
    {c : ℕ} (hc : c < W) (i : Fin k) :
    let hL := if c = 0 then none else some (expectedHStep tr cfg q (c - 1))
    let hR := if c + 1 = W then none else some (expectedHStep tr cfg q c)
    let sRef := stepRef q₀ hL hR
    stepWorkTapeOk (encodeCfgCol W cfg c) hL hR sRef
      ((tr sRef.q sRef.rIn sRef.rWork).workTapes i).2 i = true := by
  obtain ⟨hq', -, hrIn', hrW'⟩ := stepRef_expected q₀ tr cfg hW q hc
  set act := tr q cfg.inputSymbol cfg.workTapeSymbols
  have hwi := hWork i
  have hwi' := hWork' i
  have hfLt : (foldPos (cfg.workTapePos i)).1 < W := foldPos_fst_lt hwi
  dsimp only
  rw [stepWorkTapeOk_eq_true_iff]
  dsimp only
  rw [hq', hrIn', hrW']
  have hwSL : (if c = 0 then none else some (expectedHStep tr cfg q (c - 1))).elim false
      (fun a ↦ a.wSeen i) =
      if c = 0 then false else decide ((foldPos (cfg.workTapePos i)).1 ≤ c - 1) := by
    by_cases h0 : c = 0 <;> simp [h0]
  have hwSR : (if c + 1 = W then none else some (expectedHStep tr cfg q c)).elim true
      (fun b ↦ b.wSeen i) =
      if c + 1 = W then true else decide ((foldPos (cfg.workTapePos i)).1 ≤ c) := by
    by_cases hR : c + 1 = W <;> simp [hR]
  have hwCL : (if c = 0 then none else some (expectedHStep tr cfg q (c - 1))).elim WorkCross.none
      (fun a ↦ a.wCross i) =
      if c = 0 then WorkCross.none else (expectedHStep tr cfg q (c - 1)).wCross i := by
    by_cases h0 : c = 0 <;> simp [h0]
  have hwCR : (if c + 1 = W then none else some (expectedHStep tr cfg q c)).elim WorkCross.none
      (fun b ↦ b.wCross i) =
      if c + 1 = W then WorkCross.none else (expectedHStep tr cfg q c).wCross i := by
    by_cases hR : c + 1 = W <;> simp [hR]
  rw [hwSL, hwSR, hwCL, hwCR]
  have hfp : cfg.workTapePos i = (c : ℤ) ∨ cfg.workTapePos i = -(c : ℤ) - 1 ∨
      (cfg.workTapePos i ≠ (c : ℤ) ∧ cfg.workTapePos i ≠ -(c : ℤ) - 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- `seenOk`
    rcases hfp with hp | hn | ⟨hnp, hnn⟩
    · have hwh := encodeCfgCol_workHead_pos (W := W) cfg hp
      have hsym : ((encodeCfgCol W cfg c).workSym i).1 = cfg.workTapeSymbols i := by
        simp [Cfg.workTapeSymbols, hp]
      have hfl : (foldPos (cfg.workTapePos i)).1 = c :=
        congrArg Prod.fst ((foldPos_eq_pos_iff _ _).mp hp)
      rw [hwh, hsym]; simp only [decide_true, Bool.and_true]
      exact seen_hit_true hfl
    · have hwh := encodeCfgCol_workHead_neg (W := W) cfg hn
      have hsym : ((encodeCfgCol W cfg c).workSym i).2 = cfg.workTapeSymbols i := by
        simp [Cfg.workTapeSymbols, hn]
      have hfl : (foldPos (cfg.workTapePos i)).1 = c :=
        congrArg Prod.fst ((foldPos_eq_neg_iff _ _).mp hn)
      rw [hwh, hsym]; simp only [decide_true, Bool.and_true]
      exact seen_hit_true hfl
    · have hwh : (encodeCfgCol W cfg c).workHead i = .absent := by simp [hnp, hnn]
      have hfl : (foldPos (cfg.workTapePos i)).1 ≠ c := by
        intro heq
        by_cases h0 : 0 ≤ cfg.workTapePos i
        · rw [foldPos_of_nonneg h0] at heq; dsimp only at heq; omega
        · rw [foldPos_of_neg (not_le.mp h0)] at heq; dsimp only at heq; omega
      rw [hwh]
      exact seen_miss_true hfLt hfl
  · -- `leftOk`
    by_cases h0 : c = 0
    · simp [h0, colKindOfCol_zero]
    · have hc1 : c - 1 + 1 = c := by omega
      have hckNL : (encodeCfgCol W cfg c).colKind ≠ .L := mt colKindOfCol_eq_L_iff.mp h0
      simp only [h0, ↓reduceIte]
      rcases hfp with hp | hn | ⟨hnp, hnn⟩
      · have hwh := encodeCfgCol_workHead_pos (W := W) cfg hp
        rw [hwh]
        cases hd : (act.workTapes i).2 with
        | zero =>
          simp only [reduceCtorEq, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_leftPos_iff tr cfg q (c - 1) i).mp h).2; rw [hd] at this
            exact absurd this (by decide),
            fun h ↦ by
            have := ((expectedHStep_wCross_leftNeg_iff tr cfg q (c - 1) i).mp h).2; rw [hd] at this
            exact absurd this (by decide)⟩
        | neg =>
          simp only [decide_true, Bool.true_and, decide_eq_true hckNL, ↓reduceIte,
            decide_eq_true_eq]
          rw [expectedHStep_wCross_leftPos_iff, hc1]
          exact ⟨hp, hd⟩
        | pos =>
          simp only [reduceCtorEq, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_leftPos_iff tr cfg q (c - 1) i).mp h).2; rw [hd] at this
            exact absurd this (by decide),
            fun h ↦ by
            have := ((expectedHStep_wCross_leftNeg_iff tr cfg q (c - 1) i).mp h).1; omega⟩
      · have hwh := encodeCfgCol_workHead_neg (W := W) cfg hn
        rw [hwh]
        cases hd : (act.workTapes i).2 with
        | zero =>
          simp only [reduceCtorEq, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_leftPos_iff tr cfg q (c - 1) i).mp h).2; rw [hd] at this
            exact absurd this (by decide),
            fun h ↦ by
            have := ((expectedHStep_wCross_leftNeg_iff tr cfg q (c - 1) i).mp h).2; rw [hd] at this
            exact absurd this (by decide)⟩
        | neg =>
          simp only [reduceCtorEq, decide_false, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_leftPos_iff tr cfg q (c - 1) i).mp h).1; omega,
            fun h ↦ by
            have := ((expectedHStep_wCross_leftNeg_iff tr cfg q (c - 1) i).mp h).2; rw [hd] at this
            exact absurd this (by decide)⟩
        | pos =>
          simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            decide_true, Bool.true_and, decide_eq_true hckNL, decide_eq_true_eq]
          rw [expectedHStep_wCross_leftNeg_iff, hc1]
          exact ⟨hn, hd⟩
      · have hwh : (encodeCfgCol W cfg c).workHead i = .absent := by simp [hnp, hnn]
        rw [hwh]
        simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h ↦ by
          have := ((expectedHStep_wCross_leftPos_iff tr cfg q (c - 1) i).mp h).1; rw [hc1] at this
          exact hnp this,
          fun h ↦ by
          have := ((expectedHStep_wCross_leftNeg_iff tr cfg q (c - 1) i).mp h).1; rw [hc1] at this
          exact hnn this⟩
  · -- `rightOk`
    rcases hfp with hp | hn | ⟨hnp, hnn⟩
    · have hwh := encodeCfgCol_workHead_pos (W := W) cfg hp
      rw [hwh]
      cases hd : (act.workTapes i).2 with
      | zero =>
        simp only [reduceCtorEq, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hR : c + 1 = W
        · simp [hR]
        · simp only [hR, ↓reduceIte]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_rightPos_iff tr cfg q c i).mp h).2; rw [hd] at this
            exact absurd this (by decide),
            fun h ↦ by
            have := ((expectedHStep_wCross_rightNeg_iff tr cfg q c i).mp h).2; rw [hd] at this
            exact absurd this (by decide)⟩
      | neg =>
        simp only [reduceCtorEq, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hR : c + 1 = W
        · simp [hR]
        · simp only [hR, ↓reduceIte]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_rightPos_iff tr cfg q c i).mp h).2; rw [hd] at this
            exact absurd this (by decide),
            fun h ↦ by
            have := ((expectedHStep_wCross_rightNeg_iff tr cfg q c i).mp h).1; omega⟩
      | pos =>
        have hcNR : c + 1 ≠ W := by
          have hpos' : (act.apply cfg).workTapePos i = (c : ℤ) + 1 := by
            change cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) = _
            simp [hp, hd, SignType.cast]
          rw [hpos'] at hwi'; omega
        have hckNR : (encodeCfgCol W cfg c).colKind ≠ .R := mt (colKindOfCol_eq_R_iff hW).mp hcNR
        simp only [decide_true, Bool.and_true, ↓reduceIte, hcNR, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hckNR, (expectedHStep_wCross_rightPos_iff tr cfg q c i).mpr ⟨hp, hd⟩⟩
    · have hwh := encodeCfgCol_workHead_neg (W := W) cfg hn
      rw [hwh]
      cases hd : (act.workTapes i).2 with
      | zero =>
        simp only [reduceCtorEq, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hR : c + 1 = W
        · simp [hR]
        · simp only [hR, ↓reduceIte]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_rightPos_iff tr cfg q c i).mp h).2; rw [hd] at this
            exact absurd this (by decide),
            fun h ↦ by
            have := ((expectedHStep_wCross_rightNeg_iff tr cfg q c i).mp h).2; rw [hd] at this
            exact absurd this (by decide)⟩
      | neg =>
        have hcNR : c + 1 ≠ W := by
          have hpos' : (act.apply cfg).workTapePos i = -(c : ℤ) - 2 := by
            change cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) = _
            simp [hn, hd, SignType.cast]; omega
          rw [hpos'] at hwi'; omega
        have hckNR : (encodeCfgCol W cfg c).colKind ≠ .R := mt (colKindOfCol_eq_R_iff hW).mp hcNR
        simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          decide_true, Bool.and_true, hcNR, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hckNR, (expectedHStep_wCross_rightNeg_iff tr cfg q c i).mpr ⟨hn, hd⟩⟩
      | pos =>
        simp only [reduceCtorEq, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hR : c + 1 = W
        · simp [hR]
        · simp only [hR, ↓reduceIte]
          exact ⟨fun h ↦ by
            have := ((expectedHStep_wCross_rightPos_iff tr cfg q c i).mp h).1; omega,
            fun h ↦ by
            have := ((expectedHStep_wCross_rightNeg_iff tr cfg q c i).mp h).2; rw [hd] at this
            exact absurd this (by decide)⟩
    · have hwh : (encodeCfgCol W cfg c).workHead i = .absent := by simp [hnp, hnn]
      rw [hwh]
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      by_cases hR : c + 1 = W
      · simp [hR]
      · simp only [hR, ↓reduceIte]
        exact ⟨fun h ↦ hnp ((expectedHStep_wCross_rightPos_iff tr cfg q c i).mp h).1,
          fun h ↦ hnn ((expectedHStep_wCross_rightNeg_iff tr cfg q c i).mp h).1⟩

private theorem stepNextCell_expected {k Q : ℕ} {x : List Bool} {W : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : x.length + 2 < W)
    (hWork : ∀ i, -(W : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i < (W : ℤ))
    (q : Fin Q) {c : ℕ} (hc : c < W) :
    let hL := if c = 0 then none else some (expectedHStep tr cfg q (c - 1))
    let hR := if c + 1 = W then none else some (expectedHStep tr cfg q c)
    let sRef := stepRef q₀ hL hR
    let act := tr sRef.q sRef.rIn sRef.rWork
    stepNextCell (encodeCfgCol W cfg c) hL hR sRef act =
      encodeCfgCol W ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg) c := by
  obtain ⟨hq', hout', hrIn', hrW'⟩ := stepRef_expected q₀ tr cfg (by omega) q hc
  set act := tr q cfg.inputSymbol cfg.workTapeSymbols
  set cfg' := act.apply cfg
  have hinTagL : ((encodeCfgCol W cfg c).inTag = .leftBlank) ↔ c = 0 := by
    rw [encodeCfgCol_inTag]; split_ifs <;> simp_all
  have hinTagR : ((encodeCfgCol W cfg c).inTag = .rightBlank) ↔ c = x.length + 1 := by
    rw [encodeCfgCol_inTag]; split_ifs <;> simp_all; omega
  dsimp only
  rw [hq', hrIn', hrW']
  apply VCell.ext
  · rfl
  · rfl
  · rw [stepNextCell_out, encodeCfgCol_out, hout']
    exact (outClassOfList_append_opt cfg.output act.output).symm
  · rfl
  · rfl
  · -- `inHead`
    rw [stepNextCell_inHead]
    have hCL : (if c = 0 then none else some (expectedHStep tr cfg q (c - 1))).elim CrossMove.none
        (·.inCross) =
        if c = 0 then CrossMove.none else (expectedHStep tr cfg q (c - 1)).inCross := by
      by_cases h0 : c = 0 <;> simp [h0]
    have hCR : (if c + 1 = W then none else some (expectedHStep tr cfg q c)).elim CrossMove.none
        (·.inCross) = if c + 1 = W then CrossMove.none else (expectedHStep tr cfg q c).inCross := by
      by_cases hR : c + 1 = W <;> simp [hR]
    rw [hCL, hCR, Bool.eq_iff_iff]
    change (_ = true) ↔ decide ((moveInputPos cfg.inputPos act.inputTape).val = c) = true
    rw [decide_eq_true_eq]
    have hinPos_move : ((moveInputPos cfg.inputPos act.inputTape).val = c) ↔
        (cfg.inputPos.val = c ∧ ¬(act.inputTape = .neg ∧ c ≠ 0) ∧
          ¬(act.inputTape = .pos ∧ c ≠ x.length + 1)) ∨
        (0 < c ∧ cfg.inputPos.val = c - 1 ∧ act.inputTape = .pos ∧ c - 1 ≠ x.length + 1) ∨
        (c + 1 < W ∧ cfg.inputPos.val = c + 1 ∧ act.inputTape = .neg) := by
      have hm := val_moveInputPos_eq cfg.inputPos act.inputTape
      have hlt := cfg.inputPos.isLt
      cases hdir : act.inputTape <;> simp [hdir, SignType.cast] at hm ⊢ <;> omega
    rw [hinPos_move]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
    have hih_iff : (encodeCfgCol W cfg c).inHead = true ↔ cfg.inputPos.val = c := by
      simp
    have hih_false : (encodeCfgCol W cfg c).inHead = false ↔ cfg.inputPos.val ≠ c := by
      simp
    have hcrL : (if c = 0 then CrossMove.none else (expectedHStep tr cfg q (c - 1)).inCross) =
        .moveRight ↔
        (0 < c ∧ cfg.inputPos.val = c - 1 ∧ act.inputTape = .pos ∧ c - 1 ≠ x.length + 1) := by
      by_cases h0 : c = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, expectedHStep_inCross_moveRight_iff]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    have hcrR : (if c + 1 = W then CrossMove.none else (expectedHStep tr cfg q c).inCross) =
        .moveLeft ↔ (c + 1 < W ∧ cfg.inputPos.val = c + 1 ∧ act.inputTape = .neg) := by
      by_cases hR : c + 1 = W
      · simp [hR]
      · simp only [hR, ↓reduceIte, expectedHStep_inCross_moveLeft_iff]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    rw [hih_iff, hih_false, hcrL, hcrR]
    constructor
    · rintro ((⟨⟨heq, h1⟩, h2⟩ | hL') | hR')
      · left; refine ⟨heq, fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
        · rcases h1 with (h1 | h1) | h1
          · exact h1 heq
          · exact h1 ha
          · exact hb (hinTagL.mp (not_not.mp h1))
        · rcases h2 with (h2 | h2) | h2
          · exact h2 heq
          · exact h2 ha
          · exact hb (hinTagR.mp (not_not.mp h2))
      · exact Or.inr (Or.inl hL')
      · exact Or.inr (Or.inr hR')
    · rintro (⟨heq, h1, h2⟩ | hL' | hR')
      · left; left; refine ⟨⟨heq, ?_⟩, ?_⟩
        · by_cases ha : act.inputTape = .neg
          · right; rw [not_not]; exact hinTagL.mpr (by by_contra hne; exact h1 ⟨ha, hne⟩)
          · left; right; exact ha
        · by_cases ha : act.inputTape = .pos
          · right; rw [not_not]; exact hinTagR.mpr (by by_contra hne; exact h2 ⟨ha, hne⟩)
          · left; right; exact ha
      · exact Or.inl (Or.inr hL')
      · exact Or.inr hR'
  · -- `workSym`
    funext i
    rw [stepNextCell_workSym, encodeCfgCol_workHead, encodeCfgCol_workSym, encodeCfgCol_workSym]
    simp only [cfg', Action.apply]
    cases hw1 : (act.workTapes i).1 with
    | none =>
      by_cases hp : cfg.workTapePos i = (c : ℤ) <;>
        by_cases hn : cfg.workTapePos i = -(c : ℤ) - 1 <;> simp [hp, hn]
    | some s =>
      by_cases hp : cfg.workTapePos i = (c : ℤ)
      · have hne : -(c : ℤ) - 1 ≠ (c : ℤ) := by omega
        simp [hp, Function.update, hne]
      · by_cases hn : cfg.workTapePos i = -(c : ℤ) - 1
        · have hne : (c : ℤ) ≠ -(c : ℤ) - 1 := by omega
          simp [hn, Function.update, hne, hne.symm]
        · have h1 : (c : ℤ) ≠ cfg.workTapePos i := fun h ↦ hp h.symm
          have h2 : -(c : ℤ) - 1 ≠ cfg.workTapePos i := fun h ↦ hn h.symm
          simp [hp, hn, Function.update, h1, h2]
  · -- `workHead`
    funext i
    rw [stepNextCell_workHead]
    have hwCL : (if c = 0 then none else some (expectedHStep tr cfg q (c - 1))).elim WorkCross.none
        (fun a ↦ a.wCross i) =
        if c = 0 then WorkCross.none else (expectedHStep tr cfg q (c - 1)).wCross i := by
      by_cases h0 : c = 0 <;> simp [h0]
    have hwCR : (if c + 1 = W then none else some (expectedHStep tr cfg q c)).elim WorkCross.none
        (fun b ↦ b.wCross i) =
        if c + 1 = W then WorkCross.none else (expectedHStep tr cfg q c).wCross i := by
      by_cases hR : c + 1 = W <;> simp [hR]
    dsimp only; rw [hwCL, hwCR]
    have hwork_pos_next : (cfg'.workTapePos i = (c : ℤ)) ↔
        (cfg.workTapePos i = (c : ℤ) ∧ (act.workTapes i).2 = .zero) ∨
        (cfg.workTapePos i = -(c : ℤ) - 1 ∧ (act.workTapes i).2 = .pos ∧ c = 0) ∨
        (0 < c ∧ cfg.workTapePos i = ((c - 1 : ℕ) : ℤ) ∧ (act.workTapes i).2 = .pos) ∨
        (c + 1 < W ∧ cfg.workTapePos i = ((c + 1 : ℕ) : ℤ) ∧ (act.workTapes i).2 = .neg) := by
      change cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) = (c : ℤ) ↔ _
      have := hWork i; cases hd : (act.workTapes i).2 <;> simp [SignType.cast] <;> omega
    have hwork_neg_next : (cfg'.workTapePos i = -(c : ℤ) - 1) ↔
        (cfg.workTapePos i = -(c : ℤ) - 1 ∧ (act.workTapes i).2 = .zero) ∨
        (cfg.workTapePos i = (c : ℤ) ∧ (act.workTapes i).2 = .neg ∧ c = 0) ∨
        (0 < c ∧ cfg.workTapePos i = -((c - 1 : ℕ) : ℤ) - 1 ∧ (act.workTapes i).2 = .neg) ∨
        (c + 1 < W ∧ cfg.workTapePos i = -((c + 1 : ℕ) : ℤ) - 1 ∧ (act.workTapes i).2 = .pos) := by
      change cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) = -(c : ℤ) - 1 ↔ _
      have := hWork i; cases hd : (act.workTapes i).2 <;> simp [SignType.cast] <;> omega
    have hckL : (encodeCfgCol W cfg c).colKind = .L ↔ c = 0 := colKindOfCol_eq_L_iff
    have hwhP : (encodeCfgCol W cfg c).workHead i = .pos ↔ cfg.workTapePos i = (c : ℤ) := by
      rw [encodeCfgCol_workHead]
      split_ifs with h1 h2
      · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
    have hwhN : (encodeCfgCol W cfg c).workHead i = .neg ↔ cfg.workTapePos i = -(c : ℤ) - 1 := by
      rw [encodeCfgCol_workHead]
      split_ifs with h1 h2
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩
    have hcrLP : (if c = 0 then WorkCross.none else (expectedHStep tr cfg q (c - 1)).wCross i) =
        .rightPos ↔
        (0 < c ∧ cfg.workTapePos i = ((c - 1 : ℕ) : ℤ) ∧ (act.workTapes i).2 = .pos) := by
      by_cases h0 : c = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, expectedHStep_wCross_rightPos_iff]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    have hcrRP : (if c + 1 = W then WorkCross.none else (expectedHStep tr cfg q c).wCross i) =
        .leftPos ↔
        (c + 1 < W ∧ cfg.workTapePos i = ((c + 1 : ℕ) : ℤ) ∧ (act.workTapes i).2 = .neg) := by
      by_cases hR : c + 1 = W
      · simp [hR]
      · simp only [hR, ↓reduceIte, expectedHStep_wCross_leftPos_iff]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    have hcrLN : (if c = 0 then WorkCross.none else (expectedHStep tr cfg q (c - 1)).wCross i) =
        .rightNeg ↔
        (0 < c ∧ cfg.workTapePos i = -((c - 1 : ℕ) : ℤ) - 1 ∧ (act.workTapes i).2 = .neg) := by
      by_cases h0 : c = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, expectedHStep_wCross_rightNeg_iff]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    have hcrRN : (if c + 1 = W then WorkCross.none else (expectedHStep tr cfg q c).wCross i) =
        .leftNeg ↔
        (c + 1 < W ∧ cfg.workTapePos i = -((c + 1 : ℕ) : ℤ) - 1 ∧ (act.workTapes i).2 = .pos) := by
      by_cases hR : c + 1 = W
      · simp [hR]
      · simp only [hR, ↓reduceIte, expectedHStep_wCross_leftNeg_iff]
        exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    set bPos : Bool :=
      (((decide ((encodeCfgCol W cfg c).workHead i = .pos) &&
          decide ((act.workTapes i).2 = .zero)) ||
        (decide ((encodeCfgCol W cfg c).workHead i = .neg) &&
          decide ((act.workTapes i).2 = .pos) && decide ((encodeCfgCol W cfg c).colKind = .L))) ||
        decide ((if c = 0 then WorkCross.none else (expectedHStep tr cfg q (c - 1)).wCross i) =
          .rightPos) ||
        decide ((if c + 1 = W then WorkCross.none else (expectedHStep tr cfg q c).wCross i) =
          .leftPos))
    set bNeg : Bool :=
      (((decide ((encodeCfgCol W cfg c).workHead i = .neg) &&
          decide ((act.workTapes i).2 = .zero)) ||
        (decide ((encodeCfgCol W cfg c).workHead i = .pos) &&
          decide ((act.workTapes i).2 = .neg) && decide ((encodeCfgCol W cfg c).colKind = .L))) ||
        decide ((if c = 0 then WorkCross.none else (expectedHStep tr cfg q (c - 1)).wCross i) =
          .rightNeg) ||
        decide ((if c + 1 = W then WorkCross.none else (expectedHStep tr cfg q c).wCross i) =
          .leftNeg))
    have hp_iff : bPos = true ↔ cfg'.workTapePos i = (c : ℤ) := by
      dsimp only [bPos]
      rw [hwork_pos_next]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hwhP, hwhN, hckL,
        hcrLP, hcrRP]
      exact ⟨fun h ↦ by rcases h with ((h1 | ⟨⟨h2, h3⟩, h4⟩) | h5) | h6
                        · exact Or.inl h1
                        · exact Or.inr (Or.inl ⟨h2, h3, h4⟩)
                        · exact Or.inr (Or.inr (Or.inl h5))
                        · exact Or.inr (Or.inr (Or.inr h6)),
             fun h ↦ by rcases h with h1 | ⟨h2, h3, h4⟩ | h5 | h6
                        · exact Or.inl (Or.inl (Or.inl h1))
                        · exact Or.inl (Or.inl (Or.inr ⟨⟨h2, h3⟩, h4⟩))
                        · exact Or.inl (Or.inr h5)
                        · exact Or.inr h6⟩
    have hn_iff : bNeg = true ↔ cfg'.workTapePos i = -(c : ℤ) - 1 := by
      dsimp only [bNeg]
      rw [hwork_neg_next]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hwhP, hwhN, hckL,
        hcrLN, hcrRN]
      exact ⟨fun h ↦ by rcases h with ((h1 | ⟨⟨h2, h3⟩, h4⟩) | h5) | h6
                        · exact Or.inl h1
                        · exact Or.inr (Or.inl ⟨h2, h3, h4⟩)
                        · exact Or.inr (Or.inr (Or.inl h5))
                        · exact Or.inr (Or.inr (Or.inr h6)),
             fun h ↦ by rcases h with h1 | ⟨h2, h3, h4⟩ | h5 | h6
                        · exact Or.inl (Or.inl (Or.inl h1))
                        · exact Or.inl (Or.inl (Or.inr ⟨⟨h2, h3⟩, h4⟩))
                        · exact Or.inl (Or.inr h5)
                        · exact Or.inr h6⟩
    change (if bPos = true then WorkHead.pos else if bNeg = true then WorkHead.neg else .absent) =
      (if cfg'.workTapePos i = (c : ℤ) then WorkHead.pos
        else if cfg'.workTapePos i = -(c : ℤ) - 1 then WorkHead.neg else .absent)
    by_cases hp' : cfg'.workTapePos i = (c : ℤ)
    · simp only [hp', ↓reduceIte, hp_iff.mpr hp']
    · have hbP : bPos = false := Bool.eq_false_iff.mpr fun h ↦ hp' (hp_iff.mp h)
      simp only [hp', hbP, Bool.false_eq_true, ↓reduceIte]
      by_cases hn' : cfg'.workTapePos i = -(c : ℤ) - 1
      · simp only [hn', hn_iff.mpr hn', ↓reduceIte]
      · have hbN : bNeg = false := Bool.eq_false_iff.mpr fun h ↦ hn' (hn_iff.mp h)
        simp only [hn', hbN, Bool.false_eq_true, ↓reduceIte]

/-- Completeness of a single TM step row: `expectedHStep` makes `stepTileOutQ` output `cfg'`. -/
theorem stepTileOutQ_expected {k Q : ℕ} {x : List Bool} {W : ℕ}
    (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : x.length + 2 < W)
    (hWork : ∀ i, -(W : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i < (W : ℤ))
    (q : Fin Q) (hq : cfg.state = some q)
    (hWork' : ∀ i,
      -(W : ℤ) ≤ ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapePos i ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapePos i < (W : ℤ))
    (c : ℕ) (hc : c < W) :
    stepTileOutQ q₀ tr (encodeCfgCol W cfg c)
      (if c = 0 then none else some (expectedHStep tr cfg q (c - 1)))
      (if c + 1 = W then none else some (expectedHStep tr cfg q c)) =
    some (encodeCfgCol W ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg) c) := by
  rw [stepTileOutQ_eq_some_iff]
  exact ⟨stepWallOk_expected tr cfg (by omega) q hc,
    stepBcastOk_expected q₀ tr cfg (by omega) q hq hc,
    stepInOk_expected q₀ tr cfg hW q hc,
    fun i ↦ stepWorkTapeOk_expected q₀ tr cfg (by omega) hWork q hWork' hc i,
    stepNextCell_expected q₀ tr cfg hW hWork q hc⟩

/-! ### Part 2: Soundness / Uniqueness of a Single TM Step Row -/

/-- Soundness of a single TM step row: any valid horizontal sequence of `stepTiles` on bottom
colors `encodeCfgCol W cfg c` must carry `expectedHStep` on every horizontal edge and output
`encodeCfgCol W cfg' c` on every top edge (and the successor work heads stay in `[-W, W)`). -/
theorem stepRow_unique {k Q : ℕ} {x : List Bool} {W : ℕ}
    (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (hW : x.length + 2 < W)
    (hWork : ∀ i, -(W : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i < (W : ℤ))
    (q : Fin Q) (hq : cfg.state = some q)
    (row : Fin W → WangTile)
    (hstep : ∀ c : Fin W, ∃ (hL hR : Option (HStep k Q)) (topV : VCell k Q),
      stepTileOutQ q₀ tr (encodeCfgCol W cfg c.val) hL hR = some topV ∧
      row c = ⟨vCellColor topV, vCellColor (encodeCfgCol W cfg c.val),
        match hL with | none => 0 | some s => hStepColor s,
        match hR with | none => 0 | some s => hStepColor s⟩)
    (hhoriz : ∀ (c : Fin W) (hc : c.val + 1 < W), (row c).right = (row ⟨c.val + 1, hc⟩).left) :
    (∀ i, -(W : ℤ) ≤ ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapePos i ∧
      ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapePos i < (W : ℤ)) ∧
    (∀ c : Fin W, (row c).top = vCellColor
      (encodeCfgCol W ((tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg) c.val)) := by
  classical
  have hW2 : 2 ≤ W := by omega
  let hL (c : Fin W) : Option (HStep k Q) := (hstep c).choose
  let hR (c : Fin W) : Option (HStep k Q) := (hstep c).choose_spec.choose
  let topV (c : Fin W) : VCell k Q := (hstep c).choose_spec.choose_spec.choose
  have hst : ∀ c : Fin W, stepTileOutQ q₀ tr (encodeCfgCol W cfg c.val) (hL c) (hR c) =
      some (topV c) := fun c ↦ (hstep c).choose_spec.choose_spec.choose_spec.1
  have hrow : ∀ c : Fin W, row c = ⟨vCellColor (topV c), vCellColor (encodeCfgCol W cfg c.val),
      match hL c with | none => 0 | some s => hStepColor s,
      match hR c with | none => 0 | some s => hStepColor s⟩ :=
    fun c ↦ (hstep c).choose_spec.choose_spec.choose_spec.2
  have hWall : ∀ c : Fin W, stepWallOk (encodeCfgCol W cfg c.val).colKind (hL c) (hR c) = true :=
    fun c ↦ ((stepTileOutQ_eq_some_iff q₀ tr _ _ _ _).mp (hst c)).1
  have hBcast : ∀ c : Fin W,
      stepBcastOk (encodeCfgCol W cfg c.val) (hL c) (hR c) (stepRef q₀ (hL c) (hR c)) = true :=
    fun c ↦ ((stepTileOutQ_eq_some_iff q₀ tr _ _ _ _).mp (hst c)).2.1
  have hInOk : ∀ c : Fin W,
      stepInOk (encodeCfgCol W cfg c.val) (hL c) (hR c) (stepRef q₀ (hL c) (hR c))
        (tr (stepRef q₀ (hL c) (hR c)).q (stepRef q₀ (hL c) (hR c)).rIn
          (stepRef q₀ (hL c) (hR c)).rWork).inputTape = true :=
    fun c ↦ ((stepTileOutQ_eq_some_iff q₀ tr _ _ _ _).mp (hst c)).2.2.1
  have hWorkOk : ∀ (c : Fin W) (i : Fin k),
      stepWorkTapeOk (encodeCfgCol W cfg c.val) (hL c) (hR c) (stepRef q₀ (hL c) (hR c))
        ((tr (stepRef q₀ (hL c) (hR c)).q (stepRef q₀ (hL c) (hR c)).rIn
          (stepRef q₀ (hL c) (hR c)).rWork).workTapes i).2 i = true :=
    fun c i ↦ ((stepTileOutQ_eq_some_iff q₀ tr _ _ _ _).mp (hst c)).2.2.2.1 i
  -- Wall matching: `hL c = none ↔ c = 0`, `hR c = none ↔ c + 1 = W`.
  have hL_none : ∀ c : Fin W, hL c = none ↔ c.val = 0 := by
    intro c; have hw := hWall c; rw [encodeCfgCol_colKind] at hw
    by_cases h0 : c.val = 0
    · rw [h0, colKindOfCol_zero, stepWallOk_L] at hw
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
      exact ⟨fun _ ↦ h0, fun _ ↦ hw.1⟩
    · by_cases hR' : c.val + 1 = W
      · rw [colKindOfCol_right h0 hR', stepWallOk_R] at hw
        simp only [Bool.and_eq_true, Option.isSome_iff_ne_none] at hw
        exact ⟨fun h ↦ absurd h hw.1, fun h ↦ absurd h h0⟩
      · rw [colKindOfCol_mid h0 hR', stepWallOk_M] at hw
        simp only [Bool.and_eq_true, Option.isSome_iff_ne_none] at hw
        exact ⟨fun h ↦ absurd h hw.1, fun h ↦ absurd h h0⟩
  have hR_none : ∀ c : Fin W, hR c = none ↔ c.val + 1 = W := by
    intro c; have hw := hWall c; rw [encodeCfgCol_colKind] at hw
    by_cases h0 : c.val = 0
    · have hNR : c.val + 1 ≠ W := by omega
      rw [h0, colKindOfCol_zero, stepWallOk_L] at hw
      simp only [Bool.and_eq_true, Option.isSome_iff_ne_none] at hw
      exact ⟨fun h ↦ absurd h hw.2, fun h ↦ absurd h hNR⟩
    · by_cases hR' : c.val + 1 = W
      · rw [colKindOfCol_right h0 hR', stepWallOk_R] at hw
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
        exact ⟨fun _ ↦ hR', fun _ ↦ hw.2⟩
      · rw [colKindOfCol_mid h0 hR', stepWallOk_M] at hw
        simp only [Bool.and_eq_true, Option.isSome_iff_ne_none] at hw
        exact ⟨fun h ↦ absurd h hw.2, fun h ↦ absurd h hR'⟩
  -- Horizontal matching yields a single signal `sig c` at boundary `(c, c + 1)`.
  have hsig_ex : ∀ c (hc : c + 1 < W), ∃ s, hR ⟨c, by omega⟩ = some s := fun c hc ↦
    Option.ne_none_iff_exists'.mp (fun h ↦ absurd ((hR_none _).mp h) (by simp; omega))
  let sig (c : ℕ) (hc : c + 1 < W) : HStep k Q := (hsig_ex c hc).choose
  have hR_eq_sig : ∀ (c : Fin W) (hc : c.val + 1 < W), hR c = some (sig c.val hc) :=
    fun c hc ↦ (hsig_ex c.val hc).choose_spec
  have hL_eq_sig : ∀ (c : Fin W) (hc : 0 < c.val), hL c = some (sig (c.val - 1) (by omega)) := by
    intro c hc
    have hclt := c.isLt
    have hm := hhoriz ⟨c.val - 1, by omega⟩ (by simp; omega)
    have hce : (⟨c.val - 1 + 1, by omega⟩ : Fin W) = c := Fin.ext (by simp; omega)
    rw [hce, hrow ⟨c.val - 1, by omega⟩, hrow c] at hm
    dsimp only at hm
    have hR1 : hR ⟨c.val - 1, by omega⟩ = some (sig (c.val - 1) (by omega)) :=
      hR_eq_sig ⟨c.val - 1, by omega⟩ (by simp; omega)
    have hLne : hL c ≠ none := fun h ↦ absurd ((hL_none c).mp h) (by omega)
    obtain ⟨s₂, hs₂⟩ := Option.ne_none_iff_exists'.mp hLne
    rw [hR1, hs₂] at hm
    rw [hs₂, hStepColor_inj hm]
  -- Broadcast fields `(q, out, rIn, rWork)` are constant across all `sig c`.
  have hbcast_const : ∀ c (hc : c + 1 < W),
      (sig c hc).q = (sig 0 (by omega)).q ∧
      (sig c hc).out = (sig 0 (by omega)).out ∧
      (sig c hc).rIn = (sig 0 (by omega)).rIn ∧
      (sig c hc).rWork = (sig 0 (by omega)).rWork := by
    intro c
    induction c with
    | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ c ih =>
      intro hc
      have h1 := ih (by omega)
      have hb := hBcast ⟨c + 1, by omega⟩
      rw [stepBcastOk_eq_true_iff] at hb
      have hLs : hL ⟨c + 1, by omega⟩ = some (sig c (by omega)) := by
        simpa using hL_eq_sig ⟨c + 1, by omega⟩ (by simp)
      have hEq := hb.2.2 _ _ hLs (hR_eq_sig ⟨c + 1, by omega⟩ hc)
      exact ⟨hEq.1.symm.trans h1.1, hEq.2.1.symm.trans h1.2.1,
        hEq.2.2.1.symm.trans h1.2.2.1, hEq.2.2.2.symm.trans h1.2.2.2⟩
  have hsRef_bcast : ∀ c : Fin W,
      (stepRef q₀ (hL c) (hR c)).q = (sig 0 (by omega)).q ∧
      (stepRef q₀ (hL c) (hR c)).out = (sig 0 (by omega)).out ∧
      (stepRef q₀ (hL c) (hR c)).rIn = (sig 0 (by omega)).rIn ∧
      (stepRef q₀ (hL c) (hR c)).rWork = (sig 0 (by omega)).rWork := by
    intro c
    by_cases h0 : c.val = 0
    · rw [(hL_none c).mpr h0, hR_eq_sig c (by omega), stepRef_none_some]
      exact hbcast_const c.val (by omega)
    · rw [hL_eq_sig c (by omega), stepRef_some]
      exact hbcast_const (c.val - 1) (by omega)
  have hsig0_q : (sig 0 (by omega)).q = q := by
    have hb := (stepBcastOk_eq_true_iff _ _ _ _).mp (hBcast ⟨0, by omega⟩)
    have hst := hb.1
    rw [(hsRef_bcast ⟨0, by omega⟩).1, encodeCfgCol_state, hq, Option.some.injEq] at hst
    exact hst.symm
  have hsig0_out : (sig 0 (by omega)).out = outClassOfList cfg.output := by
    have hb := (stepBcastOk_eq_true_iff _ _ _ _).mp (hBcast ⟨0, by omega⟩)
    have ho := hb.2.1
    rw [(hsRef_bcast ⟨0, by omega⟩).2.1, encodeCfgCol_out] at ho
    exact ho.symm
  have hInLt : cfg.inputPos.val < W := by have := cfg.inputPos.isLt; omega
  have hsig0_rIn : (sig 0 (by omega)).rIn = cfg.inputSymbol := by
    have hi := ((stepInOk_eq_true_iff _ _ _ _ _).mp (hInOk ⟨cfg.inputPos.val, hInLt⟩)).1
    have hih : (encodeCfgCol W cfg cfg.inputPos.val).inHead = true := by simp
    rw [hih, (hsRef_bcast ⟨cfg.inputPos.val, hInLt⟩).2.2.1,
      inputSymbol_eq_encodeCfgCol (W := W) cfg rfl] at hi
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.2.symm
  have hsig0_rWork : (sig 0 (by omega)).rWork = cfg.workTapeSymbols := by
    funext i
    set c := (foldPos (cfg.workTapePos i)).1
    have hcLt : c < W := foldPos_fst_lt (hWork i)
    have hw := ((stepWorkTapeOk_eq_true_iff _ _ _ _ _ _).mp (hWorkOk ⟨c, hcLt⟩ i)).1
    rw [congrFun (hsRef_bcast ⟨c, hcLt⟩).2.2.2 i] at hw
    by_cases hp : 0 ≤ cfg.workTapePos i
    · have hpos : cfg.workTapePos i = (c : ℤ) := by
        dsimp only [c]; rw [foldPos_of_nonneg hp]; simp [hp]
      have hwh : (encodeCfgCol W cfg c).workHead i = .pos := by simp [hpos]
      rw [hwh] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hsym : ((encodeCfgCol W cfg c).workSym i).1 = cfg.workTapeSymbols i := by
        simp [Cfg.workTapeSymbols, hpos]
      rw [hsym] at hw
      exact hw.2.symm
    · have hneg : cfg.workTapePos i = -(c : ℤ) - 1 := by
        dsimp only [c]; rw [foldPos_of_neg (not_le.mp hp)]; dsimp only; omega
      have hwh := encodeCfgCol_workHead_neg (W := W) cfg hneg
      rw [hwh] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hsym : ((encodeCfgCol W cfg c).workSym i).2 = cfg.workTapeSymbols i := by
        simp [Cfg.workTapeSymbols, hneg]
      rw [hsym] at hw
      exact hw.2.symm
  set act := tr q cfg.inputSymbol cfg.workTapeSymbols
  have hsRef_act : ∀ c : Fin W,
      tr (stepRef q₀ (hL c) (hR c)).q (stepRef q₀ (hL c) (hR c)).rIn
        (stepRef q₀ (hL c) (hR c)).rWork = act := by
    intro c
    obtain ⟨h1, -, h3, h4⟩ := hsRef_bcast c
    rw [h1, h3, h4, hsig0_q, hsig0_rIn, hsig0_rWork]
  -- `inSeen` matches `expectedHStep`.
  have hinSeen_eq : ∀ c (hc : c + 1 < W), (sig c hc).inSeen = decide (cfg.inputPos.val ≤ c) := by
    intro c
    induction c with
    | zero =>
      intro hc
      have h1 := ((stepInOk_eq_true_iff _ _ _ _ _).mp (hInOk ⟨0, by omega⟩)).1
      rw [(hL_none _).mpr rfl, hR_eq_sig _ hc] at h1
      simp only [Option.elim] at h1
      by_cases hih : cfg.inputPos.val = 0
      · have hhd : (encodeCfgCol W cfg 0).inHead = true := by simp [hih]
        rw [hhd] at h1; simp only [↓reduceIte, Bool.and_eq_true] at h1
        simp [hih, h1.1.2]
      · have hhd : (encodeCfgCol W cfg 0).inHead = false := by simp [hih]
        rw [hhd] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        replace h1 := of_decide_eq_true h1
        rw [h1]; simp [show ¬(cfg.inputPos.val ≤ 0) by omega]
    | succ c ih =>
      intro hc
      have h1 := ((stepInOk_eq_true_iff _ _ _ _ _).mp (hInOk ⟨c + 1, by omega⟩)).1
      have hLs : hL ⟨c + 1, by omega⟩ = some (sig c (by omega)) := by
        simpa using hL_eq_sig ⟨c + 1, by omega⟩ (by simp)
      rw [hLs, hR_eq_sig ⟨c + 1, by omega⟩ hc] at h1
      simp only [Option.elim, ih (by omega)] at h1
      by_cases hih : cfg.inputPos.val = c + 1
      · have hhd : (encodeCfgCol W cfg (c + 1)).inHead = true := by simp [hih]
        rw [hhd] at h1; simp only [↓reduceIte, Bool.and_eq_true] at h1
        simp [hih, h1.1.2]
      · have hhd : (encodeCfgCol W cfg (c + 1)).inHead = false := by simp [hih]
        rw [hhd] at h1; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
        rw [h1, Bool.eq_iff_iff]; simp; omega
  -- `wSeen i` matches `expectedHStep`.
  have hwSeen_eq : ∀ (i : Fin k) c (hc : c + 1 < W),
      (sig c hc).wSeen i = decide ((foldPos (cfg.workTapePos i)).1 ≤ c) := by
    intro i c
    have hwh_abs_iff : ∀ n : ℕ, (encodeCfgCol W cfg n).workHead i = .absent ↔
        (foldPos (cfg.workTapePos i)).1 ≠ n := by
      intro n
      have hp := foldPos_eq_pos_iff (cfg.workTapePos i) n
      have hn := foldPos_eq_neg_iff (cfg.workTapePos i) n
      constructor
      · intro habs hfst
        cases hside : (foldPos (cfg.workTapePos i)).2 with
        | false =>
          have h1 := encodeCfgCol_workHead_pos (W := W) cfg (hp.mpr (Prod.ext hfst hside))
          rw [h1] at habs; exact absurd habs (by decide)
        | true =>
          have h2 := encodeCfgCol_workHead_neg (W := W) cfg (hn.mpr (Prod.ext hfst hside))
          rw [h2] at habs; exact absurd habs (by decide)
      · intro hne
        have h1 : cfg.workTapePos i ≠ (n : ℤ) := fun h ↦ hne (congrArg Prod.fst (hp.mp h))
        have h2 : cfg.workTapePos i ≠ -(n : ℤ) - 1 := fun h ↦ hne (congrArg Prod.fst (hn.mp h))
        simp [h1, h2]
    induction c with
    | zero =>
      intro hc
      have h1 := ((stepWorkTapeOk_eq_true_iff _ _ _ _ _ _).mp (hWorkOk ⟨0, by omega⟩ i)).1
      rw [(hL_none _).mpr rfl, hR_eq_sig _ hc] at h1
      simp only [Option.elim] at h1
      by_cases hfp : (foldPos (cfg.workTapePos i)).1 = 0
      · have hne : (encodeCfgCol W cfg 0).workHead i ≠ .absent := fun h ↦ (hwh_abs_iff 0).mp h hfp
        cases hwh : (encodeCfgCol W cfg 0).workHead i with
        | absent => exact absurd hwh hne
        | pos => rw [hwh] at h1; simp only [Bool.and_eq_true] at h1; simp [hfp, h1.1.2]
        | neg => rw [hwh] at h1; simp only [Bool.and_eq_true] at h1; simp [hfp, h1.1.2]
      · have habs : (encodeCfgCol W cfg 0).workHead i = .absent := (hwh_abs_iff 0).mpr hfp
        rw [habs] at h1; dsimp only at h1; replace h1 := of_decide_eq_true h1
        rw [h1]; simp [show ¬((foldPos (cfg.workTapePos i)).1 ≤ 0) by omega]
    | succ c ih =>
      intro hc
      have h1 := ((stepWorkTapeOk_eq_true_iff _ _ _ _ _ _).mp (hWorkOk ⟨c + 1, by omega⟩ i)).1
      have hLs : hL ⟨c + 1, by omega⟩ = some (sig c (by omega)) := by
        simpa using hL_eq_sig ⟨c + 1, by omega⟩ (by simp)
      rw [hLs, hR_eq_sig ⟨c + 1, by omega⟩ hc] at h1
      simp only [Option.elim, ih (by omega)] at h1
      by_cases hfp : (foldPos (cfg.workTapePos i)).1 = c + 1
      · have hne : (encodeCfgCol W cfg (c + 1)).workHead i ≠ .absent :=
          fun h ↦ (hwh_abs_iff (c + 1)).mp h hfp
        cases hwh : (encodeCfgCol W cfg (c + 1)).workHead i with
        | absent => exact absurd hwh hne
        | pos => rw [hwh] at h1; simp only [Bool.and_eq_true] at h1; simp [hfp, h1.1.2]
        | neg => rw [hwh] at h1; simp only [Bool.and_eq_true] at h1; simp [hfp, h1.1.2]
      · have habs : (encodeCfgCol W cfg (c + 1)).workHead i = .absent :=
          (hwh_abs_iff (c + 1)).mpr hfp
        rw [habs] at h1; simp only [decide_eq_true_eq] at h1
        rw [h1, Bool.eq_iff_iff]; simp; omega
  -- `inCross` matches `expectedHStep`.
  have hinCross_eq : ∀ c (hc : c + 1 < W),
      (sig c hc).inCross = (expectedHStep tr cfg q c).inCross := by
    intro c hc
    have hR2 := ((stepInOk_eq_true_iff _ _ _ _ _).mp (hInOk ⟨c, by omega⟩)).2.2
    rw [hsRef_act ⟨c, by omega⟩, hR_eq_sig ⟨c, by omega⟩ hc] at hR2
    simp only [Option.elim] at hR2
    have hL2 := ((stepInOk_eq_true_iff _ _ _ _ _).mp (hInOk ⟨c + 1, hc⟩)).2.1
    have hLs : hL ⟨c + 1, hc⟩ = some (sig c hc) := by simpa using hL_eq_sig ⟨c + 1, hc⟩ (by simp)
    rw [hsRef_act ⟨c + 1, hc⟩, hLs] at hL2
    simp only [Option.elim] at hL2
    have hinTagR : ((encodeCfgCol W cfg c).inTag = .rightBlank) ↔ c = x.length + 1 := by
      rw [encodeCfgCol_inTag]
      split_ifs with h1 h2 h3
      · constructor <;> intro h <;> first | exact absurd h (by decide) | omega
      · constructor <;> intro h <;> first | exact absurd h (by decide) | omega
      · exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h3⟩
    have hinTagL1 : (encodeCfgCol W cfg (c + 1)).inTag ≠ .leftBlank := by
      simp only [encodeCfgCol_inTag, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      split_ifs <;> decide
    by_cases h1 : cfg.inputPos.val = c ∧ act.inputTape = .pos ∧ c ≠ x.length + 1
    · rw [(expectedHStep_inCross_moveRight_iff tr cfg q c).mpr h1]
      have hne : (encodeCfgCol W cfg c).inTag ≠ .rightBlank := fun h ↦ h1.2.2 (hinTagR.mp h)
      have hcR : ((encodeCfgCol W cfg c).inHead && decide (act.inputTape = .pos) &&
          decide ((encodeCfgCol W cfg c).inTag ≠ .rightBlank)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp [h1.1], h1.2.1⟩, hne⟩
      rw [hcR] at hR2; simp only [↓reduceIte, Bool.and_eq_true] at hR2
      exact of_decide_eq_true hR2.2
    · by_cases h2 : cfg.inputPos.val = c + 1 ∧ act.inputTape = .neg
      · rw [(expectedHStep_inCross_moveLeft_iff tr cfg q c).mpr h2]
        have hcL : ((encodeCfgCol W cfg (c + 1)).inHead && decide (act.inputTape = .neg) &&
            decide ((encodeCfgCol W cfg (c + 1)).inTag ≠ .leftBlank)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by simp [h2.1], h2.2⟩, hinTagL1⟩
        rw [hcL] at hL2; simp only [↓reduceIte, Bool.and_eq_true] at hL2
        exact of_decide_eq_true hL2.2
      · have hexp : (expectedHStep tr cfg q c).inCross = .none := by
          cases hcv : (expectedHStep tr cfg q c).inCross with
          | none => rfl
          | moveRight => exact absurd ((expectedHStep_inCross_moveRight_iff tr cfg q c).mp hcv) h1
          | moveLeft => exact absurd ((expectedHStep_inCross_moveLeft_iff tr cfg q c).mp hcv) h2
        rw [hexp]
        have hcR : ((encodeCfgCol W cfg c).inHead && decide (act.inputTape = .pos) &&
            decide ((encodeCfgCol W cfg c).inTag ≠ .rightBlank)) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h1 ⟨by simpa using h.1.1, h.1.2, fun heq ↦ h.2 (hinTagR.mpr heq)⟩
        have hcL : ((encodeCfgCol W cfg (c + 1)).inHead && decide (act.inputTape = .neg) &&
            decide ((encodeCfgCol W cfg (c + 1)).inTag ≠ .leftBlank)) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h2 ⟨by simpa using h.1.1, h.1.2⟩
        rw [hcR] at hR2; rw [hcL] at hL2
        simp only [Bool.false_eq_true, ↓reduceIte] at hR2 hL2
        cases hcv : (sig c hc).inCross with
        | none => rfl
        | moveRight => exact absurd hcv (of_decide_eq_true hR2)
        | moveLeft => exact absurd hcv (of_decide_eq_true hL2)
  -- `wCross i` matches `expectedHStep`.
  have hwCross_eq : ∀ (i : Fin k) c (hc : c + 1 < W),
      (sig c hc).wCross i = (expectedHStep tr cfg q c).wCross i := by
    intro i c hc
    have hR2 := ((stepWorkTapeOk_eq_true_iff _ _ _ _ _ _).mp (hWorkOk ⟨c, by omega⟩ i)).2.2
    rw [hsRef_act ⟨c, by omega⟩, hR_eq_sig ⟨c, by omega⟩ hc] at hR2
    simp only [Option.elim] at hR2
    have hL2 := ((stepWorkTapeOk_eq_true_iff _ _ _ _ _ _).mp (hWorkOk ⟨c + 1, hc⟩ i)).2.1
    have hLs : hL ⟨c + 1, hc⟩ = some (sig c hc) := by simpa using hL_eq_sig ⟨c + 1, hc⟩ (by simp)
    rw [hsRef_act ⟨c + 1, hc⟩, hLs] at hL2
    simp only [Option.elim] at hL2
    have hckNL1 : (encodeCfgCol W cfg (c + 1)).colKind ≠ .L :=
      mt (@colKindOfCol_eq_L_iff W (c + 1)).mp (by omega)
    have hfpP : ∀ n, (encodeCfgCol W cfg n).workHead i = .pos ↔ cfg.workTapePos i = (n : ℤ) := by
      intro n; rw [encodeCfgCol_workHead]
      split_ifs with h1 h2
      · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
    have hfpN : ∀ n, (encodeCfgCol W cfg n).workHead i = .neg ↔
        cfg.workTapePos i = -(n : ℤ) - 1 := by
      intro n; rw [encodeCfgCol_workHead]
      split_ifs with h1 h2
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩
    by_cases h1 : cfg.workTapePos i = (c : ℤ) ∧ (act.workTapes i).2 = .pos
    · rw [(expectedHStep_wCross_rightPos_iff tr cfg q c i).mpr h1]
      have hw := (hfpP c).mpr h1.1
      simp only [hw, h1.2, decide_true, Bool.and_true, ↓reduceIte, Bool.and_eq_true] at hR2
      exact of_decide_eq_true hR2.2
    · by_cases h2 : cfg.workTapePos i = -(c : ℤ) - 1 ∧ (act.workTapes i).2 = .neg
      · rw [(expectedHStep_wCross_rightNeg_iff tr cfg q c i).mpr h2]
        have hw := (hfpN c).mpr h2.1
        simp only [hw, h2.2, reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, decide_true, Bool.and_true, Bool.and_eq_true] at hR2
        exact of_decide_eq_true hR2.2
      · by_cases h3 : cfg.workTapePos i = ((c + 1 : ℕ) : ℤ) ∧ (act.workTapes i).2 = .neg
        · rw [(expectedHStep_wCross_leftPos_iff tr cfg q c i).mpr h3]
          have hw := (hfpP (c + 1)).mpr h3.1
          simp only [hw, h3.2, decide_eq_true hckNL1, decide_true, Bool.and_true, ↓reduceIte] at hL2
          exact of_decide_eq_true hL2
        · by_cases h4 : cfg.workTapePos i = -((c + 1 : ℕ) : ℤ) - 1 ∧ (act.workTapes i).2 = .pos
          · rw [(expectedHStep_wCross_leftNeg_iff tr cfg q c i).mpr h4]
            have hw := (hfpN (c + 1)).mpr h4.1
            simp only [hw, h4.2, decide_eq_true hckNL1, reduceCtorEq, decide_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_true] at hL2
            exact of_decide_eq_true hL2
          · have hexp : (expectedHStep tr cfg q c).wCross i = .none := by
              cases hcv : (expectedHStep tr cfg q c).wCross i with
              | none => rfl
              | rightPos =>
                exact absurd ((expectedHStep_wCross_rightPos_iff tr cfg q c i).mp hcv) h1
              | rightNeg =>
                exact absurd ((expectedHStep_wCross_rightNeg_iff tr cfg q c i).mp hcv) h2
              | leftPos =>
                exact absurd ((expectedHStep_wCross_leftPos_iff tr cfg q c i).mp hcv) h3
              | leftNeg =>
                exact absurd ((expectedHStep_wCross_leftNeg_iff tr cfg q c i).mp hcv) h4
            rw [hexp]
            have hcondR1 : (decide ((encodeCfgCol W cfg c).workHead i = .pos) &&
                decide ((act.workTapes i).2 = .pos)) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h1 ⟨(hfpP c).mp h.1, h.2⟩
            have hcondR2 : (decide ((encodeCfgCol W cfg c).workHead i = .neg) &&
                decide ((act.workTapes i).2 = .neg)) = false := by
              rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h2 ⟨(hfpN c).mp h.1, h.2⟩
            have hcondL1 : (decide ((encodeCfgCol W cfg (c + 1)).workHead i = .pos) &&
                decide ((act.workTapes i).2 = .neg) &&
                decide ((encodeCfgCol W cfg (c + 1)).colKind ≠ .L)) = false := by
              rw [Bool.eq_false_iff]; intro h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h3 ⟨(hfpP (c + 1)).mp h.1.1, h.1.2⟩
            have hcondL2 : (decide ((encodeCfgCol W cfg (c + 1)).workHead i = .neg) &&
                decide ((act.workTapes i).2 = .pos) &&
                decide ((encodeCfgCol W cfg (c + 1)).colKind ≠ .L)) = false := by
              rw [Bool.eq_false_iff]; intro h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h4 ⟨(hfpN (c + 1)).mp h.1.1, h.1.2⟩
            rw [hcondR1, hcondR2] at hR2; rw [hcondL1, hcondL2] at hL2
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hR2 hL2
            cases hcv : (sig c hc).wCross i with
            | none => rfl
            | rightPos => exact absurd hcv (of_decide_eq_true hR2.1)
            | rightNeg => exact absurd hcv (of_decide_eq_true hR2.2)
            | leftPos => exact absurd hcv (of_decide_eq_true hL2.1)
            | leftNeg => exact absurd hcv (of_decide_eq_true hL2.2)
  -- Successor work heads stay inside `[-W, W)`.
  have hWork' : ∀ i,
      -(W : ℤ) ≤ (act.apply cfg).workTapePos i ∧ (act.apply cfg).workTapePos i < (W : ℤ) := by
    intro i
    change -(W : ℤ) ≤ cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) ∧
      cfg.workTapePos i + ((act.workTapes i).2.cast : ℤ) < (W : ℤ)
    have hwi := hWork i
    have hRlast2 := ((stepWorkTapeOk_eq_true_iff _ _ _ _ _ _).mp (hWorkOk ⟨W - 1, by omega⟩ i)).2.2
    rw [hsRef_act ⟨W - 1, by omega⟩] at hRlast2
    have hckR : (encodeCfgCol W cfg (W - 1)).colKind = .R := by
      rw [show (encodeCfgCol W cfg (W - 1)).colKind = colKindOfCol W (W - 1) from rfl,
        colKindOfCol_eq_R_iff hW2]
      omega
    cases hd : (act.workTapes i).2 with
    | zero =>
      simp [SignType.cast]; omega
    | neg =>
      by_cases hmin : cfg.workTapePos i = -(W : ℤ)
      · have hneg : cfg.workTapePos i = -((W - 1 : ℕ) : ℤ) - 1 := by omega
        have hwh := encodeCfgCol_workHead_neg (W := W) cfg hneg
        rw [hwh, hd, hckR] at hRlast2; simp at hRlast2
      · simp [SignType.cast]; omega
    | pos =>
      by_cases hmax : cfg.workTapePos i = ((W - 1 : ℕ) : ℤ)
      · have hwh := encodeCfgCol_workHead_pos (W := W) cfg hmax
        rw [hwh, hd, hckR] at hRlast2; simp at hRlast2
      · simp [SignType.cast]; omega
  -- Assemble `sig c hc = expectedHStep tr cfg q c` and finish via `stepTileOutQ_expected`.
  have hsig_eq : ∀ c (hc : c + 1 < W), sig c hc = expectedHStep tr cfg q c := by
    intro c hc
    have hb := hbcast_const c hc
    apply HStep.ext
    · exact hb.1.trans hsig0_q
    · exact hb.2.1.trans hsig0_out
    · exact hb.2.2.1.trans hsig0_rIn
    · exact hb.2.2.2.trans hsig0_rWork
    · exact hinSeen_eq c hc
    · exact hinCross_eq c hc
    · funext i; exact hwSeen_eq i c hc
    · funext i; exact hwCross_eq i c hc
  refine ⟨hWork', fun c ↦ ?_⟩
  rw [hrow c]
  dsimp only
  have hLeq : hL c = if c.val = 0 then none else some (expectedHStep tr cfg q (c.val - 1)) := by
    by_cases h0 : c.val = 0
    · simp [h0, (hL_none c).mpr h0]
    · simp only [h0, ↓reduceIte]
      rw [hL_eq_sig c (by omega), hsig_eq (c.val - 1) (by omega)]
  have hReq : hR c = if c.val + 1 = W then none else some (expectedHStep tr cfg q c.val) := by
    by_cases hR' : c.val + 1 = W
    · simp [hR', (hR_none c).mpr hR']
    · simp only [hR', ↓reduceIte]
      rw [hR_eq_sig c (by omega), hsig_eq c.val (by omega)]
  have hs1 := hst c
  rw [hLeq, hReq, stepTileOutQ_expected q₀ tr cfg hW hWork q hq hWork' c.val c.isLt] at hs1
  exact congrArg vCellColor (Option.some.inj hs1).symm

end Papers.arxiv_2510_19315.ExpTilingTM
