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

public import Papers.arxiv_2510_19315.UHATTailEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stages 4D–6 Evaluation and End-to-End Pipeline Specification for `tilingToUHAT`

This module completes the layer-by-layer evaluation of `tilingToUHAT` (Stages 4D–4F and Stages 5–6)
and packages the full pipeline `tilingToUHAT_pipeline_spec` connecting acceptance of a word `w`
directly to the combinatorial block, counter, border, and tile-matching invariants.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Layer Wrappers for Stages 4D–6 -/

private theorem getD_vertFinishEtopPrep1 (strictWalls : Bool) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length = uhatDim) (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS0, cS1, cS2].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      ((vertFinishEtopPrep1Layer strictWalls).eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cErrHash then
          some (if strictWalls then
                  [(cErrHash, 1), (cS2, -1), (cS3, 1), (cS4, 1), (cS5, -1)]
                else [(cErrHash, 1), (cS2, -1), (cS3, 1), (cS4, 1)], 0)
        else if c = cS0 then some ([(cS1, 1), (cS0, -1)], 0)
        else if c = cS1 then some ([(cTop01, 1), (cIsHash, 1)], -1)
        else if c = cS2 then some ([(cS6, 1), (cIsHash, 1)], -1)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS0, cS1, cS2] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by
    cases strictWalls <;> (apply ov_bounds_of_all _ uhatDim _ c hc; decide))

private theorem getD_etopPrep2 (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS0, cS1].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (etopPrep2Layer.eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cErrHash then some ([(cErrHash, 1), (cS0, 1)], 0)
        else if c = cS0 then some ([(cErrHash, 1), (cS0, 1), (cIsHash, -1)], 0)
        else if c = cS1 then some ([(cDelta, 1), (cS1, 1)], -1)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS0, cS1] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by apply ov_bounds_of_all _ uhatDim _ c hc; decide)

private theorem getD_etopPrep3 (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS2].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (etopPrep3Layer.eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cErrA then some ([(cErrA, 1), (cErrHash, 1), (cS0, -1)], 0)
        else if c = cS2 then some ([(cS2, 1), (cS1, -1)], 0)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS2] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by apply ov_bounds_of_all _ uhatDim _ c hc; decide)

private theorem getD_etopAttn (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    ((etopAttnLayer.eval vs).getD i []).getD c 0 =
    let x := vs.getD i (List.replicate uhatDim 0) ++ etopAttnLayer.attnVec vs i
    match (fun c ↦ if c = cS0 then some ([(att cTop01, 1), (cTop01, 1)], 0) else none) c with
    | some sp => (sp.1.map fun p ↦ p.2 * x.getD p.1 0).sum + sp.2
    | none => (vs.getD i []).getD c 0 :=
  getD_eval_mkLayer28 _ _ _ vs hvs i hi c hc
    (by apply ov_bounds_of_all _ (2 * uhatDim) _ c hc; decide)

private theorem getD_finalAggAttn (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    ((finalAggAttnLayer.eval vs).getD i []).getD c 0 =
    let x := vs.getD i (List.replicate uhatDim 0) ++ finalAggAttnLayer.attnVec vs i
    match (fun c ↦
        if c = cErrA then
          some ([(cErrA, 1), (att cErrA, 1), (cS0, 1),
                 (cIsHash, -1), (cDelta, -1), (cU, -1), (cIsFin, -1)], 3)
        else none) c with
    | some sp => (sp.1.map fun p ↦ p.2 * x.getD p.1 0).sum + sp.2
    | none => (vs.getD i []).getD c 0 :=
  getD_eval_mkLayer28 _ _ _ vs hvs i hi c hc
    (by apply ov_bounds_of_all _ (2 * uhatDim) _ c hc; decide)

/-! ### Stages 4D–4F Evaluation (`vs4C → vs4F`) -/

private theorem stage4DEF_spec (strictWalls : Bool) (inst : ExpTilingInstance)
    (w : List (Fin (inst.tiles.length + 3))) (vs3C vs4C : List (List ℚ))
    (h4CLen : vs4C.length = w.length) (h4CDim : ∀ v ∈ vs4C, v.length = uhatDim)
    (xU : ℕ → ℕ)
    (hxU_lt : ∀ i, i < w.length → xU i < 2 ^ inst.n)
    (h4CSpec : ∀ i (hi : i < w.length),
      let v := vs4C.getD i []
      let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
      let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
      let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
      let errC := (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0
      let errH := (vs3C.getD i []).getD cS2 0
      let botD : ℚ := if pIsTile ∧ pTile.bottom ≠ 0 then δ else 0
      let nRightD : ℚ := if pIsTile ∧ pTile.right ≠ 0 then 0 else δ
      v.getD cIsHash 0 = (if w[i].val = 2 then 1 else 0) ∧
      v.getD cDelta 0 = δ ∧
      v.getD cTop01 0 = (if pIsTile ∧ pTile.top ≠ 0 then 1 else 0) ∧
      v.getD cErrA 0 = (vs3C.getD i []).getD cErrA 0 ∧
      0 ≤ (vs3C.getD i []).getD cErrA 0 ∧
      ((vs3C.getD i []).getD cErrA 0 = 0 ∨ δ ≤ (vs3C.getD i []).getD cErrA 0) ∧
      0 ≤ errC ∧ (errC = 0 ∨ δ ≤ errC) ∧
      0 ≤ errH ∧ (errH = 0 ∨ errH = δ) ∧
      ∃ (diffCol : ℚ) (tNat : ℕ),
        0 ≤ diffCol ∧ (diffCol = 0 ∨ δ ≤ diffCol) ∧
        ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) → δ ≤ diffCol) ∧
        (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
          (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
          diffCol = 0 ∧ tNat =
            (if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
              else ⟨0, 0, 0, 0⟩).top) ∧
        v.getD cErrHash 0 =
          errC + min errH ((xU i : ℚ) * δ) + botD + (if strictWalls = true then nRightD else 0) ∧
        v.getD cS0 0 = diffCol ∧
        v.getD cS1 0 = (if pTile.bottom = tNat then 0 else δ) ∧
        v.getD cS2 0 = max 0 (botD - diffCol) ∧
        v.getD cS3 0 = (if xU i = 0 ∧ pIsTile ∧ pTile.left ≠ 0 then δ else 0) ∧
        v.getD cS4 0 = (if xU i = 2 ^ inst.n - 1 ∧ pIsTile ∧ pTile.right ≠ 0 then δ else 0) ∧
        v.getD cS5 0 = (if xU i = 2 ^ inst.n - 1 then nRightD else 0) ∧
        v.getD cS6 0 = (if xU i = 0 then δ else 0)) :
    let vs4D := [cS0, cS1, cS2].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      ((vertFinishEtopPrep1Layer strictWalls).eval vs4C)
    let vs4E := [cS0, cS1].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (etopPrep2Layer.eval vs4D)
    let vs4F := [cS2].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (etopPrep3Layer.eval vs4E)
    let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
    vs4F.length = w.length ∧
    (∀ v ∈ vs4F, v.length = uhatDim) ∧
    (∀ i (_ : i < w.length) c, 2 ≤ c → c ≤ 18 →
      (vs4F.getD i []).getD c 0 = (vs4C.getD i []).getD c 0) ∧
    ∀ i (hi : i < w.length),
      let v := vs4F.getD i []
      let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
      let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
      let errAny := v.getD cErrA 0
      0 ≤ errAny ∧ (errAny = 0 ∨ δ ≤ errAny) ∧
      (v.getD cS1 0 + v.getD cS2 0 =
        if w[i].val = 2 ∧ ((pIsTile ∧ pTile.top ≠ 0) ∨ xU i = 0) then δ else 0) ∧
      (errAny = 0 ↔
        (vs3C.getD i []).getD cErrA 0 = 0 ∧
        (w[i].val = 2 →
          (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0 = 0 ∧
          (0 < xU i → (vs3C.getD i []).getD cS2 0 = 0) ∧
          (xU i = 0 → ¬(pIsTile ∧ pTile.left ≠ 0)) ∧
          (xU i = 2 ^ inst.n - 1 → ¬(pIsTile ∧ pTile.right ≠ 0)) ∧
          (strictWalls = true → xU i + 1 < 2 ^ inst.n → pIsTile ∧ pTile.right ≠ 0) ∧
          ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) →
            ¬(pIsTile ∧ pTile.bottom ≠ 0)) ∧
          (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
            (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
            pTile.bottom =
              (if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
                else ⟨0, 0, 0, 0⟩).top))) := by
  intro vs4D vs4E vs4F δ
  let n := inst.n
  let W := 2 ^ n
  have hW_eq : W = 2 ^ inst.n := rfl
  have hWpos : 0 < W := Nat.two_pow_pos n
  have hδPos : 0 < δ := by positivity
  have hδLe1 : δ ≤ 1 := by
    have h1 : (1 / 2 : ℚ) ^ n ≤ (1 / 2 : ℚ) ^ 0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le n)
    simpa [δ] using h1
  have h4DLen : vs4D.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs4C).1.trans h4CLen
  have h4DDim : ∀ v ∈ vs4D, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs4C).2
  have h4ELen : vs4E.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs4D).1.trans h4DLen
  have h4EDim : ∀ v ∈ vs4E, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs4D).2
  have h4FLen : vs4F.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs4E).1.trans h4ELen
  have h4FDim : ∀ v ∈ vs4F, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs4E).2
  have hKeep3 : ∀ i (_ : i < w.length) c, 2 ≤ c → c ≤ 18 →
      (vs4D.getD i []).getD c 0 = (vs4C.getD i []).getD c 0 ∧
      (vs4E.getD i []).getD c 0 = (vs4C.getD i []).getD c 0 ∧
      (vs4F.getD i []).getD c 0 = (vs4C.getD i []).getD c 0 := by
    intro i hi c hc1 hc2
    have hc28 : c < uhatDim := by change c < 28; omega
    have hD : (vs4D.getD i []).getD c 0 = (vs4C.getD i []).getD c 0 := by
      rw [getD_vertFinishEtopPrep1 strictWalls vs4C h4CDim i (by omega) c hc28]
      have hn : c ∉ [cS0, cS1, cS2] := by change c ∉ [21, 22, 23]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cErrHash by change c ≠ 20; omega,
        show c ≠ cS0 by change c ≠ 21; omega, show c ≠ cS1 by change c ≠ 22; omega,
        show c ≠ cS2 by change c ≠ 23; omega]
    have hE : (vs4E.getD i []).getD c 0 = (vs4D.getD i []).getD c 0 := by
      rw [getD_etopPrep2 vs4D h4DDim i (by omega) c hc28]
      have hn : c ∉ [cS0, cS1] := by change c ∉ [21, 22]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cErrHash by change c ≠ 20; omega,
        show c ≠ cS0 by change c ≠ 21; omega, show c ≠ cS1 by change c ≠ 22; omega]
    have hF : (vs4F.getD i []).getD c 0 = (vs4E.getD i []).getD c 0 := by
      rw [getD_etopPrep3 vs4E h4EDim i (by omega) c hc28]
      have hn : c ∉ [cS2] := by change c ∉ [23]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cErrA by change c ≠ 19; omega,
        show c ≠ cS2 by change c ≠ 23; omega]
    exact ⟨hD, hE.trans hD, hF.trans (hE.trans hD)⟩
  have hKeepErrA : ∀ i (_ : i < w.length),
      (vs4E.getD i []).getD cErrA 0 = (vs4C.getD i []).getD cErrA 0 := by
    intro i hi
    have hD : (vs4D.getD i []).getD cErrA 0 = (vs4C.getD i []).getD cErrA 0 := by
      rw [getD_vertFinishEtopPrep1 strictWalls vs4C h4CDim i (by omega) cErrA (by decide)]
      simp only [show cErrA ∉ [cS0, cS1, cS2] by decide,
        show cErrA ≠ cErrHash by decide, show cErrA ≠ cS0 by decide,
        show cErrA ≠ cS1 by decide, show cErrA ≠ cS2 by decide, ↓reduceIte]
    have hE : (vs4E.getD i []).getD cErrA 0 = (vs4D.getD i []).getD cErrA 0 := by
      rw [getD_etopPrep2 vs4D h4DDim i (by omega) cErrA (by decide)]
      simp only [show cErrA ∉ [cS0, cS1] by decide,
        show cErrA ≠ cErrHash by decide, show cErrA ≠ cS0 by decide,
        show cErrA ≠ cS1 by decide, ↓reduceIte]
    rw [hE, hD]
  refine ⟨h4FLen, h4FDim, fun i hi c hc1 hc2 ↦ (hKeep3 i hi c hc1 hc2).2.2, fun i hi ↦ ?_⟩
  have hi4C : i < vs4C.length := by omega
  have hi4D : i < vs4D.length := by omega
  have hi4E : i < vs4E.length := by omega
  obtain ⟨hHashI, hDeltaI, hTop01I, hErrAEq, hErrA0, hErrA_d, hErrC0, hErrC_d, hErrH0, hErrH_d,
    diffCol, tNat, hDiffNN, hDiff0orD, hVertNone, hVertSome,
    h4C_errH, h4C_S0, h4C_S1, h4C_S2, h4C_S3, h4C_S4, h4C_S5, h4C_S6⟩ := h4CSpec i hi
  let pTileI := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
  let pIsTileI : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
  let errA := (vs3C.getD i []).getD cErrA 0
  let errC := (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0
  let errH := (vs3C.getD i []).getD cS2 0
  let uI : ℚ := (xU i : ℚ) * δ
  let errMleft : ℚ := min errH uI
  let botD : ℚ := if pIsTileI ∧ pTileI.bottom ≠ 0 then δ else 0
  let nRightD : ℚ := if pIsTileI ∧ pTileI.right ≠ 0 then 0 else δ
  change (vs4C.getD i []).getD cDelta 0 = δ at hDeltaI
  change (vs4C.getD i []).getD cTop01 0 = (if pIsTileI ∧ pTileI.top ≠ 0 then 1 else 0) at hTop01I
  change (vs4C.getD i []).getD cErrA 0 = errA at hErrAEq
  change 0 ≤ errA at hErrA0
  change errA = 0 ∨ δ ≤ errA at hErrA_d
  change 0 ≤ errC at hErrC0
  change errC = 0 ∨ δ ≤ errC at hErrC_d
  change 0 ≤ errH at hErrH0
  change errH = 0 ∨ errH = δ at hErrH_d
  change (vs4C.getD i []).getD cErrHash 0 =
    errC + errMleft + botD + (if strictWalls = true then nRightD else 0) at h4C_errH
  change (vs4C.getD i []).getD cS1 0 = (if pTileI.bottom = tNat then 0 else δ) at h4C_S1
  change (vs4C.getD i []).getD cS2 0 = max 0 (botD - diffCol) at h4C_S2
  change (vs4C.getD i []).getD cS3 0 =
    (if xU i = 0 ∧ pIsTileI ∧ pTileI.left ≠ 0 then δ else 0) at h4C_S3
  change (vs4C.getD i []).getD cS4 0 =
    (if xU i = W - 1 ∧ pIsTileI ∧ pTileI.right ≠ 0 then δ else 0) at h4C_S4
  change (vs4C.getD i []).getD cS5 0 = (if xU i = W - 1 then nRightD else 0) at h4C_S5
  change (vs4C.getD i []).getD cS6 0 = (if xU i = 0 then δ else 0) at h4C_S6
  have h4D_ev := getD_vertFinishEtopPrep1 strictWalls vs4C h4CDim i hi4C
  let errEbot : ℚ := min botD diffCol
  let errEleft : ℚ := if xU i = 0 ∧ pIsTileI ∧ pTileI.left ≠ 0 then δ else 0
  let errEright : ℚ := if xU i = W - 1 ∧ pIsTileI ∧ pTileI.right ≠ 0 then δ else 0
  let errStrict : ℚ :=
    if strictWalls = true ∧ xU i + 1 < W ∧ ¬(pIsTileI ∧ pTileI.right ≠ 0) then δ else 0
  have h4D_errH : (vs4D.getD i []).getD cErrHash 0 =
      errC + errMleft + errEbot + errEleft + errEright + errStrict := by
    rw [h4D_ev cErrHash (by decide)]
    simp only [show cErrHash ∉ [cS0, cS1, cS2] by decide, ↓reduceIte]
    have hbotMin : botD - max 0 (botD - diffCol) = errEbot := min_via_relu botD diffCol
    have hxlt := hxU_lt i hi
    cases strictWalls
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
        h4C_errH, h4C_S2, h4C_S3, h4C_S4, errEleft, errEright, errStrict, Bool.false_eq_true,
        false_and, ↓reduceIte]
      linear_combination hbotMin
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
        h4C_errH, h4C_S2, h4C_S3, h4C_S4, h4C_S5, errEleft, errEright, errStrict, true_and,
        ↓reduceIte]
      have hsr : nRightD - (if xU i = W - 1 then nRightD else 0) =
          if xU i + 1 < W ∧ ¬(pIsTileI ∧ pTileI.right ≠ 0) then δ else 0 := by
        by_cases hlast : xU i = W - 1
        · have hnot : ¬(xU i + 1 < W) := by omega
          have h1 : (if xU i = W - 1 then nRightD else 0) = nRightD :=
            ite_eq_left_of_eq_true _ _ (eq_true hlast)
          have h2 : (if xU i + 1 < W ∧ ¬(pIsTileI ∧ pTileI.right ≠ 0) then δ else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hnot h.1)
          rw [h1, h2]; ring
        · have hlt : xU i + 1 < W := by omega
          have h1 : (if xU i = W - 1 then nRightD else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false hlast)
          rw [h1, sub_zero]; dsimp only [nRightD]
          by_cases hr : pIsTileI ∧ pTileI.right ≠ 0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hr),
              ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2 hr)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hr),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt, hr⟩)]
      linear_combination hbotMin + hsr
  let errMdown : ℚ := max 0 ((if pTileI.bottom = tNat then 0 else δ) - diffCol)
  have h4D_S0 : (vs4D.getD i []).getD cS0 0 = errMdown := by
    rw [h4D_ev cS0 (by decide)]
    simp only [show cS0 ∈ [cS0, cS1, cS2] by decide, show cS0 ≠ cErrHash by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4C_S1, h4C_S0]; dsimp only [errMdown]; exact congrArg (max 0) (by ring)
  have h4D_S1 : (vs4D.getD i []).getD cS1 0 =
      if w[i].val = 2 ∧ pIsTileI ∧ pTileI.top ≠ 0 then 1 else 0 := by
    rw [h4D_ev cS1 (by decide)]
    simp only [show cS1 ∈ [cS0, cS1, cS2] by decide, show cS1 ≠ cErrHash by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hTop01I, hHashI]
    by_cases hh : w[i].val = 2 <;> by_cases ht : pIsTileI ∧ pTileI.top ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true hh),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, ht⟩)]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_left_of_eq_true _ _ (eq_true hh),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ht h.2)]; norm_num
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_right_of_eq_false _ _ (eq_false hh),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1)]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false hh),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1)]; norm_num
  have h4D_S2 : (vs4D.getD i []).getD cS2 0 = if w[i].val = 2 ∧ xU i = 0 then δ else 0 := by
    rw [h4D_ev cS2 (by decide)]
    simp only [show cS2 ∈ [cS0, cS1, cS2] by decide, show cS2 ≠ cErrHash by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4C_S6, hHashI]
    by_cases hh : w[i].val = 2 <;> by_cases hx0 : xU i = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), ite_eq_left_of_eq_true _ _ (eq_true hh),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, hx0⟩),
        show 1 * δ + 1 * 1 + -1 = δ by ring, max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0), ite_eq_left_of_eq_true _ _ (eq_true hh),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx0 h.2)]; norm_num
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), ite_eq_right_of_eq_false _ _ (eq_false hh),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1), max_eq_left]; linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0), ite_eq_right_of_eq_false _ _ (eq_false hh),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1)]; norm_num
  have h4E_ev := getD_etopPrep2 vs4D h4DDim i hi4D
  let errHashFull : ℚ := errC + errMleft + errEbot + errEleft + errEright + errStrict + errMdown
  have h4E_errH : (vs4E.getD i []).getD cErrHash 0 = errHashFull := by
    rw [h4E_ev cErrHash (by decide)]
    simp only [show cErrHash ∉ [cS0, cS1] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [h4D_errH, h4D_S0]
  have h4E_S0 : (vs4E.getD i []).getD cS0 0 =
      max 0 (errHashFull - if w[i].val = 2 then 1 else 0) := by
    rw [h4E_ev cS0 (by decide)]
    simp only [show cS0 ∈ [cS0, cS1] by decide, show cS0 ≠ cErrHash by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4D_errH, h4D_S0, (hKeep3 i hi cIsHash (by decide) (by decide)).1, hHashI]
    exact congrArg (max 0) (by dsimp only [errHashFull]; ring)
  have h4E_S1 : (vs4E.getD i []).getD cS1 0 =
      if w[i].val = 2 ∧ pIsTileI ∧ pTileI.top ≠ 0 then δ else 0 := by
    rw [h4E_ev cS1 (by decide)]
    simp only [show cS1 ∈ [cS0, cS1] by decide, show cS1 ≠ cErrHash by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).1, hDeltaI, h4D_S1]
    by_cases h : w[i].val = 2 ∧ pIsTileI ∧ pTileI.top ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        show 1 * δ + 1 * 1 + -1 = δ by ring, max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        max_eq_left]; linarith
  have h4E_S2 : (vs4E.getD i []).getD cS2 0 = if w[i].val = 2 ∧ xU i = 0 then δ else 0 := by
    rw [h4E_ev cS2 (by decide)]
    simp only [show cS2 ∉ [cS0, cS1] by decide, show cS2 ≠ cErrHash by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte, h4D_S2]
  have h4F_ev := getD_etopPrep3 vs4E h4EDim i hi4E
  have h4F_errA : (vs4F.getD i []).getD cErrA 0 =
      errA + min errHashFull (if w[i].val = 2 then 1 else 0) := by
    rw [h4F_ev cErrA (by decide)]
    simp only [show cErrA ∉ [cS2] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hKeepErrA i hi, hErrAEq, h4E_errH, h4E_S0]
    linear_combination min_via_relu errHashFull (if w[i].val = 2 then 1 else 0)
  have h4F_S1 : (vs4F.getD i []).getD cS1 0 =
      if w[i].val = 2 ∧ pIsTileI ∧ pTileI.top ≠ 0 then δ else 0 := by
    rw [h4F_ev cS1 (by decide)]
    simp only [show cS1 ∉ [cS2] by decide, show cS1 ≠ cErrA by decide, show cS1 ≠ cS2 by decide,
      ↓reduceIte, h4E_S1]
  have h4F_S2 : (vs4F.getD i []).getD cS2 0 =
      max 0 ((if w[i].val = 2 ∧ xU i = 0 then δ else 0) -
        (if w[i].val = 2 ∧ pIsTileI ∧ pTileI.top ≠ 0 then δ else 0)) := by
    rw [h4F_ev cS2 (by decide)]
    simp only [show cS2 ∈ [cS2] by decide, show cS2 ≠ cErrA by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4E_S2, h4E_S1]; exact congrArg (max 0) (by ring)
  have hMleft_spec : 0 ≤ errMleft ∧ (errMleft = 0 ∨ δ ≤ errMleft) ∧
      (errMleft = 0 ↔ (0 < xU i → errH = 0)) := by
    dsimp only [errMleft]
    by_cases hx0 : xU i = 0
    · have hu0 : uI = 0 := by simp [uI, hx0]
      rw [hu0, min_eq_right hErrH0]; simp [hx0]
    · have hge : δ ≤ uI := by
        have h1 : (1 : ℚ) ≤ (xU i : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
        dsimp only [uI]; nlinarith only [h1, hδPos]
      have hmin : min errH uI = errH := by
        rcases hErrH_d with h | h <;> rw [h, min_eq_left (by linarith)]
      rw [hmin]
      refine ⟨hErrH0, hErrH_d.imp id (fun h ↦ h.ge), ?_⟩
      simp [Nat.pos_of_ne_zero hx0]
  have hEbot_spec : 0 ≤ errEbot ∧ (errEbot = 0 ∨ δ ≤ errEbot) ∧
      (errEbot = 0 ↔ (δ ≤ diffCol → ¬(pIsTileI ∧ pTileI.bottom ≠ 0))) := by
    dsimp only [errEbot, botD]
    by_cases hb : pIsTileI ∧ pTileI.bottom ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rcases hDiff0orD with hd0 | hdd
      · rw [hd0, min_eq_right hδPos.le]; refine ⟨le_rfl, Or.inl rfl, ?_⟩
        exact ⟨fun _ h ↦ by linarith, fun _ ↦ rfl⟩
      · rw [min_eq_left hdd]; refine ⟨hδPos.le, Or.inr le_rfl, ?_⟩
        exact ⟨fun h ↦ absurd h hδPos.ne', fun h ↦ absurd hb (h hdd)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), min_eq_left hDiffNN]
      exact ⟨le_rfl, Or.inl rfl, ⟨fun _ _ ↦ hb, fun _ ↦ rfl⟩⟩
  have hEleft_spec : 0 ≤ errEleft ∧ (errEleft = 0 ∨ δ ≤ errEleft) ∧
      (errEleft = 0 ↔ (xU i = 0 → ¬(pIsTileI ∧ pTileI.left ≠ 0))) := by
    dsimp only [errEleft]; split_ifs with h
    · exact ⟨hδPos.le, Or.inr le_rfl, ⟨fun hz ↦ absurd hz hδPos.ne', fun hn ↦ absurd h.2 (hn h.1)⟩⟩
    · exact ⟨le_rfl, Or.inl rfl, ⟨fun _ hx0 hl ↦ h ⟨hx0, hl⟩, fun _ ↦ rfl⟩⟩
  have hEright_spec : 0 ≤ errEright ∧ (errEright = 0 ∨ δ ≤ errEright) ∧
      (errEright = 0 ↔ (xU i = W - 1 → ¬(pIsTileI ∧ pTileI.right ≠ 0))) := by
    dsimp only [errEright]; split_ifs with h
    · exact ⟨hδPos.le, Or.inr le_rfl, ⟨fun hz ↦ absurd hz hδPos.ne', fun hn ↦ absurd h.2 (hn h.1)⟩⟩
    · exact ⟨le_rfl, Or.inl rfl, ⟨fun _ hx hr ↦ h ⟨hx, hr⟩, fun _ ↦ rfl⟩⟩
  have hStrict_spec : 0 ≤ errStrict ∧ (errStrict = 0 ∨ δ ≤ errStrict) ∧
      (errStrict = 0 ↔ (strictWalls = true → xU i + 1 < W → pIsTileI ∧ pTileI.right ≠ 0)) := by
    dsimp only [errStrict]; split_ifs with h
    · exact ⟨hδPos.le, Or.inr le_rfl,
        ⟨fun hz ↦ absurd hz hδPos.ne', fun hi' ↦ absurd (hi' h.1 h.2.1) h.2.2⟩⟩
    · exact ⟨le_rfl, Or.inl rfl,
        ⟨fun _ hs hlt ↦ by by_contra hc; exact h ⟨hs, hlt, hc⟩, fun _ ↦ rfl⟩⟩
  have hMdown_spec : 0 ≤ errMdown ∧ (errMdown = 0 ∨ δ ≤ errMdown) ∧
      (errMdown = 0 ↔ (diffCol = 0 → pTileI.bottom = tNat)) := by
    dsimp only [errMdown]
    rcases hDiff0orD with hd0 | hdd
    · rw [hd0, sub_zero]
      by_cases heq : pTileI.bottom = tNat
      · simp [heq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), max_eq_right hδPos.le]
        exact ⟨hδPos.le, Or.inr le_rfl, ⟨fun h ↦ absurd h hδPos.ne', fun h ↦ absurd (h rfl) heq⟩⟩
    · have hle : (if pTileI.bottom = tNat then 0 else δ) - diffCol ≤ 0 := by
        by_cases heq : pTileI.bottom = tNat
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]; linarith
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]; linarith
      rw [max_eq_left hle]
      exact ⟨le_rfl, Or.inl rfl, ⟨fun _ h0 ↦ by linarith, fun _ ↦ rfl⟩⟩
  have hs1 := nonneg_zero_or_ge_sum hErrC0 hMleft_spec.1 hErrC_d hMleft_spec.2.1
  have hs2 := nonneg_zero_or_ge_sum hs1.1 hEbot_spec.1 hs1.2.2 hEbot_spec.2.1
  have hs3 := nonneg_zero_or_ge_sum hs2.1 hEleft_spec.1 hs2.2.2 hEleft_spec.2.1
  have hs4 := nonneg_zero_or_ge_sum hs3.1 hEright_spec.1 hs3.2.2 hEright_spec.2.1
  have hs5 := nonneg_zero_or_ge_sum hs4.1 hStrict_spec.1 hs4.2.2 hStrict_spec.2.1
  have hs6 := nonneg_zero_or_ge_sum hs5.1 hMdown_spec.1 hs5.2.2 hMdown_spec.2.1
  change 0 ≤ errHashFull ∧
      (errHashFull = 0 ↔
        errC + errMleft + errEbot + errEleft + errEright + errStrict = 0 ∧ errMdown = 0) ∧
      (errHashFull = 0 ∨ δ ≤ errHashFull) at hs6
  have hMinHash : 0 ≤ min errHashFull (if w[i].val = 2 then 1 else 0) ∧
      (min errHashFull (if w[i].val = 2 then 1 else 0) = 0 ∨
        δ ≤ min errHashFull (if w[i].val = 2 then 1 else 0)) ∧
      (min errHashFull (if w[i].val = 2 then 1 else 0) = 0 ↔
        (w[i].val = 2 → errHashFull = 0)) := by
    by_cases hh : w[i].val = 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]
      refine ⟨le_min hs6.1 (by norm_num), ?_, ?_⟩
      · rcases hs6.2.2 with h0 | hd
        · left; rw [h0, min_eq_left (by norm_num)]
        · right; exact le_min hd hδLe1
      · constructor
        · intro h0 _
          rw [min_eq_iff] at h0
          rcases h0 with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · norm_num at h
        · intro h0; rw [h0 hh, min_eq_left (by norm_num)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh), min_eq_right hs6.1]
      exact ⟨le_rfl, Or.inl rfl, ⟨fun _ h ↦ absurd h hh, fun _ ↦ rfl⟩⟩
  have hTot := nonneg_zero_or_ge_sum hErrA0 hMinHash.1 hErrA_d hMinHash.2.1
  dsimp only
  refine ⟨by rw [h4F_errA]; exact hTot.1, by rw [h4F_errA]; exact hTot.2.2, ?_, ?_⟩
  · change (vs4F.getD i []).getD cS1 0 + (vs4F.getD i []).getD cS2 0 =
      if w[i].val = 2 ∧ ((pIsTileI ∧ pTileI.top ≠ 0) ∨ xU i = 0) then δ else 0
    rw [h4F_S1, h4F_S2, max_via_relu]
    by_cases hh : w[i].val = 2
    · by_cases ht : pIsTileI ∧ pTileI.top ≠ 0 <;> by_cases hx0 : xU i = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, ht⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, hx0⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, Or.inl ht⟩), max_self]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, ht⟩),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx0 h.2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, Or.inl ht⟩), max_eq_left hδPos.le]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ht h.2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, hx0⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, Or.inr hx0⟩), max_eq_right hδPos.le]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ht h.2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx0 h.2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2.elim ht hx0), max_self]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hh h.1), max_self]
  · rw [h4F_errA, hTot.2.1, hMinHash.2.2]
    constructor
    · rintro ⟨hA0, hH0⟩
      refine ⟨hA0, fun hh ↦ ?_⟩
      obtain ⟨h50, hMd0⟩ := hs6.2.1.mp (hH0 hh)
      obtain ⟨h40, hSt0⟩ := hs5.2.1.mp h50
      obtain ⟨h30, hEr0⟩ := hs4.2.1.mp h40
      obtain ⟨h20, hEl0⟩ := hs3.2.1.mp h30
      obtain ⟨h10, hEb0⟩ := hs2.2.1.mp h20
      obtain ⟨hC0, hMl0⟩ := hs1.2.1.mp h10
      refine ⟨hC0, hMleft_spec.2.2.mp hMl0, hEleft_spec.2.2.mp hEl0, hEright_spec.2.2.mp hEr0,
        hStrict_spec.2.2.mp hSt0,
        fun hno ↦ hEbot_spec.2.2.mp hEb0 (hVertNone hno),
        fun jv hjv hjv2 hjvx hjvMax ↦ ?_⟩
      obtain ⟨hd0, htEq⟩ := hVertSome jv hjv hjv2 hjvx hjvMax
      have hbt := hMdown_spec.2.2.mp hMd0 hd0
      rwa [htEq] at hbt
    · rintro ⟨hA0, hImp⟩
      refine ⟨hA0, fun hh ↦ ?_⟩
      obtain ⟨hC0, hMl, hEl, hEr, hSt, hEb, hMd⟩ := hImp hh
      have hEb0 : errEbot = 0 := hEbot_spec.2.2.mpr fun hd ↦ by
        apply hEb
        intro j hj hj2 hxj
        let s := (Finset.range i).filter fun k ↦
          (w.getD k ⟨0, by omega⟩).val = 2 ∧ xU k = xU i
        have hsne : s.Nonempty := ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj, by rw [getD_eq_getElem _ _ (by omega)]; exact ⟨hj2, hxj⟩⟩⟩
        have hm := Finset.mem_filter.mp (Finset.max'_mem s hsne)
        have hmlt := Finset.mem_range.mp hm.1
        have hm2 := hm.2
        rw [getD_eq_getElem _ _ (by omega)] at hm2
        have h0 := (hVertSome (s.max' hsne) hmlt hm2.1 hm2.2 (fun k hk hk2 hkx ↦
          Finset.le_max' s k (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem _ _ (by omega)]; exact ⟨hk2, hkx⟩⟩))).1
        linarith
      have hMd0 : errMdown = 0 := hMdown_spec.2.2.mpr fun hd0 ↦ by
        by_cases hex : ∃ j, ∃ hj : j < i, (w[j]'(by omega)).val = 2 ∧ xU j = xU i
        · obtain ⟨j0, hj0, hj02, hj0x⟩ := hex
          let s := (Finset.range i).filter fun k ↦
            (w.getD k ⟨0, by omega⟩).val = 2 ∧ xU k = xU i
          have hsne : s.Nonempty := ⟨j0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj0, by rw [getD_eq_getElem _ _ (by omega)]; exact ⟨hj02, hj0x⟩⟩⟩
          have hm := Finset.mem_filter.mp (Finset.max'_mem s hsne)
          have hmlt := Finset.mem_range.mp hm.1
          have hm2 := hm.2
          rw [getD_eq_getElem _ _ (by omega)] at hm2
          have hmax : ∀ k (hk : k < i),
              (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ s.max' hsne :=
            fun k hk hk2 hkx ↦ Finset.le_max' s k (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem _ _ (by omega)]; exact ⟨hk2, hkx⟩⟩)
          have hbt := hMd (s.max' hsne) hmlt hm2.1 hm2.2 hmax
          have htEq := (hVertSome (s.max' hsne) hmlt hm2.1 hm2.2 hmax).2
          rw [htEq]; exact hbt
        · push Not at hex
          have hdd := hVertNone hex
          linarith
      exact hs6.2.1.mpr ⟨hs5.2.1.mpr ⟨hs4.2.1.mpr ⟨hs3.2.1.mpr ⟨hs2.2.1.mpr
        ⟨hs1.2.1.mpr ⟨hC0, hMleft_spec.2.2.mpr hMl⟩, hEb0⟩, hEleft_spec.2.2.mpr hEl⟩,
        hEright_spec.2.2.mpr hEr⟩, hStrict_spec.2.2.mpr hSt⟩, hMd0⟩

/-! ### Stages 5–6 Evaluation (`vs4F → vs6` & Acceptance) -/

private theorem stage56_spec (inst : ExpTilingInstance)
    (w : List (Fin (inst.tiles.length + 3))) (hL : 0 < w.length) (vs4F : List (List ℚ))
    (h4FLen : vs4F.length = w.length) (h4FDim : ∀ v ∈ vs4F, v.length = uhatDim)
    (xU : ℕ → ℕ)
    (hxU_lt : ∀ i, i < w.length → xU i < 2 ^ inst.n)
    (h4FSpec : ∀ i (hi : i < w.length),
      let v := vs4F.getD i []
      let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
      let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
      let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
      v.getD cIsHash 0 = (if w[i].val = 2 then 1 else 0) ∧
      v.getD cDelta 0 = δ ∧
      v.getD cTop01 0 = (if pIsTile ∧ pTile.top ≠ 0 then 1 else 0) ∧
      v.getD cIsFin 0 = (if pIsTile ∧ pTile = inst.finalTile then 1 else 0) ∧
      v.getD cU 0 = (xU i : ℚ) * δ ∧
      0 ≤ v.getD cErrA 0 ∧ (v.getD cErrA 0 = 0 ∨ δ ≤ v.getD cErrA 0) ∧
      v.getD cS1 0 + v.getD cS2 0 =
        (if w[i].val = 2 ∧ ((pIsTile ∧ pTile.top ≠ 0) ∨ xU i = 0) then δ else 0)) :
    let vs5 := etopAttnLayer.eval vs4F
    let vs6 := finalAggAttnLayer.eval vs5
    let last := w.length - 1
    let pTileL := if 0 < last then symTile inst.tiles (w[last - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
    let pIsTileL : Bool := decide (0 < last ∧ 3 ≤ (w[last - 1]'(by omega)).val)
    (0 < dotProd tilingAccept (vs6.getD last []) →
      (∀ i (_ : i < w.length), (vs4F.getD i []).getD cErrA 0 = 0) ∧
      (w[last]'(by omega)).val = 2 ∧
      xU last = 2 ^ inst.n - 1 ∧
      (pIsTileL ∧ pTileL = inst.finalTile) ∧
      ¬(pIsTileL ∧ pTileL.top ≠ 0) ∧
      (∀ je (hje : je < last),
        (w[je]'(by omega)).val = 2 ∧
          (((0 < je ∧ 3 ≤ (w[je - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w[je - 1]'(by omega)).val).top ≠ 0) ∨ xU je = 0) →
        (∀ k (hk : k < last), (w[k]'(by omega)).val = 2 ∧
          (((0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0) →
          k ≤ je) →
        ¬(0 < je ∧ 3 ≤ (w[je - 1]'(by omega)).val ∧
          (symTile inst.tiles (w[je - 1]'(by omega)).val).top ≠ 0))) ∧
    (((∀ i (_ : i < w.length), (vs4F.getD i []).getD cErrA 0 = 0) ∧
      (w[last]'(by omega)).val = 2 ∧
      xU last = 2 ^ inst.n - 1 ∧
      (pIsTileL ∧ pTileL = inst.finalTile) ∧
      ¬(pIsTileL ∧ pTileL.top ≠ 0) ∧
      (∃ k0, ∃ hk0 : k0 < last, (w[k0]'(by omega)).val = 2 ∧ xU k0 = 0) ∧
      (∀ je (hje : je < last),
        (w[je]'(by omega)).val = 2 ∧
          (((0 < je ∧ 3 ≤ (w[je - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w[je - 1]'(by omega)).val).top ≠ 0) ∨ xU je = 0) →
        (∀ k (hk : k < last), (w[k]'(by omega)).val = 2 ∧
          (((0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0) →
          k ≤ je) →
        ¬(0 < je ∧ 3 ≤ (w[je - 1]'(by omega)).val ∧
          (symTile inst.tiles (w[je - 1]'(by omega)).val).top ≠ 0))) →
      0 < dotProd tilingAccept (vs6.getD last [])) := by
  intro vs5 vs6 last pTileL pIsTileL
  let n := inst.n
  let W := 2 ^ n
  let δ : ℚ := (1 / 2 : ℚ) ^ n
  have hW_eq : W = 2 ^ inst.n := rfl
  have hWpos : 0 < W := Nat.two_pow_pos n
  have hδPos : 0 < δ := by positivity
  have hδLe1 : δ ≤ 1 := by
    have h1 : (1 / 2 : ℚ) ^ n ≤ (1 / 2 : ℚ) ^ 0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le n)
    simpa [δ] using h1
  have hWδ : (W : ℚ) * δ = 1 := by
    dsimp only [W, δ]; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have h5Len : vs5.length = w.length := by rw [UHALayer.length_eval, h4FLen]
  have h5Dim : ∀ v ∈ vs5, v.length = uhatDim := length_vec_eval_mkLayer28 _ _ _ vs4F
  have h6Len : vs6.length = w.length := by rw [UHALayer.length_eval, h5Len]
  have h6Dim : ∀ v ∈ vs6, v.length = uhatDim := length_vec_eval_mkLayer28 _ _ _ vs5
  have hlastLt : last < w.length := by omega
  have h5Keep : ∀ i (_ : i < w.length) c (hc : c < uhatDim), c ≠ cS0 →
      (vs5.getD i []).getD c 0 = (vs4F.getD i []).getD c 0 := by
    intro i hi c hc hne
    rw [getD_etopAttn vs4F h4FDim i (by omega) c hc]
    simp [hne]
  let attE := etopAttnLayer.attnVec vs4F last
  have hSelE := selectIndex_strictFuture_rightmost_spec etopAttnLayer rfl rfl vs4F last (by omega)
  have hScoreE : ∀ k (hk : k < last),
      etopAttnLayer.score (vs4F.getD last (List.replicate etopAttnLayer.inDim 0))
        (vs4F.getD k (List.replicate etopAttnLayer.inDim 0)) =
      if (w[k]'(by omega)).val = 2 ∧
          (((0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0)
      then δ else 0 := by
    intro k hk
    have hu : (vs4F.getD last (List.replicate etopAttnLayer.inDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ (by omega)]; exact h4FDim _ (List.getElem_mem (by omega))
    have hv : (vs4F.getD k (List.replicate etopAttnLayer.inDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ (by omega)]; exact h4FDim _ (List.getElem_mem (by omega))
    rw [score_etopAttnLayer hu hv, getD_eq_getElem vs4F _ (by omega),
      ← getD_eq_getElem vs4F [] (by omega)]
    have hspK := (h4FSpec k (by omega)).2.2.2.2.2.2.2
    have hEqP : ((decide (0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) = true ∧
        (if 0 < k then symTile inst.tiles (w[k - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩).top ≠ 0) ∨
        xU k = 0) ↔
        (((0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) ∧
          (symTile inst.tiles (w[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0) := by
      constructor
      · rintro (⟨hd, ht⟩ | hx)
        · rw [decide_eq_true_eq] at hd; simp only [hd.1, ↓reduceIte] at ht
          exact Or.inl ⟨hd, ht⟩
        · exact Or.inr hx
      · rintro (⟨⟨h0, h3⟩, ht⟩ | hx)
        · exact Or.inl ⟨decide_eq_true ⟨h0, h3⟩, by simp [h0, ht]⟩
        · exact Or.inr hx
    rw [hspK]; simp only [hEqP]; rfl
  have h5_S0 : (vs5.getD last []).getD cS0 0 =
      attE.getD cTop01 0 + (if pIsTileL ∧ pTileL.top ≠ 0 then 1 else 0) := by
    rw [getD_etopAttn vs4F h4FDim last (by omega) cS0 (by decide)]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul]
    rw [getD_att_of_concat h4FDim (by omega) _, getD_self_of_concat h4FDim (by omega) _ (by decide)]
    exact congrArg (attE.getD cTop01 0 + ·) (h4FSpec last hlastLt).2.2.1
  have hAttE01 : attE.getD cTop01 0 = 0 ∨ attE.getD cTop01 0 = 1 := by
    by_cases h0 : last = 0
    · left
      have hAtt0 : attE = List.replicate uhatDim 0 := (hSelE.1 h0).2
      rw [hAtt0]; decide
    · obtain ⟨j, hj, _, hAttJ, _, _⟩ := hSelE.2 (Nat.pos_of_ne_zero h0)
      have hAttEq : attE = vs4F.getD j [] := hAttJ
      rw [hAttEq, (h4FSpec j (by omega)).2.2.1]; split_ifs <;> simp
  have h5S0_spec : 0 ≤ (vs5.getD last []).getD cS0 0 ∧
      ((vs5.getD last []).getD cS0 0 = 0 ∨ δ ≤ (vs5.getD last []).getD cS0 0) ∧
      ((vs5.getD last []).getD cS0 0 = 0 ↔
        attE.getD cTop01 0 = 0 ∧ ¬(pIsTileL ∧ pTileL.top ≠ 0)) := by
    rw [h5_S0]
    rcases hAttE01 with h | h <;> by_cases ht : pIsTileL ∧ pTileL.top ≠ 0
    · rw [h, ite_eq_left_of_eq_true _ _ (eq_true ht), zero_add]
      exact ⟨by norm_num, Or.inr hδLe1, by simp [ht]⟩
    · rw [h, ite_eq_right_of_eq_false _ _ (eq_false ht), add_zero]
      exact ⟨le_rfl, Or.inl rfl, ⟨fun _ ↦ ⟨rfl, ht⟩, fun _ ↦ rfl⟩⟩
    · rw [h, ite_eq_left_of_eq_true _ _ (eq_true ht)]
      exact ⟨by norm_num, Or.inr (by linarith), by simp [ht]⟩
    · rw [h, ite_eq_right_of_eq_false _ _ (eq_false ht), add_zero]
      exact ⟨by norm_num, Or.inr hδLe1, by simp⟩
  let attF := finalAggAttnLayer.attnVec vs5 last
  have hSelF :=
    selectIndex_strictFuture_rightmost_spec finalAggAttnLayer rfl rfl vs5 last (by omega)
  have hAttF_spec : 0 ≤ attF.getD cErrA 0 ∧
      (attF.getD cErrA 0 = 0 ∨ δ ≤ attF.getD cErrA 0) ∧
      (attF.getD cErrA 0 = 0 ↔ ∀ j, j < last → (vs4F.getD j []).getD cErrA 0 = 0) := by
    by_cases h0 : last = 0
    · have hAtt0 : attF = List.replicate uhatDim 0 := (hSelF.1 h0).2
      have hEq : attF.getD cErrA 0 = 0 := by rw [hAtt0]; decide
      rw [hEq]; exact ⟨le_rfl, Or.inl rfl, by simp [h0]⟩
    · obtain ⟨j, hj, _, hAttJ, hMax, _⟩ := hSelF.2 (Nat.pos_of_ne_zero h0)
      have hAttEq : attF = vs5.getD j [] := hAttJ
      have hEq : attF.getD cErrA 0 = (vs4F.getD j []).getD cErrA 0 := by
        rw [hAttEq, h5Keep j (by omega) cErrA (by decide) (by decide)]
      have hspJ := h4FSpec j (by omega)
      refine ⟨by rw [hEq]; exact hspJ.2.2.2.2.2.1, by rw [hEq]; exact hspJ.2.2.2.2.2.2.1, ?_⟩
      constructor
      · intro hzero k hk
        have hle := hMax k hk
        have hu : (vs5.getD last (List.replicate finalAggAttnLayer.inDim 0)).length = uhatDim := by
          rw [getD_eq_getElem _ _ (by omega)]; exact h5Dim _ (List.getElem_mem (by omega))
        have hvk : (vs5.getD k (List.replicate finalAggAttnLayer.inDim 0)).length = uhatDim := by
          rw [getD_eq_getElem _ _ (by omega)]; exact h5Dim _ (List.getElem_mem (by omega))
        have hvj : (vs5.getD j (List.replicate finalAggAttnLayer.inDim 0)).length = uhatDim := by
          rw [getD_eq_getElem _ _ (by omega)]; exact h5Dim _ (List.getElem_mem (by omega))
        have hk5 : k < vs5.length := by omega
        have hj5 : j < vs5.length := by omega
        have hvs5k : vs5.getD k (List.replicate finalAggAttnLayer.inDim 0) = vs5.getD k [] := by
          rw [getD_eq_getElem vs5 _ hk5, getD_eq_getElem vs5 _ hk5]
        have hvs5j : vs5.getD j (List.replicate finalAggAttnLayer.inDim 0) = vs5.getD j [] := by
          rw [getD_eq_getElem vs5 _ hj5, getD_eq_getElem vs5 _ hj5]
        rw [score_finalAggAttnLayer hu hvk, score_finalAggAttnLayer hu hvj, hvs5k, hvs5j,
          h5Keep k (by omega) cErrA (by decide) (by decide),
          h5Keep j (by omega) cErrA (by decide) (by decide), ← hEq, hzero] at hle
        linarith [(h4FSpec k (by omega)).2.2.2.2.2.1]
      · intro hall; rw [hEq]; exact hall j hj
  have h6_delta : (vs6.getD last []).getD cDelta 0 = δ := by
    rw [getD_finalAggAttn vs5 h5Dim last (by omega) cDelta (by decide)]
    simp only [show cDelta ≠ cErrA by decide, ↓reduceIte]
    rw [h5Keep last hlastLt cDelta (by decide) (by decide), (h4FSpec last hlastLt).2.1]
  let tHash : ℚ := 1 - if (w[last]'hlastLt).val = 2 then 1 else 0
  let tLastU : ℚ := 1 - δ - (xU last : ℚ) * δ
  let tFin : ℚ := 1 - if pIsTileL ∧ pTileL = inst.finalTile then 1 else 0
  have h6_errA : (vs6.getD last []).getD cErrA 0 =
      (vs4F.getD last []).getD cErrA 0 + attF.getD cErrA 0 + (vs5.getD last []).getD cS0 0 +
        tHash + tLastU + tFin := by
    rw [getD_finalAggAttn vs5 h5Dim last (by omega) cErrA (by decide)]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h5Dim (by omega) _ (by decide),
      getD_att_of_concat h5Dim (by omega) _,
      getD_self_of_concat h5Dim (by omega) _ (by decide),
      getD_self_of_concat h5Dim (by omega) _ (by decide),
      getD_self_of_concat h5Dim (by omega) _ (by decide),
      getD_self_of_concat h5Dim (by omega) _ (by decide),
      getD_self_of_concat h5Dim (by omega) _ (by decide),
      h5Keep last hlastLt cErrA (by decide) (by decide),
      h5Keep last hlastLt cIsHash (by decide) (by decide),
      h5Keep last hlastLt cDelta (by decide) (by decide),
      h5Keep last hlastLt cU (by decide) (by decide),
      h5Keep last hlastLt cIsFin (by decide) (by decide)]
    obtain ⟨hH, hD, _, hF, hU, _, _, _⟩ := h4FSpec last hlastLt
    change (vs4F.getD last []).getD cDelta 0 = δ at hD
    change (vs4F.getD last []).getD cIsFin 0 =
      (if pIsTileL ∧ pTileL = inst.finalTile then 1 else 0) at hF
    change (vs4F.getD last []).getD cU 0 = (xU last : ℚ) * δ at hU
    rw [hH, hD, hU, hF]
    dsimp only [tHash, tLastU, tFin]; ring
  have hDot : dotProd tilingAccept (vs6.getD last []) =
      (1 / 2 : ℚ) * δ - (vs6.getD last []).getD cErrA 0 := by
    have hvLen : (vs6.getD last []).length = uhatDim := by
      rw [getD_eq_getElem _ _ (by omega)]; exact h6Dim _ (List.getElem_mem (by omega))
    rw [dotProd_tilingAccept hvLen, h6_delta]
  have htHash : 0 ≤ tHash ∧ (tHash = 0 ∨ δ ≤ tHash) ∧
      (tHash = 0 ↔ (w[last]'hlastLt).val = 2) := by
    dsimp only [tHash]; split_ifs with h <;> simp [h, hδLe1]
  have htLastU : 0 ≤ tLastU ∧ (tLastU = 0 ∨ δ ≤ tLastU) ∧
      (tLastU = 0 ↔ xU last = W - 1) := by
    have hxlt : xU last < W := hxU_lt last hlastLt
    have hEq : tLastU = ((W - 1 - xU last : ℕ) : ℚ) * δ := by
      have hadd : (W - 1 - xU last : ℕ) + xU last + 1 = W := by omega
      have hcast : ((W - 1 - xU last : ℕ) : ℚ) = (W : ℚ) - 1 - (xU last : ℚ) := by
        have hq : ((W - 1 - xU last : ℕ) : ℚ) + (xU last : ℚ) + 1 = (W : ℚ) := by
          exact_mod_cast hadd
        linarith
      calc tLastU = (W : ℚ) * δ - δ - (xU last : ℚ) * δ := by
            dsimp only [tLastU]; linarith only [hWδ]
        _ = ((W : ℚ) - 1 - (xU last : ℚ)) * δ := by ring
        _ = ((W - 1 - xU last : ℕ) : ℚ) * δ := by rw [hcast]
    rw [hEq]
    by_cases heq : xU last = W - 1
    · simp [heq]
    · have hpos : (1 : ℚ) ≤ ((W - 1 - xU last : ℕ) : ℚ) := by
        exact_mod_cast (show 1 ≤ W - 1 - xU last by omega)
      refine ⟨by positivity, Or.inr (by nlinarith only [hpos, hδPos]), ?_⟩
      have hnz : ((W - 1 - xU last : ℕ) : ℚ) * δ ≠ 0 := by nlinarith only [hpos, hδPos]
      simp [heq, hnz]
  have htFin : 0 ≤ tFin ∧ (tFin = 0 ∨ δ ≤ tFin) ∧
      (tFin = 0 ↔ pIsTileL ∧ pTileL = inst.finalTile) := by
    dsimp only [tFin]
    by_cases h : pIsTileL ∧ pTileL = inst.finalTile
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simp [h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), sub_zero]
      exact ⟨by norm_num, Or.inr hδLe1, ⟨fun h1 ↦ by norm_num at h1, fun hc ↦ absurd hc h⟩⟩
  have hspL := h4FSpec last hlastLt
  have hS1 := nonneg_zero_or_ge_sum hspL.2.2.2.2.2.1 hAttF_spec.1 hspL.2.2.2.2.2.2.1 hAttF_spec.2.1
  have hS2 := nonneg_zero_or_ge_sum hS1.1 h5S0_spec.1 hS1.2.2 h5S0_spec.2.1
  have hS3 := nonneg_zero_or_ge_sum hS2.1 htHash.1 hS2.2.2 htHash.2.1
  have hS4 := nonneg_zero_or_ge_sum hS3.1 htLastU.1 hS3.2.2 htLastU.2.1
  have hS5 := nonneg_zero_or_ge_sum hS4.1 htFin.1 hS4.2.2 htFin.2.1
  have hPosIff : (0 < dotProd tilingAccept (vs6.getD last [])) ↔
      (vs6.getD last []).getD cErrA 0 = 0 := by
    rw [hDot, h6_errA]
    constructor
    · intro hpos
      rcases hS5.2.2 with h0 | hd
      · exact h0
      · linarith
    · intro h0; linarith
  rw [hPosIff, h6_errA, hS5.2.1, hS4.2.1, hS3.2.1, hS2.2.1, hS1.2.1, hAttF_spec.2.2,
    h5S0_spec.2.2, htHash.2.2, htLastU.2.2, htFin.2.2]
  constructor
  · rintro ⟨⟨⟨⟨⟨hL0, hPrev0⟩, ⟨hAttE0, hTopL⟩⟩, hHashL⟩, hUL⟩, hFinL⟩
    refine ⟨fun i hi ↦ ?_, hHashL, hUL, hFinL, hTopL, fun je hje hjeP hjeMax ↦ ?_⟩
    · by_cases hil : i = last
      · subst hil; exact hL0
      · exact hPrev0 i (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) hil)
    · have hpos : 0 < last := by omega
      obtain ⟨j, hjLt, _, hAttJ, hMax, hRm⟩ := hSelE.2 hpos
      have hle := hMax je hje
      rw [hScoreE je hje, hScoreE j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hjeP)] at hle
      have hjP : (w[j]'(by omega)).val = 2 ∧
          (((0 < j ∧ 3 ≤ (w[j - 1]'(by omega)).val) ∧
            (symTile inst.tiles (w[j - 1]'(by omega)).val).top ≠ 0) ∨ xU j = 0) := by
        by_contra hne; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hle; linarith
      have hle1 : j ≤ je := hjeMax j hjLt hjP
      have hle2 : je ≤ j := hRm je hje (by
        rw [hScoreE je hje, hScoreE j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hjeP),
          ite_eq_left_of_eq_true _ _ (eq_true hjP)])
      have hjeq : j = je := by omega
      subst hjeq
      have hAttEq : attE = vs4F.getD j [] := hAttJ
      rw [hAttEq, (h4FSpec j (by omega)).2.2.1] at hAttE0
      intro ⟨h0j, htj, htopj⟩
      simp [h0j, htj, htopj] at hAttE0
  · rintro ⟨hAll0, hHashL, hUL, hFinL, hTopL, ⟨k0, hk0, hk02, hk0x⟩, hEtop⟩
    refine ⟨⟨⟨⟨⟨hAll0 last hlastLt, fun j hj ↦ hAll0 j (by omega)⟩, ⟨?_, hTopL⟩⟩, hHashL⟩, hUL⟩,
      hFinL⟩
    have hpos : 0 < last := by omega
    obtain ⟨j, hjLt, _, hAttJ, hMax, hRm⟩ := hSelE.2 hpos
    have hk0P : (w[k0]'(by omega)).val = 2 ∧
        (((0 < k0 ∧ 3 ≤ (w[k0 - 1]'(by omega)).val) ∧
          (symTile inst.tiles (w[k0 - 1]'(by omega)).val).top ≠ 0) ∨ xU k0 = 0) :=
      ⟨hk02, Or.inr hk0x⟩
    have hle := hMax k0 hk0
    rw [hScoreE k0 hk0, hScoreE j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hk0P)] at hle
    have hjP : (w[j]'(by omega)).val = 2 ∧
        (((0 < j ∧ 3 ≤ (w[j - 1]'(by omega)).val) ∧
          (symTile inst.tiles (w[j - 1]'(by omega)).val).top ≠ 0) ∨ xU j = 0) := by
      by_contra hne; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hle; linarith
    have hjMax : ∀ k (hk : k < last), (w[k]'(by omega)).val = 2 ∧
        (((0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) ∧
          (symTile inst.tiles (w[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0) →
        k ≤ j := fun k hk hkP ↦ hRm k hk (by
          rw [hScoreE k hk, hScoreE j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hkP),
            ite_eq_left_of_eq_true _ _ (eq_true hjP)])
    have hnt := hEtop j hjLt hjP hjMax
    have hAttEq : attE = vs4F.getD j [] := hAttJ
    rw [hAttEq, (h4FSpec j (by omega)).2.2.1]
    have hnot : ¬(decide (0 < j ∧ 3 ≤ (w[j - 1]'(by omega)).val) = true ∧
        (if 0 < j then symTile inst.tiles (w[j - 1]'(by omega)).val
          else ⟨0, 0, 0, 0⟩).top ≠ 0) := by
      rintro ⟨hd, ht⟩
      rw [decide_eq_true_eq] at hd
      simp only [hd.1, ↓reduceIte] at ht
      exact hnt ⟨hd.1, hd.2, ht⟩
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

/-! ### Unified End-to-End Pipeline Specification -/

private theorem tilingToUHAT_eval_eq (strictWalls : Bool) (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (w : List (Fin (inst.tiles.length + 3)))
    (vs₀ vs1 vs2 vs3A vs3B vs3C vs4A vs4B vs4C vs4D vs4E vs4F vs5 vs6 : List (List ℚ))
    (h0 : vs₀ = w.map fun a ↦ (tilingEmb inst).getD a.val (List.replicate uhatDim 0))
    (h1 : vs1 = ((List.replicate inst.n hornerStepLayers).flatten).foldl
      (fun acc L ↦ L.eval acc) vs₀)
    (h2 : vs2 = [cProd, cBadBit, cS0, cS1, cS2].foldl
      (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (shiftToHashLayer.eval vs1))
    (h3A : vs3A = [cS0, cS1, cS3, cS4].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (prevHashAttnLayer.eval vs2))
    (h3B : vs3B = [cS0, cS1, cS2, cS3, cS4].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (prevHashEval1Layer.eval vs3A))
    (h3C : vs3C = [cS1, cS2].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (prevHashEval2Layer.eval vs3B))
    (h4A : vs4A = [cS0, cS2, cS3, cS4, cS5].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (vertMatchAttnLayer.eval vs3C))
    (h4B : vs4B = [cS1, cS2, cS3, cS4, cS5].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (vertBorderEval1Layer.eval vs4A))
    (h4C : vs4C = [cS1, cS2, cS3, cS4, cS5, cS6].foldl
      (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      ((vertBorderEval2Layer strictWalls).eval vs4B))
    (h4D : vs4D = [cS0, cS1, cS2].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      ((vertFinishEtopPrep1Layer strictWalls).eval vs4C))
    (h4E : vs4E = [cS0, cS1].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (etopPrep2Layer.eval vs4D))
    (h4F : vs4F = [cS2].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (etopPrep3Layer.eval vs4E))
    (h5 : vs5 = etopAttnLayer.eval vs4F)
    (h6 : vs6 = finalAggAttnLayer.eval vs5) :
    let hAlph : (tilingToUHAT strictWalls inst).alphSize = inst.tiles.length + 3 :=
      tilingToUHAT_alphSize_of_valid strictWalls inst hvalid.1 hvalid.2
    (tilingToUHAT strictWalls inst).eval (w.map (Fin.cast hAlph.symm)) = vs6 := by
  intro hAlph
  have hT := tilingToUHAT_of_valid strictWalls inst hvalid.1 hvalid.2
  have hinit : (w.map (Fin.cast hAlph.symm)).map
      (fun a ↦ (tilingToUHAT strictWalls inst).emb.getD a.val
        (List.replicate (tilingToUHAT strictWalls inst).embDim 0)) = vs₀ := by
    rw [h0, List.map_map]; apply List.map_congr_left; intro a _
    simp [hT]
  rw [UHAT.eval_eq_foldl, hinit, hT]
  dsimp only
  rw [List.foldl_append, ← h1, foldl_tilingTailLayers]
  dsimp only
  rw [← h2, ← h3A, ← h3B, ← h3C, ← h4A, ← h4B, ← h4C, ← h4D, ← h4E, ← h4F, ← h5, ← h6]

/-- Combinatorial characterization of the end-to-end `tilingToUHAT` pipeline on any non-empty
word `w` over `Fin (inst.tiles.length + 3)`. -/
theorem tilingToUHAT_pipeline_spec (strictWalls : Bool) (inst : ExpTilingInstance)
    (hvalid : 0 < inst.n ∧ inst.finalTile ∈ inst.tiles)
    (w : List (Fin (inst.tiles.length + 3))) (hL : 0 < w.length) :
    let hAlph : (tilingToUHAT strictWalls inst).alphSize = inst.tiles.length + 3 :=
      tilingToUHAT_alphSize_of_valid strictWalls inst hvalid.1 hvalid.2
    let last := w.length - 1
    let pTileL := if 0 < last then symTile inst.tiles (w[last - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
    let pIsTileL : Bool := decide (0 < last ∧ 3 ≤ (w[last - 1]'(by omega)).val)
    ∃ xU : ℕ → ℕ,
      (∀ i, i < w.length → xU i < 2 ^ inst.n) ∧
      (∀ i, i < w.length → 0 < i → inst.n ≤ i - 1 →
        xU i = bitsVal inst.n fun k ↦
          decide ((w.getD (i - 1 - inst.n + k) ⟨0, by omega⟩).val = 1)) ∧
      let AllPos := ∀ i (hi : i < w.length),
        let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
        let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
        ((w[i].val = 2 → 0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) ∧
         (3 ≤ w[i].val → inst.n ≤ i ∧
           (∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2) ∧
           (i = inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2))) ∧
        (w[i].val = 2 →
          ((∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2) → xU i = 0) ∧
          (∀ jp (hjp : jp < i), (w[jp]'(by omega)).val = 2 →
            (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ jp) →
            xU i = (xU jp + 1) % 2 ^ inst.n ∧
            (0 < xU i → pTile.left =
              (if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val
                else ⟨0, 0, 0, 0⟩).right)) ∧
          (xU i = 0 → ¬(pIsTile ∧ pTile.left ≠ 0)) ∧
          (xU i = 2 ^ inst.n - 1 → ¬(pIsTile ∧ pTile.right ≠ 0)) ∧
          (strictWalls = true → xU i + 1 < 2 ^ inst.n → pIsTile ∧ pTile.right ≠ 0) ∧
          ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) →
            ¬(pIsTile ∧ pTile.bottom ≠ 0)) ∧
          (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
            (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
            pTile.bottom =
              (if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
                else ⟨0, 0, 0, 0⟩).top))
      let LastCond :=
        (w[last]'(by omega)).val = 2 ∧
        xU last = 2 ^ inst.n - 1 ∧
        (pIsTileL ∧ pTileL = inst.finalTile) ∧
        ¬(pIsTileL ∧ pTileL.top ≠ 0) ∧
        (∀ je (hje : je < last),
          (w[je]'(by omega)).val = 2 ∧
            (((0 < je ∧ 3 ≤ (w[je - 1]'(by omega)).val) ∧
              (symTile inst.tiles (w[je - 1]'(by omega)).val).top ≠ 0) ∨ xU je = 0) →
          (∀ k (hk : k < last), (w[k]'(by omega)).val = 2 ∧
            (((0 < k ∧ 3 ≤ (w[k - 1]'(by omega)).val) ∧
              (symTile inst.tiles (w[k - 1]'(by omega)).val).top ≠ 0) ∨ xU k = 0) →
            k ≤ je) →
          ¬(0 < je ∧ 3 ≤ (w[je - 1]'(by omega)).val ∧
            (symTile inst.tiles (w[je - 1]'(by omega)).val).top ≠ 0))
      (w.map (Fin.cast hAlph.symm) ∈ (tilingToUHAT strictWalls inst).language →
        AllPos ∧ LastCond) ∧
      ((AllPos ∧ LastCond ∧
        ∃ k0, ∃ hk0 : k0 < last, (w[k0]'(by omega)).val = 2 ∧ xU k0 = 0) →
        w.map (Fin.cast hAlph.symm) ∈ (tilingToUHAT strictWalls inst).language) := by
  intro hAlph last pTileL pIsTileL
  have hAccEq := tilingToUHAT_accept_of_valid strictWalls inst hvalid.1 hvalid.2
  have hPosEq := tilingToUHAT_outputPos_of_valid strictWalls inst hvalid.1 hvalid.2
  obtain ⟨vs₀, h0⟩ : ∃ v,
      v = w.map fun a ↦ (tilingEmb inst).getD a.val (List.replicate uhatDim 0) := ⟨_, rfl⟩
  obtain ⟨vs1, h1⟩ : ∃ v,
      v = ((List.replicate inst.n hornerStepLayers).flatten).foldl
        (fun acc L ↦ L.eval acc) vs₀ := ⟨_, rfl⟩
  obtain ⟨vs2, h2eq⟩ : ∃ v,
      v = [cProd, cBadBit, cS0, cS1, cS2].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (shiftToHashLayer.eval vs1) := ⟨_, rfl⟩
  obtain ⟨h2Len, h2Dim, h2Spec⟩ :
      vs2.length = w.length ∧
      (∀ v ∈ vs2, v.length = uhatDim) ∧
      ∀ i (hi : i < w.length),
        let v := vs2.getD i []
        let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
        let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
        v.getD cIsHash 0 = (if w[i].val = 2 then 1 else 0) ∧
        v.getD cIsTile 0 = (if 3 ≤ w[i].val then 1 else 0) ∧
        v.getD cDelta 0 = (1 / 2 : ℚ) ^ inst.n ∧
        v.getD cTop 0 = (pTile.top : ℚ) ∧
        v.getD cBot 0 = (pTile.bottom : ℚ) ∧
        v.getD cLeft 0 = (pTile.left : ℚ) ∧
        v.getD cRight 0 = (pTile.right : ℚ) ∧
        v.getD cTop01 0 = (if pIsTile ∧ pTile.top ≠ 0 then 1 else 0) ∧
        v.getD cBot01 0 = (if pIsTile ∧ pTile.bottom ≠ 0 then 1 else 0) ∧
        v.getD cLeft01 0 = (if pIsTile ∧ pTile.left ≠ 0 then 1 else 0) ∧
        v.getD cRight01 0 = (if pIsTile ∧ pTile.right ≠ 0 then 1 else 0) ∧
        v.getD cIsFin 0 = (if pIsTile ∧ pTile = inst.finalTile then 1 else 0) ∧
        (∃ x : ℕ, x < 2 ^ inst.n ∧ v.getD cU 0 = (x : ℚ) * (1 / 2 : ℚ) ^ inst.n ∧
          (0 < i → inst.n ≤ i - 1 → x = bitsVal inst.n fun k ↦
            decide ((w.getD (i - 1 - inst.n + k) ⟨0, by omega⟩).val = 1))) ∧
        v.getD cWBase 0 = (v.getD cU 0) ^ 2 ∧
        v.getD cProd 0 = (if w[i].val = 2 then v.getD cU 0 else 0) ∧
        v.getD cBadBit 0 = (if w[i].val = 2 then (v.getD cU 0) ^ 2 else 0) ∧
        v.getD cS0 0 =
          (if w[i].val = 2 ∧ ¬(0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) then 1 else 0) ∧
        v.getD cS1 0 = (if 3 ≤ w[i].val ∧
            ¬(i ≤ inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2) then 1 else 0) ∧
        v.getD cS2 0 = (if inst.n ≤ i ∧ ∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2
            then 1 else 0) := by
    rw [h2eq, h1, h0]; exact tilingToUHAT_stage2_spec inst w
  let xU : ℕ → ℕ := fun i ↦ if hi : i < w.length then
    (h2Spec i hi).2.2.2.2.2.2.2.2.2.2.2.2.1.choose else 0
  have hxU_lt : ∀ i, i < w.length → xU i < 2 ^ inst.n := fun i hi ↦ by
    simp only [xU, hi, ↓reduceDIte]
    exact (h2Spec i hi).2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1
  have hxU_eq : ∀ i (hi : i < w.length),
      (vs2.getD i []).getD cU 0 = (xU i : ℚ) * (1 / 2 : ℚ) ^ inst.n := fun i hi ↦ by
    simp only [xU, hi, ↓reduceDIte]
    exact (h2Spec i hi).2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.1
  have hxU_bits : ∀ i (hi : i < w.length), 0 < i → inst.n ≤ i - 1 →
      xU i = bitsVal inst.n fun k ↦
        decide ((w.getD (i - 1 - inst.n + k) ⟨0, by omega⟩).val = 1) := fun i hi h0 hn ↦ by
    simp only [xU, hi, ↓reduceDIte]
    exact (h2Spec i hi).2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2 h0 hn
  obtain ⟨vs3A, h3Aeq⟩ : ∃ v, v = [cS0, cS1, cS3, cS4].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (prevHashAttnLayer.eval vs2) := ⟨_, rfl⟩
  obtain ⟨vs3B, h3Beq⟩ : ∃ v, v = [cS0, cS1, cS2, cS3, cS4].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (prevHashEval1Layer.eval vs3A) := ⟨_, rfl⟩
  obtain ⟨vs3C, h3Ceq⟩ : ∃ v, v = [cS1, cS2].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (prevHashEval2Layer.eval vs3B) := ⟨_, rfl⟩
  obtain ⟨h3CLen, h3CDim, h3CKeep, h3CSpec⟩ :
      vs3C.length = w.length ∧
      (∀ v ∈ vs3C, v.length = uhatDim) ∧
      (∀ i (_ : i < w.length) c, 2 ≤ c → c ≤ 18 →
        (vs3C.getD i []).getD c 0 = (vs2.getD i []).getD c 0) ∧
      ∀ i (hi : i < w.length),
        let v := vs3C.getD i []
        let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
        let errA := v.getD cErrA 0
        let errC := v.getD cS0 0 - v.getD cS1 0
        let errHoriz := v.getD cS2 0
        (0 ≤ errA ∧ (errA = 0 ∨ (1 / 2 : ℚ) ^ inst.n ≤ errA) ∧
          (errA = 0 ↔
            (w[i].val = 2 → 0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) ∧
            (3 ≤ w[i].val → inst.n ≤ i ∧
              (∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2) ∧
              (i = inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2)))) ∧
        (0 ≤ errC ∧ (errC = 0 ∨ (1 / 2 : ℚ) ^ inst.n ≤ errC)) ∧
        (0 ≤ errHoriz ∧ (errHoriz = 0 ∨ errHoriz = (1 / 2 : ℚ) ^ inst.n)) ∧
        ((∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2) → (errC = 0 ↔ xU i = 0)) ∧
        (∀ jp (hjp : jp < i), (w[jp]'(by omega)).val = 2 →
          (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ jp) →
          (errC = 0 ↔ xU i = (xU jp + 1) % 2 ^ inst.n) ∧
          (errHoriz = 0 ↔ pTile.left =
            (if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val
              else ⟨0, 0, 0, 0⟩).right)) := by
    rw [h3Ceq, h3Beq, h3Aeq]
    exact stage3_spec inst w vs2 h2Len h2Dim xU hxU_lt fun i hi ↦ by
      have hs := h2Spec i hi
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hxU_eq i hi,
        by rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hxU_eq i hi],
        hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have h3CSpecFull : ∀ i (hi : i < w.length),
      let v := vs3C.getD i []
      let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
      let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
      let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
      v.getD cIsHash 0 = (if w[i].val = 2 then 1 else 0) ∧
      v.getD cDelta 0 = δ ∧
      v.getD cTop 0 = (pTile.top : ℚ) ∧
      v.getD cBot 0 = (pTile.bottom : ℚ) ∧
      v.getD cTop01 0 = (if pIsTile ∧ pTile.top ≠ 0 then 1 else 0) ∧
      v.getD cBot01 0 = (if pIsTile ∧ pTile.bottom ≠ 0 then 1 else 0) ∧
      v.getD cLeft01 0 = (if pIsTile ∧ pTile.left ≠ 0 then 1 else 0) ∧
      v.getD cRight01 0 = (if pIsTile ∧ pTile.right ≠ 0 then 1 else 0) ∧
      v.getD cIsFin 0 = (if pIsTile ∧ pTile = inst.finalTile then 1 else 0) ∧
      v.getD cU 0 = (xU i : ℚ) * δ ∧
      v.getD cProd 0 = (if w[i].val = 2 then (xU i : ℚ) * δ else 0) ∧
      v.getD cBadBit 0 = (if w[i].val = 2 then ((xU i : ℚ) * δ) ^ 2 else 0) ∧
      0 ≤ v.getD cErrA 0 ∧ (v.getD cErrA 0 = 0 ∨ δ ≤ v.getD cErrA 0) ∧
      0 ≤ v.getD cS0 0 - v.getD cS1 0 ∧
      (v.getD cS0 0 - v.getD cS1 0 = 0 ∨ δ ≤ v.getD cS0 0 - v.getD cS1 0) ∧
      0 ≤ v.getD cS2 0 ∧ (v.getD cS2 0 = 0 ∨ v.getD cS2 0 = δ) := fun i hi ↦ by
    obtain ⟨hHash, _, hDelta, hTop, hBot, _, _, hTop01, hBot01, hLeft01, hRight01,
      hIsFin, _, _, hProd, hBadBit, _, _, _⟩ := h2Spec i hi
    have h3 := h3CSpec i hi
    refine ⟨(h3CKeep i hi cIsHash (by decide) (by decide)).trans hHash,
      (h3CKeep i hi cDelta (by decide) (by decide)).trans hDelta,
      (h3CKeep i hi cTop (by decide) (by decide)).trans hTop,
      (h3CKeep i hi cBot (by decide) (by decide)).trans hBot,
      (h3CKeep i hi cTop01 (by decide) (by decide)).trans hTop01,
      (h3CKeep i hi cBot01 (by decide) (by decide)).trans hBot01,
      (h3CKeep i hi cLeft01 (by decide) (by decide)).trans hLeft01,
      (h3CKeep i hi cRight01 (by decide) (by decide)).trans hRight01,
      (h3CKeep i hi cIsFin (by decide) (by decide)).trans hIsFin,
      (h3CKeep i hi cU (by decide) (by decide)).trans (hxU_eq i hi),
      (h3CKeep i hi cProd (by decide) (by decide)).trans (by rw [hProd, hxU_eq i hi]),
      (h3CKeep i hi cBadBit (by decide) (by decide)).trans (by rw [hBadBit, hxU_eq i hi]),
      h3.1.1, h3.1.2.1, h3.2.1.1, h3.2.1.2, h3.2.2.1.1, h3.2.2.1.2⟩
  obtain ⟨vs4A, h4Aeq⟩ : ∃ v, v = [cS0, cS2, cS3, cS4, cS5].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (vertMatchAttnLayer.eval vs3C) := ⟨_, rfl⟩
  obtain ⟨vs4B, h4Beq⟩ : ∃ v, v = [cS1, cS2, cS3, cS4, cS5].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (vertBorderEval1Layer.eval vs4A) := ⟨_, rfl⟩
  obtain ⟨vs4C, h4Ceq⟩ : ∃ v, v = [cS1, cS2, cS3, cS4, cS5, cS6].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
    ((vertBorderEval2Layer strictWalls).eval vs4B) := ⟨_, rfl⟩
  obtain ⟨h4CLen, h4CDim, h4CKeep, h4CErrA, h4CSpec⟩ :
      vs4C.length = w.length ∧
      (∀ v ∈ vs4C, v.length = uhatDim) ∧
      (∀ i (_ : i < w.length) c, 2 ≤ c → c ≤ 18 →
        (vs4C.getD i []).getD c 0 = (vs3C.getD i []).getD c 0) ∧
      (∀ i (_ : i < w.length),
        (vs4C.getD i []).getD cErrA 0 = (vs3C.getD i []).getD cErrA 0) ∧
      ∀ i (hi : i < w.length),
        let v := vs4C.getD i []
        let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
        let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
        let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
        let errC := (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0
        let errH := (vs3C.getD i []).getD cS2 0
        let botD : ℚ := if pIsTile ∧ pTile.bottom ≠ 0 then δ else 0
        let nRightD : ℚ := if pIsTile ∧ pTile.right ≠ 0 then 0 else δ
        ∃ (diffCol : ℚ) (tNat : ℕ),
          0 ≤ diffCol ∧ (diffCol = 0 ∨ δ ≤ diffCol) ∧
          ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) → δ ≤ diffCol) ∧
          (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
            (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
            diffCol = 0 ∧ tNat =
              (if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
                else ⟨0, 0, 0, 0⟩).top) ∧
          v.getD cErrHash 0 =
            errC + min errH ((xU i : ℚ) * δ) + botD + (if strictWalls = true then nRightD else 0) ∧
          v.getD cS0 0 = diffCol ∧
          v.getD cS1 0 = (if pTile.bottom = tNat then 0 else δ) ∧
          v.getD cS2 0 = max 0 (botD - diffCol) ∧
          v.getD cS3 0 = (if xU i = 0 ∧ pIsTile ∧ pTile.left ≠ 0 then δ else 0) ∧
          v.getD cS4 0 = (if xU i = 2 ^ inst.n - 1 ∧ pIsTile ∧ pTile.right ≠ 0 then δ else 0) ∧
          v.getD cS5 0 = (if xU i = 2 ^ inst.n - 1 then nRightD else 0) ∧
          v.getD cS6 0 = (if xU i = 0 then δ else 0) := by
    rw [h4Ceq, h4Beq, h4Aeq]
    exact stage4ABC_spec strictWalls inst w vs3C h3CLen h3CDim xU hxU_lt h3CSpecFull
  obtain ⟨vs4D, h4Deq⟩ : ∃ v, v = [cS0, cS1, cS2].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
    ((vertFinishEtopPrep1Layer strictWalls).eval vs4C) := ⟨_, rfl⟩
  obtain ⟨vs4E, h4Eeq⟩ : ∃ v, v = [cS0, cS1].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (etopPrep2Layer.eval vs4D) := ⟨_, rfl⟩
  obtain ⟨vs4F, h4Feq⟩ : ∃ v, v = [cS2].foldl
    (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (etopPrep3Layer.eval vs4E) := ⟨_, rfl⟩
  obtain ⟨h4FLen, h4FDim, h4FKeep, h4FSpec⟩ :
      vs4F.length = w.length ∧
      (∀ v ∈ vs4F, v.length = uhatDim) ∧
      (∀ i (_ : i < w.length) c, 2 ≤ c → c ≤ 18 →
        (vs4F.getD i []).getD c 0 = (vs4C.getD i []).getD c 0) ∧
      ∀ i (hi : i < w.length),
        let v := vs4F.getD i []
        let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
        let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
        let errAny := v.getD cErrA 0
        0 ≤ errAny ∧ (errAny = 0 ∨ (1 / 2 : ℚ) ^ inst.n ≤ errAny) ∧
        (v.getD cS1 0 + v.getD cS2 0 =
          if w[i].val = 2 ∧ ((pIsTile ∧ pTile.top ≠ 0) ∨ xU i = 0)
            then (1 / 2 : ℚ) ^ inst.n else 0) ∧
        (errAny = 0 ↔
          (vs3C.getD i []).getD cErrA 0 = 0 ∧
          (w[i].val = 2 →
            (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0 = 0 ∧
            (0 < xU i → (vs3C.getD i []).getD cS2 0 = 0) ∧
            (xU i = 0 → ¬(pIsTile ∧ pTile.left ≠ 0)) ∧
            (xU i = 2 ^ inst.n - 1 → ¬(pIsTile ∧ pTile.right ≠ 0)) ∧
            (strictWalls = true → xU i + 1 < 2 ^ inst.n → pIsTile ∧ pTile.right ≠ 0) ∧
            ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) →
              ¬(pIsTile ∧ pTile.bottom ≠ 0)) ∧
            (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
              (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
              pTile.bottom =
                (if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
                  else ⟨0, 0, 0, 0⟩).top))) := by
    rw [h4Feq, h4Eeq, h4Deq]
    exact stage4DEF_spec strictWalls inst w vs3C vs4C h4CLen h4CDim xU hxU_lt fun i hi ↦ by
      have h3 := h3CSpecFull i hi
      refine ⟨(h4CKeep i hi cIsHash (by decide) (by decide)).trans h3.1,
        (h4CKeep i hi cDelta (by decide) (by decide)).trans h3.2.1,
        (h4CKeep i hi cTop01 (by decide) (by decide)).trans h3.2.2.2.2.1,
        h4CErrA i hi, h3.2.2.2.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        h4CSpec i hi⟩
  have h56 := stage56_spec inst w hL vs4F h4FLen h4FDim xU hxU_lt fun i hi ↦ by
    have h3 := h3CSpecFull i hi
    have h4 := h4FSpec i hi
    have hK := fun c hc1 hc2 ↦ (h4FKeep i hi c hc1 hc2).trans (h4CKeep i hi c hc1 hc2)
    exact ⟨(hK cIsHash (by decide) (by decide)).trans h3.1,
      (hK cDelta (by decide) (by decide)).trans h3.2.1,
      (hK cTop01 (by decide) (by decide)).trans h3.2.2.2.2.1,
      (hK cIsFin (by decide) (by decide)).trans h3.2.2.2.2.2.2.2.2.1,
      (hK cU (by decide) (by decide)).trans h3.2.2.2.2.2.2.2.2.2.1,
      h4.1, h4.2.1, h4.2.2.1⟩
  have hErrAny_iff : ∀ i (hi : i < w.length),
      (vs4F.getD i []).getD cErrA 0 = 0 ↔
        let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
        let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
        ((w[i].val = 2 → 0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) ∧
         (3 ≤ w[i].val → inst.n ≤ i ∧
           (∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2) ∧
           (i = inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2))) ∧
        (w[i].val = 2 →
          ((∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2) → xU i = 0) ∧
          (∀ jp (hjp : jp < i), (w[jp]'(by omega)).val = 2 →
            (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ jp) →
            xU i = (xU jp + 1) % 2 ^ inst.n ∧
            (0 < xU i → pTile.left =
              (if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val
                else ⟨0, 0, 0, 0⟩).right)) ∧
          (xU i = 0 → ¬(pIsTile ∧ pTile.left ≠ 0)) ∧
          (xU i = 2 ^ inst.n - 1 → ¬(pIsTile ∧ pTile.right ≠ 0)) ∧
          (strictWalls = true → xU i + 1 < 2 ^ inst.n → pIsTile ∧ pTile.right ≠ 0) ∧
          ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) →
            ¬(pIsTile ∧ pTile.bottom ≠ 0)) ∧
          (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
            (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
            pTile.bottom =
              (if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
                else ⟨0, 0, 0, 0⟩).top)) := fun i hi ↦ by
    have h4 := (h4FSpec i hi).2.2.2
    have h3 := h3CSpec i hi
    rw [h4, h3.1.2.2]
    refine and_congr Iff.rfl (forall_congr' fun _ ↦ ?_)
    constructor
    · rintro ⟨hC0, hH0, hEl, hEr, hSt, hEb, hMd⟩
      refine ⟨fun hno ↦ (h3.2.2.2.1 hno).mp hC0, fun jp hjp hjp2 hjpMax ↦ ?_,
        hEl, hEr, hSt, hEb, hMd⟩
      have hpair := h3.2.2.2.2 jp hjp hjp2 hjpMax
      exact ⟨hpair.1.mp hC0, fun hxpos ↦ hpair.2.mp (hH0 hxpos)⟩
    · rintro ⟨hNo, hPrev, hEl, hEr, hSt, hEb, hMd⟩
      refine ⟨?_, fun hxpos ↦ ?_, hEl, hEr, hSt, hEb, hMd⟩
      · by_cases hno : ∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2
        · exact (h3.2.2.2.1 hno).mpr (hNo hno)
        · push Not at hno
          obtain ⟨j0, hj0, hj02⟩ := hno
          let s := (Finset.range i).filter fun k ↦ (w.getD k ⟨0, by omega⟩).val = 2
          have hsne : s.Nonempty := ⟨j0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj0, by rw [getD_eq_getElem _ _ (by omega)]; exact hj02⟩⟩
          have hm := Finset.mem_filter.mp (Finset.max'_mem s hsne)
          have hmlt := Finset.mem_range.mp hm.1
          have hm2 : (w[s.max' hsne]'(by omega)).val = 2 := by
            have := hm.2; rwa [getD_eq_getElem _ _ (by omega)] at this
          have hmax : ∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ s.max' hsne :=
            fun k hk hk2 ↦ Finset.le_max' s k (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem _ _ (by omega)]; exact hk2⟩)
          exact (h3.2.2.2.2 (s.max' hsne) hmlt hm2 hmax).1.mpr (hPrev _ hmlt hm2 hmax).1
      · by_cases hno : ∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2
        · have := hNo hno; omega
        · push Not at hno
          obtain ⟨j0, hj0, hj02⟩ := hno
          let s := (Finset.range i).filter fun k ↦ (w.getD k ⟨0, by omega⟩).val = 2
          have hsne : s.Nonempty := ⟨j0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj0, by rw [getD_eq_getElem _ _ (by omega)]; exact hj02⟩⟩
          have hm := Finset.mem_filter.mp (Finset.max'_mem s hsne)
          have hmlt := Finset.mem_range.mp hm.1
          have hm2 : (w[s.max' hsne]'(by omega)).val = 2 := by
            have := hm.2; rwa [getD_eq_getElem _ _ (by omega)] at this
          have hmax : ∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ s.max' hsne :=
            fun k hk hk2 ↦ Finset.le_max' s k (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem _ _ (by omega)]; exact hk2⟩)
          exact (h3.2.2.2.2 (s.max' hsne) hmlt hm2 hmax).2.mpr ((hPrev _ hmlt hm2 hmax).2 hxpos)
  have hEval : (tilingToUHAT strictWalls inst).eval (w.map (Fin.cast hAlph.symm)) =
      finalAggAttnLayer.eval (etopAttnLayer.eval vs4F) :=
    tilingToUHAT_eval_eq strictWalls inst hvalid w
      vs₀ vs1 vs2 vs3A vs3B vs3C vs4A vs4B vs4C vs4D vs4E vs4F
      (etopAttnLayer.eval vs4F) (finalAggAttnLayer.eval (etopAttnLayer.eval vs4F))
      h0 h1 h2eq h3Aeq h3Beq h3Ceq h4Aeq h4Beq h4Ceq h4Deq h4Eeq h4Feq rfl rfl
  have hLangIff : (w.map (Fin.cast hAlph.symm) ∈ (tilingToUHAT strictWalls inst).language) ↔
      0 < dotProd tilingAccept ((finalAggAttnLayer.eval (etopAttnLayer.eval vs4F)).getD last []) :=
    by
      constructor
      · rintro ⟨hLm, hdot⟩
        rw [hAccEq, hEval] at hdot
        have hidx : ((tilingToUHAT strictWalls inst).outputPos.index
            (w.map (Fin.cast hAlph.symm)).length hLm).val = last := by
          simp [hPosEq, last]
        rwa [hidx] at hdot
      · intro hdot
        refine ⟨by simp [hL], ?_⟩
        rw [hAccEq, hEval]
        have hidx : ((tilingToUHAT strictWalls inst).outputPos.index
            (w.map (Fin.cast hAlph.symm)).length (by simp [hL])).val = last := by
          simp [hPosEq, last]
        rwa [hidx]
  refine ⟨xU, hxU_lt, hxU_bits, ?_, ?_⟩
  · intro hmem
    obtain ⟨hAll0, hRest⟩ := h56.1 (hLangIff.mp hmem)
    exact ⟨fun i hi ↦ (hErrAny_iff i hi).mp (hAll0 i hi), hRest⟩
  · rintro ⟨hAll, ⟨hHashL, hUL, hFinL, hTopL, hEtop⟩, hEx⟩
    exact hLangIff.mpr (h56.2 ⟨fun i hi ↦ (hErrAny_iff i hi).mpr (hAll i hi),
      hHashL, hUL, hFinL, hTopL, hEx, hEtop⟩)

end Papers.arxiv_2510_19315
