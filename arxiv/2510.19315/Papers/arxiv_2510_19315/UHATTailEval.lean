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

public import Papers.arxiv_2510_19315.BRASPBlockEval
public import Papers.arxiv_2510_19315.UHATStageEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stages 3–4C Evaluation Invariants for the Constant-Width UHAT Tiling Reduction

This module provides generic strict-future rightmost attention selection lemmas and exact
evaluation specifications for Stages 3A–3C (`stage3_spec`) and Stages 4A–4C (`stage4ABC_spec`)
of `tilingToUHAT`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Generic Strict-Future Rightmost Attention Helper -/

/-- Exact characterization of strict-future rightmost attention selection. -/
theorem selectIndex_strictFuture_rightmost_spec (L : UHALayer)
    (hmask : L.mask = .strictFuture) (htb : L.tieBreak = .rightmost)
    (vs : List (List ℚ)) (i : ℕ) (hi : i < vs.length) :
    (i = 0 → L.selectIndex vs i = none ∧ L.attnVec vs i = List.replicate L.inDim 0) ∧
    (0 < i → ∃ j < i,
      L.selectIndex vs i = some j ∧
      L.attnVec vs i = vs.getD j [] ∧
      (∀ k < i,
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD k (List.replicate L.inDim 0)) ≤
          L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD j (List.replicate L.inDim 0))) ∧
      (∀ k < i,
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD k (List.replicate L.inDim 0)) =
          L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD j (List.replicate L.inDim 0)) →
        k ≤ j)) := by
  constructor
  · intro hi0
    have hnone : L.selectIndex vs i = none := by
      rw [L.selectIndex_eq_none_iff]
      intro j _
      simp [hmask, hi0]
    exact ⟨hnone, L.attnVec_of_selectIndex_none hnone⟩
  · intro hiPos
    cases hsel : L.selectIndex vs i with
    | none =>
      have hno := (L.selectIndex_eq_none_iff vs i).mp hsel 0 (by omega)
      simp [hmask, hiPos] at hno
    | some j =>
      obtain ⟨hjLen, hjMask, hmax, _, hrm⟩ := (L.selectIndex_eq_some_iff vs i j).mp hsel
      simp only [hmask, Mask.holds_strictFuture, decide_eq_true_eq] at hjMask
      refine ⟨j, hjMask, rfl, ?_, ?_, ?_⟩
      · rw [L.attnVec_of_selectIndex_some hsel, getD_eq_getElem vs _ hjLen,
          getD_eq_getElem vs _ hjLen]
      · intro k hk
        exact hmax k (by omega) (by simp [hmask, hk])
      · intro k hk heq
        exact hrm htb k (by omega) (by simp [hmask, hk]) heq

/-- Sum closure of nonnegative rationals that are either `0` or at least `δ`. -/
theorem nonneg_zero_or_ge_sum {δ a b : ℚ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a = 0 ∨ δ ≤ a) (hb : b = 0 ∨ δ ≤ b) :
    0 ≤ a + b ∧ (a + b = 0 ↔ a = 0 ∧ b = 0) ∧ (a + b = 0 ∨ δ ≤ a + b) := by
  refine ⟨by linarith, ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩, ?_⟩
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · left; linarith
    · right; linarith
  · right; linarith

/-! ### Layer-Specific Evaluation Wrappers for Stages 3–4 -/

/-- Sequence length and width-28 preservation for a `mkLayer28` followed by a chain of ReLUs. -/
theorem relu_mkLayer_len_dim (q k : AffineMap)
    (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (ks : List ℕ) (vs : List (List ℚ)) :
    (ks.foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      ((mkLayer28 q k ov).eval vs)).length = vs.length ∧
    ∀ v ∈ ks.foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      ((mkLayer28 q k ov).eval vs), v.length = uhatDim :=
  let h := relu_chain_len uhatDim ks _ (length_vec_eval_mkLayer28 q k ov vs)
  ⟨h.1.trans (UHALayer.length_eval _ _), h.2⟩

private theorem getD_prevHashAttn (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS0, cS1, cS3, cS4].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (prevHashAttnLayer.eval vs)).getD i []).getD c 0 =
    let x := vs.getD i (List.replicate uhatDim 0) ++ prevHashAttnLayer.attnVec vs i
    let raw := match (fun c ↦
        if c = cErrA then some ([(cS0, 1), (cS1, 1)], 0)
        else if c = cS0 then some ([(cIsTile, 1), (cS2, -1)], 0)
        else if c = cS1 then some ([(cDelta, 1), (att cIsHash, -1)], 0)
        else if c = cS2 then some ([(att cProd, 1), (att cIsHash, -1), (cDelta, 1), (cU, -1)], 1)
        else if c = cS3 then some ([(cLeft, 1), (att cRight, -1)], 0)
        else if c = cS4 then some ([(att cRight, 1), (cLeft, -1)], 0)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * x.getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS0, cS1, cS3, cS4] then max 0 raw else raw :=
  getD_relu_mkLayer28 _ _ _ _ vs hvs i hi c hc
    (by apply ov_bounds_of_all _ (2 * uhatDim) _ c hc; decide)

private theorem getD_prevHashEval1 (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS0, cS1, cS2, cS3, cS4].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (prevHashEval1Layer.eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cErrA then some ([(cErrA, 1), (cS0, 1)], 0)
        else if c = cS0 then some ([(cS2, 1), (cS1, -1)], 0)
        else if c = cS1 then some ([(cS1, 1), (cS2, -1)], 0)
        else if c = cS2 then some ([(cS2, 1), (cS1, -1)], -1)
        else if c = cS3 then some ([(cS1, 1), (cS2, -1)], 1)
        else if c = cS4 then some ([(cS3, -1), (cS4, -1)], 1)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS0, cS1, cS2, cS3, cS4] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by apply ov_bounds_of_all _ uhatDim _ c hc; decide)

private theorem getD_prevHashEval2 (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS1, cS2].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (prevHashEval2Layer.eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cS0 then some ([(cS0, 1), (cS1, 1)], 0)
        else if c = cS1 then some ([(cS0, 1), (cS1, 1), (cS2, -1), (cS3, -1)], 0)
        else if c = cS2 then some ([(cDelta, 1), (cS4, -1)], 0)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS1, cS2] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by apply ov_bounds_of_all _ uhatDim _ c hc; decide)

private theorem getD_vertMatchAttn (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS0, cS2, cS3, cS4, cS5].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (vertMatchAttnLayer.eval vs)).getD i []).getD c 0 =
    let x := vs.getD i (List.replicate uhatDim 0) ++ vertMatchAttnLayer.attnVec vs i
    let raw := match (fun c ↦
        if c = cErrHash then some ([(cS0, 1), (cS1, -1), (cS2, 1)], 0)
        else if c = cS0 then some ([(cS2, 1), (cU, -1)], 0)
        else if c = cS1 then some ([(att cIsHash, -1)], 1)
        else if c = cS2 then some ([(cU, 1), (att cU, -1)], 0)
        else if c = cS3 then some ([(att cU, 1), (cU, -1)], 0)
        else if c = cS4 then some ([(cBot, 1), (att cTop, -1)], 0)
        else if c = cS5 then some ([(att cTop, 1), (cBot, -1)], 0)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * x.getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS0, cS2, cS3, cS4, cS5] then max 0 raw else raw :=
  getD_relu_mkLayer28 _ _ _ _ vs hvs i hi c hc
    (by apply ov_bounds_of_all _ (2 * uhatDim) _ c hc; decide)

private theorem getD_vertBorderEval1 (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS1, cS2, cS3, cS4, cS5].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      (vertBorderEval1Layer.eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cErrHash then some ([(cErrHash, 1), (cS0, -1)], 0)
        else if c = cS0 then some ([(cS1, 1), (cS2, 1), (cS3, 1)], 0)
        else if c = cS1 then some ([(cS4, -1), (cS5, -1)], 1)
        else if c = cS2 then some ([(cDelta, 1), (cBot01, 1)], -1)
        else if c = cS3 then some ([(cDelta, 1), (cLeft01, 1)], -1)
        else if c = cS4 then some ([(cDelta, 1), (cRight01, 1)], -1)
        else if c = cS5 then some ([(cDelta, 1), (cRight01, -1)], 0)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS1, cS2, cS3, cS4, cS5] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by apply ov_bounds_of_all _ uhatDim _ c hc; decide)

private theorem getD_vertBorderEval2 (strictWalls : Bool) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length = uhatDim) (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim) :
    (([cS1, cS2, cS3, cS4, cS5, cS6].foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      ((vertBorderEval2Layer strictWalls).eval vs)).getD i []).getD c 0 =
    let raw := match (fun c ↦
        if c = cErrHash then
          some (if strictWalls then [(cErrHash, 1), (cS2, 1), (cS5, 1)]
                else [(cErrHash, 1), (cS2, 1)], 0)
        else if c = cS1 then some ([(cDelta, 1), (cS1, -1)], 0)
        else if c = cS2 then some ([(cS2, 1), (cS0, -1)], 0)
        else if c = cS3 then some ([(cS3, 1), (cU, -1)], 0)
        else if c = cS4 then some ([(cS4, 1), (cDelta, 1), (cU, 1)], -1)
        else if c = cS5 then some ([(cS5, 1), (cDelta, 1), (cU, 1)], -1)
        else if c = cS6 then some ([(cDelta, 1), (cU, -1)], 0)
        else none) c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    if c ∈ [cS1, cS2, cS3, cS4, cS5, cS6] then max 0 raw else raw :=
  getD_relu_mkShiftSelf _ _ vs hvs i hi c hc (by
    cases strictWalls <;> (apply ov_bounds_of_all _ uhatDim _ c hc; decide))

/-! ### Stage 3 Evaluation (`vs2 → vs3C`) -/

/-- Exact evaluation of Stages 3A–3C (`prevHashAttnLayer`, `prevHashEval1Layer`,
`prevHashEval2Layer` and their ReLU chains). -/
theorem stage3_spec (inst : ExpTilingInstance)
    (w : List (Fin (inst.tiles.length + 3))) (vs2 : List (List ℚ))
    (h2Len : vs2.length = w.length) (h2Dim : ∀ v ∈ vs2, v.length = uhatDim)
    (xU : ℕ → ℕ)
    (hxU_lt : ∀ i, i < w.length → xU i < 2 ^ inst.n)
    (h2Spec : ∀ i (hi : i < w.length),
      let v := vs2.getD i []
      let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
      let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
      v.getD cIsHash 0 = (if w[i].val = 2 then 1 else 0) ∧
      v.getD cIsTile 0 = (if 3 ≤ w[i].val then 1 else 0) ∧
      v.getD cDelta 0 = δ ∧
      v.getD cLeft 0 = (pTile.left : ℚ) ∧
      v.getD cRight 0 = (pTile.right : ℚ) ∧
      v.getD cU 0 = (xU i : ℚ) * δ ∧
      v.getD cProd 0 = (if w[i].val = 2 then (xU i : ℚ) * δ else 0) ∧
      v.getD cS0 0 =
        (if w[i].val = 2 ∧ ¬(0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) then 1 else 0) ∧
      v.getD cS1 0 = (if 3 ≤ w[i].val ∧
        ¬(i ≤ inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2) then 1 else 0) ∧
      v.getD cS2 0 = (if inst.n ≤ i ∧ ∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2
        then 1 else 0)) :
    let vs3A := [cS0, cS1, cS3, cS4].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (prevHashAttnLayer.eval vs2)
    let vs3B := [cS0, cS1, cS2, cS3, cS4].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (prevHashEval1Layer.eval vs3A)
    let vs3C := [cS1, cS2].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (prevHashEval2Layer.eval vs3B)
    let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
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
      (0 ≤ errA ∧ (errA = 0 ∨ δ ≤ errA) ∧
        (errA = 0 ↔
          (w[i].val = 2 → 0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) ∧
          (3 ≤ w[i].val → inst.n ≤ i ∧
            (∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2) ∧
            (i = inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2)))) ∧
      (0 ≤ errC ∧ (errC = 0 ∨ δ ≤ errC)) ∧
      (0 ≤ errHoriz ∧ (errHoriz = 0 ∨ errHoriz = δ)) ∧
      ((∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2) → (errC = 0 ↔ xU i = 0)) ∧
      (∀ jp (hjp : jp < i), (w[jp]'(by omega)).val = 2 →
        (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ jp) →
        (errC = 0 ↔ xU i = (xU jp + 1) % 2 ^ inst.n) ∧
        (errHoriz = 0 ↔ pTile.left =
          (if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩).right))
    := by
  intro vs3A vs3B vs3C δ
  let n := inst.n
  let W := 2 ^ n
  have hδPos : 0 < δ := by positivity
  have hδLe1 : δ ≤ 1 := by
    have h1 : (1 / 2 : ℚ) ^ n ≤ (1 / 2 : ℚ) ^ 0 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.zero_le n)
    simpa [δ] using h1
  have hWδ : (W : ℚ) * δ = 1 := by
    dsimp only [W, δ]; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have h3ALen : vs3A.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs2).1.trans h2Len
  have h3ADim : ∀ v ∈ vs3A, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs2).2
  have h3BLen : vs3B.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs3A).1.trans h3ALen
  have h3BDim : ∀ v ∈ vs3B, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs3A).2
  have h3CLen : vs3C.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs3B).1.trans h3BLen
  have h3CDim : ∀ v ∈ vs3C, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs3B).2
  -- Preservation of coordinates `2..18`.
  have hKeep : ∀ i (hi : i < w.length) c, 2 ≤ c → c ≤ 18 →
      (vs3C.getD i []).getD c 0 = (vs2.getD i []).getD c 0 := by
    intro i hi c hc1 hc2
    have hc28 : c < uhatDim := by change c < 28; omega
    have hA : (vs3A.getD i []).getD c 0 = (vs2.getD i []).getD c 0 := by
      rw [getD_prevHashAttn vs2 h2Dim i (by omega) c hc28]
      have hn : c ∉ [cS0, cS1, cS3, cS4] := by change c ∉ [21, 22, 24, 25]; simp; omega
      simp only [hn, ↓reduceIte,
        show c ≠ cErrA by change c ≠ 19; omega, show c ≠ cS0 by change c ≠ 21; omega,
        show c ≠ cS1 by change c ≠ 22; omega, show c ≠ cS2 by change c ≠ 23; omega,
        show c ≠ cS3 by change c ≠ 24; omega, show c ≠ cS4 by change c ≠ 25; omega]
    have hB : (vs3B.getD i []).getD c 0 = (vs3A.getD i []).getD c 0 := by
      rw [getD_prevHashEval1 vs3A h3ADim i (by omega) c hc28]
      have hn : c ∉ [cS0, cS1, cS2, cS3, cS4] := by change c ∉ [21, 22, 23, 24, 25]; simp; omega
      simp only [hn, ↓reduceIte,
        show c ≠ cErrA by change c ≠ 19; omega, show c ≠ cS0 by change c ≠ 21; omega,
        show c ≠ cS1 by change c ≠ 22; omega, show c ≠ cS2 by change c ≠ 23; omega,
        show c ≠ cS3 by change c ≠ 24; omega, show c ≠ cS4 by change c ≠ 25; omega]
    have hC : (vs3C.getD i []).getD c 0 = (vs3B.getD i []).getD c 0 := by
      rw [getD_prevHashEval2 vs3B h3BDim i (by omega) c hc28]
      have hn : c ∉ [cS1, cS2] := by change c ∉ [22, 23]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cS0 by change c ≠ 21; omega,
        show c ≠ cS1 by change c ≠ 22; omega, show c ≠ cS2 by change c ≠ 23; omega]
    rw [hC, hB, hA]
  refine ⟨h3CLen, h3CDim, hKeep, fun i hi ↦ ?_⟩
  have hi2 : i < vs2.length := by omega
  have hi3A : i < vs3A.length := by omega
  have hi3B : i < vs3B.length := by omega
  obtain ⟨hHashI, hTileI, hDeltaI, hLeftI, _, hUI, _, hS0I, hS1I, hS2I⟩ := h2Spec i hi
  change (vs2.getD i []).getD cDelta 0 = δ at hDeltaI
  change (vs2.getD i []).getD cU 0 = (xU i : ℚ) * δ at hUI
  -- Attention vector of `prevHashAttnLayer` at position `i`.
  let attV := prevHashAttnLayer.attnVec vs2 i
  have hSel := selectIndex_strictFuture_rightmost_spec prevHashAttnLayer rfl rfl vs2 i hi2
  have hScore : ∀ k (hk : k < i),
      prevHashAttnLayer.score (vs2.getD i (List.replicate prevHashAttnLayer.inDim 0))
        (vs2.getD k (List.replicate prevHashAttnLayer.inDim 0)) =
      if (w[k]'(by omega)).val = 2 then 1 else 0 := by
    intro k hk
    have hu : (vs2.getD i (List.replicate prevHashAttnLayer.inDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ hi2]; exact h2Dim _ (List.getElem_mem hi2)
    have hv : (vs2.getD k (List.replicate prevHashAttnLayer.inDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ (by omega)]; exact h2Dim _ (List.getElem_mem (by omega))
    rw [score_prevHashAttnLayer hu hv, getD_eq_getElem vs2 _ (by omega),
      ← getD_eq_getElem vs2 [] (by omega)]
    exact (h2Spec k (by omega)).1
  have hAttProps :
      (attV.getD cIsHash 0 = 0 ∨ attV.getD cIsHash 0 = 1) ∧
      (∃ rNat : ℕ, attV.getD cRight 0 = (rNat : ℚ)) ∧
      ((∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2) →
        attV.getD cIsHash 0 = 0 ∧ attV.getD cProd 0 = 0) ∧
      (∀ jp (hjp : jp < i), (w[jp]'(by omega)).val = 2 →
        (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ jp) →
        attV.getD cIsHash 0 = 1 ∧ attV.getD cProd 0 = (xU jp : ℚ) * δ ∧
        attV.getD cRight 0 =
          ((if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val
            else ⟨0, 0, 0, 0⟩).right : ℚ)) := by
    by_cases hi0 : i = 0
    · have hAtt0 : attV = List.replicate uhatDim 0 := (hSel.1 hi0).2
      refine ⟨Or.inl (by rw [hAtt0]; decide),
        ⟨0, by rw [hAtt0]; decide⟩,
        fun _ ↦ ⟨by rw [hAtt0]; decide, by rw [hAtt0]; decide⟩,
        fun jp hjp _ _ ↦ by omega⟩
    · obtain ⟨j, hjLt, _, hAttJ, hMax, hRm⟩ := hSel.2 (Nat.pos_of_ne_zero hi0)
      have hjW : j < w.length := by omega
      have hspJ := h2Spec j hjW
      have hAttEq : attV = vs2.getD j [] := hAttJ
      refine ⟨by rw [hAttEq, hspJ.1]; split_ifs <;> simp,
        ⟨(if 0 < j then symTile inst.tiles (w[j - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩).right,
          by rw [hAttEq]; exact hspJ.2.2.2.2.1⟩, ?_, ?_⟩
      · intro hno
        have hne : (w[j]'hjW).val ≠ 2 := hno j hjLt
        rw [hAttEq, hspJ.1, hspJ.2.2.2.2.2.2.1]
        simp [hne]
      · intro jp hjp hjp2 hjpMax
        have hj2 : (w[j]'hjW).val = 2 := by
          have hle := hMax jp hjp
          rw [hScore jp hjp, hScore j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hjp2)] at hle
          by_contra hne
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hle
          linarith
        have hle1 : j ≤ jp := hjpMax j hjLt hj2
        have hle2 : jp ≤ j := hRm jp hjp (by rw [hScore jp hjp, hScore j hjLt]; simp [hjp2, hj2])
        have hjeq : j = jp := by omega
        subst hjeq
        refine ⟨by rw [hAttEq, hspJ.1]; simp [hjp2],
          by rw [hAttEq, hspJ.2.2.2.2.2.2.1]; simp only [hjp2, ↓reduceIte]; rfl,
          by rw [hAttEq]; exact hspJ.2.2.2.2.1⟩
  obtain ⟨hAttHash01, ⟨rNat, hrNat⟩, hAttNone, hAttSome⟩ := hAttProps
  -- Evaluate Stage 3A coordinates.
  have h3A_errA : (vs3A.getD i []).getD cErrA 0 =
      (vs2.getD i []).getD cS0 0 + (vs2.getD i []).getD cS1 0 := by
    rw [getD_prevHashAttn vs2 h2Dim i hi2 cErrA (by decide)]
    simp only [show cErrA ∉ [cS0, cS1, cS3, cS4] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [getD_self_of_concat h2Dim hi2 _ (by decide), getD_self_of_concat h2Dim hi2 _ (by decide)]
  have h3A_S0 : (vs3A.getD i []).getD cS0 0 =
      max 0 ((vs2.getD i []).getD cIsTile 0 - (vs2.getD i []).getD cS2 0) := by
    rw [getD_prevHashAttn vs2 h2Dim i hi2 cS0 (by decide)]
    simp only [show cS0 ∈ [cS0, cS1, cS3, cS4] by decide, show cS0 ≠ cErrA by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h2Dim hi2 _ (by decide), getD_self_of_concat h2Dim hi2 _ (by decide)]
    exact congrArg (max 0) (by ring)
  have h3A_S1 : (vs3A.getD i []).getD cS1 0 = max 0 (δ - attV.getD cIsHash 0) := by
    rw [getD_prevHashAttn vs2 h2Dim i hi2 cS1 (by decide)]
    simp only [show cS1 ∈ [cS0, cS1, cS3, cS4] by decide, show cS1 ≠ cErrA by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h2Dim hi2 _ (by decide), getD_att_of_concat h2Dim hi2 _, hDeltaI]
    exact congrArg (max 0) (by ring)
  have h3A_S2 : (vs3A.getD i []).getD cS2 0 =
      attV.getD cProd 0 - attV.getD cIsHash 0 + δ - (xU i : ℚ) * δ + 1 := by
    rw [getD_prevHashAttn vs2 h2Dim i hi2 cS2 (by decide)]
    simp only [show cS2 ∉ [cS0, cS1, cS3, cS4] by decide, show cS2 ≠ cErrA by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_att_of_concat h2Dim hi2 _, getD_att_of_concat h2Dim hi2 _,
      getD_self_of_concat h2Dim hi2 _ (by decide), getD_self_of_concat h2Dim hi2 _ (by decide),
      hDeltaI, hUI]
    ring
  have h3A_S3 : (vs3A.getD i []).getD cS3 0 =
      max 0 ((vs2.getD i []).getD cLeft 0 - attV.getD cRight 0) := by
    rw [getD_prevHashAttn vs2 h2Dim i hi2 cS3 (by decide)]
    simp only [show cS3 ∈ [cS0, cS1, cS3, cS4] by decide, show cS3 ≠ cErrA by decide,
      show cS3 ≠ cS0 by decide, show cS3 ≠ cS1 by decide, show cS3 ≠ cS2 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h2Dim hi2 _ (by decide), getD_att_of_concat h2Dim hi2 _]
    exact congrArg (max 0) (by ring)
  have h3A_S4 : (vs3A.getD i []).getD cS4 0 =
      max 0 (attV.getD cRight 0 - (vs2.getD i []).getD cLeft 0) := by
    rw [getD_prevHashAttn vs2 h2Dim i hi2 cS4 (by decide)]
    simp only [show cS4 ∈ [cS0, cS1, cS3, cS4] by decide, show cS4 ≠ cErrA by decide,
      show cS4 ≠ cS0 by decide, show cS4 ≠ cS1 by decide, show cS4 ≠ cS2 by decide,
      show cS4 ≠ cS3 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_att_of_concat h2Dim hi2 _, getD_self_of_concat h2Dim hi2 _ (by decide)]
    exact congrArg (max 0) (by ring)
  -- Evaluate Stage 3B coordinates.
  let Δ : ℚ := (vs3A.getD i []).getD cS2 0 - (vs3A.getD i []).getD cS1 0
  have h3B_errA : (vs3B.getD i []).getD cErrA 0 =
      (vs2.getD i []).getD cS0 0 + (vs2.getD i []).getD cS1 0 +
      max 0 ((vs2.getD i []).getD cIsTile 0 - (vs2.getD i []).getD cS2 0) := by
    rw [getD_prevHashEval1 vs3A h3ADim i hi3A cErrA (by decide)]
    simp only [show cErrA ∉ [cS0, cS1, cS2, cS3, cS4] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [h3A_errA, h3A_S0]
  have h3B_S0 : (vs3B.getD i []).getD cS0 0 = max 0 Δ := by
    rw [getD_prevHashEval1 vs3A h3ADim i hi3A cS0 (by decide)]
    simp only [show cS0 ∈ [cS0, cS1, cS2, cS3, cS4] by decide, show cS0 ≠ cErrA by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg (max 0) (by dsimp only [Δ]; ring)
  have h3B_S1 : (vs3B.getD i []).getD cS1 0 = max 0 (-Δ) := by
    rw [getD_prevHashEval1 vs3A h3ADim i hi3A cS1 (by decide)]
    simp only [show cS1 ∈ [cS0, cS1, cS2, cS3, cS4] by decide, show cS1 ≠ cErrA by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg (max 0) (by dsimp only [Δ]; ring)
  have h3B_S2 : (vs3B.getD i []).getD cS2 0 = max 0 (Δ - 1) := by
    rw [getD_prevHashEval1 vs3A h3ADim i hi3A cS2 (by decide)]
    simp only [show cS2 ∈ [cS0, cS1, cS2, cS3, cS4] by decide, show cS2 ≠ cErrA by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg (max 0) (by dsimp only [Δ]; ring)
  have h3B_S3 : (vs3B.getD i []).getD cS3 0 = max 0 (-(Δ - 1)) := by
    rw [getD_prevHashEval1 vs3A h3ADim i hi3A cS3 (by decide)]
    simp only [show cS3 ∈ [cS0, cS1, cS2, cS3, cS4] by decide, show cS3 ≠ cErrA by decide,
      show cS3 ≠ cS0 by decide, show cS3 ≠ cS1 by decide, show cS3 ≠ cS2 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg (max 0) (by dsimp only [Δ]; ring)
  let pTileI := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
  have h3B_S4 : (vs3B.getD i []).getD cS4 0 = if pTileI.left = rNat then 1 else 0 := by
    rw [getD_prevHashEval1 vs3A h3ADim i hi3A cS4 (by decide)]
    simp only [show cS4 ∈ [cS0, cS1, cS2, cS3, cS4] by decide, show cS4 ≠ cErrA by decide,
      show cS4 ≠ cS0 by decide, show cS4 ≠ cS1 by decide, show cS4 ≠ cS2 by decide,
      show cS4 ≠ cS3 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h3A_S3, h3A_S4, hLeftI, hrNat]
    obtain ⟨k, hkEq, hk0⟩ := abs_nat_diff_spec pTileI.left rNat
    have hsum : -1 * max 0 ((pTileI.left : ℚ) - (rNat : ℚ)) +
        -1 * max 0 ((rNat : ℚ) - (pTileI.left : ℚ)) + 1 = 1 - (k : ℚ) := by
      linear_combination -hkEq
    rw [hsum]
    by_cases heq : pTileI.left = rNat
    · have hk : k = 0 := hk0.mpr heq
      simp [heq, hk]
    · have hk : k ≠ 0 := fun h ↦ heq (hk0.mp h)
      have hge : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      simp [heq, max_eq_left (show 1 - (k : ℚ) ≤ 0 by linarith)]
  -- Evaluate Stage 3C coordinates.
  have h3C_errA : (vs3C.getD i []).getD cErrA 0 = (vs3B.getD i []).getD cErrA 0 := by
    rw [getD_prevHashEval2 vs3B h3BDim i hi3B cErrA (by decide)]
    simp only [show cErrA ∉ [cS1, cS2] by decide, show cErrA ≠ cS0 by decide,
      show cErrA ≠ cS1 by decide, show cErrA ≠ cS2 by decide, ↓reduceIte]
  have h3C_S0 : (vs3C.getD i []).getD cS0 0 = |Δ| := by
    rw [getD_prevHashEval2 vs3B h3BDim i hi3B cS0 (by decide)]
    simp only [show cS0 ∉ [cS1, cS2] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [h3B_S0, h3B_S1, abs_via_relu]
  have h3C_S1 : (vs3C.getD i []).getD cS1 0 = max 0 (|Δ| - |Δ - 1|) := by
    rw [getD_prevHashEval2 vs3B h3BDim i hi3B cS1 (by decide)]
    simp only [show cS1 ∈ [cS1, cS2] by decide, show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h3B_S0, h3B_S1, h3B_S2, h3B_S3]
    exact congrArg (max 0) (by rw [← abs_via_relu Δ, ← abs_via_relu (Δ - 1)]; ring)
  have hErrC_eq : (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0 = min |Δ| |Δ - 1| := by
    rw [h3C_S0, h3C_S1, min_via_relu]
  have h3C_S2 : (vs3C.getD i []).getD cS2 0 = if pTileI.left = rNat then 0 else δ := by
    rw [getD_prevHashEval2 vs3B h3BDim i hi3B cS2 (by decide)]
    simp only [show cS2 ∈ [cS1, cS2] by decide, show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hDelta3B : (vs3B.getD i []).getD cDelta 0 = δ := by
      have hA : (vs3A.getD i []).getD cDelta 0 = δ := by
        rw [getD_prevHashAttn vs2 h2Dim i hi2 cDelta (by decide)]
        simp only [show cDelta ∉ [cS0, cS1, cS3, cS4] by decide, show cDelta ≠ cErrA by decide,
          show cDelta ≠ cS0 by decide, show cDelta ≠ cS1 by decide, show cDelta ≠ cS2 by decide,
          show cDelta ≠ cS3 by decide, show cDelta ≠ cS4 by decide, ↓reduceIte, hDeltaI]
      rw [getD_prevHashEval1 vs3A h3ADim i hi3A cDelta (by decide)]
      simp only [show cDelta ∉ [cS0, cS1, cS2, cS3, cS4] by decide, show cDelta ≠ cErrA by decide,
        show cDelta ≠ cS0 by decide, show cDelta ≠ cS1 by decide, show cDelta ≠ cS2 by decide,
        show cDelta ≠ cS3 by decide, show cDelta ≠ cS4 by decide, ↓reduceIte, hA]
    rw [hDelta3B, h3B_S4]
    by_cases hlr : pTileI.left = rNat
    · simp only [hlr, ↓reduceIte]; rw [max_eq_left]; linarith
    · simp only [hlr, ↓reduceIte]; rw [show 1 * δ + -1 * 0 = δ by ring, max_eq_right hδPos.le]
  -- Package all Stage 3 properties.
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `errA`
    rw [h3C_errA, h3B_errA, hS0I, hS1I, hTileI, hS2I]
    set P0 := w[i].val = 2 ∧ ¬(0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
    set P1 := 3 ≤ w[i].val ∧ ¬(i ≤ n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2)
    set P2 := 3 ≤ w[i].val ∧ ¬(n ≤ i ∧ ∀ r < n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2)
    have hP2eq : max 0 ((if 3 ≤ w[i].val then (1 : ℚ) else 0) -
        (if n ≤ i ∧ ∀ r < n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2 then 1 else 0)) =
        if P2 then 1 else 0 := by
      dsimp only [P2]
      by_cases h1 : 3 ≤ w[i].val <;>
        by_cases h2 : n ≤ i ∧ ∀ r < n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2 h2)]; norm_num
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h1 h.1)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h1 h.1)]; norm_num
    rw [hP2eq]
    have hnn : ∀ (P : Prop) [Decidable P], (0 : ℚ) ≤ if P then 1 else 0 := fun P _ ↦ by
      split_ifs <;> norm_num
    have h01 : ∀ (P : Prop) [Decidable P],
        (if P then (1 : ℚ) else 0) = 0 ∨ δ ≤ if P then 1 else 0 := fun P _ ↦ by
      split_ifs
      · right; exact hδLe1
      · left; rfl
    have hsum1 := nonneg_zero_or_ge_sum (hnn P0) (hnn P1) (h01 P0) (h01 P1)
    have hsum2 := nonneg_zero_or_ge_sum hsum1.1 (hnn P2) hsum1.2.2 (h01 P2)
    refine ⟨hsum2.1, hsum2.2.2, ?_⟩
    rw [hsum2.2.1, hsum1.2.1]
    have hite0 : ∀ (P : Prop) [Decidable P], ((if P then (1 : ℚ) else 0) = 0) ↔ ¬P := fun P _ ↦ by
      split_ifs with h <;> simp [h]
    rw [hite0 P0, hite0 P1, hite0 P2]
    dsimp only [P0, P1, P2]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨fun hh ↦ by by_contra hc; exact h0 ⟨hh, hc⟩, fun ht ↦ ?_⟩
      have hge : n ≤ i ∧ ∀ r < n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2 := by
        by_contra hc; exact h2 ⟨ht, hc⟩
      have hor : i ≤ n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2 := by
        by_contra hc; exact h1 ⟨ht, hc⟩
      refine ⟨hge.1, hge.2, ?_⟩
      rcases hor with hle | heq
      · left; omega
      · right; exact heq
    · rintro ⟨hA1, hA2⟩
      refine ⟨⟨fun ⟨hh, hc⟩ ↦ hc (hA1 hh), fun ⟨ht, hc⟩ ↦ hc ?_⟩,
        fun ⟨ht, hc⟩ ↦ hc ⟨(hA2 ht).1, (hA2 ht).2.1⟩⟩
      rcases (hA2 ht).2.2 with heq | h2
      · left; omega
      · right; exact h2
  · -- `errC ≥ 0 ∧ (errC = 0 ∨ δ ≤ errC)`
    rw [hErrC_eq]
    by_cases hno : ∀ j (hj : j < i), (w[j]'(by omega)).val ≠ 2
    · obtain ⟨hH0, hP0⟩ := hAttNone hno
      have hΔ : Δ = 1 - (xU i : ℚ) * δ := by
        dsimp only [Δ]; rw [h3A_S2, h3A_S1, hH0, hP0, sub_zero, sub_zero, max_eq_right hδPos.le]
        ring
      have hΔ1 : Δ = (((W : ℤ) - xU i : ℤ) : ℚ) * δ := by rw [hΔ, ← hWδ]; push_cast; ring
      have hΔ2 : Δ - 1 = ((-(xU i : ℤ) : ℤ) : ℚ) * δ := by rw [hΔ]; push_cast; ring
      refine ⟨le_min (abs_nonneg _) (abs_nonneg _), ?_⟩
      by_cases hz : min |Δ| |Δ - 1| = 0
      · exact Or.inl hz
      · right
        have h1 : |Δ| ≠ 0 := fun h ↦ hz (by rw [h, min_eq_left (abs_nonneg _)])
        have h2 : |Δ - 1| ≠ 0 := fun h ↦ hz (by rw [h, min_eq_right (abs_nonneg _)])
        rw [hΔ2] at h2 ⊢; rw [hΔ1] at h1 ⊢
        exact le_min ((int_mul_delta_abs hδPos _).resolve_left h1)
          ((int_mul_delta_abs hδPos _).resolve_left h2)
    · push Not at hno
      -- Pick the rightmost `jp < i` with `w[jp] = 2`.
      have hexMax : ∃ jp, ∃ hjp : jp < i, (w[jp]'(by omega)).val = 2 ∧
          ∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → k ≤ jp := by
        obtain ⟨j0, hj0, hj02⟩ := hno
        let s := (Finset.range i).filter fun k ↦ (w.getD k ⟨0, by omega⟩).val = 2
        have hsne : s.Nonempty := ⟨j0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj0, by rw [getD_eq_getElem _ _ (by omega)]; exact hj02⟩⟩
        refine ⟨s.max' hsne,
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem s hsne)).1, ?_, ?_⟩
        · have hm := (Finset.mem_filter.mp (Finset.max'_mem s hsne)).2
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem s hsne)).1
          rwa [getD_eq_getElem _ _ (by omega)] at hm
        · intro k hk hk2
          exact Finset.le_max' s k (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hk, by rw [getD_eq_getElem _ _ (by omega)]; exact hk2⟩)
      obtain ⟨jp, hjp, hjp2, hjpMax⟩ := hexMax
      obtain ⟨hH1, hP1, _⟩ := hAttSome jp hjp hjp2 hjpMax
      have hΔ : Δ = (xU jp : ℚ) * δ + δ - (xU i : ℚ) * δ := by
        dsimp only [Δ]; rw [h3A_S2, h3A_S1, hH1, hP1, max_eq_left (by linarith)]; ring
      have hcs := counter_err_spec hδPos hWδ (hxU_lt jp (by omega)) (hxU_lt i hi)
      rw [← hΔ] at hcs
      refine ⟨hcs.1, ?_⟩
      by_cases h0 : min |Δ| |Δ - 1| = 0
      · exact Or.inl h0
      · exact Or.inr (hcs.2.2 h0)
  · -- `errHoriz ≥ 0 ∧ (errHoriz = 0 ∨ errHoriz = δ)`
    rw [h3C_S2]; split_ifs <;> simp [hδPos.le]
  · -- No past `#`: `errC = 0 ↔ xU i = 0`
    intro hno
    obtain ⟨hH0, hP0⟩ := hAttNone hno
    have hΔ : Δ = 1 - (xU i : ℚ) * δ := by
      dsimp only [Δ]; rw [h3A_S2, h3A_S1, hH0, hP0, sub_zero, sub_zero, max_eq_right hδPos.le]; ring
    rw [hErrC_eq, hΔ]
    have hxlt : xU i < W := hxU_lt i hi
    have h1pos : 0 < 1 - (xU i : ℚ) * δ := by
      have : (xU i : ℚ) + 1 ≤ (W : ℚ) := by exact_mod_cast hxlt
      nlinarith only [this, hWδ, hδPos]
    have h2eq : (1 - (xU i : ℚ) * δ) - 1 = -((xU i : ℚ) * δ) := by ring
    rw [h2eq, abs_neg, abs_of_pos h1pos, abs_of_nonneg (by positivity)]
    constructor
    · intro h0
      rw [min_eq_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨h2, _⟩
      · linarith
      · have hzero : (xU i : ℚ) = 0 := (mul_eq_zero.mp h2).resolve_right hδPos.ne'
        exact_mod_cast hzero
    · intro hx0
      rw [hx0, Nat.cast_zero, zero_mul, sub_zero, min_eq_right (by norm_num)]
  · -- Rightmost past `#` at `jp`: `errC = 0 ↔ ...` and `errHoriz = 0 ↔ ...`
    intro jp hjp hjp2 hjpMax
    obtain ⟨hH1, hP1, hR1⟩ := hAttSome jp hjp hjp2 hjpMax
    have hΔ : Δ = (xU jp : ℚ) * δ + δ - (xU i : ℚ) * δ := by
      dsimp only [Δ]; rw [h3A_S2, h3A_S1, hH1, hP1, max_eq_left (by linarith)]; ring
    have hcs := counter_err_spec hδPos hWδ (hxU_lt jp (by omega)) (hxU_lt i hi)
    rw [← hΔ] at hcs
    have hrEq : rNat = (if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val
        else ⟨0, 0, 0, 0⟩).right := by
      exact_mod_cast hrNat.symm.trans hR1
    refine ⟨by rw [hErrC_eq]; exact hcs.2.1, ?_⟩
    set rPrev := (if 0 < jp then symTile inst.tiles (w[jp - 1]'(by omega)).val
      else ⟨0, 0, 0, 0⟩).right
    rw [h3C_S2, hrEq]
    change (if pTileI.left = rPrev then 0 else δ) = 0 ↔ pTileI.left = rPrev
    by_cases h : pTileI.left = rPrev
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simp [h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; simp [h, hδPos.ne']

/-! ### Stage 4 Evaluation (`vs3C → vs4F`) -/

/-- Exact evaluation of Stages 4A–4C (`vertMatchAttnLayer`, `vertBorderEval1Layer`,
`vertBorderEval2Layer`). -/
theorem stage4ABC_spec (strictWalls : Bool) (inst : ExpTilingInstance)
    (w : List (Fin (inst.tiles.length + 3))) (vs3C : List (List ℚ))
    (h3CLen : vs3C.length = w.length) (h3CDim : ∀ v ∈ vs3C, v.length = uhatDim)
    (xU : ℕ → ℕ)
    (hxU_lt : ∀ i, i < w.length → xU i < 2 ^ inst.n)
    (h3CSpec : ∀ i (hi : i < w.length),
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
      0 ≤ v.getD cS2 0 ∧ (v.getD cS2 0 = 0 ∨ v.getD cS2 0 = δ)) :
    let vs4A := [cS0, cS2, cS3, cS4, cS5].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (vertMatchAttnLayer.eval vs3C)
    let vs4B := [cS1, cS2, cS3, cS4, cS5].foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      (vertBorderEval1Layer.eval vs4A)
    let vs4C := [cS1, cS2, cS3, cS4, cS5, cS6].foldl
      (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
      ((vertBorderEval2Layer strictWalls).eval vs4B)
    let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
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
  intro vs4A vs4B vs4C δ
  let n := inst.n
  let W := 2 ^ n
  have hW_eq : W = 2 ^ inst.n := rfl
  have hWpos : 0 < W := Nat.two_pow_pos n
  have hδPos : 0 < δ := by positivity
  have hδLe1 : δ ≤ 1 := by
    have h1 : (1 / 2 : ℚ) ^ n ≤ (1 / 2 : ℚ) ^ 0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le n)
    simpa [δ] using h1
  have hWδ : (W : ℚ) * δ = 1 := by
    dsimp only [W, δ]; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have h4ALen : vs4A.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs3C).1.trans h3CLen
  have h4ADim : ∀ v ∈ vs4A, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs3C).2
  have h4BLen : vs4B.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs4A).1.trans h4ALen
  have h4BDim : ∀ v ∈ vs4B, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs4A).2
  have h4CLen : vs4C.length = w.length := (relu_mkLayer_len_dim _ _ _ _ vs4B).1.trans h4BLen
  have h4CDim : ∀ v ∈ vs4C, v.length = uhatDim := (relu_mkLayer_len_dim _ _ _ _ vs4B).2
  have hKeep3 : ∀ i (_ : i < w.length) c, 2 ≤ c → c ≤ 18 →
      (vs4A.getD i []).getD c 0 = (vs3C.getD i []).getD c 0 ∧
      (vs4B.getD i []).getD c 0 = (vs3C.getD i []).getD c 0 ∧
      (vs4C.getD i []).getD c 0 = (vs3C.getD i []).getD c 0 := by
    intro i hi c hc1 hc2
    have hc28 : c < uhatDim := by change c < 28; omega
    have hA : (vs4A.getD i []).getD c 0 = (vs3C.getD i []).getD c 0 := by
      rw [getD_vertMatchAttn vs3C h3CDim i (by omega) c hc28]
      have hn : c ∉ [cS0, cS2, cS3, cS4, cS5] := by change c ∉ [21, 23, 24, 25, 26]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cErrHash by change c ≠ 20; omega,
        show c ≠ cS0 by change c ≠ 21; omega, show c ≠ cS1 by change c ≠ 22; omega,
        show c ≠ cS2 by change c ≠ 23; omega, show c ≠ cS3 by change c ≠ 24; omega,
        show c ≠ cS4 by change c ≠ 25; omega, show c ≠ cS5 by change c ≠ 26; omega]
    have hB : (vs4B.getD i []).getD c 0 = (vs4A.getD i []).getD c 0 := by
      rw [getD_vertBorderEval1 vs4A h4ADim i (by omega) c hc28]
      have hn : c ∉ [cS1, cS2, cS3, cS4, cS5] := by change c ∉ [22, 23, 24, 25, 26]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cErrHash by change c ≠ 20; omega,
        show c ≠ cS0 by change c ≠ 21; omega, show c ≠ cS1 by change c ≠ 22; omega,
        show c ≠ cS2 by change c ≠ 23; omega, show c ≠ cS3 by change c ≠ 24; omega,
        show c ≠ cS4 by change c ≠ 25; omega, show c ≠ cS5 by change c ≠ 26; omega]
    have hC : (vs4C.getD i []).getD c 0 = (vs4B.getD i []).getD c 0 := by
      rw [getD_vertBorderEval2 strictWalls vs4B h4BDim i (by omega) c hc28]
      have hn : c ∉ [cS1, cS2, cS3, cS4, cS5, cS6] := by
        change c ∉ [22, 23, 24, 25, 26, 27]; simp; omega
      simp only [hn, ↓reduceIte, show c ≠ cErrHash by change c ≠ 20; omega,
        show c ≠ cS1 by change c ≠ 22; omega, show c ≠ cS2 by change c ≠ 23; omega,
        show c ≠ cS3 by change c ≠ 24; omega, show c ≠ cS4 by change c ≠ 25; omega,
        show c ≠ cS5 by change c ≠ 26; omega, show c ≠ cS6 by change c ≠ 27; omega]
    exact ⟨hA, hB.trans hA, hC.trans (hB.trans hA)⟩
  have hKeepErrA : ∀ i (_ : i < w.length),
      (vs4C.getD i []).getD cErrA 0 = (vs3C.getD i []).getD cErrA 0 := by
    intro i hi
    have hA : (vs4A.getD i []).getD cErrA 0 = (vs3C.getD i []).getD cErrA 0 := by
      rw [getD_vertMatchAttn vs3C h3CDim i (by omega) cErrA (by decide)]
      simp only [show cErrA ∉ [cS0, cS2, cS3, cS4, cS5] by decide,
        show cErrA ≠ cErrHash by decide, show cErrA ≠ cS0 by decide, show cErrA ≠ cS1 by decide,
        show cErrA ≠ cS2 by decide, show cErrA ≠ cS3 by decide, show cErrA ≠ cS4 by decide,
        show cErrA ≠ cS5 by decide, ↓reduceIte]
    have hB : (vs4B.getD i []).getD cErrA 0 = (vs4A.getD i []).getD cErrA 0 := by
      rw [getD_vertBorderEval1 vs4A h4ADim i (by omega) cErrA (by decide)]
      simp only [show cErrA ∉ [cS1, cS2, cS3, cS4, cS5] by decide,
        show cErrA ≠ cErrHash by decide, show cErrA ≠ cS0 by decide, show cErrA ≠ cS1 by decide,
        show cErrA ≠ cS2 by decide, show cErrA ≠ cS3 by decide, show cErrA ≠ cS4 by decide,
        show cErrA ≠ cS5 by decide, ↓reduceIte]
    have hC : (vs4C.getD i []).getD cErrA 0 = (vs4B.getD i []).getD cErrA 0 := by
      rw [getD_vertBorderEval2 strictWalls vs4B h4BDim i (by omega) cErrA (by decide)]
      simp only [show cErrA ∉ [cS1, cS2, cS3, cS4, cS5, cS6] by decide,
        show cErrA ≠ cErrHash by decide, show cErrA ≠ cS1 by decide, show cErrA ≠ cS2 by decide,
        show cErrA ≠ cS3 by decide, show cErrA ≠ cS4 by decide, show cErrA ≠ cS5 by decide,
        show cErrA ≠ cS6 by decide, ↓reduceIte]
    rw [hC, hB, hA]
  refine ⟨h4CLen, h4CDim,
    fun i hi c hc1 hc2 ↦ (hKeep3 i hi c hc1 hc2).2.2, hKeepErrA, fun i hi ↦ ?_⟩
  have hi3C : i < vs3C.length := by omega
  have hi4A : i < vs4A.length := by omega
  have hi4B : i < vs4B.length := by omega
  obtain ⟨_, hDeltaI, _, hBotI, _, hBot01I, hLeft01I, hRight01I, _, hUI, _, _, _, _, _, _, _, _⟩ :=
    h3CSpec i hi
  let pTileI := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
  let pIsTileI : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
  let uI : ℚ := (xU i : ℚ) * δ
  change (vs3C.getD i []).getD cDelta 0 = δ at hDeltaI
  change (vs3C.getD i []).getD cBot 0 = (pTileI.bottom : ℚ) at hBotI
  change (vs3C.getD i []).getD cBot01 0 = (if pIsTileI ∧ pTileI.bottom ≠ 0 then 1 else 0) at hBot01I
  change (vs3C.getD i []).getD cLeft01 0 = (if pIsTileI ∧ pTileI.left ≠ 0 then 1 else 0) at hLeft01I
  change (vs3C.getD i []).getD cRight01 0 =
    (if pIsTileI ∧ pTileI.right ≠ 0 then 1 else 0) at hRight01I
  change (vs3C.getD i []).getD cU 0 = (xU i : ℚ) * δ at hUI
  have huI0 : 0 ≤ uI := by positivity
  have huI1 : uI ≤ 1 - δ := by
    have hlt : (xU i : ℚ) + 1 ≤ (W : ℚ) := by exact_mod_cast hxU_lt i hi
    dsimp only [uI]; nlinarith only [hlt, hWδ, hδPos]
  -- Attention vector of `vertMatchAttnLayer` at position `i`.
  let attV := vertMatchAttnLayer.attnVec vs3C i
  have hSel := selectIndex_strictFuture_rightmost_spec vertMatchAttnLayer rfl rfl vs3C i hi3C
  have hScore : ∀ k (hk : k < i),
      vertMatchAttnLayer.score (vs3C.getD i (List.replicate vertMatchAttnLayer.inDim 0))
        (vs3C.getD k (List.replicate vertMatchAttnLayer.inDim 0)) =
      if (w[k]'(by omega)).val = 2 then
        4 + uI ^ 2 - (uI - (xU k : ℚ) * δ) ^ 2
      else 0 := by
    intro k hk
    have hu : (vs3C.getD i (List.replicate vertMatchAttnLayer.inDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ hi3C]; exact h3CDim _ (List.getElem_mem hi3C)
    have hv : (vs3C.getD k (List.replicate vertMatchAttnLayer.inDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ (by omega)]; exact h3CDim _ (List.getElem_mem (by omega))
    rw [score_vertMatchAttnLayer hu hv, getD_eq_getElem vs3C _ hi3C,
      ← getD_eq_getElem vs3C [] hi3C, getD_eq_getElem vs3C _ (by omega),
      ← getD_eq_getElem vs3C [] (by omega)]
    have hspK := h3CSpec k (by omega)
    rw [hUI, hspK.1, hspK.2.2.2.2.2.2.2.2.2.2.1, hspK.2.2.2.2.2.2.2.2.2.2.2.1]
    by_cases hk2 : (w[k]'(by omega)).val = 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk2), ite_eq_left_of_eq_true _ _ (eq_true hk2),
        ite_eq_left_of_eq_true _ _ (eq_true hk2), ite_eq_left_of_eq_true _ _ (eq_true hk2)]
      dsimp only [uI, δ]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk2), ite_eq_right_of_eq_false _ _ (eq_false hk2),
        ite_eq_right_of_eq_false _ _ (eq_false hk2), ite_eq_right_of_eq_false _ _ (eq_false hk2)]
      ring
  let diffCol : ℚ := (1 - attV.getD cIsHash 0) + |uI - attV.getD cU 0|
  have hVertProps :
      (∃ tNat : ℕ, attV.getD cTop 0 = (tNat : ℚ)) ∧
      0 ≤ diffCol ∧ (diffCol = 0 ∨ δ ≤ diffCol) ∧
      ((∀ j (hj : j < i), (w[j]'(by omega)).val = 2 → xU j ≠ xU i) → δ ≤ diffCol) ∧
      (∀ jv (hjv : jv < i), (w[jv]'(by omega)).val = 2 → xU jv = xU i →
        (∀ k (hk : k < i), (w[k]'(by omega)).val = 2 → xU k = xU i → k ≤ jv) →
        diffCol = 0 ∧ attV.getD cTop 0 =
          ((if 0 < jv then symTile inst.tiles (w[jv - 1]'(by omega)).val
            else ⟨0, 0, 0, 0⟩).top : ℚ)) := by
    by_cases hi0 : i = 0
    · have hAtt0 : attV = List.replicate uhatDim 0 := (hSel.1 hi0).2
      have hH0 : attV.getD cIsHash 0 = 0 := by rw [hAtt0]; decide
      have hU0 : attV.getD cU 0 = 0 := by rw [hAtt0]; decide
      have hD : diffCol = 1 + uI := by
        dsimp only [diffCol]; rw [hH0, hU0, sub_zero, sub_zero, abs_of_nonneg huI0]
      refine ⟨⟨0, by rw [hAtt0]; decide⟩, by linarith, Or.inr (by linarith),
        fun _ ↦ by linarith, fun jv hjv _ _ _ ↦ by omega⟩
    · obtain ⟨j, hjLt, _, hAttJ, hMax, hRm⟩ := hSel.2 (Nat.pos_of_ne_zero hi0)
      have hjW : j < w.length := by omega
      have hspJ := h3CSpec j hjW
      have hAttEq : attV = vs3C.getD j [] := hAttJ
      have hTopJ : attV.getD cTop 0 =
          ((if 0 < j then symTile inst.tiles (w[j - 1]'(by omega)).val
            else ⟨0, 0, 0, 0⟩).top : ℚ) := by rw [hAttEq]; exact hspJ.2.2.1
      have hUJ : attV.getD cU 0 = (xU j : ℚ) * δ := by rw [hAttEq]; exact hspJ.2.2.2.2.2.2.2.2.2.1
      have hHJ : attV.getD cIsHash 0 = if (w[j]'hjW).val = 2 then 1 else 0 := by
        rw [hAttEq]; exact hspJ.1
      have hDiffEq : diffCol = (if (w[j]'hjW).val = 2 then 0 else 1) +
          |(((xU i : ℤ) - xU j : ℤ) : ℚ) * δ| := by
        dsimp only [diffCol, uI]; rw [hHJ, hUJ]
        have hsub : (xU i : ℚ) * δ - (xU j : ℚ) * δ = (((xU i : ℤ) - xU j : ℤ) : ℚ) * δ := by
          push_cast; ring
        rw [hsub]; split_ifs <;> ring
      have hDiffNN : 0 ≤ diffCol := by
        rw [hDiffEq]; split_ifs <;> linarith [abs_nonneg ((((xU i : ℤ) - xU j : ℤ) : ℚ) * δ)]
      have hDiff0orD : diffCol = 0 ∨ δ ≤ diffCol := by
        rw [hDiffEq]
        by_cases hj2 : (w[j]'hjW).val = 2
        · simp only [hj2, ↓reduceIte, zero_add]; exact int_mul_delta_abs hδPos _
        · simp only [hj2, ↓reduceIte]
          right; linarith [abs_nonneg ((((xU i : ℤ) - xU j : ℤ) : ℚ) * δ)]
      refine ⟨⟨_, hTopJ⟩, hDiffNN, hDiff0orD, ?_, ?_⟩
      · intro hno
        rw [hDiffEq]
        by_cases hj2 : (w[j]'hjW).val = 2
        · have hne : xU j ≠ xU i := hno j hjLt hj2
          simp only [hj2, ↓reduceIte, zero_add]
          have hnz : (((xU i : ℤ) - xU j : ℤ) : ℚ) * δ ≠ 0 := by
            intro h; have := (mul_eq_zero.mp h).resolve_right hδPos.ne'
            have : (xU i : ℤ) - xU j = 0 := by exact_mod_cast this
            omega
          exact (int_mul_delta_abs hδPos _).resolve_left (abs_ne_zero.mpr hnz)
        · simp only [hj2, ↓reduceIte]
          linarith [abs_nonneg ((((xU i : ℤ) - xU j : ℤ) : ℚ) * δ)]
      · intro jv hjv hjv2 hjvx hjvMax
        have hle := hMax jv hjv
        rw [hScore jv hjv, hScore j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hjv2), hjvx,
          sub_self, zero_pow two_ne_zero, sub_zero] at hle
        have hj2 : (w[j]'hjW).val = 2 := by
          by_contra hne
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hle
          nlinarith only [hle, sq_nonneg uI]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj2)] at hle
        have hsq0 : (uI - (xU j : ℚ) * δ) ^ 2 = 0 := by
          nlinarith only [hle, sq_nonneg (uI - (xU j : ℚ) * δ)]
        have huEq : (xU j : ℚ) * δ = uI := by
          have : uI - (xU j : ℚ) * δ = 0 := sq_eq_zero_iff.mp hsq0
          linarith
        have hxEq : xU j = xU i := by
          have : (xU j : ℚ) = (xU i : ℚ) := mul_right_cancel₀ hδPos.ne' huEq
          exact_mod_cast this
        have hle1 : j ≤ jv := hjvMax j hjLt hj2 hxEq
        have hle2 : jv ≤ j := hRm jv hjv (by
          rw [hScore jv hjv, hScore j hjLt, ite_eq_left_of_eq_true _ _ (eq_true hjv2),
            ite_eq_left_of_eq_true _ _ (eq_true hj2), hjvx, hxEq])
        have hjeq : j = jv := by omega
        subst hjeq
        refine ⟨?_, hTopJ⟩
        rw [hDiffEq, ite_eq_left_of_eq_true _ _ (eq_true hjv2), hjvx]; simp
  obtain ⟨⟨tNat, htNat⟩, hDiffNN, hDiff0orD, hVertNone, hVertSome⟩ := hVertProps
  let errC := (vs3C.getD i []).getD cS0 0 - (vs3C.getD i []).getD cS1 0
  let errH := (vs3C.getD i []).getD cS2 0
  -- Stage 4A evaluations.
  have h4A_ev := getD_vertMatchAttn vs3C h3CDim i hi3C
  have h4A_errH : (vs4A.getD i []).getD cErrHash 0 = errC + errH := by
    rw [h4A_ev cErrHash (by decide)]
    simp only [show cErrHash ∉ [cS0, cS2, cS3, cS4, cS5] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h3CDim hi3C _ (by decide),
      getD_self_of_concat h3CDim hi3C _ (by decide),
      getD_self_of_concat h3CDim hi3C _ (by decide)]
    dsimp only [errC, errH]; ring
  have h4A_S0 : (vs4A.getD i []).getD cS0 0 = max 0 (errH - uI) := by
    rw [h4A_ev cS0 (by decide)]
    simp only [show cS0 ∈ [cS0, cS2, cS3, cS4, cS5] by decide, show cS0 ≠ cErrHash by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h3CDim hi3C _ (by decide),
      getD_self_of_concat h3CDim hi3C _ (by decide), hUI]
    exact congrArg (max 0) (by dsimp only [errH, uI]; ring)
  have h4A_S1 : (vs4A.getD i []).getD cS1 0 = 1 - attV.getD cIsHash 0 := by
    rw [h4A_ev cS1 (by decide)]
    simp only [show cS1 ∉ [cS0, cS2, cS3, cS4, cS5] by decide, show cS1 ≠ cErrHash by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_att_of_concat h3CDim hi3C _]; ring
  have h4A_S2 : (vs4A.getD i []).getD cS2 0 = max 0 (uI - attV.getD cU 0) := by
    rw [h4A_ev cS2 (by decide)]
    simp only [show cS2 ∈ [cS0, cS2, cS3, cS4, cS5] by decide, show cS2 ≠ cErrHash by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h3CDim hi3C _ (by decide), getD_att_of_concat h3CDim hi3C _, hUI]
    exact congrArg (max 0) (by dsimp only [uI]; ring)
  have h4A_S3 : (vs4A.getD i []).getD cS3 0 = max 0 (-(uI - attV.getD cU 0)) := by
    rw [h4A_ev cS3 (by decide)]
    simp only [show cS3 ∈ [cS0, cS2, cS3, cS4, cS5] by decide, show cS3 ≠ cErrHash by decide,
      show cS3 ≠ cS0 by decide, show cS3 ≠ cS1 by decide, show cS3 ≠ cS2 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_att_of_concat h3CDim hi3C _, getD_self_of_concat h3CDim hi3C _ (by decide), hUI]
    exact congrArg (max 0) (by dsimp only [uI]; ring)
  have h4A_S4 : (vs4A.getD i []).getD cS4 0 = max 0 ((pTileI.bottom : ℚ) - (tNat : ℚ)) := by
    rw [h4A_ev cS4 (by decide)]
    simp only [show cS4 ∈ [cS0, cS2, cS3, cS4, cS5] by decide, show cS4 ≠ cErrHash by decide,
      show cS4 ≠ cS0 by decide, show cS4 ≠ cS1 by decide, show cS4 ≠ cS2 by decide,
      show cS4 ≠ cS3 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_self_of_concat h3CDim hi3C _ (by decide), getD_att_of_concat h3CDim hi3C _,
      hBotI, htNat]; exact congrArg (max 0) (by ring)
  have h4A_S5 : (vs4A.getD i []).getD cS5 0 = max 0 ((tNat : ℚ) - (pTileI.bottom : ℚ)) := by
    rw [h4A_ev cS5 (by decide)]
    simp only [show cS5 ∈ [cS0, cS2, cS3, cS4, cS5] by decide, show cS5 ≠ cErrHash by decide,
      show cS5 ≠ cS0 by decide, show cS5 ≠ cS1 by decide, show cS5 ≠ cS2 by decide,
      show cS5 ≠ cS3 by decide, show cS5 ≠ cS4 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [getD_att_of_concat h3CDim hi3C _, getD_self_of_concat h3CDim hi3C _ (by decide),
      hBotI, htNat]; exact congrArg (max 0) (by ring)
  -- Stage 4B evaluations.
  have h4B_ev := getD_vertBorderEval1 vs4A h4ADim i hi4A
  let errMleft : ℚ := min errH uI
  have h4B_errH : (vs4B.getD i []).getD cErrHash 0 = errC + errMleft := by
    rw [h4B_ev cErrHash (by decide)]
    simp only [show cErrHash ∉ [cS1, cS2, cS3, cS4, cS5] by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4A_errH, h4A_S0]
    dsimp only [errMleft]; linear_combination min_via_relu errH uI
  have h4B_S0 : (vs4B.getD i []).getD cS0 0 = diffCol := by
    rw [h4B_ev cS0 (by decide)]
    simp only [show cS0 ∉ [cS1, cS2, cS3, cS4, cS5] by decide, show cS0 ≠ cErrHash by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4A_S1, h4A_S2, h4A_S3]
    dsimp only [diffCol]; linear_combination abs_via_relu (uI - attV.getD cU 0)
  have h4B_S1 : (vs4B.getD i []).getD cS1 0 = if pTileI.bottom = tNat then 1 else 0 := by
    rw [h4B_ev cS1 (by decide)]
    simp only [show cS1 ∈ [cS1, cS2, cS3, cS4, cS5] by decide, show cS1 ≠ cErrHash by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4A_S4, h4A_S5]
    obtain ⟨k, hkEq, hk0⟩ := abs_nat_diff_spec pTileI.bottom tNat
    have hsum : -1 * max 0 ((pTileI.bottom : ℚ) - (tNat : ℚ)) +
        -1 * max 0 ((tNat : ℚ) - (pTileI.bottom : ℚ)) + 1 = 1 - (k : ℚ) := by
      linear_combination -hkEq
    rw [hsum]
    by_cases heq : pTileI.bottom = tNat
    · rw [hk0.mpr heq]; simp [heq]
    · have hk : k ≠ 0 := fun h ↦ heq (hk0.mp h)
      have hge : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      simp [heq, max_eq_left (show 1 - (k : ℚ) ≤ 0 by linarith)]
  have h4B_S2 : (vs4B.getD i []).getD cS2 0 =
      if pIsTileI ∧ pTileI.bottom ≠ 0 then δ else 0 := by
    rw [h4B_ev cS2 (by decide)]
    simp only [show cS2 ∈ [cS1, cS2, cS3, cS4, cS5] by decide, show cS2 ≠ cErrHash by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).1,
      (hKeep3 i hi cBot01 (by decide) (by decide)).1, hDeltaI, hBot01I]
    by_cases h : pIsTileI ∧ pTileI.bottom ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        show 1 * δ + 1 * 1 + -1 = δ by ring, max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        max_eq_left]; linarith
  have h4B_S3 : (vs4B.getD i []).getD cS3 0 =
      if pIsTileI ∧ pTileI.left ≠ 0 then δ else 0 := by
    rw [h4B_ev cS3 (by decide)]
    simp only [show cS3 ∈ [cS1, cS2, cS3, cS4, cS5] by decide, show cS3 ≠ cErrHash by decide,
      show cS3 ≠ cS0 by decide, show cS3 ≠ cS1 by decide, show cS3 ≠ cS2 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).1,
      (hKeep3 i hi cLeft01 (by decide) (by decide)).1, hDeltaI, hLeft01I]
    by_cases h : pIsTileI ∧ pTileI.left ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        show 1 * δ + 1 * 1 + -1 = δ by ring, max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        max_eq_left]; linarith
  have h4B_S4 : (vs4B.getD i []).getD cS4 0 =
      if pIsTileI ∧ pTileI.right ≠ 0 then δ else 0 := by
    rw [h4B_ev cS4 (by decide)]
    simp only [show cS4 ∈ [cS1, cS2, cS3, cS4, cS5] by decide, show cS4 ≠ cErrHash by decide,
      show cS4 ≠ cS0 by decide, show cS4 ≠ cS1 by decide, show cS4 ≠ cS2 by decide,
      show cS4 ≠ cS3 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).1,
      (hKeep3 i hi cRight01 (by decide) (by decide)).1, hDeltaI, hRight01I]
    by_cases h : pIsTileI ∧ pTileI.right ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        show 1 * δ + 1 * 1 + -1 = δ by ring, max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        max_eq_left]; linarith
  have h4B_S5 : (vs4B.getD i []).getD cS5 0 =
      if pIsTileI ∧ pTileI.right ≠ 0 then 0 else δ := by
    rw [h4B_ev cS5 (by decide)]
    simp only [show cS5 ∈ [cS1, cS2, cS3, cS4, cS5] by decide, show cS5 ≠ cErrHash by decide,
      show cS5 ≠ cS0 by decide, show cS5 ≠ cS1 by decide, show cS5 ≠ cS2 by decide,
      show cS5 ≠ cS3 by decide, show cS5 ≠ cS4 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).1,
      (hKeep3 i hi cRight01 (by decide) (by decide)).1, hDeltaI, hRight01I]
    by_cases h : pIsTileI ∧ pTileI.right ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        max_eq_left]; linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        show 1 * δ + -1 * 0 = δ by ring, max_eq_right hδPos.le]
  -- Stage 4C evaluations.
  have h4C_ev := getD_vertBorderEval2 strictWalls vs4B h4BDim i hi4B
  let botD : ℚ := if pIsTileI ∧ pTileI.bottom ≠ 0 then δ else 0
  let nRightD : ℚ := if pIsTileI ∧ pTileI.right ≠ 0 then 0 else δ
  have h4C_errH : (vs4C.getD i []).getD cErrHash 0 =
      errC + errMleft + botD + (if strictWalls = true then nRightD else 0) := by
    rw [h4C_ev cErrHash (by decide)]
    simp only [show cErrHash ∉ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, ↓reduceIte]
    cases strictWalls
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
        h4B_errH, h4B_S2, botD, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
        h4B_errH, h4B_S2, h4B_S5, botD, nRightD, ↓reduceIte]; ring
  have h4C_S0 : (vs4C.getD i []).getD cS0 0 = diffCol := by
    rw [h4C_ev cS0 (by decide)]
    simp only [show cS0 ∉ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS0 ≠ cErrHash by decide,
      show cS0 ≠ cS1 by decide, show cS0 ≠ cS2 by decide, show cS0 ≠ cS3 by decide,
      show cS0 ≠ cS4 by decide, show cS0 ≠ cS5 by decide, show cS0 ≠ cS6 by decide, ↓reduceIte,
      h4B_S0]
  have h4C_S1 : (vs4C.getD i []).getD cS1 0 = if pTileI.bottom = tNat then 0 else δ := by
    rw [h4C_ev cS1 (by decide)]
    simp only [show cS1 ∈ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS1 ≠ cErrHash by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).2.1, hDeltaI, h4B_S1]
    by_cases h : pTileI.bottom = tNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        max_eq_left]; linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        show 1 * δ + -1 * 0 = δ by ring, max_eq_right hδPos.le]
  have h4C_S2 : (vs4C.getD i []).getD cS2 0 = max 0 (botD - diffCol) := by
    rw [h4C_ev cS2 (by decide)]
    simp only [show cS2 ∈ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS2 ≠ cErrHash by decide,
      show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4B_S2, h4B_S0]; exact congrArg (max 0) (by dsimp only [botD]; ring)
  have h4C_S3 : (vs4C.getD i []).getD cS3 0 =
      if xU i = 0 ∧ pIsTileI ∧ pTileI.left ≠ 0 then δ else 0 := by
    rw [h4C_ev cS3 (by decide)]
    simp only [show cS3 ∈ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS3 ≠ cErrHash by decide,
      show cS3 ≠ cS1 by decide, show cS3 ≠ cS2 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4B_S3, (hKeep3 i hi cU (by decide) (by decide)).2.1, hUI]
    by_cases hx0 : xU i = 0 <;> by_cases hl : pIsTileI ∧ pTileI.left ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hx0, hl⟩), hx0, Nat.cast_zero, zero_mul,
        show 1 * δ + -1 * 0 = δ by ring, max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hl h.2), hx0, Nat.cast_zero, zero_mul]
      norm_num
    · have hge : (1 : ℚ) ≤ (xU i : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hl),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx0 h.1), max_eq_left]
      nlinarith only [hge, hδPos]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hl h.2), max_eq_left]
      dsimp only [uI] at huI0; linarith only [huI0]
  have h4C_S4 : (vs4C.getD i []).getD cS4 0 =
      if xU i = W - 1 ∧ pIsTileI ∧ pTileI.right ≠ 0 then δ else 0 := by
    rw [h4C_ev cS4 (by decide)]
    simp only [show cS4 ∈ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS4 ≠ cErrHash by decide,
      show cS4 ≠ cS1 by decide, show cS4 ≠ cS2 by decide, show cS4 ≠ cS3 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4B_S4, (hKeep3 i hi cDelta (by decide) (by decide)).2.1,
      (hKeep3 i hi cU (by decide) (by decide)).2.1, hDeltaI, hUI]
    have hxlt := hxU_lt i hi
    by_cases hlast : xU i = W - 1 <;> by_cases hr : pIsTileI ∧ pTileI.right ≠ 0
    · have h1 : (xU i : ℚ) * δ + δ = 1 := by
        have hq : (xU i : ℚ) + 1 = (W : ℚ) := by exact_mod_cast (show xU i + 1 = W by omega)
        nlinarith only [hq, hWδ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hlast, hr⟩),
        show 1 * δ + (1 * δ + 1 * ((xU i : ℚ) * δ)) + -1 = δ by linarith only [h1],
        max_eq_right hδPos.le]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hr h.2), max_eq_left]
      dsimp only [uI] at huI1; linarith only [huI1]
    · have hle : (xU i : ℚ) + 2 ≤ (W : ℚ) := by exact_mod_cast (show xU i + 2 ≤ W by omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hr),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hlast h.1), max_eq_left]
      nlinarith only [hle, hWδ, hδPos]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hr h.2), max_eq_left]
      dsimp only [uI] at huI1; linarith only [huI1]
  have h4C_S5 : (vs4C.getD i []).getD cS5 0 = if xU i = W - 1 then nRightD else 0 := by
    rw [h4C_ev cS5 (by decide)]
    simp only [show cS5 ∈ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS5 ≠ cErrHash by decide,
      show cS5 ≠ cS1 by decide, show cS5 ≠ cS2 by decide, show cS5 ≠ cS3 by decide,
      show cS5 ≠ cS4 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h4B_S5, (hKeep3 i hi cDelta (by decide) (by decide)).2.1,
      (hKeep3 i hi cU (by decide) (by decide)).2.1, hDeltaI, hUI]
    have hxlt := hxU_lt i hi
    have hnr0 : 0 ≤ nRightD := by dsimp only [nRightD]; split_ifs <;> linarith only [hδPos]
    have hnrD : nRightD ≤ δ := by dsimp only [nRightD]; split_ifs <;> linarith only [hδPos]
    by_cases hlast : xU i = W - 1
    · have h1 : (xU i : ℚ) * δ + δ = 1 := by
        have hq : (xU i : ℚ) + 1 = (W : ℚ) := by exact_mod_cast (show xU i + 1 = W by omega)
        nlinarith only [hq, hWδ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlast)]
      have harg : 1 * nRightD + (1 * δ + 1 * ((xU i : ℚ) * δ)) + -1 = nRightD := by
        linarith only [h1]
      exact (congrArg (max 0) harg).trans (max_eq_right hnr0)
    · have hle : (xU i : ℚ) + 2 ≤ (W : ℚ) := by exact_mod_cast (show xU i + 2 ≤ W by omega)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlast)]
      exact max_eq_left (by nlinarith only [hle, hWδ, hδPos, hnrD])
  have h4C_S6 : (vs4C.getD i []).getD cS6 0 = if xU i = 0 then δ else 0 := by
    rw [h4C_ev cS6 (by decide)]
    simp only [show cS6 ∈ [cS1, cS2, cS3, cS4, cS5, cS6] by decide, show cS6 ≠ cErrHash by decide,
      show cS6 ≠ cS1 by decide, show cS6 ≠ cS2 by decide, show cS6 ≠ cS3 by decide,
      show cS6 ≠ cS4 by decide, show cS6 ≠ cS5 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(hKeep3 i hi cDelta (by decide) (by decide)).2.1,
      (hKeep3 i hi cU (by decide) (by decide)).2.1, hDeltaI, hUI]
    by_cases hx0 : xU i = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), hx0, Nat.cast_zero, zero_mul,
        show 1 * δ + -1 * 0 = δ by ring, max_eq_right hδPos.le]
    · have hge : (1 : ℚ) ≤ (xU i : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx0), max_eq_left]
      nlinarith only [hge, hδPos]
  refine ⟨diffCol, tNat, hDiffNN, hDiff0orD, hVertNone, fun jv hjv hjv2 hjvx hjvMax ↦ ?_,
    h4C_errH, h4C_S0, h4C_S1, h4C_S2, h4C_S3, h4C_S4, h4C_S5, h4C_S6⟩
  obtain ⟨hd0, htopEq⟩ := hVertSome jv hjv hjv2 hjvx hjvMax
  exact ⟨hd0, by exact_mod_cast htNat.symm.trans htopEq⟩


end Papers.arxiv_2510_19315
