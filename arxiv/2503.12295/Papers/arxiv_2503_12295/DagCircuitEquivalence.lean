module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2503_12295.PolynomialCircuits

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# General Unbounded-Arity DAG Arithmetic Circuit Equivalence

Formalizes the general unbounded-arity DAG arithmetic circuit simulation theorem
(`thm:AC-BC-equiv-zoology`, `definitions.tex:197-204, 467-470`) via cyclic `BaseConv`
(`dagCircuit_to_cyclicBaseConv`) and strictly causal unrolling (`dagCircuit_to_baseConv`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».exists_layers_for_segmentedProd`: `3 * r`-layer cyclic `BaseConv`
  segmented parallel product over monotone segments.
* `Papers.«arxiv-2503.12295».dagCircuit_to_cyclicBaseConv`: simulates any unbounded-arity
  `(N * D, s, Δ, w)`-DAG arithmetic circuit (`1 ≤ D`) via `O((Δ + 1) * (log(w + N * D) + 1))`
  cyclic `BaseConv` layers of inner length `O(w + N * D)` and `(BB^*)^1_2` weights.
* `Papers.«arxiv-2503.12295».dagCircuit_to_baseConv`: combined strictly causal `BaseConv`
  simulation of any unbounded-arity `(N * D, s, Δ, w)`-DAG arithmetic circuit.

## Source correspondence

* `appendix/theorems/definitions.tex`: `def: circuit-tuple` (footnote 5), `thm:AC-BC-equiv-zoology`.
-/

public section

namespace Papers.arxiv_2503_12295

open scoped Matrix

/-! ### 1. `DagCircuit` Evaluation and Level Invariants -/

private theorem gateValsPrefix_of_le {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (x : Fin nIn → ℝ)
    (g : Fin C.numGates) :
    ∀ {m : ℕ}, g.1 < m → C.gateValsPrefix x m g = C.gateValsPrefix x (g.1 + 1) g
  | 0, hm => by omega
  | m + 1, hm => by
      by_cases hgm : g.1 = m
      · subst hgm; rfl
      · have hlt : g.1 < m := by omega
        have hrec := gateValsPrefix_of_le C x g hlt
        rw [DagCircuit.gateValsPrefix_succ, ite_eq_right hgm, hrec]

private theorem gateVal_eq {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (x : Fin nIn → ℝ)
    (g : Fin C.numGates) :
    C.gateVal x g =
      let vals := (C.gateInputs g).map (C.nodeRefVal x (C.gateVal x))
      match C.gateOp g with | .add => vals.sum | .mul => vals.prod := by
  have h1 : C.gateVal x g = C.gateValsPrefix x (g.1 + 1) g := by
    rw [DagCircuit.gateVal_def]; exact gateValsPrefix_of_le C x g g.isLt
  rw [h1, DagCircuit.gateValsPrefix_succ, ite_eq_left rfl]
  have hmap : (C.gateInputs g).map (C.nodeRefVal x (C.gateValsPrefix x g.1)) =
      (C.gateInputs g).map (C.nodeRefVal x (C.gateVal x)) := by
    refine List.map_congr_left fun u hu ↦ ?_
    rcases u with c | i | u
    · simp
    · simp
    · have ult : u.1 < g.1 := C.acyclic g u hu
      rw [DagCircuit.nodeRefVal_inr_inr, DagCircuit.nodeRefVal_inr_inr, DagCircuit.gateVal_def,
        gateValsPrefix_of_le C x u ult, ← gateValsPrefix_of_le C x u u.isLt]
  rw [hmap]; rfl

private theorem gateLevelPrefix_of_le {nIn nOut : ℕ} (C : DagCircuit nIn nOut)
    (g : Fin C.numGates) :
    ∀ {m : ℕ}, g.1 < m → C.gateLevelPrefix m g = C.gateLevelPrefix (g.1 + 1) g
  | 0, hm => by omega
  | m + 1, hm => by
      by_cases hgm : g.1 = m
      · subst hgm; rfl
      · have hlt : g.1 < m := by omega
        have hrec := gateLevelPrefix_of_le C g hlt
        rw [DagCircuit.gateLevelPrefix_succ, ite_eq_right hgm, hrec]

private theorem gateLevel_eq {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (g : Fin C.numGates) :
    C.gateLevel g = 1 + ((C.gateInputs g).map C.nodeLevel).foldr max 0 := by
  have h1 : C.gateLevel g = C.gateLevelPrefix (g.1 + 1) g := by
    rw [DagCircuit.gateLevel_def]; exact gateLevelPrefix_of_le C g g.isLt
  rw [h1, DagCircuit.gateLevelPrefix_succ, ite_eq_left rfl]
  have hmap : (C.gateInputs g).map (C.nodeRefLevel (C.gateLevelPrefix g.1)) =
      (C.gateInputs g).map C.nodeLevel := by
    refine List.map_congr_left fun u hu ↦ ?_
    rcases u with c | i | u
    · simp
    · simp
    · have ult : u.1 < g.1 := C.acyclic g u hu
      rw [DagCircuit.nodeLevel_def, DagCircuit.nodeRefLevel_inr_inr,
        DagCircuit.nodeRefLevel_inr_inr, DagCircuit.gateLevel_def,
        gateLevelPrefix_of_le C u ult, ← gateLevelPrefix_of_le C u u.isLt]
  rw [hmap]

private theorem le_foldr_max {α : Type*} (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_max_left _ _
      · exact le_trans (ih ha') (le_max_right _ _)

private theorem one_le_gateLevel {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (g : Fin C.numGates) :
    1 ≤ C.gateLevel g := by
  rw [gateLevel_eq]; omega

private theorem nodeLevel_lt_gateLevel {nIn nOut : ℕ} (C : DagCircuit nIn nOut)
    {g : Fin C.numGates} {u : Fin C.numConsts ⊕ Fin nIn ⊕ Fin C.numGates}
    (hu : u ∈ C.gateInputs g) : C.nodeLevel u < C.gateLevel g := by
  rw [gateLevel_eq]
  have := le_foldr_max (C.gateInputs g) C.nodeLevel hu; omega

private theorem nodeLevel_outputs_le_depth {nIn nOut : ℕ} (C : DagCircuit nIn nOut)
    (i : Fin nOut) : C.nodeLevel (C.outputs i) ≤ C.depth := by
  rw [DagCircuit.depth_def]
  exact Finset.le_sup (f := fun j : Fin nOut ↦ C.nodeLevel (C.outputs j)) (Finset.mem_univ i)

/-! ### 2. Segmented Parallel Product on `state32` -/

private theorem eval_block0_mask_keep {P D : ℕ} (X M sA sB : Matrix (Fin P) (Fin D) ℝ) :
    ({ W := 1, B₁ := 0, H := 0, B₂ := blockPut 0 M + blockOnes 15 + blockOnes 23 } :
      CyclicBaseConvLayer (32 * P) D).eval (state32 X sA sB) =
      state32 (Matrix.hadamard X M) sA sB := by
  ext r j; rw [CyclicBaseConvLayer.eval_apply]
  simp only [Matrix.add_apply, Matrix.mul_one, cyclicConv_zero_left, zero_add, state32_apply,
    blockPut_apply, blockOnes_apply, Matrix.hadamard_apply]
  split_ifs <;> first | (exfalso; omega) | simp_all

private theorem eval_block0_addConst_keep {P D : ℕ} (X C sA sB : Matrix (Fin P) (Fin D) ℝ) :
    ({ W := 1, B₁ := blockPut 0 C, H := 0,
       B₂ := blockOnes 0 + blockOnes 15 + blockOnes 23 } :
      CyclicBaseConvLayer (32 * P) D).eval (state32 X sA sB) =
      state32 (X + C) sA sB := by
  ext r j; rw [CyclicBaseConvLayer.eval_apply]
  simp only [Matrix.add_apply, Matrix.mul_one, cyclicConv_zero_left, zero_add, state32_apply,
    blockPut_apply, blockOnes_apply]
  split_ifs <;> first | (exfalso; omega) | simp_all

private theorem blockOnes_of_mem {P D : ℕ} (b : ℕ) {r : Fin (32 * P)} {j : Fin D}
    (h1 : b * P ≤ r.1) (h2 : r.1 < (b + 1) * P) :
    (blockOnes b : Matrix (Fin (32 * P)) (Fin D) ℝ) r j = 1 := by simp [blockOnes_apply, h1, h2]

private theorem blockOnes_of_not {P D : ℕ} (b : ℕ) {r : Fin (32 * P)} {j : Fin D}
    (h : ¬ (b * P ≤ r.1 ∧ r.1 < (b + 1) * P)) :
    (blockOnes b : Matrix (Fin (32 * P)) (Fin D) ℝ) r j = 0 := by simp [blockOnes_apply, h]

private theorem blockRowMask_of_mem {P D : ℕ} (b : ℕ) (v : Fin P → ℝ)
    {r : Fin (32 * P)} {j : Fin D} (h1 : b * P ≤ r.1) (h2 : r.1 < (b + 1) * P) :
    (blockRowMask b v : Matrix (Fin (32 * P)) (Fin D) ℝ) r j =
      v ⟨r.1 - b * P, Nat.sub_lt_left_of_lt_add h1 (lt_of_lt_of_eq h2 (Nat.add_one_mul b P))⟩ := by
  simp [blockRowMask_apply, h1, h2]

private theorem blockRowMask_of_not {P D : ℕ} (b : ℕ) (v : Fin P → ℝ)
    {r : Fin (32 * P)} {j : Fin D} (h : ¬ (b * P ≤ r.1 ∧ r.1 < (b + 1) * P)) :
    (blockRowMask b v : Matrix (Fin (32 * P)) (Fin D) ℝ) r j = 0 := by
  simp [blockRowMask_apply, h]

private theorem blockPut_of_mem {P D : ℕ} (b : ℕ) (A : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (h1 : b * P ≤ r.1) (h2 : r.1 < (b + 1) * P) :
    blockPut b A r j = A ⟨r.1 - b * P,
      Nat.sub_lt_left_of_lt_add h1 (lt_of_lt_of_eq h2 (Nat.add_one_mul b P))⟩ j := by
  simp [blockPut_apply, h1, h2]

private theorem blockPut_of_not {P D : ℕ} (b : ℕ) (A : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (h : ¬ (b * P ≤ r.1 ∧ r.1 < (b + 1) * P)) :
    blockPut b A r j = 0 := by simp [blockPut_apply, h]

private theorem blockPut4_0 {P D : ℕ} (A B C E : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (h0 : r.1 < P) :
    blockPut 0 A r j + blockPut 2 B r j + blockPut 15 C r j + blockPut 23 E r j =
      A ⟨r.1, h0⟩ j := by
  rw [blockPut_of_mem 0 A r j (by omega) (by omega), blockPut_of_not 2 B r j (by omega),
    blockPut_of_not 15 C r j (by omega), blockPut_of_not 23 E r j (by omega),
    add_zero, add_zero, add_zero]
  congr 1; exact Fin.ext (by dsimp; omega)

private theorem blockPut4_2 {P D : ℕ} (A B C E : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (hlo : 2 * P ≤ r.1) (hhi : r.1 < 3 * P) :
    blockPut 0 A r j + blockPut 2 B r j + blockPut 15 C r j + blockPut 23 E r j =
      B ⟨r.1 - 2 * P, by omega⟩ j := by
  rw [blockPut_of_not 0 A r j (by omega), blockPut_of_mem 2 B r j hlo (by omega),
    blockPut_of_not 15 C r j (by omega), blockPut_of_not 23 E r j (by omega),
    zero_add, add_zero, add_zero]

private theorem blockPut4_15 {P D : ℕ} (A B C E : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (hlo : 15 * P ≤ r.1) (hhi : r.1 < 16 * P) :
    blockPut 0 A r j + blockPut 2 B r j + blockPut 15 C r j + blockPut 23 E r j =
      C ⟨r.1 - 15 * P, by omega⟩ j := by
  rw [blockPut_of_not 0 A r j (by omega), blockPut_of_not 2 B r j (by omega),
    blockPut_of_mem 15 C r j hlo (by omega), blockPut_of_not 23 E r j (by omega),
    zero_add, zero_add, add_zero]

private theorem blockPut4_23 {P D : ℕ} (A B C E : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (hlo : 23 * P ≤ r.1) (hhi : r.1 < 24 * P) :
    blockPut 0 A r j + blockPut 2 B r j + blockPut 15 C r j + blockPut 23 E r j =
      E ⟨r.1 - 23 * P, by omega⟩ j := by
  rw [blockPut_of_not 0 A r j (by omega), blockPut_of_not 2 B r j (by omega),
    blockPut_of_not 15 C r j (by omega), blockPut_of_mem 23 E r j hlo (by omega),
    zero_add, zero_add, zero_add]

private theorem blockPut4_else {P D : ℕ} (A B C E : Matrix (Fin P) (Fin D) ℝ)
    (r : Fin (32 * P)) (j : Fin D) (h0 : ¬ r.1 < P)
    (h2 : ¬ (2 * P ≤ r.1 ∧ r.1 < 3 * P)) (h15 : ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P))
    (h23 : ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P)) :
    blockPut 0 A r j + blockPut 2 B r j + blockPut 15 C r j + blockPut 23 E r j = 0 := by
  rw [blockPut_of_not 0 A r j (by omega), blockPut_of_not 2 B r j (by omega),
    blockPut_of_not 15 C r j (by omega), blockPut_of_not 23 E r j (by omega),
    zero_add, zero_add, zero_add]

private def save0To23Layer {P D : ℕ} : CyclicBaseConvLayer (32 * P) D where
  W := 0
  B₁ := blockOnes 0 + blockOnes 15 + blockOnes 23
  H := rowDelta 0 + rowDelta (23 * P)
  B₂ := 0

private theorem save0To23Layer_eval {P D : ℕ} (hP : 1 ≤ P) (x sA : Matrix (Fin P) (Fin D) ℝ) :
    (save0To23Layer : CyclicBaseConvLayer (32 * P) D).eval (state32 x sA 0) =
      state32 x sA x := by
  have hk0 : 0 < 32 * P := by omega
  have hk23 : 23 * P < 32 * P := by omega
  ext r j; rw [CyclicBaseConvLayer.eval_apply]
  simp only [save0To23Layer, Matrix.mul_zero, Matrix.zero_apply, Matrix.add_apply,
    cyclicConv_add_left]
  by_cases hr0 : r.1 < P
  · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
      cyclicConv_rowDelta_of_lt (23 * P) hk23 _ (by omega) j,
      state32_block0 (by omega) (by omega),
      state32_of_disj (by omega) (by omega) (by omega) (by omega), state32_block0 r.isLt hr0,
      blockOnes_of_mem 0 (by omega) (by omega), blockOnes_of_not 15 (by omega),
      blockOnes_of_not 23 (by omega),
      show (⟨r.1 - 0, by omega⟩ : Fin P) = ⟨r.1, hr0⟩ from Fin.ext rfl]
    ring
  · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
    · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
        cyclicConv_rowDelta_of_lt (23 * P) hk23 _ (by omega) j,
        state32_block15 (by omega) (by omega) (by omega),
        state32_of_disj (by omega) (by omega) (by omega) (by omega),
        state32_block15 r.isLt hr15.1 hr15.2, blockOnes_of_not 0 (by omega),
        blockOnes_of_mem 15 hr15.1 (by omega), blockOnes_of_not 23 (by omega),
        show (⟨r.1 - 0 - 15 * P, by omega⟩ : Fin P) = ⟨r.1 - 15 * P, by omega⟩ from Fin.ext rfl]
      ring
    · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
      · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
          cyclicConv_rowDelta_of_le (23 * P) hk23 _ hr23.1 j,
          state32_block23 (by omega) (by omega) (by omega), state32_block0 (by omega) (by omega),
          state32_block23 r.isLt hr23.1 hr23.2, blockOnes_of_not 0 (by omega),
          blockOnes_of_not 15 (by omega), blockOnes_of_mem 23 hr23.1 (by omega), Matrix.zero_apply]
        ring
      · rw [state32_of_disj r.isLt hr0 hr15 hr23, blockOnes_of_not 0 (by omega),
          blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega)]; ring

private def merge0To15And23To0Layers {P D : ℕ} : List (CyclicBaseConvLayer (32 * P) D) :=
  [ { W := 0, B₁ := blockOnes 15 + blockOnes 23,
      H := rowDelta 0 + rowDelta (15 * P), B₂ := 0 },
    { W := 0, B₁ := blockOnes 0 + blockOnes 15,
      H := rowDelta 0 + rowDelta (9 * P), B₂ := 0 } ]

private theorem merge0To15And23To0Layers_inKaleidoscope {P D : ℕ}
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ merge0To15And23To0Layers) :
    InKaleidoscope 1 2 L.W := by
  simp only [merge0To15And23To0Layers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> exact zero_inKaleidoscope D

private theorem evalCyclicLayerList_merge0To15And23To0 {P D : ℕ} (hP : 1 ≤ P)
    (y sA x : Matrix (Fin P) (Fin D) ℝ) :
    evalCyclicLayerList merge0To15And23To0Layers (state32 y sA x) = state32 x (y + sA) 0 := by
  have hk0 : 0 < 32 * P := by omega
  have hk9 : 9 * P < 32 * P := by omega
  have hk15 : 15 * P < 32 * P := by omega
  let L1 : CyclicBaseConvLayer (32 * P) D :=
    { W := 0, B₁ := blockOnes 15 + blockOnes 23, H := rowDelta 0 + rowDelta (15 * P), B₂ := 0 }
  let L2 : CyclicBaseConvLayer (32 * P) D :=
    { W := 0, B₁ := blockOnes 0 + blockOnes 15, H := rowDelta 0 + rowDelta (9 * P), B₂ := 0 }
  have h1 : L1.eval (state32 y sA x) = state32 0 (y + sA) x := by
    ext r j; rw [CyclicBaseConvLayer.eval_apply]
    simp only [L1, Matrix.mul_zero, Matrix.zero_apply, Matrix.add_apply, cyclicConv_add_left]
    by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
    · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
        cyclicConv_rowDelta_of_le (15 * P) hk15 _ hr15.1 j,
        state32_block15 (by omega) (by omega) (by omega), state32_block0 (by omega) (by omega),
        state32_block15 r.isLt hr15.1 hr15.2, blockOnes_of_mem 15 hr15.1 (by omega),
        blockOnes_of_not 23 (by omega),
        show (⟨r.1 - 0 - 15 * P, by omega⟩ : Fin P) = ⟨r.1 - 15 * P, by omega⟩ from Fin.ext rfl]
      simp; ring
    · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
      · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
          cyclicConv_rowDelta_of_le (15 * P) hk15 _ (by omega) j,
          state32_block23 (by omega) (by omega) (by omega),
          state32_of_disj (by omega) (by omega) (by omega) (by omega),
          state32_block23 r.isLt hr23.1 hr23.2, blockOnes_of_not 15 (by omega),
          blockOnes_of_mem 23 hr23.1 (by omega),
          show (⟨r.1 - 0 - 23 * P, by omega⟩ : Fin P) = ⟨r.1 - 23 * P, by omega⟩ from Fin.ext rfl]
        ring
      · rw [blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega)]
        simp [state32_apply, hr15, hr23]
  have h2 : L2.eval (state32 0 (y + sA) x) = state32 x (y + sA) 0 := by
    ext r j; rw [CyclicBaseConvLayer.eval_apply]
    simp only [L2, Matrix.mul_zero, Matrix.zero_apply, Matrix.add_apply, cyclicConv_add_left]
    by_cases hr0 : r.1 < P
    · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
        cyclicConv_rowDelta_of_lt (9 * P) hk9 _ (by omega) j,
        state32_block0 (by omega) (by omega), state32_block23 (by omega) (by omega) (by omega),
        state32_block0 r.isLt hr0, blockOnes_of_mem 0 (by omega) (by omega),
        blockOnes_of_not 15 (by omega), Matrix.zero_apply]
      simp only [zero_add, add_zero, one_mul]; congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
      · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
          cyclicConv_rowDelta_of_le (9 * P) hk9 _ (by omega) j,
          state32_block15 (by omega) (by omega) (by omega),
          state32_of_disj (by omega) (by omega) (by omega) (by omega),
          state32_block15 r.isLt hr15.1 hr15.2, blockOnes_of_not 0 (by omega),
          blockOnes_of_mem 15 hr15.1 (by omega),
          show (⟨r.1 - 0 - 15 * P, by omega⟩ : Fin P) = ⟨r.1 - 15 * P, by omega⟩ from Fin.ext rfl]
        ring
      · rw [blockOnes_of_not 0 (by omega), blockOnes_of_not 15 (by omega)]
        simp [state32_apply, hr0, hr15]
  rw [merge0To15And23To0Layers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_nil]
  change L2.eval (L1.eval (state32 y sA x)) = _; rw [h1, h2]

private def move15To0Layer {P D : ℕ} : CyclicBaseConvLayer (32 * P) D :=
  ⟨0, blockOnes 0, rowDelta (17 * P), 0⟩

private theorem move15To0Layer_eval {P D : ℕ} (hP : 1 ≤ P) (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    (move15To0Layer : CyclicBaseConvLayer (32 * P) D).eval (state32 x sA sB) = state32 sA 0 0 := by
  have hk17 : 17 * P < 32 * P := by omega
  ext r j; rw [CyclicBaseConvLayer.eval_apply]
  simp only [move15To0Layer, Matrix.mul_zero, Matrix.zero_apply, zero_add, add_zero]
  by_cases hr0 : r.1 < P
  · rw [cyclicConv_rowDelta_of_lt (17 * P) hk17 _ (by omega) j,
      state32_block15 (by omega) (by omega) (by omega), state32_block0 r.isLt hr0,
      blockOnes_of_mem 0 (by omega) (by omega), one_mul]
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [blockOnes_of_not 0 (by omega), zero_mul]; simp [state32_apply, hr0]

private def mulStep1 {P D : ℕ} (s : ℕ) (mask : Fin P → ℝ) : CyclicBaseConvLayer (32 * P) D :=
  ⟨0, blockOnes 4 + blockRowMask 5 mask + blockRowMask 8 (fun i ↦ 1 - mask i) +
    blockOnes 15 + blockOnes 23, rowDelta 0 + rowDelta (4 * P) + rowDelta (5 * P + s),
    blockOnes 8⟩

private def mulStep2 {P D : ℕ} : CyclicBaseConvLayer (32 * P) D :=
  ⟨0, blockOnes 0 + blockOnes 2 + blockOnes 15 + blockOnes 23,
    rowDelta 0 + rowDelta (26 * P) + rowDelta (28 * P) + rowDelta (29 * P), 0⟩

private def mulStep3 {P D : ℕ} : CyclicBaseConvLayer (32 * P) D :=
  ⟨1, 0, rowDelta (30 * P), blockOnes 15 + blockOnes 23⟩

private def mulStep3Layers {P D : ℕ} (s : ℕ) (mask : Fin P → ℝ) :
    List (CyclicBaseConvLayer (32 * P) D) :=
  [mulStep1 s mask, mulStep2, mulStep3]

private theorem mulStep3Layers_inKaleidoscope {P D : ℕ} (s : ℕ) (mask : Fin P → ℝ)
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ mulStep3Layers s mask) :
    InKaleidoscope 1 2 L.W := by
  simp only [mulStep3Layers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl <;>
    first | exact zero_inKaleidoscope D | exact one_inKaleidoscope D

private def mulStep1Out {P D : ℕ} (s : ℕ) (mask : Fin P → ℝ)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) : Matrix (Fin (32 * P)) (Fin D) ℝ :=
  Matrix.of fun r j ↦
    if hr4 : 4 * P ≤ r.1 ∧ r.1 < 5 * P then x ⟨r.1 - 4 * P, by omega⟩ j
    else if hr5 : 5 * P ≤ r.1 ∧ r.1 < 6 * P then
      if s ≤ r.1 - 5 * P then mask ⟨r.1 - 5 * P, by omega⟩ * x ⟨r.1 - 5 * P - s, by omega⟩ j
      else 0
    else if hr8 : 8 * P ≤ r.1 ∧ r.1 < 9 * P then 1 - mask ⟨r.1 - 8 * P, by omega⟩
    else if hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P then sA ⟨r.1 - 15 * P, by omega⟩ j
    else if hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P then sB ⟨r.1 - 23 * P, by omega⟩ j
    else 0

private theorem mulStep1_eval {P D : ℕ} (hP : 1 ≤ P) {s : ℕ} (hs1 : 1 ≤ s) (hsP : s < P)
    (mask : Fin P → ℝ) (hmask0 : ∀ i : Fin P, i.1 < s → mask i = 0)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    (mulStep1 s mask).eval (state32 x sA sB) = mulStep1Out s mask x sA sB := by
  have hk0 : 0 < 32 * P := by omega
  have hk4 : 4 * P < 32 * P := by omega
  have hk5 : 5 * P + s < 32 * P := by omega
  ext r j; rw [CyclicBaseConvLayer.eval_apply]
  simp only [mulStep1, Matrix.mul_zero, Matrix.zero_apply, Matrix.add_apply, cyclicConv_add_left,
    mulStep1Out, Matrix.of_apply]
  by_cases hr4 : 4 * P ≤ r.1 ∧ r.1 < 5 * P
  · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
      cyclicConv_rowDelta_of_le (4 * P) hk4 _ hr4.1 j,
      cyclicConv_rowDelta_of_lt (5 * P + s) hk5 _ (by omega) j,
      state32_of_disj (by omega) (by omega) (by omega) (by omega),
      state32_block0 (by omega) (by omega),
      state32_of_disj (by omega) (by omega) (by omega) (by omega),
      blockOnes_of_mem 4 hr4.1 (by omega), blockRowMask_of_not 5 _ (by omega),
      blockRowMask_of_not 8 _ (by omega), blockOnes_of_not 15 (by omega),
      blockOnes_of_not 23 (by omega), blockOnes_of_not 8 (by omega)]
    simp [hr4]
  · by_cases hr5 : 5 * P ≤ r.1 ∧ r.1 < 6 * P
    · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
        cyclicConv_rowDelta_of_le (4 * P) hk4 _ (by omega) j,
        state32_of_disj (by omega) (by omega) (by omega) (by omega),
        state32_of_disj (by omega) (by omega) (by omega) (by omega),
        blockOnes_of_not 4 (by omega), blockRowMask_of_mem 5 mask hr5.1 (by omega),
        blockRowMask_of_not 8 _ (by omega), blockOnes_of_not 15 (by omega),
        blockOnes_of_not 23 (by omega), blockOnes_of_not 8 (by omega)]
      by_cases hs : s ≤ r.1 - 5 * P
      · rw [cyclicConv_rowDelta_of_le (5 * P + s) hk5 _ (by omega) j,
          state32_block0 (by omega) (by omega), show (⟨r.1 - (5 * P + s), by omega⟩ : Fin P) =
            ⟨r.1 - 5 * P - s, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [hr4, hr5, hs]
      · rw [cyclicConv_rowDelta_of_lt (5 * P + s) hk5 _ (by omega) j,
          state32_of_disj (by omega) (by omega) (by omega) (by omega)]
        have hm0 := hmask0 ⟨r.1 - 5 * P, by omega⟩ (by dsimp; omega)
        simp [hr4, hr5, hs, hm0]
    · by_cases hr8 : 8 * P ≤ r.1 ∧ r.1 < 9 * P
      · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
          cyclicConv_rowDelta_of_le (4 * P) hk4 _ (by omega) j,
          cyclicConv_rowDelta_of_le (5 * P + s) hk5 _ (by omega) j,
          state32_of_disj (by omega) (by omega) (by omega) (by omega),
          state32_of_disj (by omega) (by omega) (by omega) (by omega),
          state32_of_disj (by omega) (by omega) (by omega) (by omega),
          blockOnes_of_not 4 (by omega), blockRowMask_of_not 5 _ (by omega),
          blockRowMask_of_mem 8 (fun i ↦ 1 - mask i) hr8.1 (by omega),
          blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega),
          blockOnes_of_mem 8 hr8.1 (by omega)]
        simp [hr4, hr5, hr8]
      · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
        · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
            cyclicConv_rowDelta_of_le (4 * P) hk4 _ (by omega) j,
            cyclicConv_rowDelta_of_le (5 * P + s) hk5 _ (by omega) j,
            state32_block15 (by omega) (by omega) (by omega),
            state32_of_disj (by omega) (by omega) (by omega) (by omega),
            state32_of_disj (by omega) (by omega) (by omega) (by omega),
            blockOnes_of_not 4 (by omega), blockRowMask_of_not 5 _ (by omega),
            blockRowMask_of_not 8 _ (by omega), blockOnes_of_mem 15 hr15.1 (by omega),
            blockOnes_of_not 23 (by omega), blockOnes_of_not 8 (by omega),
            show (⟨r.1 - 0 - 15 * P, by omega⟩ : Fin P) = ⟨r.1 - 15 * P, by omega⟩ from Fin.ext rfl]
          simp [hr4, hr5, hr8, hr15]
        · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
          · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
              cyclicConv_rowDelta_of_le (4 * P) hk4 _ (by omega) j,
              cyclicConv_rowDelta_of_le (5 * P + s) hk5 _ (by omega) j,
              state32_block23 (by omega) (by omega) (by omega),
              state32_of_disj (by omega) (by omega) (by omega) (by omega),
              state32_of_disj (by omega) (by omega) (by omega) (by omega),
              blockOnes_of_not 4 (by omega), blockRowMask_of_not 5 _ (by omega),
              blockRowMask_of_not 8 _ (by omega), blockOnes_of_not 15 (by omega),
              blockOnes_of_mem 23 hr23.1 (by omega), blockOnes_of_not 8 (by omega),
              show (⟨r.1 - 0 - 23 * P, by omega⟩ : Fin P) = ⟨r.1 - 23 * P, by omega⟩ from
                Fin.ext rfl]
            simp [hr4, hr5, hr8, hr15, hr23]
          · rw [blockOnes_of_not 4 (by omega), blockRowMask_of_not 5 _ (by omega),
              blockRowMask_of_not 8 _ (by omega), blockOnes_of_not 15 (by omega),
              blockOnes_of_not 23 (by omega), blockOnes_of_not 8 (by omega)]
            simp [hr4, hr5, hr8, hr15, hr23]

private theorem mulStep1Out_eq_zero {P D : ℕ} {s : ℕ} {mask : Fin P → ℝ}
    {x sA sB : Matrix (Fin P) (Fin D) ℝ} {q : ℕ} (hq : q < 32 * P)
    (h : q < 4 * P ∨ (6 * P ≤ q ∧ q < 8 * P) ∨ (9 * P ≤ q ∧ q < 15 * P) ∨
      (16 * P ≤ q ∧ q < 23 * P) ∨ 24 * P ≤ q) (j : Fin D) :
    mulStep1Out s mask x sA sB ⟨q, hq⟩ j = 0 := by
  simp only [mulStep1Out, Matrix.of_apply]; split_ifs <;> first | rfl | (exfalso; omega)

private theorem evalCyclicLayerList_mulStep3Layers {P D : ℕ} (hP : 1 ≤ P) {s : ℕ} (hs1 : 1 ≤ s)
    (hsP : s < P) (mask : Fin P → ℝ) (hmask0 : ∀ i : Fin P, i.1 < s → mask i = 0)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    evalCyclicLayerList (mulStep3Layers s mask) (state32 x sA sB) =
      state32 (Matrix.of fun i j ↦
        x i j * (if hs : s ≤ i.1 then
          mask i * x ⟨i.1 - s, by omega⟩ j + (1 - mask i) else 1)) sA sB := by
  have hk0 : 0 < 32 * P := by omega
  have hk26 : 26 * P < 32 * P := by omega
  have hk28 : 28 * P < 32 * P := by omega
  have hk29 : 29 * P < 32 * P := by omega
  have hk30 : 30 * P < 32 * P := by omega
  let y : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i j ↦
    if hs : s ≤ i.1 then mask i * x ⟨i.1 - s, by omega⟩ j + (1 - mask i) else 1
  have h2 : (mulStep2 : CyclicBaseConvLayer (32 * P) D).eval (mulStep1Out s mask x sA sB) =
      blockPut 0 x + blockPut 2 y + blockPut 15 sA + blockPut 23 sB := by
    ext r j; rw [CyclicBaseConvLayer.eval_apply]
    simp only [mulStep2, Matrix.mul_zero, Matrix.zero_apply, Matrix.add_apply, cyclicConv_add_left]
    by_cases hr0 : r.1 < P
    · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
        cyclicConv_rowDelta_of_lt (26 * P) hk26 _ (by omega) j,
        cyclicConv_rowDelta_of_lt (28 * P) hk28 _ (by omega) j,
        cyclicConv_rowDelta_of_lt (29 * P) hk29 _ (by omega) j,
        mulStep1Out_eq_zero (q := r.1 - 0) (by omega) (by omega),
        mulStep1Out_eq_zero (q := r.1 + 32 * P - 26 * P) (by omega) (by omega),
        mulStep1Out_eq_zero (q := r.1 + 32 * P - 29 * P) (by omega) (by omega),
        blockOnes_of_mem 0 (by omega) (by omega), blockOnes_of_not 2 (by omega),
        blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega),
        blockPut4_0 x y sA sB r j hr0]
      simp [mulStep1Out,
        show 4 * P ≤ r.1 + 32 * P - 28 * P ∧ r.1 + 32 * P - 28 * P < 5 * P by omega,
        show (⟨r.1 + 32 * P - 28 * P - 4 * P, by omega⟩ : Fin P) = ⟨r.1, hr0⟩ from
          Fin.ext (by dsimp; omega)]
    · by_cases hr2 : 2 * P ≤ r.1 ∧ r.1 < 3 * P
      · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
          cyclicConv_rowDelta_of_lt (26 * P) hk26 _ (by omega) j,
          cyclicConv_rowDelta_of_lt (28 * P) hk28 _ (by omega) j,
          cyclicConv_rowDelta_of_lt (29 * P) hk29 _ (by omega) j,
          mulStep1Out_eq_zero (q := r.1 - 0) (by omega) (by omega),
          mulStep1Out_eq_zero (q := r.1 + 32 * P - 28 * P) (by omega) (by omega),
          blockOnes_of_not 0 (by omega), blockOnes_of_mem 2 hr2.1 (by omega),
          blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega),
          blockPut4_2 x y sA sB r j hr2.1 hr2.2]
        let i : Fin P := ⟨r.1 - 2 * P, by omega⟩
        have h5 : mulStep1Out s mask x sA sB ⟨r.1 + 32 * P - 29 * P, by omega⟩ j =
            if s ≤ i.1 then mask i * x ⟨i.1 - s, by omega⟩ j else 0 := by
          simp only [mulStep1Out, Matrix.of_apply,
            show ¬ (4 * P ≤ r.1 + 32 * P - 29 * P ∧ r.1 + 32 * P - 29 * P < 5 * P) by omega,
            show 5 * P ≤ r.1 + 32 * P - 29 * P ∧ r.1 + 32 * P - 29 * P < 6 * P by omega,
            and_self, ↓reduceDIte, show r.1 + 32 * P - 29 * P - 5 * P = i.1 by dsimp [i]; omega,
            Fin.eta]
        have h8 : mulStep1Out s mask x sA sB ⟨r.1 + 32 * P - 26 * P, by omega⟩ j = 1 - mask i := by
          simp only [mulStep1Out, Matrix.of_apply,
            show ¬ (4 * P ≤ r.1 + 32 * P - 26 * P ∧ r.1 + 32 * P - 26 * P < 5 * P) by omega,
            show ¬ (5 * P ≤ r.1 + 32 * P - 26 * P ∧ r.1 + 32 * P - 26 * P < 6 * P) by omega,
            show 8 * P ≤ r.1 + 32 * P - 26 * P ∧ r.1 + 32 * P - 26 * P < 9 * P by omega,
            and_self, ↓reduceDIte, show (⟨r.1 + 32 * P - 26 * P - 8 * P, by omega⟩ : Fin P) = i from
              Fin.ext (by dsimp [i]; omega)]
        rw [h5, h8]; by_cases hsi : s ≤ i.1
        · simp only [hsi, ↓reduceIte, y, Matrix.of_apply, ↓reduceDIte, i]; ring
        · have hm0 := hmask0 i (Nat.lt_of_not_ge hsi)
          simp only [hsi, ↓reduceIte, y, Matrix.of_apply, ↓reduceDIte, i, hm0]; ring
      · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
        · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
            cyclicConv_rowDelta_of_lt (26 * P) hk26 _ (by omega) j,
            cyclicConv_rowDelta_of_lt (28 * P) hk28 _ (by omega) j,
            cyclicConv_rowDelta_of_lt (29 * P) hk29 _ (by omega) j,
            mulStep1Out_eq_zero (q := r.1 + 32 * P - 26 * P) (by omega) (by omega),
            mulStep1Out_eq_zero (q := r.1 + 32 * P - 28 * P) (by omega) (by omega),
            mulStep1Out_eq_zero (q := r.1 + 32 * P - 29 * P) (by omega) (by omega),
            blockOnes_of_not 0 (by omega), blockOnes_of_not 2 (by omega),
            blockOnes_of_mem 15 hr15.1 (by omega), blockOnes_of_not 23 (by omega),
            blockPut4_15 x y sA sB r j hr15.1 hr15.2]
          simp [mulStep1Out, hr15, show ¬ (4 * P ≤ r.1 ∧ r.1 < 5 * P) by omega,
            show ¬ (5 * P ≤ r.1 ∧ r.1 < 6 * P) by omega,
            show ¬ (8 * P ≤ r.1 ∧ r.1 < 9 * P) by omega]
        · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
          · rw [cyclicConv_rowDelta_of_le 0 hk0 _ (Nat.zero_le _) j,
              cyclicConv_rowDelta_of_lt (26 * P) hk26 _ (by omega) j,
              cyclicConv_rowDelta_of_lt (28 * P) hk28 _ (by omega) j,
              cyclicConv_rowDelta_of_lt (29 * P) hk29 _ (by omega) j,
              mulStep1Out_eq_zero (q := r.1 + 32 * P - 26 * P) (by omega) (by omega),
              mulStep1Out_eq_zero (q := r.1 + 32 * P - 28 * P) (by omega) (by omega),
              mulStep1Out_eq_zero (q := r.1 + 32 * P - 29 * P) (by omega) (by omega),
              blockOnes_of_not 0 (by omega), blockOnes_of_not 2 (by omega),
              blockOnes_of_not 15 (by omega), blockOnes_of_mem 23 hr23.1 (by omega),
              blockPut4_23 x y sA sB r j hr23.1 hr23.2]
            simp [mulStep1Out, hr23, show ¬ (4 * P ≤ r.1 ∧ r.1 < 5 * P) by omega,
              show ¬ (5 * P ≤ r.1 ∧ r.1 < 6 * P) by omega,
              show ¬ (8 * P ≤ r.1 ∧ r.1 < 9 * P) by omega,
              show ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) by omega]
          · rw [blockOnes_of_not 0 (by omega), blockOnes_of_not 2 (by omega),
              blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega),
              blockPut4_else x y sA sB r j hr0 hr2 hr15 hr23]; ring
  have h3 : (mulStep3 : CyclicBaseConvLayer (32 * P) D).eval
      (blockPut 0 x + blockPut 2 y + blockPut 15 sA + blockPut 23 sB) =
      state32 (Matrix.hadamard x y) sA sB := by
    ext r j; rw [CyclicBaseConvLayer.eval_apply]
    simp only [mulStep3, Matrix.mul_one, Matrix.zero_apply, Matrix.add_apply]
    by_cases hr0 : r.1 < P
    · rw [blockPut4_0 x y sA sB r j hr0, cyclicConv_rowDelta_of_lt (30 * P) hk30 _ (by omega) j,
        Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        blockPut4_2 x y sA sB _ j (by dsimp; omega) (by dsimp; omega),
        blockOnes_of_not 15 (by omega), blockOnes_of_not 23 (by omega), state32_block0 r.isLt hr0]
      simp only [Matrix.hadamard_apply, add_zero]; congr 2; exact Fin.ext (by dsimp; omega)
    · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
      · rw [blockPut4_15 x y sA sB r j hr15.1 hr15.2,
          cyclicConv_rowDelta_of_lt (30 * P) hk30 _ (by omega) j, Matrix.add_apply,
          Matrix.add_apply, Matrix.add_apply, blockPut4_else x y sA sB _ j
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
          blockOnes_of_mem 15 hr15.1 (by omega), blockOnes_of_not 23 (by omega),
          state32_block15 r.isLt hr15.1 hr15.2]; ring
      · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P
        · rw [blockPut4_23 x y sA sB r j hr23.1 hr23.2,
            cyclicConv_rowDelta_of_lt (30 * P) hk30 _ (by omega) j, Matrix.add_apply,
            Matrix.add_apply, Matrix.add_apply, blockPut4_else x y sA sB _ j
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
            blockOnes_of_not 15 (by omega), blockOnes_of_mem 23 hr23.1 (by omega),
            state32_block23 r.isLt hr23.1 hr23.2]; ring
        · rw [state32_of_disj r.isLt hr0 hr15 hr23, blockOnes_of_not 15 (by omega),
            blockOnes_of_not 23 (by omega)]
          by_cases hr2 : 2 * P ≤ r.1 ∧ r.1 < 3 * P
          · rw [blockPut4_2 x y sA sB r j hr2.1 hr2.2,
              cyclicConv_rowDelta_of_lt (30 * P) hk30 _ (by omega) j, Matrix.add_apply,
              Matrix.add_apply, Matrix.add_apply, blockPut4_else x y sA sB _ j
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; ring
          · rw [blockPut4_else x y sA sB r j hr0 hr2 hr15 hr23]; ring
  rw [mulStep3Layers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_cons, evalCyclicLayerList_nil]
  change mulStep3.eval (mulStep2.eval ((mulStep1 s mask).eval (state32 x sA sB))) = _
  rw [mulStep1_eval hP hs1 hsP mask hmask0, h2, h3]; rfl

/-- Realizes a monotone segmented prefix-product on block `0` of `state32 x sA sB` using `3 * r`
cyclic `BaseConv` layers with `(BB^*)^1_2` weights: slots with `isMul i = true` compute
`∏ k ∈ [segHead seg i .. i], x k c`, while slots with `isMul i = false` remain `x i c`. -/
theorem exists_layers_for_segmentedProd {r D : ℕ} (isMul : Fin (2 ^ r) → Bool)
    (seg : Fin (2 ^ r) → Fin (2 ^ r)) (hseg : Monotone seg)
    (hconst : ∀ a b, seg a = seg b → isMul a = isMul b) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 3 * r ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        evalCyclicLayerList ls (state32 x sA sB) =
          state32 (Matrix.of fun i c ↦
            if isMul i then
              ∏ k : Fin (2 ^ r), if (segHead seg i).1 ≤ k.1 ∧ k.1 ≤ i.1 then x k c else 1
            else x i c) sA sB := by
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hprefix : ∀ (m : ℕ) (hm : m ≤ r),
      ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
        ls.length = 3 * m ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
        ∀ (x sA sB : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
          ∃ y : Matrix (Fin (2 ^ r)) (Fin D) ℝ,
            evalCyclicLayerList ls (state32 x sA sB) = state32 y sA sB ∧
            ∀ j c, y j c = if isMul j then
              ∏ k : Fin (2 ^ r),
                if max (segHead seg j).1 (j.1 + 1 - 2 ^ m) ≤ k.1 ∧ k.1 ≤ j.1 then x k c else 1
              else x j c := by
    intro m; induction m with
    | zero =>
        intro _; refine ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun x sA sB ↦
          ⟨x, evalCyclicLayerList_nil _, fun j c ↦ ?_⟩⟩
        by_cases hmul : isMul j = true
        · have hle := segHead_le seg j
          have hmax : max (segHead seg j).1 (j.1 + 1 - 2 ^ 0) = j.1 := by simp; omega
          simp only [hmul, ↓reduceIte, hmax]
          rw [Finset.prod_eq_single j]
          · simp
          · intro k _ hk; rw [ite_eq_right]; intro ⟨h1, h2⟩
            exact hk (Fin.ext (by omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hmul]
    | succ m ih =>
        intro hm
        obtain ⟨ls0, hlen0, hK0, hEval0⟩ := ih (Nat.le_of_succ_le hm)
        have hs1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have hsP : 2 ^ m < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hm
        let mask : Fin (2 ^ r) → ℝ := fun j ↦
          if h : 2 ^ m ≤ j.1 ∧ isMul j = true ∧ seg ⟨j.1 - 2 ^ m, by omega⟩ = seg j
          then 1 else 0
        have hmask0 : ∀ i : Fin (2 ^ r), i.1 < 2 ^ m → mask i = 0 := fun i hi ↦ by
          have hnot : ¬ (2 ^ m ≤ i.1 ∧ isMul i = true ∧ seg ⟨i.1 - 2 ^ m, by omega⟩ = seg i) :=
            fun h ↦ by omega
          simp only [mask, hnot, ↓reduceDIte]
        let lsStep := mulStep3Layers (D := D) (2 ^ m) mask
        refine ⟨ls0 ++ lsStep, by simp [lsStep, mulStep3Layers, hlen0]; ring,
          fun L hL ↦ (List.mem_append.mp hL).elim (hK0 L)
            (mulStep3Layers_inKaleidoscope _ _ L), fun x sA sB ↦ ?_⟩
        obtain ⟨y, hyEval, hySpec⟩ := hEval0 x sA sB
        let yNext : Matrix (Fin (2 ^ r)) (Fin D) ℝ := Matrix.of fun i j ↦
          y i j * (if hs : 2 ^ m ≤ i.1 then
            mask i * y ⟨i.1 - 2 ^ m, by omega⟩ j + (1 - mask i) else 1)
        refine ⟨yNext, ?_, fun j c ↦ ?_⟩
        · rw [evalCyclicLayerList_append, hyEval,
            evalCyclicLayerList_mulStep3Layers hpow_pos hs1 hsP mask hmask0]
        · simp only [yNext, Matrix.of_apply]
          by_cases hmul : isMul j = true
          · simp only [hmul, ↓reduceIte]
            by_cases hcond : 2 ^ m ≤ j.1 ∧ seg ⟨j.1 - 2 ^ m, by omega⟩ = seg j
            · have hmj : 2 ^ m ≤ j.1 := hcond.1
              have hmul' : isMul ⟨j.1 - 2 ^ m, by omega⟩ = true :=
                (hconst _ _ hcond.2).trans hmul
              have hhead' : segHead seg ⟨j.1 - 2 ^ m, by omega⟩ = segHead seg j :=
                segHead_eq_of_eq seg hcond.2
              have hhead_le : (segHead seg j).1 ≤ j.1 - 2 ^ m := by
                rw [← hhead']; exact segHead_le seg ⟨j.1 - 2 ^ m, by omega⟩
              simp only [hmj, ↓reduceDIte]
              rw [hySpec j c, hySpec ⟨j.1 - 2 ^ m, by omega⟩ c]
              simp only [mask, hmj, hmul, hcond.2, and_self, ↓reduceDIte, one_mul, sub_self,
                add_zero, ↓reduceIte, hmul', hhead']
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              have hpow_succ : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
              rw [hpow_succ]
              split_ifs <;> first | (exfalso; omega) | ring
            · have hhead_gt : j.1 + 1 - 2 ^ m ≤ (segHead seg j).1 := by
                by_contra hlt; push Not at hlt
                have hmj : 2 ^ m ≤ j.1 := by omega
                have h1 : seg (segHead seg j) ≤ seg ⟨j.1 - 2 ^ m, by omega⟩ :=
                  hseg (show segHead seg j ≤ ⟨j.1 - 2 ^ m, by omega⟩ from Nat.le_of_lt_succ (by
                    change (segHead seg j).1 < j.1 - 2 ^ m + 1; omega))
                have h2 : seg ⟨j.1 - 2 ^ m, by omega⟩ ≤ seg j :=
                  hseg (show (⟨j.1 - 2 ^ m, by omega⟩ : Fin (2 ^ r)) ≤ j from by
                    change j.1 - 2 ^ m ≤ j.1; omega)
                rw [segHead_spec seg j] at h1
                exact hcond ⟨hmj, le_antisymm h2 h1⟩
              have hpow_succ : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
              have hnot : ¬ (2 ^ m ≤ j.1 ∧ isMul j = true ∧
                  seg ⟨j.1 - 2 ^ m, by omega⟩ = seg j) := fun h ↦ hcond ⟨h.1, h.2.2⟩
              rw [hySpec j c]
              have hm_val : mask j = 0 := by simp only [mask, hnot, ↓reduceDIte]
              have hd1 : (if _ : 2 ^ m ≤ j.1 then (1 : ℝ) else 1) = 1 := ite_self _
              simp only [hm_val, zero_mul, sub_zero, zero_add, hd1, mul_one, hmul, ↓reduceIte]
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              rw [show max (segHead seg j).1 (j.1 + 1 - 2 ^ m) = (segHead seg j).1 by omega,
                show max (segHead seg j).1 (j.1 + 1 - 2 ^ (m + 1)) = (segHead seg j).1 by
                  rw [hpow_succ]; omega]
          · have hnot : ¬ (2 ^ m ≤ j.1 ∧ isMul j = true ∧
                seg ⟨j.1 - 2 ^ m, by omega⟩ = seg j) := fun h ↦ hmul h.2.1
            have hm_val : mask j = 0 := by simp only [mask, hnot, ↓reduceDIte]
            rw [hySpec j c]; simp [hm_val, hmul]
  obtain ⟨ls, hlen, hK, hEval⟩ := hprefix r le_rfl
  refine ⟨ls, hlen, hK, fun x sA sB ↦ ?_⟩
  obtain ⟨y, hyEval, hySpec⟩ := hEval x sA sB
  rw [hyEval]; congr 1; ext i c; rw [Matrix.of_apply, hySpec]
  simp [show i.1 + 1 - 2 ^ r = 0 by have := i.isLt; omega]

/-! ### 3. General Unbounded-Arity DAG Circuit Simulation (`thm:AC-BC-equiv-zoology`) -/

private abbrev DagNodeId {nIn nOut : ℕ} (C : DagCircuit nIn nOut) :=
  Fin C.numConsts ⊕ Fin nIn ⊕ Fin C.numGates

private theorem list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

private def wiresCrossingCut {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    List (DagNodeId C) :=
  (List.finRange C.numGates).flatMap fun g ↦
    if t < C.gateLevel g ∧ C.gateLevel g ≤ C.depth then
      (C.gateInputs g).filter (fun u ↦ decide (C.nodeLevel u ≤ t))
    else []

private theorem length_wiresCrossingCut_le {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    (wiresCrossingCut C t).length ≤ C.cutWidth t := by
  simp only [wiresCrossingCut, DagCircuit.cutWidth_def, List.length_flatMap]
  rw [list_sum_map_finRange]; refine Finset.sum_le_sum fun g _ ↦ ?_
  split_ifs with h1 h2
  · rw [List.countP_eq_length_filter]
  · exact absurd h1.1 h2
  · exact Nat.zero_le _
  · exact le_rfl

private theorem mem_wiresCrossingCut {nIn nOut : ℕ} (C : DagCircuit nIn nOut) {t : ℕ}
    {g : Fin C.numGates} {u : DagNodeId C} (hg : t < C.gateLevel g)
    (hg_le : C.gateLevel g ≤ C.depth) (hu : u ∈ C.gateInputs g) (hlev : C.nodeLevel u ≤ t) :
    u ∈ wiresCrossingCut C t := by
  rw [wiresCrossingCut, List.mem_flatMap]
  exact ⟨g, List.mem_finRange g, by
    rw [ite_eq_left ⟨hg, hg_le⟩, List.mem_filter]; exact ⟨hu, decide_eq_true hlev⟩⟩

private def activeNodes {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) : List (DagNodeId C) :=
  (wiresCrossingCut C t).dedup

private theorem activeNodes_length_le {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    (activeNodes C t).length ≤ C.cutWidth t :=
  le_trans (List.dedup_sublist _).length_le (length_wiresCrossingCut_le C t)

private theorem activeNodes_mem_of_lt {nIn nOut : ℕ} (C : DagCircuit nIn nOut) {t : ℕ}
    {g : Fin C.numGates} {u : DagNodeId C} (hg : t < C.gateLevel g)
    (hg_le : C.gateLevel g ≤ C.depth) (hu : u ∈ C.gateInputs g) (hlev : C.nodeLevel u ≤ t) :
    u ∈ activeNodes C t := List.mem_dedup.mpr (mem_wiresCrossingCut C hg hg_le hu hlev)

private theorem nodeLevel_le_of_mem_activeNodes {nIn nOut : ℕ} (C : DagCircuit nIn nOut)
    {t : ℕ} {u : DagNodeId C} (hu : u ∈ activeNodes C t) : C.nodeLevel u ≤ t := by
  rw [activeNodes, List.mem_dedup, wiresCrossingCut, List.mem_flatMap] at hu
  rcases hu with ⟨g, _, hmem⟩
  split_ifs at hmem with hg <;> [exact of_decide_eq_true (List.mem_filter.mp hmem).2; cases hmem]

private theorem activeNodes_zero_eq_nil {nIn nOut : ℕ} (C : DagCircuit nIn nOut)
    (h0 : C.depth = 0) : activeNodes C 0 = [] := by
  rw [activeNodes, List.dedup_eq_nil, wiresCrossingCut, List.flatMap_eq_nil_iff]
  exact fun g _ ↦ by rw [ite_eq_right (by omega)]

private def gatesAtLevel {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    List (Fin C.numGates) :=
  (List.finRange C.numGates).filter (fun g ↦ decide (C.gateLevel g = t))

private theorem gatesAtLevel_nodup {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    (gatesAtLevel C t).Nodup := (List.nodup_finRange C.numGates).filter _

private theorem mem_gatesAtLevel {nIn nOut : ℕ} (C : DagCircuit nIn nOut) {t : ℕ}
    {g : Fin C.numGates} : g ∈ gatesAtLevel C t ↔ C.gateLevel g = t := by simp [gatesAtLevel]

private def passThroughNodes {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    List (DagNodeId C) :=
  (activeNodes C (t + 1)).filter (fun u ↦ decide (C.nodeLevel u ≤ t))

private theorem passThroughNodes_nodup {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    (passThroughNodes C t).Nodup := (List.nodup_dedup _).filter _

private def wiresCrossingAbove {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    List (DagNodeId C) :=
  (List.finRange C.numGates).flatMap fun g ↦
    if t + 1 < C.gateLevel g then (C.gateInputs g).filter (fun u ↦ decide (C.nodeLevel u ≤ t))
    else []

private theorem length_gatesAtLevel_plus_wiresAbove {nIn nOut : ℕ}
    (C : DagCircuit nIn nOut) (t : ℕ) :
    ((gatesAtLevel C (t + 1)).map (fun g ↦ (C.gateInputs g).length)).sum +
      (wiresCrossingAbove C t).length = C.cutWidth t := by
  have h1 : ((gatesAtLevel C (t + 1)).map (fun g ↦ (C.gateInputs g).length)).sum =
      ∑ g : Fin C.numGates,
        if C.gateLevel g = t + 1 then (C.gateInputs g).length else 0 := by
    simp only [gatesAtLevel]
    have hmap : ∀ l : List (Fin C.numGates),
        ((l.filter (fun g ↦ decide (C.gateLevel g = t + 1))).map
          (fun g ↦ (C.gateInputs g).length)).sum =
        (l.map (fun g ↦ if C.gateLevel g = t + 1 then (C.gateInputs g).length else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.filter_cons]; by_cases ha : C.gateLevel a = t + 1 <;> simp [ha, ih]
    rw [hmap, list_sum_map_finRange]
  have h2 : (wiresCrossingAbove C t).length = ∑ g : Fin C.numGates, if t + 1 < C.gateLevel g then
      (C.gateInputs g).countP (fun u ↦ decide (C.nodeLevel u ≤ t)) else 0 := by
    simp only [wiresCrossingAbove, List.length_flatMap, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> [rw [List.countP_eq_length_filter]; rfl]
  rw [h1, h2, DagCircuit.cutWidth_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases heq : C.gateLevel g = t + 1
  · rw [ite_eq_left heq, ite_eq_right (by omega), add_zero, ite_eq_left (by omega)]
    symm; rw [List.countP_eq_length]
    exact fun u hu ↦ decide_eq_true (by have := nodeLevel_lt_gateLevel C hu; omega)
  · by_cases hgt : t + 1 < C.gateLevel g
    · rw [ite_eq_right heq, ite_eq_left hgt, zero_add, ite_eq_left (by omega)]
    · rw [ite_eq_right heq, ite_eq_right hgt, add_zero, ite_eq_right (by omega)]

private theorem passThroughNodes_length_le {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    (passThroughNodes C t).length ≤ (wiresCrossingAbove C t).length := by
  have hsub : (passThroughNodes C t).toFinset ⊆ (wiresCrossingAbove C t).toFinset := by
    intro u hu; rw [List.mem_toFinset] at hu ⊢
    simp only [passThroughNodes, List.mem_filter, activeNodes, List.mem_dedup,
      wiresCrossingCut, List.mem_flatMap] at hu
    rcases hu with ⟨⟨g, _, hmem⟩, hlevt⟩
    split_ifs at hmem with hg
    · rw [wiresCrossingAbove, List.mem_flatMap]
      exact ⟨g, List.mem_finRange g, by
        rw [ite_eq_left hg.1, List.mem_filter]; exact ⟨(List.mem_filter.mp hmem).1, hlevt⟩⟩
    · cases hmem
  calc (passThroughNodes C t).length = (passThroughNodes C t).toFinset.card :=
        (List.toFinset_card_of_nodup (passThroughNodes_nodup C t)).symm
    _ ≤ (wiresCrossingAbove C t).toFinset.card := Finset.card_le_card hsub
    _ ≤ (wiresCrossingAbove C t).length := List.toFinset_card_le _

private theorem level_slots_le_cutWidth {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    ((gatesAtLevel C (t + 1)).map (fun g ↦ (C.gateInputs g).length)).sum +
      (passThroughNodes C t).length ≤ C.cutWidth t :=
  le_trans (Nat.add_le_add_left (passThroughNodes_length_le C t) _)
    (length_gatesAtLevel_plus_wiresAbove C t).le

private def gateSegStart {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gateSegStart C t k + if hk : k < (gatesAtLevel C (t + 1)).length then
      (C.gateInputs ((gatesAtLevel C (t + 1))[k]'hk)).length else 0

private theorem gateSegStart_succ {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ)
    {k : ℕ} (hk : k < (gatesAtLevel C (t + 1)).length) : gateSegStart C t (k + 1) =
      gateSegStart C t k + (C.gateInputs ((gatesAtLevel C (t + 1))[k]'hk)).length := by
  simp only [gateSegStart, hk, ↓reduceDIte]

private theorem gateSegStart_mono {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    Monotone (gateSegStart C t) := by
  intro a b hab
  induction hab with | refl => exact le_rfl | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

private theorem gateSegStart_lt_succ {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ)
    {k : ℕ} (hk : k < (gatesAtLevel C (t + 1)).length) :
    gateSegStart C t k < gateSegStart C t (k + 1) := by
  rw [gateSegStart_succ C t hk]
  have := List.length_pos_of_ne_nil (C.gateInputs_nonempty ((gatesAtLevel C (t + 1))[k]'hk)); omega

private theorem gateSegStart_end {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ) :
    gateSegStart C t (gatesAtLevel C (t + 1)).length =
      ((gatesAtLevel C (t + 1)).map (fun g ↦ (C.gateInputs g).length)).sum := by
  suffices h : ∀ m ≤ (gatesAtLevel C (t + 1)).length, gateSegStart C t m =
      (((gatesAtLevel C (t + 1)).take m).map (fun g ↦ (C.gateInputs g).length)).sum by
    simpa using h (gatesAtLevel C (t + 1)).length le_rfl
  intro m; induction m with
  | zero => intro _; simp [gateSegStart]
  | succ m ih =>
      intro hm; rw [gateSegStart_succ C t hm, ih (Nat.le_of_succ_le hm), List.take_add_one,
        List.getElem?_eq_getElem hm, Option.toList_some, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]

private noncomputable def levelSlotGateIdx {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ)
    (i : ℕ) : ℕ :=
  Nat.find (p := fun k ↦ i < gateSegStart C t (k + 1) ∨
    (gatesAtLevel C (t + 1)).length ≤ k) ⟨(gatesAtLevel C (t + 1)).length, Or.inr le_rfl⟩

private theorem levelSlotGateIdx_spec {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ)
    {i : ℕ} (hi : i < gateSegStart C t (gatesAtLevel C (t + 1)).length) :
    let k := levelSlotGateIdx C t i
    ∃ _ : k < (gatesAtLevel C (t + 1)).length,
      gateSegStart C t k ≤ i ∧ i < gateSegStart C t (k + 1) := by
  let P_pred : ℕ → Prop := fun k ↦
    i < gateSegStart C t (k + 1) ∨ (gatesAtLevel C (t + 1)).length ≤ k
  have hspec := Nat.find_spec (p := P_pred) ⟨(gatesAtLevel C (t + 1)).length, Or.inr le_rfl⟩
  have hmin : ∀ m < levelSlotGateIdx C t i, ¬ P_pred m := fun m hm ↦ Nat.find_min _ hm
  have hle_len : levelSlotGateIdx C t i ≤ (gatesAtLevel C (t + 1)).length :=
    Nat.find_min' _ (Or.inr le_rfl)
  by_cases hlt_len : levelSlotGateIdx C t i < (gatesAtLevel C (t + 1)).length
  · have hi_lt : i < gateSegStart C t (levelSlotGateIdx C t i + 1) :=
      Or.resolve_right hspec (Nat.not_le.mpr hlt_len)
    refine ⟨hlt_len, ?_, hi_lt⟩
    rcases Nat.eq_zero_or_pos (levelSlotGateIdx C t i) with h0 | hpos
    · rw [h0, gateSegStart]; exact Nat.zero_le _
    · have h1 := (not_or.mp (hmin _ (by omega : levelSlotGateIdx C t i - 1 <
        levelSlotGateIdx C t i))).1
      rw [Nat.sub_add_cancel hpos] at h1; exact Nat.le_of_not_lt h1
  · exfalso
    have heq_len : levelSlotGateIdx C t i = (gatesAtLevel C (t + 1)).length :=
      le_antisymm hle_len (Nat.le_of_not_lt hlt_len)
    rcases Nat.eq_zero_or_pos (gatesAtLevel C (t + 1)).length with h0 | hpos
    · rw [h0, gateSegStart] at hi; omega
    · have h1 := (not_or.mp (hmin _ (by omega : (gatesAtLevel C (t + 1)).length - 1 <
        levelSlotGateIdx C t i))).1
      rw [Nat.sub_add_cancel hpos] at h1; omega

private theorem levelSlotGateIdx_mono {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < gateSegStart C t (gatesAtLevel C (t + 1)).length) :
    levelSlotGateIdx C t i ≤ levelSlotGateIdx C t j :=
  Nat.find_min' _ (Or.inl (lt_of_le_of_lt hij (levelSlotGateIdx_spec C t hj).2.2))

private theorem levelSlotGateIdx_of_mem {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t : ℕ)
    {k : ℕ} (hk : k < (gatesAtLevel C (t + 1)).length) {i : ℕ}
    (hlo : gateSegStart C t k ≤ i) (hhi : i < gateSegStart C t (k + 1)) :
    levelSlotGateIdx C t i = k := by
  have hi_tot : i < gateSegStart C t (gatesAtLevel C (t + 1)).length :=
    lt_of_lt_of_le hhi (gateSegStart_mono C t hk)
  obtain ⟨_, hlo', hhi'⟩ := levelSlotGateIdx_spec C t hi_tot
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := gateSegStart_mono C t (by omega : levelSlotGateIdx C t i + 1 ≤ k); omega
  · have := gateSegStart_mono C t (by omega : k + 1 ≤ levelSlotGateIdx C t i); omega

private noncomputable def activeSlot {nIn nOut : ℕ} (C : DagCircuit nIn nOut) (t P : ℕ)
    (hP : 0 < P) (u : DagNodeId C) : Fin P :=
  match t with
  | 0 => ⟨(activeNodes C 0).idxOf u % P, Nat.mod_lt _ hP⟩
  | t' + 1 =>
      if C.nodeLevel u ≤ t' then
        ⟨(gateSegStart C t' (gatesAtLevel C (t' + 1)).length +
          (passThroughNodes C t').idxOf u) % P, Nat.mod_lt _ hP⟩
      else
        match u with
        | .inr (.inr g) =>
            let k := (gatesAtLevel C (t' + 1)).idxOf g
            ⟨(gateSegStart C t' (k + 1) - 1) % P, Nat.mod_lt _ hP⟩
        | _ => ⟨0, hP⟩

private theorem exists_dagStep_layers {N D r : ℕ} (hD : 1 ≤ D)
    (C : DagCircuit (N * D) (N * D)) (hND : N * D ≤ 2 ^ r) (hw : C.width ≤ 2 ^ r)
    {t : ℕ} (ht : t < C.depth) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 25 * r + 4 ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (uIn : Matrix (Fin N) (Fin D) ℝ) (x sA : Matrix (Fin (2 ^ r)) (Fin D) ℝ),
        (∀ u ∈ activeNodes C t,
          x (activeSlot C t (2 ^ r) (Nat.one_le_pow r 2 (by decide)) u) ⟨0, hD⟩ =
            C.nodeRefVal (flattenMat uIn) (C.gateVal (flattenMat uIn)) u) →
        (∀ i : Fin (N * D),
          sA ⟨i.1, lt_of_lt_of_le i.isLt hND⟩ ⟨0, hD⟩ =
            if C.nodeLevel (C.outputs i) ≤ t then C.eval (flattenMat uIn) i else 0) →
        (∀ k c, ¬ (k.1 < N * D ∧ c.1 = 0) → sA k c = 0) →
        ∃ x' sA' : Matrix (Fin (2 ^ r)) (Fin D) ℝ,
          evalCyclicLayerList ls (state32 x sA 0) = state32 x' sA' 0 ∧
          (∀ u ∈ activeNodes C (t + 1),
            x' (activeSlot C (t + 1) (2 ^ r) (Nat.one_le_pow r 2 (by decide)) u) ⟨0, hD⟩ =
              C.nodeRefVal (flattenMat uIn) (C.gateVal (flattenMat uIn)) u) ∧
          (∀ i : Fin (N * D),
            sA' ⟨i.1, lt_of_lt_of_le i.isLt hND⟩ ⟨0, hD⟩ =
              if C.nodeLevel (C.outputs i) ≤ t + 1 then C.eval (flattenMat uIn) i else 0) ∧
          (∀ k c, ¬ (k.1 < N * D ∧ c.1 = 0) → sA' k c = 0) := by
  let P := 2 ^ r
  have hP : 0 < P := Nat.one_le_pow r 2 (by decide)
  let gates := gatesAtLevel C (t + 1)
  let pass := passThroughNodes C t
  let G := gateSegStart C t gates.length
  have hcut : C.cutWidth t ≤ C.width := by
    rw [DagCircuit.width_def]; exact Finset.le_sup (f := C.cutWidth) (Finset.mem_range.mpr ht)
  have hGP : G + pass.length ≤ P := by
    have h1 := level_slots_le_cutWidth C t
    dsimp only [G, gates, pass]; rw [← gateSegStart_end] at h1
    exact le_trans h1 (le_trans hcut hw)
  have hG_le : G ≤ P := by omega
  let seg : Fin P → Fin P := fun i ↦
    if hi : i.1 < G then
      ⟨gateSegStart C t (levelSlotGateIdx C t i.1),
        lt_of_le_of_lt (levelSlotGateIdx_spec C t hi).2.1 hi |>.trans_le (by omega)⟩
    else i
  have hseg_mono : Monotone seg := by
    intro a b hab; change (seg a).1 ≤ (seg b).1
    by_cases ha : a.1 < G
    · by_cases hb : b.1 < G
      · simp only [seg, ha, hb, ↓reduceDIte]
        exact gateSegStart_mono C t (levelSlotGateIdx_mono C t hab hb)
      · simp only [seg, ha, hb, ↓reduceDIte]
        have := (levelSlotGateIdx_spec C t ha).2.1; change a.1 ≤ b.1 at hab; omega
    · have hb : ¬ b.1 < G := fun h ↦ ha (lt_of_le_of_lt hab h)
      simp only [seg, ha, hb, ↓reduceDIte]; exact hab
  let isAdd : Fin P → Bool := fun i ↦ if hi : i.1 < G then
    C.gateOp (gates[levelSlotGateIdx C t i.1]'(levelSlotGateIdx_spec C t hi).1) == .add else false
  let isMul : Fin P → Bool := fun i ↦ if hi : i.1 < G then
    C.gateOp (gates[levelSlotGateIdx C t i.1]'(levelSlotGateIdx_spec C t hi).1) == .mul else false
  have hseg_eq_imp : ∀ a b : Fin P, seg a = seg b →
      (a.1 < G ∧ b.1 < G ∧ levelSlotGateIdx C t a.1 = levelSlotGateIdx C t b.1) ∨
      (G ≤ a.1 ∧ G ≤ b.1 ∧ a = b) := by
    intro a b hab; have hval := congrArg Fin.val hab
    by_cases ha : a.1 < G <;> by_cases hb : b.1 < G
    · refine Or.inl ⟨ha, hb, ?_⟩
      simp only [seg, ha, hb, ↓reduceDIte] at hval
      obtain ⟨hka, _, _⟩ := levelSlotGateIdx_spec C t ha
      obtain ⟨hkb, _, _⟩ := levelSlotGateIdx_spec C t hb
      by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := gateSegStart_lt_succ C t hka
        have := gateSegStart_mono C t (by omega : levelSlotGateIdx C t a.1 + 1 ≤
          levelSlotGateIdx C t b.1); omega
      · have := gateSegStart_lt_succ C t hkb
        have := gateSegStart_mono C t (by omega : levelSlotGateIdx C t b.1 + 1 ≤
          levelSlotGateIdx C t a.1); omega
    · simp only [seg, ha, hb, ↓reduceDIte] at hval
      have := (levelSlotGateIdx_spec C t ha).2.1; omega
    · simp only [seg, ha, hb, ↓reduceDIte] at hval
      have := (levelSlotGateIdx_spec C t hb).2.1; omega
    · exact Or.inr ⟨Nat.le_of_not_lt ha, Nat.le_of_not_lt hb, by
        simp only [seg, ha, hb, ↓reduceDIte] at hval; exact Fin.ext hval⟩
  have hconst_add : ∀ a b, seg a = seg b → isAdd a = isAdd b := fun a b hab ↦ by
    rcases hseg_eq_imp a b hab with ⟨ha, hb, hkeq⟩ | ⟨_, _, rfl⟩ <;> simp [isAdd, *]
  have hconst_mul : ∀ a b, seg a = seg b → isMul a = isMul b := fun a b hab ↦ by
    rcases hseg_eq_imp a b hab with ⟨ha, hb, hkeq⟩ | ⟨_, _, rfl⟩ <;> simp [isMul, *]
  let fRoute : Fin P → Fin P := fun i ↦
    if hi : i.1 < G then
      let k := levelSlotGateIdx C t i.1
      have hk := (levelSlotGateIdx_spec C t hi).1
      let g := gates[k]'hk
      have hoff : i.1 - gateSegStart C t k < (C.gateInputs g).length := by
        have hlo := (levelSlotGateIdx_spec C t hi).2.1
        have hhi := (levelSlotGateIdx_spec C t hi).2.2
        rw [gateSegStart_succ C t hk] at hhi; dsimp only [k, g, gates] at *; omega
      activeSlot C t P hP ((C.gateInputs g)[i.1 - gateSegStart C t k]'hoff)
    else if hp : i.1 - G < pass.length then activeSlot C t P hP (pass[i.1 - G]'hp)
    else ⟨0, hP⟩
  obtain ⟨lsRoute, hlenRoute, hKRoute, hEvalRoute⟩ := exists_layers_for_funRouting (D := D) fRoute
  obtain ⟨lsSum, hlenSum, hKSum, hEvalSum⟩ :=
    exists_layers_for_segmentedSum (D := D) isAdd seg hseg_mono hconst_add
  obtain ⟨lsProd, hlenProd, hKProd, hEvalProd⟩ :=
    exists_layers_for_segmentedProd (D := D) isMul seg hseg_mono hconst_mul
  let fOut : Fin P → Fin P := fun i ↦ if hi : i.1 < N * D then
    match C.outputs ⟨i.1, hi⟩ with
    | .inr (.inr g) =>
        if C.gateLevel g = t + 1 then activeSlot C (t + 1) P hP (.inr (.inr g)) else ⟨0, hP⟩
    | _ => ⟨0, hP⟩ else ⟨0, hP⟩
  let outMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i c ↦
    if hi : i.1 < N * D ∧ c.1 = 0 then
      if C.nodeLevel (C.outputs ⟨i.1, hi.1⟩) = t + 1 then 1 else 0
    else 0
  let outMaskLayer : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, 0, 0, blockPut 0 outMask + blockOnes 15 + blockOnes 23⟩
  obtain ⟨lsOutRoute, hlenOutRoute, hKOutRoute, hEvalOutRoute⟩ :=
    exists_layers_for_funRouting (D := D) fOut
  let lsAll : List (CyclicBaseConvLayer (32 * P) D) := lsRoute ++ lsSum ++ lsProd ++
    [save0To23Layer] ++ lsOutRoute ++ [outMaskLayer] ++ merge0To15And23To0Layers
  have hlenAll : lsAll.length = 25 * r + 4 := by
    simp only [lsAll, List.length_append, List.length_cons, List.length_nil,
      hlenRoute, hlenSum, hlenProd, hlenOutRoute, merge0To15And23To0Layers]; omega
  have hKAll : ∀ L ∈ lsAll, InKaleidoscope 1 2 L.W := fun L hL ↦ by
    simp only [lsAll, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with ((((((h | h) | h) | rfl) | h) | rfl) | h) <;>
      first | exact hKRoute L h | exact hKSum L h | exact hKProd L h |
        exact zero_inKaleidoscope D | exact hKOutRoute L h | exact one_inKaleidoscope D |
        exact merge0To15And23To0Layers_inKaleidoscope L h
  refine ⟨lsAll, hlenAll, hKAll, fun uIn x sA hx hsA hsA_zero ↦ ?_⟩
  let x1 : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i c ↦ x (fRoute i) c
  let x2 : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i c ↦
    if isAdd i then ∑ k : Fin P, if (segHead seg i).1 ≤ k.1 ∧ k.1 ≤ i.1 then x1 k c else 0
    else x1 i c
  let x3 : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i c ↦
    if isMul i then ∏ k : Fin P, if (segHead seg i).1 ≤ k.1 ∧ k.1 ≤ i.1 then x2 k c else 1
    else x2 i c
  let yOut : Matrix (Fin P) (Fin D) ℝ :=
    Matrix.hadamard (Matrix.of fun i c ↦ x3 (fOut i) c) outMask
  have hx1_gate : ∀ {k : ℕ} (hk : k < gates.length) {m : ℕ}
      (hm : m < (C.gateInputs (gates[k]'hk)).length),
      let idx : Fin P := ⟨gateSegStart C t k + m, by
        have hhi : gateSegStart C t (k + 1) ≤ G := gateSegStart_mono C t (by omega)
        have hsucc := gateSegStart_succ C t hk
        have hm' : m < (C.gateInputs ((gatesAtLevel C (t + 1))[k]'hk)).length := hm
        omega⟩
      x1 idx ⟨0, hD⟩ = C.nodeRefVal (flattenMat uIn) (C.gateVal (flattenMat uIn))
        ((C.gateInputs (gates[k]'hk))[m]'hm) := by
    intro k hk m hm idx
    have hhi : idx.1 < gateSegStart C t (k + 1) := by
      have hsucc := gateSegStart_succ C t hk
      have hm' : m < (C.gateInputs ((gatesAtLevel C (t + 1))[k]'hk)).length := hm
      dsimp only [idx]; omega
    have hidx_G : idx.1 < G := lt_of_lt_of_le hhi (gateSegStart_mono C t hk)
    have hkf : levelSlotGateIdx C t idx.1 = k :=
      levelSlotGateIdx_of_mem C t hk (Nat.le_add_right _ _) hhi
    have hmem_g : C.gateLevel (gates[k]'hk) = t + 1 :=
      mem_gatesAtLevel C |>.mp (List.getElem_mem hk)
    have hu_mem : (C.gateInputs (gates[k]'hk))[m]'hm ∈ activeNodes C t :=
      activeNodes_mem_of_lt C (by omega) (by omega) (List.getElem_mem hm)
        (Nat.le_of_lt_succ (by have := nodeLevel_lt_gateLevel C (List.getElem_mem hm); omega))
    simp only [x1, Matrix.of_apply, fRoute, hidx_G, ↓reduceDIte]
    have hi' : idx.1 - gateSegStart C t k = m := by dsimp [idx]; omega
    have heq_node : ∀ {k'} (hk' : k' < gates.length), k' = k →
        ∀ {m'} (hm' : m' < (C.gateInputs (gates[k']'hk')).length), m' = m →
        (C.gateInputs (gates[k']'hk'))[m']'hm' = (C.gateInputs (gates[k]'hk))[m]'hm := by
      rintro k' hk' rfl m' hm' rfl; rfl
    rw [heq_node _ hkf _ (by rw [hkf, hi'])]; exact hx _ hu_mem
  have hx3_gate : ∀ {k : ℕ} (hk : k < gates.length),
      let lastIdx : Fin P := ⟨gateSegStart C t (k + 1) - 1, by
        have := gateSegStart_lt_succ C t hk
        have := gateSegStart_mono C t (by omega : k + 1 ≤ gates.length)
        dsimp only [G] at hG_le; omega⟩
      x3 lastIdx ⟨0, hD⟩ = C.gateVal (flattenMat uIn) (gates[k]'hk) := by
    intro k hk lastIdx
    let g := gates[k]'hk
    have hpos := gateSegStart_lt_succ C t hk
    have hle_G : gateSegStart C t (k + 1) ≤ G := gateSegStart_mono C t hk
    have hlast_G : lastIdx.1 < G := by dsimp [lastIdx]; omega
    have hkf : levelSlotGateIdx C t lastIdx.1 = k :=
      levelSlotGateIdx_of_mem C t hk (by dsimp [lastIdx]; omega) (by dsimp [lastIdx]; omega)
    have hhead : (segHead seg lastIdx).1 = gateSegStart C t k := by
      let startIdx : Fin P := ⟨gateSegStart C t k, by omega⟩
      have hseg_start : seg startIdx = ⟨gateSegStart C t k, by omega⟩ := by
        have hsG : startIdx.1 < G := by dsimp [startIdx]; omega
        simp only [seg, hsG, ↓reduceDIte]
        congr 1; exact congrArg (gateSegStart C t) (levelSlotGateIdx_of_mem C t hk le_rfl hpos)
      have hseg_last : seg lastIdx = ⟨gateSegStart C t k, by omega⟩ := by simp [seg, hlast_G, hkf]
      have hhead_le : (segHead seg lastIdx).1 ≤ startIdx.1 := by
        change segHead seg lastIdx ≤ startIdx; rw [segHead_def]
        exact Fin.find_le_of_pos (p := fun j ↦ seg j = seg lastIdx) ⟨lastIdx, rfl⟩
          (hseg_start.trans hseg_last.symm)
      have hhead_ge : startIdx.1 ≤ (segHead seg lastIdx).1 := by
        have hheadG : (segHead seg lastIdx).1 < G :=
          lt_of_le_of_lt (segHead_le seg lastIdx) hlast_G
        have h1 : (seg (segHead seg lastIdx)).1 =
            gateSegStart C t (levelSlotGateIdx C t (segHead seg lastIdx).1) := by
          simp [seg, hheadG]
        have hspec : gateSegStart C t (levelSlotGateIdx C t (segHead seg lastIdx).1) =
            gateSegStart C t k :=
          h1.symm.trans ((congrArg Fin.val (segHead_spec seg lastIdx)).trans
            (congrArg Fin.val hseg_last))
        have hlo := (levelSlotGateIdx_spec C t hheadG).2.1
        rw [hspec] at hlo; exact hlo
      exact le_antisymm (by simpa [startIdx] using hhead_le) (by simpa [startIdx] using hhead_ge)
    have hlen_eq : gateSegStart C t (k + 1) = gateSegStart C t k + (C.gateInputs g).length :=
      gateSegStart_succ C t hk
    have hm_bd : ∀ m : Fin (C.gateInputs g).length, gateSegStart C t k + m.1 < P := fun m ↦ by
      have := m.isLt; omega
    let fEmbed : Fin (C.gateInputs g).length ↪ Fin P :=
      ⟨fun m ↦ ⟨gateSegStart C t k + m.1, hm_bd m⟩,
        fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
    have hfilt_eq : Finset.univ.filter (fun j : Fin P ↦
        gateSegStart C t k ≤ j.1 ∧ j.1 ≤ lastIdx.1) = Finset.univ.map fEmbed := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.1 - gateSegStart C t k, by dsimp [lastIdx] at h2; omega⟩,
          Fin.ext (by change gateSegStart C t k + (j.1 - gateSegStart C t k) = j.1; omega)⟩,
        fun ⟨m, hm⟩ ↦ by
          subst hm; have hfm : (fEmbed m).1 = gateSegStart C t k + m.1 := rfl
          have := m.isLt; dsimp [lastIdx]; omega⟩
    have hmap_eq : (C.gateInputs g).map
        (C.nodeRefVal (flattenMat uIn) (C.gateVal (flattenMat uIn))) =
        List.ofFn fun m : Fin (C.gateInputs g).length ↦
          C.nodeRefVal (flattenMat uIn) (C.gateVal (flattenMat uIn))
            ((C.gateInputs g)[m.1]'m.isLt) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [gateVal_eq]
    cases hop : C.gateOp g with
    | add =>
        have hadd_last : isAdd lastIdx = true := by simp [isAdd, hlast_G, hkf, hop, g]
        have hmul_last : isMul lastIdx = false := by simp [isMul, hlast_G, hkf, hop, g]
        simp only [x3, Matrix.of_apply, hmul_last, Bool.false_eq_true, ↓reduceIte, x2, hadd_last]
        rw [hhead, ← Finset.sum_filter, hfilt_eq, Finset.sum_map, hmap_eq, List.sum_ofFn]
        exact Finset.sum_congr rfl fun m _ ↦ hx1_gate hk m.isLt
    | mul =>
        have hmul_last : isMul lastIdx = true := by simp [isMul, hlast_G, hkf, hop, g]
        simp only [x3, Matrix.of_apply, hmul_last, ↓reduceIte]
        rw [hhead, ← Finset.prod_filter, hfilt_eq, Finset.prod_map, hmap_eq, List.prod_ofFn]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        let j : Fin P := ⟨gateSegStart C t k + m.1, hm_bd m⟩
        have hjG : j.1 < G := lt_of_lt_of_le (by dsimp [j]; omega) hle_G
        have hkj : levelSlotGateIdx C t j.1 = k := levelSlotGateIdx_of_mem C t hk
          (by dsimp [j]; omega) (by dsimp [j]; have := m.isLt; omega)
        have hadd_j : isAdd j = false := by simp [isAdd, hjG, hkj, hop, g]
        have hf : fEmbed m = j := rfl
        rw [hf]; change x2 j ⟨0, hD⟩ = _
        simp only [x2, Matrix.of_apply, hadd_j, Bool.false_eq_true, ↓reduceIte]
        exact hx1_gate hk m.isLt
  refine ⟨x3, yOut + sA, ?_, ?_, ?_, ?_⟩
  · simp only [lsAll, evalCyclicLayerList_append, evalCyclicLayerList_cons, evalCyclicLayerList_nil]
    rw [hEvalRoute, hEvalSum, hEvalProd, save0To23Layer_eval hP, hEvalOutRoute]
    change evalCyclicLayerList merge0To15And23To0Layers
      (outMaskLayer.eval (state32 (Matrix.of fun i c ↦ x3 (fOut i) c) sA x3)) = _
    rw [eval_block0_mask_keep _ outMask sA x3, evalCyclicLayerList_merge0To15And23To0 hP]
  · intro u hu
    have hlev_u := nodeLevel_le_of_mem_activeNodes C hu
    by_cases hlet : C.nodeLevel u ≤ t
    · have hpass_mem : u ∈ pass := List.mem_filter.mpr ⟨hu, decide_eq_true hlet⟩
      have hidx_bd : G + pass.idxOf u < P := by
        have := List.idxOf_lt_length_of_mem hpass_mem; omega
      let idx : Fin P := ⟨G + pass.idxOf u, hidx_bd⟩
      have hslot : activeSlot C (t + 1) P hP u = idx := by
        apply Fin.ext; simp only [activeSlot, hlet, ↓reduceIte, idx, G, gates, pass]
        exact Nat.mod_eq_of_lt hidx_bd
      have hnG : ¬ idx.1 < G := by dsimp [idx]; omega
      have hadd_idx : isAdd idx = false := by simp [isAdd, hnG]
      have hmul_idx : isMul idx = false := by simp [isMul, hnG]
      have hlt_p : idx.1 - G < pass.length := by
        dsimp [idx]; rw [Nat.add_sub_cancel_left]; exact List.idxOf_lt_length_of_mem hpass_mem
      have hu_eq : pass[idx.1 - G]'hlt_p = u := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hpass_mem)]
        congr 1; exact Nat.add_sub_cancel_left _ _
      have hu_act : u ∈ activeNodes C t := by
        rw [activeNodes, List.mem_dedup, wiresCrossingCut, List.mem_flatMap] at hu
        rcases hu with ⟨g, _, hmem⟩
        split_ifs at hmem with hg
        · exact activeNodes_mem_of_lt C (by omega) hg.2 (List.mem_filter.mp hmem).1 hlet
        · cases hmem
      rw [hslot]; simp only [x3, x2, x1, Matrix.of_apply, hmul_idx, hadd_idx, Bool.false_eq_true,
        ↓reduceIte, fRoute, hnG, ↓reduceDIte, hlt_p, hu_eq]; exact hx u hu_act
    · have hlev_eq : C.nodeLevel u = t + 1 := by omega
      rcases u with c | idx | g
      · simp [DagCircuit.nodeLevel_def] at hlev_eq
      · simp [DagCircuit.nodeLevel_def] at hlev_eq
      · have hg_lev : C.gateLevel g = t + 1 := by simpa [DagCircuit.nodeLevel_def] using hlev_eq
        have hg_mem : g ∈ gates := mem_gatesAtLevel C |>.mpr hg_lev
        let k := gates.idxOf g
        have hk : k < gates.length := List.idxOf_lt_length_of_mem hg_mem
        have hbd : gateSegStart C t (k + 1) - 1 < P := by
          have := gateSegStart_lt_succ C t hk
          have := gateSegStart_mono C t (by omega : k + 1 ≤ gates.length)
          dsimp only [G] at hG_le; omega
        have hslot : activeSlot C (t + 1) P hP (.inr (.inr g)) =
            ⟨gateSegStart C t (k + 1) - 1, hbd⟩ := by
          apply Fin.ext; simp only [activeSlot, hlet, ↓reduceIte, k, gates]
          exact Nat.mod_eq_of_lt hbd
        have hg_eq : gates[k]'hk = g := List.getElem_idxOf hk
        rw [hslot]; simpa [hg_eq] using hx3_gate hk
  · intro i
    have hiP : i.1 < P := lt_of_lt_of_le i.isLt hND
    rw [Matrix.add_apply, hsA i]
    by_cases hle : C.nodeLevel (C.outputs i) ≤ t
    · have hle' : C.nodeRefLevel C.gateLevel (C.outputs i) ≤ t := by
        simpa [DagCircuit.nodeLevel_def] using hle
      simp [yOut, outMask, hle', show C.nodeRefLevel C.gateLevel (C.outputs i) ≤ t + 1 by omega,
        show C.nodeRefLevel C.gateLevel (C.outputs i) ≠ t + 1 by omega, i.isLt]
    · by_cases heq1 : C.nodeLevel (C.outputs i) = t + 1
      · have hle' : C.nodeRefLevel C.gateLevel (C.outputs i) ≤ t + 1 := by
          simpa [DagCircuit.nodeLevel_def] using heq1.le
        have hle0 : ¬ C.nodeRefLevel C.gateLevel (C.outputs i) ≤ t := by
          simpa [DagCircuit.nodeLevel_def] using hle
        simp only [hle0, ↓reduceIte, add_zero, DagCircuit.nodeLevel_def, hle']
        rcases hout : C.outputs i with c | idx | g
        · simp [DagCircuit.nodeLevel_def, hout] at heq1
        · simp [DagCircuit.nodeLevel_def, hout] at heq1
        · have hg_lev : C.gateLevel g = t + 1 := by
            simpa [DagCircuit.nodeLevel_def, hout] using heq1
          have hle_g : ¬ C.nodeLevel (.inr (.inr g)) ≤ t := by simpa [hout] using hle
          have hg_mem : g ∈ gates := mem_gatesAtLevel C |>.mpr hg_lev
          let k := gates.idxOf g
          have hk : k < gates.length := List.idxOf_lt_length_of_mem hg_mem
          have hbd : gateSegStart C t (k + 1) - 1 < P := by
            have := gateSegStart_lt_succ C t hk
            have := gateSegStart_mono C t (by omega : k + 1 ≤ gates.length)
            dsimp only [G] at hG_le; omega
          have hfOut : fOut ⟨i.1, hiP⟩ = ⟨gateSegStart C t (k + 1) - 1, hbd⟩ := by
            apply Fin.ext
            simp only [fOut, i.isLt, ↓reduceDIte, hout, hg_lev, activeSlot, hle_g, ↓reduceIte, k,
              gates]
            exact Nat.mod_eq_of_lt hbd
          have hg_eq : gates[k]'hk = g := List.getElem_idxOf hk
          simp only [yOut, outMask, Matrix.hadamard_apply, Matrix.of_apply, i.isLt, hg_lev,
            ↓reduceIte, hfOut, DagCircuit.eval_apply, hout, DagCircuit.nodeRefVal_inr_inr,
            DagCircuit.nodeLevel_def, DagCircuit.nodeRefLevel_inr_inr]
          simpa [hg_eq] using hx3_gate hk
      · have hle' : ¬ C.nodeRefLevel C.gateLevel (C.outputs i) ≤ t := by
          simpa [DagCircuit.nodeLevel_def] using hle
        have heq1' : C.nodeRefLevel C.gateLevel (C.outputs i) ≠ t + 1 := by
          simpa [DagCircuit.nodeLevel_def] using heq1
        simp [yOut, outMask, hle', heq1',
          show ¬ C.nodeRefLevel C.gateLevel (C.outputs i) ≤ t + 1 by omega, i.isLt]
  · intro k c hk; rw [Matrix.add_apply, hsA_zero k c hk, add_zero]; simp [yOut, outMask, hk]

/-- Simulates any unbounded-arity `(N * D, s, Δ, w)`-DAG arithmetic circuit (`1 ≤ D`) by a
cyclic `BaseConv` network with `Δ' = O((Δ + 1) * (log(w + N * D) + 1))`, `N' = O(w + N * D)`,
and `(BB^*)^1_2` weights (`thm:AC-BC-equiv-zoology`). -/
theorem dagCircuit_to_cyclicBaseConv {N D s Δ w : ℕ} (hD : 1 ≤ D)
    (C : DagCircuit (N * D) (N * D)) (hC : IsDagCircuitOfType (N * D) s Δ w C) :
    ∃ (Δ' N' : ℕ) (M : CyclicBaseConvNetwork N Δ' D N' D),
      Δ' ≤ 50 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (w + N * D) ∧ (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M.eval u = unflattenVec (C.eval (flattenMat u)) := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨0, 0, ⟨le_rfl, le_rfl, 0, 0, le_rfl, (Nat.zero_add D).le, finZeroElim⟩,
      Nat.zero_le _, Nat.zero_le _, fun t ↦ Fin.elim0 t, fun u ↦ ?_⟩
    ext i; exact Fin.elim0 i
  have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
  rw [isDagCircuitOfType_iff] at hC
  have hCw : C.width ≤ w := hC.2.2
  have hCd : C.depth ≤ Δ := hC.2.1
  let B := max 1 (max w (N * D)); let r := Nat.log 2 B + 1; let P := 2 ^ r
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hP_pos : 0 < P := Nat.one_le_pow r 2 (by decide)
  have hB_lt : B < P := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
  have hw_le : C.width ≤ P :=
    le_trans hCw (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_lt.le)
  have hND_le : N * D ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_lt.le
  have hN_le_P : N ≤ P := le_trans (Nat.le_mul_of_pos_right N hD) hND_le
  have hP_bd : P ≤ 2 * B := by
    have := Nat.pow_log_le_self 2 (by omega : B ≠ 0); simp only [P, r, pow_succ, mul_comm]; omega
  have hB_le : B ≤ w + N * D := max_le (Nat.le_add_left_of_le (Nat.mul_pos hN hD))
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hr_bd : r ≤ Nat.log 2 (max 2 (w + N * D)) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  obtain ⟨lsUnpack, hlenUnpack, hKUnpack, hEvalUnpack⟩ := exists_layers_for_unpack hN hD hND_le
  let fOut0 : Fin P → Fin P := fun i ↦ if hi : i.1 < N * D then match C.outputs ⟨i.1, hi⟩ with
    | .inr (.inl idx) => ⟨idx.1, lt_of_lt_of_le idx.isLt hND_le⟩ | _ => ⟨0, hP_pos⟩ else ⟨0, hP_pos⟩
  obtain ⟨lsOut0Route, hlenOut0Route, hKOut0Route, hEvalOut0Route⟩ :=
    exists_layers_for_funRouting (D := D) fOut0
  let out0Mask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i c ↦
    if hi : i.1 < N * D ∧ c.1 = 0 then
      match C.outputs ⟨i.1, hi.1⟩ with | .inr (.inl _) => 1 | _ => 0 else 0
  let out0Const : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun i c ↦
    if hi : i.1 < N * D ∧ c.1 = 0 then
      match C.outputs ⟨i.1, hi.1⟩ with | .inl a => C.consts a | _ => 0 else 0
  let out0MaskLayer : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, 0, 0, blockPut 0 out0Mask + blockOnes 15 + blockOnes 23⟩
  let out0AddLayer : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, blockPut 0 out0Const, 0, blockOnes 0 + blockOnes 15 + blockOnes 23⟩
  let fInit : Fin P → Fin P := fun j ↦ if hj : j.1 < (activeNodes C 0).length then
    match (activeNodes C 0)[j.1]'hj with
    | .inr (.inl idx) => ⟨idx.1, lt_of_lt_of_le idx.isLt hND_le⟩ | _ => ⟨0, hP_pos⟩ else ⟨0, hP_pos⟩
  obtain ⟨lsInitRoute, hlenInitRoute, hKInitRoute, hEvalInitRoute⟩ :=
    exists_layers_for_funRouting (D := D) fInit
  let initKeepMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun j c ↦ if c.1 = 0 then
    if hj : j.1 < (activeNodes C 0).length then
      match (activeNodes C 0)[j.1]'hj with | .inr (.inl _) => 1 | _ => 0 else 0 else 0
  let initConstMat : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun j c ↦ if c.1 = 0 then
    if hj : j.1 < (activeNodes C 0).length then
      match (activeNodes C 0)[j.1]'hj with | .inl a => C.consts a | _ => 0 else 0 else 0
  let initKeepLayer : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, 0, 0, blockPut 0 initKeepMask + blockOnes 15 + blockOnes 23⟩
  let initAddLayer : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, blockPut 0 initConstMat, 0, blockOnes 0 + blockOnes 15 + blockOnes 23⟩
  have hStepExist : ∀ m ≤ C.depth, ∃ ls : List (CyclicBaseConvLayer (32 * P) D),
      ls.length = m * (25 * r + 4) ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (u : Matrix (Fin N) (Fin D) ℝ) (x0 sA0 : Matrix (Fin P) (Fin D) ℝ),
        (∀ nd ∈ activeNodes C 0, x0 (activeSlot C 0 P hP_pos nd) ⟨0, hD⟩ =
            C.nodeRefVal (flattenMat u) (C.gateVal (flattenMat u)) nd) →
        (∀ i : Fin (N * D), sA0 ⟨i.1, lt_of_lt_of_le i.isLt hND_le⟩ ⟨0, hD⟩ =
            if C.nodeLevel (C.outputs i) ≤ 0 then C.eval (flattenMat u) i else 0) →
        (∀ k c, ¬ (k.1 < N * D ∧ c.1 = 0) → sA0 k c = 0) →
        ∃ xm sAm : Matrix (Fin P) (Fin D) ℝ,
          evalCyclicLayerList ls (state32 x0 sA0 0) = state32 xm sAm 0 ∧
          (∀ nd ∈ activeNodes C m, xm (activeSlot C m P hP_pos nd) ⟨0, hD⟩ =
              C.nodeRefVal (flattenMat u) (C.gateVal (flattenMat u)) nd) ∧
          (∀ i : Fin (N * D), sAm ⟨i.1, lt_of_lt_of_le i.isLt hND_le⟩ ⟨0, hD⟩ =
              if C.nodeLevel (C.outputs i) ≤ m then C.eval (flattenMat u) i else 0) ∧
          (∀ k c, ¬ (k.1 < N * D ∧ c.1 = 0) → sAm k c = 0) := by
    intro m; induction m with
    | zero =>
        exact fun _ ↦ ⟨[], by simp, fun _ h ↦ False.elim (List.not_mem_nil h),
          fun u x0 sA0 hx0 hsA0 hsA0z ↦ ⟨x0, sA0, evalCyclicLayerList_nil _, hx0, hsA0, hsA0z⟩⟩
    | succ m ih =>
        intro hm
        obtain ⟨lsA, hlenA, hKA, hEA⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨lsS, hlenS, hKS, hES⟩ := exists_dagStep_layers hD C hND_le hw_le hm
        refine ⟨lsA ++ lsS, by simp [hlenA, hlenS]; ring,
          fun L hL ↦ (List.mem_append.mp hL).elim (hKA L) (hKS L), fun u x0 sA0 hx0 hsA0 hsA0z ↦ ?_⟩
        obtain ⟨xm, sAm, hEvalA, hxm, hsAm, hsAmz⟩ := hEA u x0 sA0 hx0 hsA0 hsA0z
        obtain ⟨xm', sAm', hEvalS, hxm', hsAm', hsAmz'⟩ := hES u xm sAm hxm hsAm hsAmz
        exact ⟨xm', sAm', by rw [evalCyclicLayerList_append, hEvalA, hEvalS], hxm', hsAm', hsAmz'⟩
  obtain ⟨lsSteps, hlenSteps, hKSteps, hEvalSteps⟩ := hStepExist C.depth le_rfl
  obtain ⟨lsPack, hlenPack, hKPack, hEvalPack⟩ := exists_layers_for_pack hN hD hND_le
  let lsAll : List (CyclicBaseConvLayer (32 * P) D) := lsUnpack ++ [save0To23Layer] ++
    lsOut0Route ++ [out0MaskLayer, out0AddLayer] ++ merge0To15And23To0Layers ++ lsInitRoute ++
    [initKeepLayer, initAddLayer] ++ lsSteps ++ [move15To0Layer] ++ lsPack
  have hLen : lsAll.length ≤ 50 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) := by
    have hsum : lsAll.length = lsUnpack.length + 1 + lsOut0Route.length + 2 + 2 +
        lsInitRoute.length + 2 + lsSteps.length + 1 + lsPack.length := by
      simp [lsAll, merge0To15And23To0Layers]; omega
    have h1 : lsAll.length ≤ 35 * r + 8 + C.depth * (25 * r + 4) := by
      rw [hsum, hlenOut0Route, hlenInitRoute, hlenSteps]; omega
    have h2 : 35 * r + 8 + C.depth * (25 * r + 4) ≤ 50 * (Δ + 1) * r := by nlinarith [hr1, hCd]
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left _ hr_bd))
  have hKAll : ∀ L ∈ lsAll, InKaleidoscope 1 2 L.W := fun L hL ↦ by
    have hL' : L ∈ lsUnpack ∨ L = save0To23Layer ∨ L ∈ lsOut0Route ∨ L = out0MaskLayer ∨
        L = out0AddLayer ∨ L ∈ merge0To15And23To0Layers ∨ L ∈ lsInitRoute ∨
        L = initKeepLayer ∨ L = initAddLayer ∨ L ∈ lsSteps ∨ L = move15To0Layer ∨
        L ∈ lsPack := by
      simpa [lsAll, or_assoc] using hL
    rcases hL' with h | rfl | h | rfl | rfl | h | h | rfl | rfl | h | rfl | h <;>
      first | exact zero_inKaleidoscope D | exact one_inKaleidoscope D |
        exact hKUnpack _ h | exact hKOut0Route _ h |
        exact merge0To15And23To0Layers_inKaleidoscope _ h | exact hKInitRoute _ h |
        exact hKSteps _ h | exact hKPack _ h
  have hN_le_32P : N ≤ 32 * P := le_trans hN_le_P (by omega)
  refine ⟨lsAll.length, 32 * P,
    ⟨hN_le_32P, le_rfl, 0, 0, by rw [Nat.zero_add]; exact hN_le_32P, (Nat.zero_add D).le,
      fun t ↦ lsAll[t]⟩, hLen, by nlinarith [hP_bd, hB_le],
    fun t ↦ hKAll lsAll[t] (List.getElem_mem t.isLt), fun u ↦ ?_⟩
  rw [CyclicBaseConvNetwork.eval_def]; dsimp only; rw [evalCyclicLayerSeq_of_list]
  have hZero : (zeroPadMat u : Matrix (Fin (32 * P)) (Fin D) ℝ) =
      state32 (zeroPadMat u : Matrix (Fin P) (Fin D) ℝ) 0 0 := by
    ext r c; by_cases hr : r.1 < P <;> simp [zeroPadMat_apply, state32_apply, hr]; omega
  let xUnpacked : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun k c ↦
    if hk : k.1 < N * D ∧ c.1 = 0 then flattenMat u ⟨k.1, hk.1⟩ else 0
  let sA0 : Matrix (Fin P) (Fin D) ℝ :=
    Matrix.hadamard (Matrix.of fun i c ↦ xUnpacked (fOut0 i) c) out0Mask + out0Const
  let x0 : Matrix (Fin P) (Fin D) ℝ :=
    Matrix.hadamard (Matrix.of fun j c ↦ xUnpacked (fInit j) c) initKeepMask + initConstMat
  have hsA0 : ∀ i : Fin (N * D), sA0 ⟨i.1, lt_of_lt_of_le i.isLt hND_le⟩ ⟨0, hD⟩ =
      if C.nodeLevel (C.outputs i) ≤ 0 then C.eval (flattenMat u) i else 0 := fun i ↦ by
    simp only [sA0, Matrix.add_apply, Matrix.hadamard_apply, Matrix.of_apply,
      out0Mask, out0Const, fOut0, i.isLt, ↓reduceDIte, DagCircuit.eval_apply]
    rcases hout : C.outputs i with c | idx | g
    · simp [hout]
    · simp [hout, xUnpacked, idx.isLt]
    · have := one_le_gateLevel C g; simp [hout, show ¬ C.gateLevel g ≤ 0 by omega]
  have hsA0z : ∀ k c, ¬ (k.1 < N * D ∧ c.1 = 0) → sA0 k c = 0 := fun k c hk ↦ by
    simp [sA0, out0Mask, out0Const, hk]
  have hx0 : ∀ nd ∈ activeNodes C 0, x0 (activeSlot C 0 P hP_pos nd) ⟨0, hD⟩ =
      C.nodeRefVal (flattenMat u) (C.gateVal (flattenMat u)) nd := by
    intro nd hnd
    have hnd_lev : C.nodeLevel nd ≤ 0 := nodeLevel_le_of_mem_activeNodes C hnd
    have hact_le : (activeNodes C 0).length ≤ P := by
      rcases Nat.eq_zero_or_pos C.depth with h0 | hpos
      · rw [activeNodes_zero_eq_nil C h0] at hnd; cases hnd
      · have hcut0 : C.cutWidth 0 ≤ C.width := by
          rw [DagCircuit.width_def]
          exact Finset.le_sup (f := C.cutWidth) (Finset.mem_range.mpr hpos)
        exact le_trans (activeNodes_length_le C 0) (le_trans hcut0 hw_le)
    have hidx_lt : (activeNodes C 0).idxOf nd < (activeNodes C 0).length :=
      List.idxOf_lt_length_of_mem hnd
    have hidx_P : (activeNodes C 0).idxOf nd < P := lt_of_lt_of_le hidx_lt hact_le
    have hslot : activeSlot C 0 P hP_pos nd = ⟨(activeNodes C 0).idxOf nd, hidx_P⟩ := by
      apply Fin.ext; simp [activeSlot, Nat.mod_eq_of_lt hidx_P]
    rw [hslot]
    simp only [x0, Matrix.add_apply, Matrix.hadamard_apply, Matrix.of_apply,
      initKeepMask, initConstMat, fInit, hidx_lt, ↓reduceDIte, ↓reduceIte,
      List.getElem_idxOf hidx_lt]
    rcases nd with c | idx | g
    · simp
    · simp [xUnpacked, idx.isLt]
    · have := one_le_gateLevel C g; simp at hnd_lev; omega
  obtain ⟨xm, sAm, hxFinalEval, _, hsAmSpec, hsAmz⟩ := hEvalSteps u x0 sA0 hx0 hsA0 hsA0z
  have hsAm_eq : sAm = Matrix.of fun k c ↦
      if hk : k.1 < N * D ∧ c.1 = 0 then C.eval (flattenMat u) ⟨k.1, hk.1⟩ else 0 := by
    ext k c; by_cases hk : k.1 < N * D ∧ c.1 = 0
    · have hc0 : c = ⟨0, hD⟩ := Fin.ext hk.2; subst hc0
      simp only [Matrix.of_apply, hk]
      have hspec := hsAmSpec ⟨k.1, hk.1⟩
      rw [ite_eq_left (nodeLevel_outputs_le_depth C ⟨k.1, hk.1⟩)] at hspec; exact hspec
    · simp only [Matrix.of_apply, hk, ↓reduceDIte]; exact hsAmz k c hk
  simp only [lsAll, evalCyclicLayerList_append, evalCyclicLayerList_cons, evalCyclicLayerList_nil]
  rw [hZero, hEvalUnpack, save0To23Layer_eval hP_pos, hEvalOut0Route, eval_block0_mask_keep,
    eval_block0_addConst_keep, evalCyclicLayerList_merge0To15And23To0 hP_pos, hEvalInitRoute,
    eval_block0_mask_keep, eval_block0_addConst_keep,
    show Matrix.hadamard (Matrix.of fun i c ↦ (Matrix.of fun k c ↦
        if hk : k.1 < N * D ∧ c.1 = 0 then flattenMat u ⟨k.1, hk.1⟩ else 0) (fOut0 i) c)
      out0Mask + out0Const + 0 = sA0 from add_zero _,
    show Matrix.hadamard (Matrix.of fun i c ↦ (Matrix.of fun k c ↦
        if hk : k.1 < N * D ∧ c.1 = 0 then flattenMat u ⟨k.1, hk.1⟩ else 0) (fInit i) c)
      initKeepMask + initConstMat = x0 from rfl,
    hxFinalEval, move15To0Layer_eval hP_pos, hsAm_eq, hEvalPack]
  have hi2r_fn : ∀ i : Fin N, i.1 < 2 ^ r := fun i ↦ by dsimp only [P] at hN_le_P; omega
  ext i j; simp only [sliceMat_apply, state32_apply, zeroPadMat_apply, Nat.zero_add,
    hi2r_fn i, i.isLt, j.isLt, ↓reduceDIte]

/-- Simulates any unbounded-arity `(N * D, s, Δ, w)`-DAG arithmetic circuit (`1 ≤ D`) by a
strictly causal `BaseConv` network with `(BB^*)^1_2` weights (`thm:AC-BC-equiv-zoology`). -/
theorem dagCircuit_to_baseConv {N D s Δ w : ℕ} (hD : 1 ≤ D)
    (C : DagCircuit (N * D) (N * D)) (hC : IsDagCircuitOfType (N * D) s Δ w C) :
    ∃ (Δ' N' : ℕ) (M : BaseConvNetwork N Δ' D N' D),
      Δ' ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (100 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) + 1) * (w + N * D) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M.eval u = unflattenVec (C.eval (flattenMat u)) := by
  obtain ⟨ℓ, N₁, Mcyc, hℓ, hN₁, hK, hEval⟩ := dagCircuit_to_cyclicBaseConv hD C hC
  obtain ⟨M, _, _, hK', hEval'⟩ := cyclicBaseConv_to_baseConv Mcyc
  have hℓ3 : 3 * ℓ ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) :=
    (Nat.mul_le_mul_left 3 hℓ).trans_eq (by ring)
  refine ⟨3 * ℓ, (2 * ℓ + 1) * N₁, M, hℓ3, ?_, hK' hK, fun u ↦ (hEval' u).trans (hEval u)⟩
  nlinarith [hℓ, hN₁]

end Papers.arxiv_2503_12295
