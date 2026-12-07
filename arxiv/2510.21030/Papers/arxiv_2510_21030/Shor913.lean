module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Overlapped-repetition Shor
   codes achieving fourfold asymptotic rate", arXiv:2510.21030 (v2),
   https://arxiv.org/abs/2510.21030v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21030.CSSPrelims

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The `[[9, 1, 3]]` Shor Code and Syndrome Tables

This module formalizes Section II.A and Tables I and II of En-Jui Chang, *"Overlapped-repetition
Shor codes achieving fourfold asymptotic rate"* (`arXiv:2510.21030v2`), under standard Lean
axioms, built directly on the canonical `QuantumCoding.CSSCode` and
`QuantumInformation.PauliString` carriers.

Main results include:
- The `[[9, 1, 3]]` Shor CSS code `shor913CSS`, with explicit stabilizer generators `g_0..g_7`,
  check weights `6` and `2`, stabilizer count `8` (`shor913CSS_numStabilizers`), total stabilizer
  weight `24`, average stabilizer weight `3`, grouped rule count `16` vs. `256` syndrome
  patterns (`shor913GroupedRecoveryRules_eq`, `shor913FullSyndromeSpaceSize_eq`), CSS
  commutativity `shor913CSS_commutes`, nontrivial codespace `shor913CSS_codespace_ne_bot`,
  logical dimension `1`, code rate `1 / 9`, and `xDist = zDist = dist = pauliDistance = 3`.
- The 8-bit syndrome map `shor913Syndrome` on `QuantumInformation.PauliString (Fin 9)` and its
  kernel characterization `shor913Syndrome_eq_zero_iff`.
- Single-qubit and weight-two Pauli errors (`singleXPauli`, `singleZPauli`, `singleYPauli`,
  `twoQubitXZPauli`, `twoQubitYZPauli`) with verified Pauli weights and overlapping equivalence
  `twoQubitXZPauli_self`.
- Complete verification of all 27 single-qubit syndromes (Table I), the three degenerate
  $Z$-error blocks, injectivity and nonvanishing of the 21 non-degenerate representatives, all 12
  tabulated weight-two syndromes (Table II), their unique separation from all weight-0 and
  weight-1 error representatives (`shor913_table2_correctable_witness`), and an explicit
  uncorrectable weight-two $Z_0 Z_3$ witness (`shor913_uncorrectable_weight2_witness`).
-/

public section

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding QuantumInformation TauCeti

/-! ### 1. Stabilizer Matrices, Weights, Commutativity, and Parameters of `[[9, 1, 3]]` -/

section Shor913Code

/-- The $2 \times 9$ binary $X$-stabilizer parity-check matrix of the $[[9, 1, 3]]$ Shor code,
with rows $g_0 = X_0 X_1 X_2 X_3 X_4 X_5$ and $g_1 = X_0 X_1 X_2 X_6 X_7 X_8$. -/
def shor913XMatrix : Matrix (Fin 2) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j.val < 6 then 1 else 0) else (if j.val < 3 ∨ 6 ≤ j.val then 1 else 0)

/-- Definitional expansion of `shor913XMatrix`. -/
theorem shor913XMatrix_def :
    shor913XMatrix = Matrix.of fun (i : Fin 2) (j : Fin 9) ↦
      if i = 0 then (if j.val < 6 then 1 else 0)
      else (if j.val < 3 ∨ 6 ≤ j.val then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `shor913XMatrix`. -/
@[simp]
theorem shor913XMatrix_apply (i : Fin 2) (j : Fin 9) :
    shor913XMatrix i j =
      if i = 0 then (if j.val < 6 then 1 else 0)
      else (if j.val < 3 ∨ 6 ≤ j.val then 1 else 0) := by
  rfl

/-- The $6 \times 9$ binary $Z$-stabilizer parity-check matrix of the $[[9, 1, 3]]$ Shor code,
with rows $g_2 = Z_0 Z_1$, $g_3 = Z_1 Z_2$, $g_4 = Z_3 Z_4$, $g_5 = Z_4 Z_5$, $g_6 = Z_6 Z_7$, and
$g_7 = Z_7 Z_8$. -/
def shor913ZMatrix : Matrix (Fin 6) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j ↦
    if j.val = 3 * (i.val / 2) + i.val % 2 ∨ j.val = 3 * (i.val / 2) + i.val % 2 + 1 then 1 else 0

/-- Definitional expansion of `shor913ZMatrix`. -/
theorem shor913ZMatrix_def :
    shor913ZMatrix = Matrix.of fun (i : Fin 6) (j : Fin 9) ↦
      if j.val = 3 * (i.val / 2) + i.val % 2 ∨ j.val = 3 * (i.val / 2) + i.val % 2 + 1
      then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `shor913ZMatrix`. -/
@[simp]
theorem shor913ZMatrix_apply (i : Fin 6) (j : Fin 9) :
    shor913ZMatrix i j =
      if j.val = 3 * (i.val / 2) + i.val % 2 ∨ j.val = 3 * (i.val / 2) + i.val % 2 + 1
      then 1 else 0 := by
  rfl

/-- The $[[9, 1, 3]]$ Shor code as a `QuantumCoding.CSSCode (Fin 9) (Fin 2) (Fin 6)`. -/
def shor913CSS : QuantumCoding.CSSCode (Fin 9) (Fin 2) (Fin 6) :=
  ⟨shor913XMatrix, shor913ZMatrix⟩

/-- Definitional expansion of `shor913CSS`. -/
theorem shor913CSS_def : shor913CSS = ⟨shor913XMatrix, shor913ZMatrix⟩ := by rfl

/-- The $X$-check matrix of `shor913CSS` is `shor913XMatrix`. -/
@[simp]
theorem shor913CSS_hX : shor913CSS.hX = shor913XMatrix := by rfl

/-- The $Z$-check matrix of `shor913CSS` is `shor913ZMatrix`. -/
@[simp]
theorem shor913CSS_hZ : shor913CSS.hZ = shor913ZMatrix := by rfl

/-- Explicit vector form of $g_0 = X_0 X_1 X_2 X_3 X_4 X_5$. -/
theorem shor913XMatrix_row_zero : shor913XMatrix.row 0 = ![1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  decide

/-- Explicit vector form of $g_1 = X_0 X_1 X_2 X_6 X_7 X_8$. -/
theorem shor913XMatrix_row_one : shor913XMatrix.row 1 = ![1, 1, 1, 0, 0, 0, 1, 1, 1] := by
  decide

/-- Explicit vector form of $g_2 = Z_0 Z_1$. -/
theorem shor913ZMatrix_row_zero : shor913ZMatrix.row 0 = ![1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Explicit vector form of $g_3 = Z_1 Z_2$. -/
theorem shor913ZMatrix_row_one : shor913ZMatrix.row 1 = ![0, 1, 1, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Explicit vector form of $g_4 = Z_3 Z_4$. -/
theorem shor913ZMatrix_row_two : shor913ZMatrix.row 2 = ![0, 0, 0, 1, 1, 0, 0, 0, 0] := by
  decide

/-- Explicit vector form of $g_5 = Z_4 Z_5$. -/
theorem shor913ZMatrix_row_three : shor913ZMatrix.row 3 = ![0, 0, 0, 0, 1, 1, 0, 0, 0] := by
  decide

/-- Explicit vector form of $g_6 = Z_6 Z_7$. -/
theorem shor913ZMatrix_row_four : shor913ZMatrix.row 4 = ![0, 0, 0, 0, 0, 0, 1, 1, 0] := by
  decide

/-- Explicit vector form of $g_7 = Z_7 Z_8$. -/
theorem shor913ZMatrix_row_five : shor913ZMatrix.row 5 = ![0, 0, 0, 0, 0, 0, 0, 1, 1] := by
  decide

/-- Both $X$-stabilizer generators $g_0, g_1$ have weight $6$. -/
@[simp]
theorem shor913CSS_xCheckWeight (i : Fin 2) : shor913CSS.xCheckWeight i = 6 := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, shor913CSS_hX]
  fin_cases i <;> decide

/-- All six $Z$-stabilizer generators $g_2, \dots, g_7$ have weight $2$. -/
@[simp]
theorem shor913CSS_zCheckWeight (i : Fin 6) : shor913CSS.zCheckWeight i = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, shor913CSS_hZ]
  fin_cases i <;> decide

/-- The total stabilizer weight of the $[[9, 1, 3]]$ Shor code is
$2 \times 6 + 6 \times 2 = 24$. -/
@[simp]
theorem shor913CSS_totalStabilizerWeight : cssTotalStabilizerWeight shor913CSS = 24 := by
  rw [cssTotalStabilizerWeight_def]
  simp

/-- The average stabilizer weight of the $[[9, 1, 3]]$ Shor code is $24 / 8 = 3$. -/
@[simp]
theorem shor913CSS_avgStabilizerWeight : cssAvgStabilizerWeight shor913CSS = 3 := by
  rw [cssAvgStabilizerWeight_def, shor913CSS_totalStabilizerWeight]
  norm_num

/-- The $X$- and $Z$-stabilizer generators of `shor913CSS` mutually commute. -/
theorem shor913CSS_commutes : shor913CSS.Commutes := by
  refine cssCode_commutes_of_dotProduct fun j k ↦ ?_
  rw [shor913CSS_hX, shor913CSS_hZ]
  fin_cases j <;> fin_cases k <;> decide

/-- The stabilizer codespace of `shor913CSS` in $\mathcal{H}_2^{\otimes 9}$ is nontrivial. -/
theorem shor913CSS_codespace_ne_bot : shor913CSS.cssCodespace ≠ ⊥ :=
  QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot shor913CSS_commutes

/-- The two rows of `shor913XMatrix` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_shor913XMatrix :
    LinearIndependent (ZMod 2) shor913XMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  decide

/-- The six rows of `shor913ZMatrix` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_shor913ZMatrix :
    LinearIndependent (ZMod 2) shor913ZMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  decide

/-- The $[[9, 1, 3]]$ Shor code encodes $k = 1$ logical qubit. -/
@[simp]
theorem shor913CSS_logicalDim : shor913CSS.logicalDim = 1 := by
  have hX : LinearIndependent (ZMod 2) shor913CSS.hX.row := by
    rw [shor913CSS_hX]; exact linearIndependent_row_shor913XMatrix
  have hZ : LinearIndependent (ZMod 2) shor913CSS.hZ.row := by
    rw [shor913CSS_hZ]; exact linearIndependent_row_shor913ZMatrix
  rw [logicalDim_eq_of_linearIndependent hX hZ]
  norm_num

/-- The code rate of the $[[9, 1, 3]]$ Shor code is $1 / 9$. -/
@[simp]
theorem shor913CSS_codeRate : cssCodeRate shor913CSS = 1 / 9 := by
  rw [cssCodeRate_def, shor913CSS_logicalDim]
  norm_num

/-- The $[[9, 1, 3]]$ Shor code has $2 + 6 = 8$ stabilizer generators. -/
theorem shor913CSS_numStabilizers : Fintype.card (Fin 2) + Fintype.card (Fin 6) = 8 := by
  decide

/-- The $[[9, 1, 3]]$ Shor code ($d = 3$) reduces decoding across its four two-bit stabilizer
groups to $(1 + 3) 2^2 = 16$ elementary recovery rules. -/
theorem shor913GroupedRecoveryRules_eq : shorGroupedRecoveryRules 3 = 16 :=
  shorGroupedRecoveryRules_three

/-- The full unstructured syndrome space of the $[[9, 1, 3]]$ Shor code has size $2^8 = 256$. -/
theorem shor913FullSyndromeSpaceSize_eq : shorFullSyndromeSpaceSize 3 = 256 :=
  shorFullSyndromeSpaceSize_three

/-! ### 2. Logical Operators and Quantum Distances of `[[9, 1, 3]]` -/

/-- Canonical weight-$3$ logical-$X$ representative $\bar{X} = X_0 X_1 X_2$. -/
def shor913LogicalX : Fin 9 → ZMod 2 := fun j ↦ if j.val < 3 then 1 else 0

/-- Definitional expansion of `shor913LogicalX`. -/
theorem shor913LogicalX_def :
    shor913LogicalX = fun (j : Fin 9) ↦ if j.val < 3 then 1 else 0 := by rfl

/-- Canonical weight-$3$ logical-$Z$ representative $\bar{Z} = Z_0 Z_3 Z_6$. -/
def shor913LogicalZ : Fin 9 → ZMod 2 :=
  fun j ↦ if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 then 1 else 0

/-- Definitional expansion of `shor913LogicalZ`. -/
theorem shor913LogicalZ_def :
    shor913LogicalZ = fun (j : Fin 9) ↦ if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 then 1 else 0 := by
  rfl

/-- `shor913LogicalX` has Hamming weight $3$. -/
@[simp]
theorem hammingNorm_shor913LogicalX : hammingNorm shor913LogicalX = 3 := by decide

/-- `shor913LogicalZ` has Hamming weight $3$. -/
@[simp]
theorem hammingNorm_shor913LogicalZ : hammingNorm shor913LogicalZ = 3 := by decide

/-- `shor913LogicalX` lies in the $X$-normalizer of `shor913CSS` outside its $X$-stabilizer. -/
theorem shor913LogicalX_mem_xNormalizer_not_xStabilizer :
    shor913LogicalX ∈ shor913CSS.xNormalizerCode ∧
      shor913LogicalX ∉ shor913CSS.xStabilizerCode := by
  rw [CSSCode.mem_xNormalizerCode_iff, CSSCode.mem_xStabilizerCode_iff, shor913CSS_hZ,
    shor913CSS_hX]
  decide

/-- `shor913LogicalZ` lies in the $Z$-normalizer of `shor913CSS` outside its $Z$-stabilizer. -/
theorem shor913LogicalZ_mem_zNormalizer_not_zStabilizer :
    shor913LogicalZ ∈ shor913CSS.zNormalizerCode ∧
      shor913LogicalZ ∉ shor913CSS.zStabilizerCode := by
  rw [CSSCode.mem_zNormalizerCode_iff, CSSCode.mem_zStabilizerCode_iff, shor913CSS_hX,
    shor913CSS_hZ]
  decide

private lemma fin9_sum {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have h : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [h]; simp [add_assoc]

private lemma shor913_hammingNorm_eq (w : Fin 9 → ZMod 2) :
    hammingNorm w =
      ((if w 0 ≠ 0 then 1 else 0) + (if w 1 ≠ 0 then 1 else 0) + (if w 2 ≠ 0 then 1 else 0)) +
      ((if w 3 ≠ 0 then 1 else 0) + (if w 4 ≠ 0 then 1 else 0) + (if w 5 ≠ 0 then 1 else 0)) +
      ((if w 6 ≠ 0 then 1 else 0) + (if w 7 ≠ 0 then 1 else 0) + (if w 8 ≠ 0 then 1 else 0)) := by
  rw [hammingNorm, Finset.card_filter, fin9_sum]; omega

private lemma shor913_hammingNorm_ge_three_of_xLogical {u : Fin 9 → ZMod 2}
    (hu1 : u ∈ shor913CSS.xNormalizerCode) (hu2 : u ∉ shor913CSS.xStabilizerCode) :
    3 ≤ hammingNorm u := by
  rw [CSSCode.mem_xNormalizerCode_iff, shor913CSS_hZ] at hu1
  have hrow (i : Fin 6) : shor913ZMatrix.row i ⬝ᵥ u = 0 := congrFun hu1 i
  have h01 : u 0 + u 1 = 0 := by
    have h := hrow 0; rw [shor913ZMatrix_row_zero, dotProduct, fin9_sum] at h; simpa using h
  have h12 : u 1 + u 2 = 0 := by
    have h := hrow 1; rw [shor913ZMatrix_row_one, dotProduct, fin9_sum] at h; simpa using h
  have h34 : u 3 + u 4 = 0 := by
    have h := hrow 2; rw [shor913ZMatrix_row_two, dotProduct, fin9_sum] at h; simpa using h
  have h45 : u 4 + u 5 = 0 := by
    have h := hrow 3; rw [shor913ZMatrix_row_three, dotProduct, fin9_sum] at h; simpa using h
  have h67 : u 6 + u 7 = 0 := by
    have h := hrow 4; rw [shor913ZMatrix_row_four, dotProduct, fin9_sum] at h; simpa using h
  have h78 : u 7 + u 8 = 0 := by
    have h := hrow 5; rw [shor913ZMatrix_row_five, dotProduct, fin9_sum] at h; simpa using h
  have hne0 : u ≠ 0 := fun h ↦ hu2 (h ▸ shor913CSS.xStabilizerCode.zero_mem)
  have hblk : ∀ a b c : ZMod 2, a + b = 0 → b + c = 0 →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
        3 ≤ (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if c ≠ 0 then 1 else 0) := by
    decide
  rw [shor913_hammingNorm_eq]
  rcases hblk (u 0) (u 1) (u 2) h01 h12 with ⟨ha0, ha1, ha2⟩ | h1
  · rcases hblk (u 3) (u 4) (u 5) h34 h45 with ⟨ha3, ha4, ha5⟩ | h2
    · rcases hblk (u 6) (u 7) (u 8) h67 h78 with ⟨ha6, ha7, ha8⟩ | h3
      · exfalso; apply hne0; ext j; fin_cases j <;> assumption
      · omega
    · omega
  · omega

private lemma shor913_zStabilizer_of_block_sums_eq_zero {v : Fin 9 → ZMod 2}
    (hb0 : v 0 + v 1 + v 2 = 0) (hb1 : v 3 + v 4 + v 5 = 0) (hb2 : v 6 + v 7 + v 8 = 0) :
    v ∈ shor913CSS.zStabilizerCode := by
  rw [CSSCode.mem_zStabilizerCode_iff, shor913CSS_hZ]
  refine ⟨![v 0, v 0 + v 1, v 3, v 3 + v 4, v 6, v 6 + v 7], ?_⟩
  have hblk : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b ∧ a + b = c := by decide
  obtain ⟨h01, h02⟩ := hblk (v 0) (v 1) (v 2) hb0
  obtain ⟨h34, h35⟩ := hblk (v 3) (v 4) (v 5) hb1
  obtain ⟨h67, h68⟩ := hblk (v 6) (v 7) (v 8) hb2
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, h01, h02, h34, h35, h67, h68]

private lemma shor913_hammingNorm_ge_three_of_zLogical {v : Fin 9 → ZMod 2}
    (hv1 : v ∈ shor913CSS.zNormalizerCode) (hv2 : v ∉ shor913CSS.zStabilizerCode) :
    3 ≤ hammingNorm v := by
  rw [CSSCode.mem_zNormalizerCode_iff, shor913CSS_hX] at hv1
  have hrow (i : Fin 2) : shor913XMatrix.row i ⬝ᵥ v = 0 := congrFun hv1 i
  have hg0 : (v 0 + v 1 + v 2) + (v 3 + v 4 + v 5) = 0 := by
    have h0 := hrow 0; rw [shor913XMatrix_row_zero, dotProduct, fin9_sum] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul,
      add_zero] at h0
    linear_combination h0
  have hg1 : (v 0 + v 1 + v 2) + (v 6 + v 7 + v 8) = 0 := by
    have h1 := hrow 1; rw [shor913XMatrix_row_one, dotProduct, fin9_sum] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul,
      add_zero] at h1
    linear_combination h1
  have hb0_ne : v 0 + v 1 + v 2 ≠ 0 := by
    intro hb0
    have hb1 : v 3 + v 4 + v 5 = 0 := by rw [hb0, zero_add] at hg0; exact hg0
    have hb2 : v 6 + v 7 + v 8 = 0 := by rw [hb0, zero_add] at hg1; exact hg1
    exact hv2 (shor913_zStabilizer_of_block_sums_eq_zero hb0 hb1 hb2)
  have hb1_ne : v 3 + v 4 + v 5 ≠ 0 := fun hb1 ↦ hb0_ne (by rw [hb1, add_zero] at hg0; exact hg0)
  have hb2_ne : v 6 + v 7 + v 8 ≠ 0 := fun hb2 ↦ hb0_ne (by rw [hb2, add_zero] at hg1; exact hg1)
  have hblk : ∀ a b c : ZMod 2, a + b + c ≠ 0 →
      1 ≤ (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if c ≠ 0 then 1 else 0) := by
    decide
  have h1 := hblk (v 0) (v 1) (v 2) hb0_ne
  have h2 := hblk (v 3) (v 4) (v 5) hb1_ne
  have h3 := hblk (v 6) (v 7) (v 8) hb2_ne
  rw [shor913_hammingNorm_eq]; omega

/-- The $X$-distance of the $[[9, 1, 3]]$ Shor code is $3$. -/
@[simp]
theorem shor913CSS_xDist : shor913CSS.xDist = 3 :=
  xDist_eq_of_bounds (fun _ h1 h2 ↦ shor913_hammingNorm_ge_three_of_xLogical h1 h2)
    ⟨shor913LogicalX, shor913LogicalX_mem_xNormalizer_not_xStabilizer.1,
      shor913LogicalX_mem_xNormalizer_not_xStabilizer.2, hammingNorm_shor913LogicalX⟩

/-- The $Z$-distance of the $[[9, 1, 3]]$ Shor code is $3$. -/
@[simp]
theorem shor913CSS_zDist : shor913CSS.zDist = 3 :=
  zDist_eq_of_bounds (fun _ h1 h2 ↦ shor913_hammingNorm_ge_three_of_zLogical h1 h2)
    ⟨shor913LogicalZ, shor913LogicalZ_mem_zNormalizer_not_zStabilizer.1,
      shor913LogicalZ_mem_zNormalizer_not_zStabilizer.2, hammingNorm_shor913LogicalZ⟩

/-- The CSS distance of the $[[9, 1, 3]]$ Shor code is $d = 3$. -/
@[simp]
theorem shor913CSS_dist : shor913CSS.dist = 3 :=
  dist_eq_of_xDist_zDist shor913CSS_xDist shor913CSS_zDist

/-- The operational Pauli distance of the $[[9, 1, 3]]$ Shor code is $3$. -/
@[simp]
theorem shor913CSS_pauliDistance : cssPauliDistance shor913CSS = 3 := by
  rw [cssPauliDistance_eq_dist (by simp), shor913CSS_dist]

/-! ### 3. Syndrome Map and Pauli Error Constructors -/

/-- The $8$-bit syndrome map of the $[[9, 1, 3]]$ Shor code acting on `PauliString (Fin 9)`: bits
$0$ and $1$ give the outer $Z$-syndrome from $g_0, g_1$, and bits $2, \dots, 7$ give the inner
$X$-syndrome from $g_2, \dots, g_7$. -/
def shor913Syndrome (p : QuantumInformation.PauliString (Fin 9)) : Fin 8 → ZMod 2 :=
  fun k ↦
    if h : k.val < 2 then shor913CSS.zSyndrome (pauliZPart p) ⟨k.val, h⟩
    else shor913CSS.xSyndrome (pauliXPart p) ⟨k.val - 2, by omega⟩

/-- Definitional expansion of `shor913Syndrome`. -/
theorem shor913Syndrome_def (p : QuantumInformation.PauliString (Fin 9)) :
    shor913Syndrome p = fun k : Fin 8 ↦
      if h : k.val < 2 then shor913CSS.zSyndrome (pauliZPart p) ⟨k.val, h⟩
      else shor913CSS.xSyndrome (pauliXPart p) ⟨k.val - 2, by omega⟩ := by
  rfl

/-- Explicit matrix-vector form of `shor913Syndrome`. -/
theorem shor913Syndrome_eq_mulVec (p : QuantumInformation.PauliString (Fin 9)) :
    shor913Syndrome p = fun k : Fin 8 ↦
      if h : k.val < 2 then (shor913XMatrix *ᵥ pauliZPart p) ⟨k.val, h⟩
      else (shor913ZMatrix *ᵥ pauliXPart p) ⟨k.val - 2, by omega⟩ := by
  ext k
  rw [shor913Syndrome_def]
  simp only [CSSCode.zSyndrome_def, CSSCode.xSyndrome_def, shor913CSS_hX, shor913CSS_hZ]

/-- The $8$-bit syndrome of a Pauli string vanishes iff its $X$-part lies in the $X$-normalizer
and its $Z$-part lies in the $Z$-normalizer of `shor913CSS`. -/
theorem shor913Syndrome_eq_zero_iff (p : QuantumInformation.PauliString (Fin 9)) :
    shor913Syndrome p = 0 ↔
      pauliXPart p ∈ shor913CSS.xNormalizerCode ∧ pauliZPart p ∈ shor913CSS.zNormalizerCode := by
  rw [CSSCode.mem_xNormalizerCode_iff_xSyndrome, CSSCode.mem_zNormalizerCode_iff_zSyndrome]
  simp only [funext_iff, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := h ⟨i.val + 2, by omega⟩
      rw [shor913Syndrome_def] at hi
      simpa using hi
    · have hi := h ⟨i.val, by omega⟩
      rw [shor913Syndrome_def] at hi
      simpa [i.isLt] using hi
  · rintro ⟨hX, hZ⟩ k
    rw [shor913Syndrome_def]
    dsimp only
    split_ifs with hk
    · exact hZ ⟨k.val, hk⟩
    · exact hX ⟨k.val - 2, by omega⟩

/-- Single-qubit Pauli-$X_j$ error as a `PauliString (Fin 9)`. -/
def singleXPauli (j : Fin 9) : QuantumInformation.PauliString (Fin 9) :=
  pauliOfXZ (Pi.single j 1) 0

/-- Definitional expansion of `singleXPauli`. -/
theorem singleXPauli_def (j : Fin 9) : singleXPauli j = pauliOfXZ (Pi.single j 1) 0 := by rfl

/-- Single-qubit Pauli-$Z_j$ error as a `PauliString (Fin 9)`. -/
def singleZPauli (j : Fin 9) : QuantumInformation.PauliString (Fin 9) :=
  pauliOfXZ 0 (Pi.single j 1)

/-- Definitional expansion of `singleZPauli`. -/
theorem singleZPauli_def (j : Fin 9) : singleZPauli j = pauliOfXZ 0 (Pi.single j 1) := by rfl

/-- Single-qubit Pauli-$Y_j$ error as a `PauliString (Fin 9)`. -/
def singleYPauli (j : Fin 9) : QuantumInformation.PauliString (Fin 9) :=
  pauliOfXZ (Pi.single j 1) (Pi.single j 1)

/-- Definitional expansion of `singleYPauli`. -/
theorem singleYPauli_def (j : Fin 9) :
    singleYPauli j = pauliOfXZ (Pi.single j 1) (Pi.single j 1) := by rfl

/-- Weight-two Pauli-$X_j Z_k$ error as a `PauliString (Fin 9)`. -/
def twoQubitXZPauli (j k : Fin 9) : QuantumInformation.PauliString (Fin 9) :=
  pauliOfXZ (Pi.single j 1) (Pi.single k 1)

/-- Definitional expansion of `twoQubitXZPauli`. -/
theorem twoQubitXZPauli_def (j k : Fin 9) :
    twoQubitXZPauli j k = pauliOfXZ (Pi.single j 1) (Pi.single k 1) := by rfl

/-- Weight-two Pauli-$Y_j Z_k$ error as a `PauliString (Fin 9)`. -/
def twoQubitYZPauli (j k : Fin 9) : QuantumInformation.PauliString (Fin 9) :=
  pauliOfXZ (Pi.single j 1) (Pi.single j 1 + Pi.single k 1)

/-- Definitional expansion of `twoQubitYZPauli`. -/
theorem twoQubitYZPauli_def (j k : Fin 9) :
    twoQubitYZPauli j k = pauliOfXZ (Pi.single j 1) (Pi.single j 1 + Pi.single k 1) := by rfl

/-- When the locations of an $X_j Z_k$ error overlap ($j = k$), the combined Pauli error equals
the single-qubit error $Y_j$. -/
@[simp]
theorem twoQubitXZPauli_self (j : Fin 9) : twoQubitXZPauli j j = singleYPauli j := by rfl

private lemma pauliWeight_pauliOfXZ_eq {Q : Type*} [Fintype Q] (x z : Q → ZMod 2) :
    pauliWeight (pauliOfXZ x z) = (Finset.univ.filter fun i ↦ x i ≠ 0 ∨ z i ≠ 0).card := by
  rw [pauliWeight_def]
  congr 1; ext i
  have h : ∀ s : SinglePauli, s ≠ .I ↔ s.xBit ≠ 0 ∨ s.zBit ≠ 0 := fun s ↦ by cases s <;> decide
  have hi := h (pauliOfXZ x z i)
  have hx : (pauliOfXZ x z i).xBit = x i := congrFun (pauliXPart_pauliOfXZ x z) i
  have hz : (pauliOfXZ x z i).zBit = z i := congrFun (pauliZPart_pauliOfXZ x z) i
  simpa [hx, hz] using hi

/-- Every single-qubit $X_j$ error has Pauli weight $1$. -/
@[simp]
theorem pauliWeight_singleXPauli (j : Fin 9) : pauliWeight (singleXPauli j) = 1 := by
  rw [singleXPauli_def, pauliWeight_pauliOfXZ_zero_right]
  fin_cases j <;> decide

/-- Every single-qubit $Z_j$ error has Pauli weight $1$. -/
@[simp]
theorem pauliWeight_singleZPauli (j : Fin 9) : pauliWeight (singleZPauli j) = 1 := by
  rw [singleZPauli_def, pauliWeight_pauliOfXZ_zero_left]
  fin_cases j <;> decide

/-- Every single-qubit $Y_j$ error has Pauli weight $1$. -/
@[simp]
theorem pauliWeight_singleYPauli (j : Fin 9) : pauliWeight (singleYPauli j) = 1 := by
  rw [singleYPauli_def, pauliWeight_pauliOfXZ_eq]
  fin_cases j <;> decide

/-- Every non-overlapping $X_j Z_k$ error ($j \ne k$) has Pauli weight $2$. -/
theorem pauliWeight_twoQubitXZPauli {j k : Fin 9} (hjk : j ≠ k) :
    pauliWeight (twoQubitXZPauli j k) = 2 := by
  rw [twoQubitXZPauli_def, pauliWeight_pauliOfXZ_eq]
  revert hjk; fin_cases j <;> fin_cases k <;> decide

/-- Every non-overlapping $Y_j Z_k$ error ($j \ne k$) has Pauli weight $2$. -/
theorem pauliWeight_twoQubitYZPauli {j k : Fin 9} (hjk : j ≠ k) :
    pauliWeight (twoQubitYZPauli j k) = 2 := by
  rw [twoQubitYZPauli_def, pauliWeight_pauliOfXZ_eq]
  revert hjk; fin_cases j <;> fin_cases k <;> decide

private def shor913SyndromeXZ (x z : Fin 9 → ZMod 2) : Fin 8 → ZMod 2 :=
  fun k ↦
    if h : k.val < 2 then (shor913XMatrix *ᵥ z) ⟨k.val, h⟩
    else (shor913ZMatrix *ᵥ x) ⟨k.val - 2, by omega⟩

private lemma shor913Syndrome_pauliOfXZ (x z : Fin 9 → ZMod 2) :
    shor913Syndrome (pauliOfXZ x z) = shor913SyndromeXZ x z := by
  rw [shor913Syndrome_eq_mulVec, pauliXPart_pauliOfXZ, pauliZPart_pauliOfXZ]; rfl

/-! ### 4. Complete Verification of Table I: All 27 Single-Qubit Error Syndromes -/

/-- Single-qubit $X_0$ syndrome: `00100000`. -/
@[simp] theorem shor913Syndrome_singleX_zero :
    shor913Syndrome (singleXPauli 0) = ![0, 0, 1, 0, 0, 0, 0, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_1$ syndrome: `00110000`. -/
@[simp] theorem shor913Syndrome_singleX_one :
    shor913Syndrome (singleXPauli 1) = ![0, 0, 1, 1, 0, 0, 0, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_2$ syndrome: `00010000`. -/
@[simp] theorem shor913Syndrome_singleX_two :
    shor913Syndrome (singleXPauli 2) = ![0, 0, 0, 1, 0, 0, 0, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_3$ syndrome: `00001000`. -/
@[simp] theorem shor913Syndrome_singleX_three :
    shor913Syndrome (singleXPauli 3) = ![0, 0, 0, 0, 1, 0, 0, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_4$ syndrome: `00001100`. -/
@[simp] theorem shor913Syndrome_singleX_four :
    shor913Syndrome (singleXPauli 4) = ![0, 0, 0, 0, 1, 1, 0, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_5$ syndrome: `00000100`. -/
@[simp] theorem shor913Syndrome_singleX_five :
    shor913Syndrome (singleXPauli 5) = ![0, 0, 0, 0, 0, 1, 0, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_6$ syndrome: `00000010`. -/
@[simp] theorem shor913Syndrome_singleX_six :
    shor913Syndrome (singleXPauli 6) = ![0, 0, 0, 0, 0, 0, 1, 0] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_7$ syndrome: `00000011`. -/
@[simp] theorem shor913Syndrome_singleX_seven :
    shor913Syndrome (singleXPauli 7) = ![0, 0, 0, 0, 0, 0, 1, 1] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $X_8$ syndrome: `00000001`. -/
@[simp] theorem shor913Syndrome_singleX_eight :
    shor913Syndrome (singleXPauli 8) = ![0, 0, 0, 0, 0, 0, 0, 1] := by
  rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]; decide

/-- Single-qubit $Y_0$ syndrome: `11100000`. -/
@[simp] theorem shor913Syndrome_singleY_zero :
    shor913Syndrome (singleYPauli 0) = ![1, 1, 1, 0, 0, 0, 0, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_1$ syndrome: `11110000`. -/
@[simp] theorem shor913Syndrome_singleY_one :
    shor913Syndrome (singleYPauli 1) = ![1, 1, 1, 1, 0, 0, 0, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_2$ syndrome: `11010000`. -/
@[simp] theorem shor913Syndrome_singleY_two :
    shor913Syndrome (singleYPauli 2) = ![1, 1, 0, 1, 0, 0, 0, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_3$ syndrome: `10001000`. -/
@[simp] theorem shor913Syndrome_singleY_three :
    shor913Syndrome (singleYPauli 3) = ![1, 0, 0, 0, 1, 0, 0, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_4$ syndrome: `10001100`. -/
@[simp] theorem shor913Syndrome_singleY_four :
    shor913Syndrome (singleYPauli 4) = ![1, 0, 0, 0, 1, 1, 0, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_5$ syndrome: `10000100`. -/
@[simp] theorem shor913Syndrome_singleY_five :
    shor913Syndrome (singleYPauli 5) = ![1, 0, 0, 0, 0, 1, 0, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_6$ syndrome: `01000010`. -/
@[simp] theorem shor913Syndrome_singleY_six :
    shor913Syndrome (singleYPauli 6) = ![0, 1, 0, 0, 0, 0, 1, 0] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_7$ syndrome: `01000011`. -/
@[simp] theorem shor913Syndrome_singleY_seven :
    shor913Syndrome (singleYPauli 7) = ![0, 1, 0, 0, 0, 0, 1, 1] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Y_8$ syndrome: `01000001`. -/
@[simp] theorem shor913Syndrome_singleY_eight :
    shor913Syndrome (singleYPauli 8) = ![0, 1, 0, 0, 0, 0, 0, 1] := by
  rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]; decide

/-- Single-qubit $Z_0$ syndrome: `11000000`. -/
@[simp] theorem shor913Syndrome_singleZ_zero :
    shor913Syndrome (singleZPauli 0) = ![1, 1, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_1$ syndrome: `11000000`. -/
@[simp] theorem shor913Syndrome_singleZ_one :
    shor913Syndrome (singleZPauli 1) = ![1, 1, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_2$ syndrome: `11000000`. -/
@[simp] theorem shor913Syndrome_singleZ_two :
    shor913Syndrome (singleZPauli 2) = ![1, 1, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_3$ syndrome: `10000000`. -/
@[simp] theorem shor913Syndrome_singleZ_three :
    shor913Syndrome (singleZPauli 3) = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_4$ syndrome: `10000000`. -/
@[simp] theorem shor913Syndrome_singleZ_four :
    shor913Syndrome (singleZPauli 4) = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_5$ syndrome: `10000000`. -/
@[simp] theorem shor913Syndrome_singleZ_five :
    shor913Syndrome (singleZPauli 5) = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_6$ syndrome: `01000000`. -/
@[simp] theorem shor913Syndrome_singleZ_six :
    shor913Syndrome (singleZPauli 6) = ![0, 1, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_7$ syndrome: `01000000`. -/
@[simp] theorem shor913Syndrome_singleZ_seven :
    shor913Syndrome (singleZPauli 7) = ![0, 1, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Single-qubit $Z_8$ syndrome: `01000000`. -/
@[simp] theorem shor913Syndrome_singleZ_eight :
    shor913Syndrome (singleZPauli 8) = ![0, 1, 0, 0, 0, 0, 0, 0] := by
  rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]; decide

/-- Degeneracy of single-qubit $Z$ errors in the first inner repetition block $\{Z_0, Z_1, Z_2\}$:
all three share the syndrome `11000000` and pairwise differ by elements of
`shor913CSS.zStabilizerCode`. -/
theorem shor913Syndrome_singleZ_block0_degenerate :
    shor913Syndrome (singleZPauli 0) = shor913Syndrome (singleZPauli 1) ∧
      shor913Syndrome (singleZPauli 1) = shor913Syndrome (singleZPauli 2) ∧
      pauliZPart (singleZPauli 0) - pauliZPart (singleZPauli 1) ∈ shor913CSS.zStabilizerCode ∧
      pauliZPart (singleZPauli 1) - pauliZPart (singleZPauli 2) ∈ shor913CSS.zStabilizerCode := by
  rw [shor913Syndrome_singleZ_zero, shor913Syndrome_singleZ_one, shor913Syndrome_singleZ_two]
  simp only [singleZPauli_def, pauliZPart_pauliOfXZ, CSSCode.mem_zStabilizerCode_iff,
    shor913CSS_hZ, true_and]
  decide

/-- Degeneracy of single-qubit $Z$ errors in the second inner repetition block
$\{Z_3, Z_4, Z_5\}$: all three share the syndrome `10000000` and pairwise differ by elements of
`shor913CSS.zStabilizerCode`. -/
theorem shor913Syndrome_singleZ_block1_degenerate :
    shor913Syndrome (singleZPauli 3) = shor913Syndrome (singleZPauli 4) ∧
      shor913Syndrome (singleZPauli 4) = shor913Syndrome (singleZPauli 5) ∧
      pauliZPart (singleZPauli 3) - pauliZPart (singleZPauli 4) ∈ shor913CSS.zStabilizerCode ∧
      pauliZPart (singleZPauli 4) - pauliZPart (singleZPauli 5) ∈ shor913CSS.zStabilizerCode := by
  rw [shor913Syndrome_singleZ_three, shor913Syndrome_singleZ_four, shor913Syndrome_singleZ_five]
  simp only [singleZPauli_def, pauliZPart_pauliOfXZ, CSSCode.mem_zStabilizerCode_iff,
    shor913CSS_hZ, true_and]
  decide

/-- Degeneracy of single-qubit $Z$ errors in the third inner repetition block $\{Z_6, Z_7, Z_8\}$:
all three share the syndrome `01000000` and pairwise differ by elements of
`shor913CSS.zStabilizerCode`. -/
theorem shor913Syndrome_singleZ_block2_degenerate :
    shor913Syndrome (singleZPauli 6) = shor913Syndrome (singleZPauli 7) ∧
      shor913Syndrome (singleZPauli 7) = shor913Syndrome (singleZPauli 8) ∧
      pauliZPart (singleZPauli 6) - pauliZPart (singleZPauli 7) ∈ shor913CSS.zStabilizerCode ∧
      pauliZPart (singleZPauli 7) - pauliZPart (singleZPauli 8) ∈ shor913CSS.zStabilizerCode := by
  rw [shor913Syndrome_singleZ_six, shor913Syndrome_singleZ_seven, shor913Syndrome_singleZ_eight]
  simp only [singleZPauli_def, pauliZPart_pauliOfXZ, CSSCode.mem_zStabilizerCode_iff,
    shor913CSS_hZ, true_and]
  decide

/-- Enumeration of the $21$ non-degenerate single-qubit error representatives of the $[[9, 1, 3]]$
Shor code: $X_0, \dots, X_8$ (indices $0, \dots, 8$), $Y_0, \dots, Y_8$ (indices $9, \dots, 17$),
and the three degenerate $Z$-block representatives $Z_0, Z_3, Z_6$ (indices $18, 19, 20$). -/
def shor913Table1ErrorRep (idx : Fin 21) : QuantumInformation.PauliString (Fin 9) :=
  if h1 : idx.val < 9 then singleXPauli ⟨idx.val, h1⟩
  else if h2 : idx.val < 18 then singleYPauli ⟨idx.val - 9, by omega⟩
  else singleZPauli ⟨3 * (idx.val - 18), by omega⟩

/-- Definitional expansion of `shor913Table1ErrorRep`. -/
theorem shor913Table1ErrorRep_def (idx : Fin 21) :
    shor913Table1ErrorRep idx =
      if h1 : idx.val < 9 then singleXPauli ⟨idx.val, h1⟩
      else if h2 : idx.val < 18 then singleYPauli ⟨idx.val - 9, by omega⟩
      else singleZPauli ⟨3 * (idx.val - 18), by omega⟩ := by
  rfl

/-- Every representative in `shor913Table1ErrorRep` has Pauli weight $1$. -/
@[simp]
theorem pauliWeight_shor913Table1ErrorRep (idx : Fin 21) :
    pauliWeight (shor913Table1ErrorRep idx) = 1 := by
  rw [shor913Table1ErrorRep_def]
  split_ifs <;> simp

private def shor913Table1SyndromeVec (idx : Fin 21) : Fin 8 → ZMod 2 :=
  if h1 : idx.val < 9 then shor913SyndromeXZ (Pi.single ⟨idx.val, h1⟩ 1) 0
  else if h2 : idx.val < 18 then
    shor913SyndromeXZ (Pi.single ⟨idx.val - 9, by omega⟩ 1) (Pi.single ⟨idx.val - 9, by omega⟩ 1)
  else shor913SyndromeXZ 0 (Pi.single ⟨3 * (idx.val - 18), by omega⟩ 1)

private lemma shor913Syndrome_table1ErrorRep_eq (idx : Fin 21) :
    shor913Syndrome (shor913Table1ErrorRep idx) = shor913Table1SyndromeVec idx := by
  rw [shor913Table1ErrorRep_def, shor913Table1SyndromeVec]
  split_ifs
  · rw [singleXPauli_def, shor913Syndrome_pauliOfXZ]
  · rw [singleYPauli_def, shor913Syndrome_pauliOfXZ]
  · rw [singleZPauli_def, shor913Syndrome_pauliOfXZ]

/-- The $21$ non-degenerate single-qubit error syndromes of the $[[9, 1, 3]]$ Shor code are
pairwise distinct and all nonzero. -/
theorem shor913_table1_syndromes_injective :
    Function.Injective (fun idx : Fin 21 ↦ shor913Syndrome (shor913Table1ErrorRep idx)) ∧
      ∀ idx : Fin 21, shor913Syndrome (shor913Table1ErrorRep idx) ≠ 0 := by
  simp only [Function.Injective, shor913Syndrome_table1ErrorRep_eq]
  decide

/-! ### 5. Complete Verification of Table II: Weight-Two Error Syndromes -/

/-- Weight-two $X_0 Z_3$ syndrome: `10100000`. -/
@[simp] theorem shor913Syndrome_X0_Z3 :
    shor913Syndrome (twoQubitXZPauli 0 3) = ![1, 0, 1, 0, 0, 0, 0, 0] := by
  rw [twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $X_1 Z_3$ syndrome: `10110000`. -/
@[simp] theorem shor913Syndrome_X1_Z3 :
    shor913Syndrome (twoQubitXZPauli 1 3) = ![1, 0, 1, 1, 0, 0, 0, 0] := by
  rw [twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $X_2 Z_3$ syndrome: `10010000`. -/
@[simp] theorem shor913Syndrome_X2_Z3 :
    shor913Syndrome (twoQubitXZPauli 2 3) = ![1, 0, 0, 1, 0, 0, 0, 0] := by
  rw [twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $X_6 Z_3$ syndrome: `10000010`. -/
@[simp] theorem shor913Syndrome_X6_Z3 :
    shor913Syndrome (twoQubitXZPauli 6 3) = ![1, 0, 0, 0, 0, 0, 1, 0] := by
  rw [twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $X_7 Z_3$ syndrome: `10000011`. -/
@[simp] theorem shor913Syndrome_X7_Z3 :
    shor913Syndrome (twoQubitXZPauli 7 3) = ![1, 0, 0, 0, 0, 0, 1, 1] := by
  rw [twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $X_8 Z_3$ syndrome: `10000001`. -/
@[simp] theorem shor913Syndrome_X8_Z3 :
    shor913Syndrome (twoQubitXZPauli 8 3) = ![1, 0, 0, 0, 0, 0, 0, 1] := by
  rw [twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $Y_0 Z_3$ syndrome: `01100000`. -/
@[simp] theorem shor913Syndrome_Y0_Z3 :
    shor913Syndrome (twoQubitYZPauli 0 3) = ![0, 1, 1, 0, 0, 0, 0, 0] := by
  rw [twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $Y_1 Z_3$ syndrome: `01110000`. -/
@[simp] theorem shor913Syndrome_Y1_Z3 :
    shor913Syndrome (twoQubitYZPauli 1 3) = ![0, 1, 1, 1, 0, 0, 0, 0] := by
  rw [twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $Y_2 Z_3$ syndrome: `01010000`. -/
@[simp] theorem shor913Syndrome_Y2_Z3 :
    shor913Syndrome (twoQubitYZPauli 2 3) = ![0, 1, 0, 1, 0, 0, 0, 0] := by
  rw [twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $Y_6 Z_3$ syndrome: `11000010`. -/
@[simp] theorem shor913Syndrome_Y6_Z3 :
    shor913Syndrome (twoQubitYZPauli 6 3) = ![1, 1, 0, 0, 0, 0, 1, 0] := by
  rw [twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $Y_7 Z_3$ syndrome: `11000011`. -/
@[simp] theorem shor913Syndrome_Y7_Z3 :
    shor913Syndrome (twoQubitYZPauli 7 3) = ![1, 1, 0, 0, 0, 0, 1, 1] := by
  rw [twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]; decide
/-- Weight-two $Y_8 Z_3$ syndrome: `11000001`. -/
@[simp] theorem shor913Syndrome_Y8_Z3 :
    shor913Syndrome (twoQubitYZPauli 8 3) = ![1, 1, 0, 0, 0, 0, 0, 1] := by
  rw [twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]; decide

/-- Enumeration of the $12$ weight-two Pauli errors $X_j Z_3$ and $Y_j Z_3$ for
$j \in \{0, 1, 2, 6, 7, 8\}$. -/
def shor913Table2Error (idx : Fin 12) : QuantumInformation.PauliString (Fin 9) :=
  let j : Fin 9 :=
    if idx.val % 6 < 3 then ⟨idx.val % 6, by omega⟩ else ⟨(idx.val % 6) + 3, by omega⟩
  if idx.val < 6 then twoQubitXZPauli j 3 else twoQubitYZPauli j 3

/-- Definitional expansion of `shor913Table2Error`. -/
theorem shor913Table2Error_def (idx : Fin 12) :
    shor913Table2Error idx =
      let j : Fin 9 :=
        if idx.val % 6 < 3 then ⟨idx.val % 6, by omega⟩ else ⟨(idx.val % 6) + 3, by omega⟩
      if idx.val < 6 then twoQubitXZPauli j 3 else twoQubitYZPauli j 3 := by
  rfl

/-- Every weight-two error in `shor913Table2Error` has Pauli weight $2$ (strictly exceeding the
worst-case guaranteed correction radius $\lfloor (3 - 1) / 2 \rfloor = 1$). -/
@[simp]
theorem pauliWeight_shor913Table2Error (idx : Fin 12) :
    pauliWeight (shor913Table2Error idx) = 2 := by
  rw [shor913Table2Error_def]
  dsimp only
  set j : Fin 9 :=
    if idx.val % 6 < 3 then ⟨idx.val % 6, by omega⟩ else ⟨(idx.val % 6) + 3, by omega⟩
  have hne : j ≠ 3 := by dsimp only [j]; fin_cases idx <;> decide
  by_cases h : idx.val < 6
  · simp only [h, ↓reduceIte]
    exact pauliWeight_twoQubitXZPauli hne
  · simp only [h, ↓reduceIte]
    exact pauliWeight_twoQubitYZPauli hne

private def shor913Table2SyndromeVec (idx : Fin 12) : Fin 8 → ZMod 2 :=
  let j : Fin 9 :=
    if idx.val % 6 < 3 then ⟨idx.val % 6, by omega⟩ else ⟨(idx.val % 6) + 3, by omega⟩
  if idx.val < 6 then shor913SyndromeXZ (Pi.single j 1) (Pi.single 3 1)
  else shor913SyndromeXZ (Pi.single j 1) (Pi.single j 1 + Pi.single 3 1)

private lemma shor913Syndrome_table2Error_eq (idx : Fin 12) :
    shor913Syndrome (shor913Table2Error idx) = shor913Table2SyndromeVec idx := by
  rw [shor913Table2Error_def, shor913Table2SyndromeVec]
  dsimp only
  by_cases h : idx.val < 6
  · simp only [h, ↓reduceIte, twoQubitXZPauli_def, shor913Syndrome_pauliOfXZ]
  · simp only [h, ↓reduceIte, twoQubitYZPauli_def, shor913Syndrome_pauliOfXZ]

/-- All $12$ weight-two error syndromes in `shor913Table2Error` are pairwise distinct and
nonzero. -/
theorem shor913_table2_syndromes_injective :
    Function.Injective (fun idx : Fin 12 ↦ shor913Syndrome (shor913Table2Error idx)) ∧
      ∀ idx : Fin 12, shor913Syndrome (shor913Table2Error idx) ≠ 0 := by
  simp only [Function.Injective, shor913Syndrome_table2Error_eq]
  decide

/-- The $12$ weight-two error syndromes in `shor913Table2Error` are completely disjoint from the
$21$ non-degenerate single-qubit error syndromes in `shor913Table1ErrorRep` and from all $27$
single-qubit $X_j$, $Y_j$, and $Z_j$ syndromes. -/
theorem shor913_table2_syndromes_disjoint_table1 :
    (∀ (i : Fin 12) (j : Fin 21),
      shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (shor913Table1ErrorRep j)) ∧
    (∀ (i : Fin 12) (j : Fin 9),
      shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (singleXPauli j) ∧
        shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (singleYPauli j) ∧
        shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (singleZPauli j)) := by
  simp only [shor913Syndrome_table2Error_eq, shor913Syndrome_table1ErrorRep_eq, singleXPauli_def,
    singleYPauli_def, singleZPauli_def, shor913Syndrome_pauliOfXZ]
  decide

/-- Each of the $12$ weight-two errors in `shor913Table2Error` has Pauli weight $2$, has nonzero
syndrome (hence is separated from the weight-$0$ identity error), is uniquely identified within
Table II, and has a syndrome distinct from all $21$ non-degenerate weight-$1$ error
representatives (and from all $27$ single-qubit Pauli errors), so these higher-weight errors remain
correctable against the single-qubit and Table II lookup set. -/
theorem shor913_table2_correctable_witness (i : Fin 12) :
    pauliWeight (shor913Table2Error i) = 2 ∧
      shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (pauliOfXZ 0 0) ∧
      (∀ i' : Fin 12,
        shor913Syndrome (shor913Table2Error i) = shor913Syndrome (shor913Table2Error i') →
          i = i') ∧
      (∀ j : Fin 21,
        shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (shor913Table1ErrorRep j)) ∧
      (∀ j : Fin 9,
        shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (singleXPauli j) ∧
          shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (singleYPauli j) ∧
          shor913Syndrome (shor913Table2Error i) ≠ shor913Syndrome (singleZPauli j)) := by
  have hzero : shor913Syndrome (pauliOfXZ 0 0) = 0 := by
    rw [shor913Syndrome_pauliOfXZ]
    decide
  refine ⟨pauliWeight_shor913Table2Error i, ?_, ?_,
    shor913_table2_syndromes_disjoint_table1.1 i,
    shor913_table2_syndromes_disjoint_table1.2 i⟩
  · rw [hzero]
    exact shor913_table2_syndromes_injective.2 i
  · intro i' hEq
    exact shor913_table2_syndromes_injective.1 hEq

/-- Concrete non-correctable weight-two error witness in the $[[9, 1, 3]]$ Shor code:
the weight-$2$ error $Z_0 Z_3$ (`pauliOfXZ 0 (Pi.single 0 1 + Pi.single 3 1)`) has the exact same
$8$-bit syndrome `01000000` as the single-qubit error $Z_6$ (`singleZPauli 6`), and their
symplectic difference $Z_0 Z_3 + Z_6$ equals the nontrivial logical operator `shor913LogicalZ`,
which lies in `shor913CSS.zNormalizerCode` outside `shor913CSS.zStabilizerCode`. Hence a standard
minimum-weight decoder maps $Z_0 Z_3$ to the wrong coset by a logical $\bar{Z}$ error. -/
theorem shor913_uncorrectable_weight2_witness :
    let e : QuantumInformation.PauliString (Fin 9) := pauliOfXZ 0 (Pi.single 0 1 + Pi.single 3 1)
    pauliWeight e = 2 ∧
      shor913Syndrome e = shor913Syndrome (singleZPauli 6) ∧
      pauliZPart e + pauliZPart (singleZPauli 6) = shor913LogicalZ ∧
      pauliZPart e - pauliZPart (singleZPauli 6) = shor913LogicalZ ∧
      pauliZPart e - pauliZPart (singleZPauli 6) ∉ shor913CSS.zStabilizerCode := by
  dsimp only
  have hwt : pauliWeight (pauliOfXZ 0 (Pi.single 0 1 + Pi.single 3 1 : Fin 9 → ZMod 2)) = 2 := by
    rw [pauliWeight_pauliOfXZ_zero_left]
    decide
  have hsyn :
      shor913Syndrome (pauliOfXZ 0 (Pi.single 0 1 + Pi.single 3 1 : Fin 9 → ZMod 2)) =
        shor913Syndrome (singleZPauli 6) := by
    rw [shor913Syndrome_singleZ_six, shor913Syndrome_pauliOfXZ]
    decide
  have hadd :
      pauliZPart (pauliOfXZ 0 (Pi.single 0 1 + Pi.single 3 1 : Fin 9 → ZMod 2)) +
        pauliZPart (singleZPauli 6) = shor913LogicalZ := by
    rw [singleZPauli_def, pauliZPart_pauliOfXZ, pauliZPart_pauliOfXZ]
    decide
  have hsub :
      pauliZPart (pauliOfXZ 0 (Pi.single 0 1 + Pi.single 3 1 : Fin 9 → ZMod 2)) -
        pauliZPart (singleZPauli 6) = shor913LogicalZ := by
    rw [singleZPauli_def, pauliZPart_pauliOfXZ, pauliZPart_pauliOfXZ]
    decide
  refine ⟨hwt, hsyn, hadd, hsub, ?_⟩
  rw [hsub]
  exact shor913LogicalZ_mem_zNormalizer_not_zStabilizer.2

end Shor913Code

end Papers.arxiv_2510_21030
