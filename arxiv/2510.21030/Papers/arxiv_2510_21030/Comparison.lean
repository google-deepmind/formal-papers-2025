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

public import Papers.arxiv_2510_21030.BothOverlappedShor
public import Papers.arxiv_2510_21030.ConstantExcitationAndBosonic
public import Papers.arxiv_2510_21030.InnerOverlappedShor
public import Papers.arxiv_2510_21030.LDPCOverlappedShor
public import Papers.arxiv_2510_21030.OuterOverlappedShor

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal-Overlap Strategy Comparison, `[[540, 12, 12]]` Benchmark, and Codespace Instantiations

This module formalizes Section III.D (, Table III, lines 421–441) and the
concrete CSS codespace instantiations of the collective coherent error immunity construction from
Section IV.B (line 472) of En-Jui Chang, *"Overlapped-repetition Shor codes achieving fourfold
asymptotic rate"* (`arXiv:2510.21030v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_21030.table3OuterQubits`,
  `Papers.arxiv_2510_21030.table3InnerQubits`,
  `Papers.arxiv_2510_21030.table3BothQubits`: maximal-overlap ($\ell = \lfloor d / 2 \rfloor$)
  physical qubit counts from Table III, proved equal to the physical qubit counts of
  `outerOverlappedShorCSS`, `innerOverlappedShorCSS`, and `bothOverlappedShorCSS`.
* `Papers.arxiv_2510_21030.table3InnerQubits_eq_table3OuterQubits_add`,
  `Papers.arxiv_2510_21030.table3InnerQubits_eq_table3BothQubits_add`,
  `Papers.arxiv_2510_21030.table3BothQubits_le_table3InnerQubits`,
  `Papers.arxiv_2510_21030.table3BothQubits_lt_table3InnerQubits`,
  `Papers.arxiv_2510_21030.table3BothQubits_le_table3OuterQubits`: exact parameter comparisons
  across the three integration strategies.
* `Papers.arxiv_2510_21030.bothOverlappedShorCSS_12_12_6_parameters`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_12_12_6_codeRate`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_12_12_6_avgStabilizerWeight`,
  `Papers.arxiv_2510_21030.surfaceCode12Copies_d11_qubits`,
  `Papers.arxiv_2510_21030.surfaceCode12Copies_d13_qubits`,
  `Papers.arxiv_2510_21030.qubit_count_comparison_12_12_6`,
  `Papers.arxiv_2510_21030.bothShor_12_12_6_rate_improvement_over_surface11`,
  `Papers.arxiv_2510_21030.bothShor_12_12_6_rate_improvement_over_surface13`,
  `Papers.arxiv_2510_21030.bb144_rate_improvement_over_surface11`,
  `Papers.arxiv_2510_21030.bb144_rate_improvement_over_surface13`: complete verification of the
  $[[540, 12, 12]]$ specialization and surface/BB code comparisons in Section III.D.
* `Papers.arxiv_2510_21030.innerOverlappedShorCSSFin`,
  `Papers.arxiv_2510_21030.innerOverlappedShorCSS_codespace_ne_bot`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSSFin`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_codespace_ne_bot`,
  `Papers.arxiv_2510_21030.ldpcOverlappedShorCSSFin`,
  `Papers.arxiv_2510_21030.ldpcOverlappedShorCSS_codespace_ne_bot`: linearized Hilbert-space
  codespace nontriviality witnesses.
* `Papers.arxiv_2510_21030.collectiveCoherentZHamiltonian_outerOverlappedShorCSS`,
  `Papers.arxiv_2510_21030.collectiveCoherentZHamiltonian_innerOverlappedShorCSS`,
  `Papers.arxiv_2510_21030.collectiveCoherentZHamiltonian_bothOverlappedShorCSS`: direct
  instantiations of Section IV.B collective coherent error immunity on the quantum codespaces of
  all three constructions (`Even d` for outer; `Even (d - ℓ)` and `Even ℓ` for inner and both).
-/

public section

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding QuantumInformation TauCeti

/-! ### 1. Table III Maximal-Overlap Strategy Comparison -/

section TableIII

/-- Physical qubit count $d(k\lceil d / 2 \rceil + \lfloor d / 2 \rfloor)$ of the outer
overlapped-repetition Shor construction at maximal overlap $\ell = \lfloor d / 2 \rfloor$
(Table III, row 1). -/
def table3OuterQubits (k d : ℕ) : ℕ :=
  d * (k * (d - d / 2) + d / 2)

/-- Definitional expansion of `table3OuterQubits`. -/
theorem table3OuterQubits_def (k d : ℕ) :
    table3OuterQubits k d = d * (k * (d - d / 2) + d / 2) := by
  rfl

/-- Physical qubit count $((k + 1)d - 1)\lceil d / 2 \rceil + \lfloor d / 2 \rfloor$ of the inner
overlapped-repetition Shor construction at maximal overlap $\ell = \lfloor d / 2 \rfloor$
(Table III, row 2). -/
def table3InnerQubits (k d : ℕ) : ℕ :=
  ((k + 1) * d - 1) * (d - d / 2) + d / 2

/-- Definitional expansion of `table3InnerQubits`. -/
theorem table3InnerQubits_def (k d : ℕ) :
    table3InnerQubits k d = ((k + 1) * d - 1) * (d - d / 2) + d / 2 := by
  rfl

/-- Physical qubit count
$k\lceil d / 2 \rceil^2 + \lfloor d / 2 \rfloor(\lceil d / 2 \rceil + 1) +
(d - 1)\lceil d / 2 \rceil$ of the dual outer-and-inner overlapped-repetition Shor construction at
maximal overlap $\ell = \lfloor d / 2 \rfloor$ (Table III, row 3 and Eq. (1)). -/
def table3BothQubits (k d : ℕ) : ℕ :=
  k * (d - d / 2) ^ 2 + (d / 2) * ((d - d / 2) + 1) + (d - 1) * (d - d / 2)

/-- Definitional expansion of `table3BothQubits`. -/
theorem table3BothQubits_def (k d : ℕ) :
    table3BothQubits k d =
      k * (d - d / 2) ^ 2 + (d / 2) * ((d - d / 2) + 1) + (d - 1) * (d - d / 2) := by
  rfl

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$, the physical qubit count of
`outerOverlappedShorCSS k d (d / 2)` coincides with `table3OuterQubits k d`. -/
theorem outerOverlappedShorCSS_card_eq_table3OuterQubits (k d : ℕ) :
    Fintype.card (OuterShorCoord k d (d / 2)) = table3OuterQubits k d :=
  card_outerShorCoord k d (d / 2)

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$, the physical qubit count of
`innerOverlappedShorCSS k d (d / 2)` coincides with `table3InnerQubits k d`. -/
theorem innerOverlappedShorCSS_card_eq_table3InnerQubits (k d : ℕ) :
    Fintype.card (InnerShorCoord k d (d / 2)) = table3InnerQubits k d :=
  card_innerShorCoord k d (d / 2)

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$, the physical qubit count of
`bothOverlappedShorCSS k d (d / 2)` coincides with `table3BothQubits k d`. -/
theorem bothOverlappedShorCSS_card_eq_table3BothQubits (k d : ℕ) :
    Fintype.card (BothShorCoord k d (d / 2)) = table3BothQubits k d :=
  card_bothShorCoord_half k d

/-- Exact difference identity between `table3InnerQubits` and `table3OuterQubits` for $1 \le d$:
`table3InnerQubits k d = table3OuterQubits k d + (d - 1) * (d % 2)`. -/
theorem table3InnerQubits_eq_table3OuterQubits_add {k d : ℕ} (hd : 1 ≤ d) :
    table3InnerQubits k d = table3OuterQubits k d + (d - 1) * (d % 2) := by
  have h := inner_sub_outer_qubits (k := k) (d := d) (ℓ := d / 2) hd le_rfl
  rw [card_innerShorCoord] at h
  have hmod : d - 2 * (d / 2) = d % 2 := by omega
  rw [table3InnerQubits_def, table3OuterQubits_def, h, hmod]

/-- Exact difference identity between `table3InnerQubits` and `table3BothQubits` for $1 \le k$ and
$1 \le d$:
`table3InnerQubits k d = table3BothQubits k d + (k - 1) * (d / 2) * (d - d / 2)`. -/
theorem table3InnerQubits_eq_table3BothQubits_add {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    table3InnerQubits k d = table3BothQubits k d + (k - 1) * (d / 2) * (d - d / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [table3InnerQubits_def, table3BothQubits_def]
  have hsplit : (m + 1 + 1) * (n + 1) - 1 = (m + 1) * (n + 1) + n := by
    have : (m + 1 + 1) * (n + 1) = (m + 1) * (n + 1) + n + 1 := by ring
    omega
  have hsum : (n + 1 - (n + 1) / 2) + (n + 1) / 2 = n + 1 :=
    Nat.sub_add_cancel (Nat.div_le_self (n + 1) 2)
  rw [hsplit]
  calc ((m + 1) * (n + 1) + n) * (n + 1 - (n + 1) / 2) + (n + 1) / 2
      = ((m + 1) * ((n + 1 - (n + 1) / 2) + (n + 1) / 2) + n) * (n + 1 - (n + 1) / 2) +
          (n + 1) / 2 := by rw [hsum]
    _ = (m + 1) * (n + 1 - (n + 1) / 2) ^ 2 +
          (n + 1) / 2 * (n + 1 - (n + 1) / 2 + 1) +
          (n + 1 - 1) * (n + 1 - (n + 1) / 2) +
          (m + 1 - 1) * ((n + 1) / 2) * (n + 1 - (n + 1) / 2) := by
        simp only [Nat.add_sub_cancel]
        ring

/-- For $1 \le k$ and $1 \le d$, the dual outer-and-inner overlapped-repetition construction uses
at most as many physical qubits as the inner overlapped-repetition construction:
`table3BothQubits k d ≤ table3InnerQubits k d`. -/
theorem table3BothQubits_le_table3InnerQubits {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    table3BothQubits k d ≤ table3InnerQubits k d := by
  rw [table3InnerQubits_eq_table3BothQubits_add hk hd]
  exact Nat.le_add_right _ _

/-- For $2 \le k$ and $2 \le d$, the dual outer-and-inner overlapped-repetition construction uses
strictly fewer physical qubits than the inner overlapped-repetition construction:
`table3BothQubits k d < table3InnerQubits k d`. -/
theorem table3BothQubits_lt_table3InnerQubits {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    table3BothQubits k d < table3InnerQubits k d := by
  rw [table3InnerQubits_eq_table3BothQubits_add (by omega) (by omega)]
  have hprod : 0 < (k - 1) * (d / 2) * (d - d / 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  omega

/-- For $2 \le k$ and $2 \le d$, the dual outer-and-inner overlapped-repetition construction uses
at most as many physical qubits as the outer overlapped-repetition construction:
`table3BothQubits k d ≤ table3OuterQubits k d`. -/
theorem table3BothQubits_le_table3OuterQubits {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    table3BothQubits k d ≤ table3OuterQubits k d := by
  have h1 := table3InnerQubits_eq_table3OuterQubits_add (k := k) (d := d) (by omega)
  have h2 := table3InnerQubits_eq_table3BothQubits_add (k := k) (d := d) (by omega) (by omega)
  have hmod : (d - 1) * (d % 2) ≤ (k - 1) * (d / 2) * (d - d / 2) := by
    have hlo : 1 ≤ k - 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1'
    · simp [h0]
    · rw [h1', mul_one]
      have hprod : d - 1 ≤ (d / 2) * (d - d / 2) := by
        obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
        have hm : 1 ≤ m := by omega
        have hsub : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hsub, hdiv, Nat.add_sub_cancel]
        have hsq : m ≤ m * m := Nat.le_mul_self m
        linarith [show m * (m + 1) = m * m + m by ring]
      calc d - 1 ≤ (d / 2) * (d - d / 2) := hprod
        _ = 1 * ((d / 2) * (d - d / 2)) := (one_mul _).symm
        _ ≤ (k - 1) * ((d / 2) * (d - d / 2)) := Nat.mul_le_mul_right _ hlo
        _ = (k - 1) * (d / 2) * (d - d / 2) := (Nat.mul_assoc _ _ _).symm
  omega

end TableIII

/-! ### 2. Concrete $k = d = 12, \ell = 6$ `[[540, 12, 12]]` Benchmark (Section III.D) -/

section Benchmark540

/-- At $k = d = 12$ and maximal overlap $\ell = 6$, `bothOverlappedShorCSS 12 12 6` is a genuine
commuting $[[540, 12, 12]]$ quantum CSS code with $540$ physical qubits, logical dimension $12$,
$X$-distance $12$, $Z$-distance $12$, CSS distance $12$, and operational Pauli distance $12$. -/
theorem bothOverlappedShorCSS_12_12_6_parameters :
    (bothOverlappedShorCSS 12 12 6).Commutes ∧
      Fintype.card (BothShorCoord 12 12 6) = 540 ∧
      (bothOverlappedShorCSS 12 12 6).logicalDim = 12 ∧
      (bothOverlappedShorCSS 12 12 6).xDist = 12 ∧
      (bothOverlappedShorCSS 12 12 6).zDist = 12 ∧
      (bothOverlappedShorCSS 12 12 6).dist = 12 ∧
      cssPauliDistance (bothOverlappedShorCSS 12 12 6) = 12 := by
  refine ⟨bothOverlappedShorCSS_commutes 12 12 6, ?_,
    bothOverlappedShorCSS_logicalDim (by decide) (by decide),
    bothOverlappedShorCSS_xDist (by decide) (by decide) (by decide) (by decide),
    bothOverlappedShorCSS_zDist (by decide) (by decide) (by decide) (by decide),
    bothOverlappedShorCSS_dist (by decide) (by decide) (by decide) (by decide),
    bothOverlappedShorCSS_pauliDistance (by decide) (by decide) (by decide) (by decide)⟩
  rw [card_bothShorCoord]
  decide

/-- Code rate $12 / 540 = 1 / 45$ of the $[[540, 12, 12]]$ dual overlapped-repetition Shor CSS
code. -/
theorem bothOverlappedShorCSS_12_12_6_codeRate :
    cssCodeRate (bothOverlappedShorCSS 12 12 6) = 1 / 45 := by
  rw [cssCodeRate_def, bothOverlappedShorCSS_logicalDim (by decide) (by decide), card_bothShorCoord]
  norm_num

/-- Exact total and average stabilizer weight of the $[[540, 12, 12]]$ dual overlapped-repetition
Shor CSS code: total weight $1986$ across $528$ independent stabilizers, giving average stabilizer
weight $1986 / 528 = 331 / 88 < 4$ ($\approx 3.76$). -/
theorem bothOverlappedShorCSS_12_12_6_avgStabilizerWeight :
    cssTotalStabilizerWeight (bothOverlappedShorCSS 12 12 6) = 1986 ∧
      Fintype.card (BothShorXIdx 12 12 6) +
          Fintype.card (OverlapCheckIdx (bothKi 12 12 6) 12 6) = 528 ∧
      cssAvgStabilizerWeight (bothOverlappedShorCSS 12 12 6) = 331 / 88 ∧
      cssAvgStabilizerWeight (bothOverlappedShorCSS 12 12 6) < 4 := by
  have htot : cssTotalStabilizerWeight (bothOverlappedShorCSS 12 12 6) = 1986 := by
    rw [bothTotalStabilizerWeight_eq (by decide) (by decide), bothKi_def,
      bothOuterCrossingWeight_of_even ⟨6, rfl⟩]
  have hnum : Fintype.card (BothShorXIdx 12 12 6) +
      Fintype.card (OverlapCheckIdx (bothKi 12 12 6) 12 6) = 528 := by
    rw [bothOverlappedShorCSS_numStabilizers (by decide) (by decide), card_bothShorCoord]
    decide
  refine ⟨htot, hnum, ?_, ?_⟩
  · rw [cssAvgStabilizerWeight_def, htot, hnum]
    norm_num
  · rw [cssAvgStabilizerWeight_def, htot, hnum]
    norm_num

/-- Twelve copies of the $[[121, 1, 11]]$ surface code ($11^2 = 121$ physical qubits per logical
qubit) require $1452$ physical qubits. -/
theorem surfaceCode12Copies_d11_qubits : 12 * 11 ^ 2 = 1452 := by
  decide

/-- Twelve copies of the $[[169, 1, 13]]$ surface code ($13^2 = 169$ physical qubits per logical
qubit) require $2028$ physical qubits. -/
theorem surfaceCode12Copies_d13_qubits : 12 * 13 ^ 2 = 2028 := by
  decide

/-- Physical qubit count ordering at $k = d = 12$: the $[[540, 12, 12]]$ dual overlapped-repetition
Shor code uses more physical qubits than the $[[144, 12, 12]]$ bivariate bicycle code ($144$), and
strictly fewer than $12$ copies of the $[[121, 1, 11]]$ ($1452$) and $[[169, 1, 13]]$ ($2028$)
surface codes. -/
theorem qubit_count_comparison_12_12_6 :
    144 < Fintype.card (BothShorCoord 12 12 6) ∧
      Fintype.card (BothShorCoord 12 12 6) < 1452 ∧
      1452 < 2028 := by
  rw [card_bothShorCoord]
  decide

/-- Code rate improvement factor $1452 / 540 = 121 / 45 \in (2.68, 2.69)$ of the $[[540, 12, 12]]$
dual overlapped-repetition Shor code over $12$ copies of the $[[121, 1, 11]]$ surface code
($2.69$ rounded to two decimal places). -/
theorem bothShor_12_12_6_rate_improvement_over_surface11 :
    cssCodeRate (bothOverlappedShorCSS 12 12 6) / ((12 : ℚ) / (12 * 11 ^ 2)) = 121 / 45 ∧
      (268 : ℚ) / 100 < cssCodeRate (bothOverlappedShorCSS 12 12 6) / ((12 : ℚ) / (12 * 11 ^ 2)) ∧
      cssCodeRate (bothOverlappedShorCSS 12 12 6) / ((12 : ℚ) / (12 * 11 ^ 2)) <
        (269 : ℚ) / 100 := by
  rw [bothOverlappedShorCSS_12_12_6_codeRate]
  norm_num

/-- Code rate improvement factor $2028 / 540 = 169 / 45 \in (3.75, 3.76)$ of the $[[540, 12, 12]]$
dual overlapped-repetition Shor code over $12$ copies of the $[[169, 1, 13]]$ surface code
($3.76$ rounded to two decimal places). -/
theorem bothShor_12_12_6_rate_improvement_over_surface13 :
    cssCodeRate (bothOverlappedShorCSS 12 12 6) / ((12 : ℚ) / (12 * 13 ^ 2)) = 169 / 45 ∧
      (375 : ℚ) / 100 < cssCodeRate (bothOverlappedShorCSS 12 12 6) / ((12 : ℚ) / (12 * 13 ^ 2)) ∧
      cssCodeRate (bothOverlappedShorCSS 12 12 6) / ((12 : ℚ) / (12 * 13 ^ 2)) <
        (376 : ℚ) / 100 := by
  rw [bothOverlappedShorCSS_12_12_6_codeRate]
  norm_num

/-- Code rate improvement factor $1452 / 144 = 121 / 12 \in (10.08, 10.09)$ of the
$[[144, 12, 12]]$ bivariate bicycle code over $12$ copies of the $[[121, 1, 11]]$ surface code
($10.08$ rounded to two decimal places). -/
theorem bb144_rate_improvement_over_surface11 :
    ((12 : ℚ) / 144) / ((12 : ℚ) / (12 * 11 ^ 2)) = 121 / 12 ∧
      (1008 : ℚ) / 100 < ((12 : ℚ) / 144) / ((12 : ℚ) / (12 * 11 ^ 2)) ∧
      ((12 : ℚ) / 144) / ((12 : ℚ) / (12 * 11 ^ 2)) < (1009 : ℚ) / 100 := by
  norm_num

/-- Code rate improvement factor $2028 / 144 = 169 / 12 \in (14.08, 14.09)$ of the
$[[144, 12, 12]]$ bivariate bicycle code over $12$ copies of the $[[169, 1, 13]]$ surface code
($14.08$ rounded to two decimal places). -/
theorem bb144_rate_improvement_over_surface13 :
    ((12 : ℚ) / 144) / ((12 : ℚ) / (12 * 13 ^ 2)) = 169 / 12 ∧
      (1408 : ℚ) / 100 < ((12 : ℚ) / 144) / ((12 : ℚ) / (12 * 13 ^ 2)) ∧
      ((12 : ℚ) / 144) / ((12 : ℚ) / (12 * 13 ^ 2)) < (1409 : ℚ) / 100 := by
  norm_num

end Benchmark540

/-! ### 3. Linearized Codespace Nontriviality and Section IV.B Collective Coherent Error Immunity -/

section CodespaceInstantiations

private theorem mem_xNormalizerCode_cssCodeReindexQubits_iff {Q Q' C_X C_Z : Type*}
    [Fintype Q] [Fintype Q'] (e : Q ≃ Q') (C : QuantumCoding.CSSCode Q C_X C_Z)
    (c : Q' → ZMod 2) :
    c ∈ (cssCodeReindexQubits e C).xNormalizerCode ↔ (c ∘ e) ∈ C.xNormalizerCode := by
  rw [CSSCode.mem_xNormalizerCode_iff, CSSCode.mem_xNormalizerCode_iff, cssCodeReindexQubits_hZ]
  constructor
  · intro hc
    ext r
    have hr := congrFun hc r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hr ⊢
    have hsum := Equiv.sum_comp e (fun q' ↦ C.hZ r (e.symm q') * c q')
    simp only [Equiv.symm_apply_apply] at hsum
    simpa [Function.comp] using hsum.trans hr
  · intro hc
    ext r
    have hr := congrFun hc r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hr ⊢
    rw [← Equiv.sum_comp e]
    simpa [Function.comp] using hr

private theorem hammingNorm_comp_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q']
    (e : Q ≃ Q') (v : Q' → ZMod 2) :
    hammingNorm (v ∘ e) = hammingNorm v := by
  simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp e fun q' ↦ if v q' ≠ 0 then (1 : ℕ) else 0

/-- When $d$ is even, `OuterShorCoord k d ℓ` has even cardinality $2M$. -/
theorem card_outerShorCoord_eq_two_mul {k d ℓ : ℕ} (hd : Even d) :
    Fintype.card (OuterShorCoord k d ℓ) = 2 * ((d * (k * (d - ℓ) + ℓ)) / 2) := by
  rw [card_outerShorCoord]
  obtain ⟨m, rfl⟩ := hd
  have h : (m + m) * (k * (m + m - ℓ) + ℓ) = 2 * (m * (k * (m + m - ℓ) + ℓ)) := by ring
  rw [h, Nat.mul_div_right _ (by decide)]

/-- When $d - \ell$ and $\ell$ are both even, `OverlapCoord k d ℓ` has even cardinality $2M$. -/
theorem card_overlapCoord_eq_two_mul {k d ℓ : ℕ} (hdℓ : Even (d - ℓ)) (hℓ : Even ℓ) :
    Fintype.card (OverlapCoord k d ℓ) = 2 * ((k * (d - ℓ) + ℓ) / 2) := by
  rw [card_overlapCoord]
  obtain ⟨m₁, hm₁⟩ := hdℓ
  obtain ⟨m₂, hm₂⟩ := hℓ
  rw [hm₁, hm₂]
  have h : k * (m₁ + m₁) + (m₂ + m₂) = 2 * (k * m₁ + m₂) := by ring
  rw [h, Nat.mul_div_right _ (by decide)]

/-- Linearized qubit-indexed version of `innerOverlappedShorCSS k d ℓ` on
`Fin (((k + 1) * d - 1) * (d - ℓ) + ℓ)`. -/
noncomputable def innerOverlappedShorCSSFin (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (Fin (((k + 1) * d - 1) * (d - ℓ) + ℓ))
      (Fin (k + 1) × Fin (d - 1)) (OverlapCheckIdx (innerKi k d) d ℓ) :=
  cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_innerShorCoord k d ℓ))
    (innerOverlappedShorCSS k d ℓ)

/-- Definitional expansion of `innerOverlappedShorCSSFin`. -/
theorem innerOverlappedShorCSSFin_def (k d ℓ : ℕ) :
    innerOverlappedShorCSSFin k d ℓ =
      cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_innerShorCoord k d ℓ))
        (innerOverlappedShorCSS k d ℓ) := by
  rfl

/-- The stabilizer codespace of `innerOverlappedShorCSSFin k d ℓ` in
$\mathcal{H}_2^{\otimes (((k + 1)d - 1)(d - \ell) + \ell)}$ is nontrivial (`≠ ⊥`) whenever
$1 \le d - \ell$ and $1 \le \ell$. -/
theorem innerOverlappedShorCSS_codespace_ne_bot {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (innerOverlappedShorCSSFin k d ℓ).cssCodespace ≠ ⊥ :=
  QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot
    (cssCodeReindexQubits_commutes _ (innerOverlappedShorCSS_commutes hdℓ hℓ))

/-- Linearized qubit-indexed version of `bothOverlappedShorCSS k d ℓ` on
`Fin (k * (d - ℓ) ^ 2 + ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ)`. -/
noncomputable def bothOverlappedShorCSSFin (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (Fin (k * (d - ℓ) ^ 2 + ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ))
      (BothShorXIdx k d ℓ) (OverlapCheckIdx (bothKi k d ℓ) d ℓ) :=
  cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_bothShorCoord k d ℓ))
    (bothOverlappedShorCSS k d ℓ)

/-- Definitional expansion of `bothOverlappedShorCSSFin`. -/
theorem bothOverlappedShorCSSFin_def (k d ℓ : ℕ) :
    bothOverlappedShorCSSFin k d ℓ =
      cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_bothShorCoord k d ℓ))
        (bothOverlappedShorCSS k d ℓ) := by
  rfl

/-- The stabilizer codespace of `bothOverlappedShorCSSFin k d ℓ` in
$\mathcal{H}_2^{\otimes (k(d - \ell)^2 + \ell(d - \ell) + (d - 1)(d - \ell) + \ell)}$ is
nontrivial (`≠ ⊥`) for all $k, d, \ell$. -/
theorem bothOverlappedShorCSS_codespace_ne_bot (k d ℓ : ℕ) :
    (bothOverlappedShorCSSFin k d ℓ).cssCodespace ≠ ⊥ :=
  QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot
    (cssCodeReindexQubits_commutes _ (bothOverlappedShorCSS_commutes k d ℓ))

/-- Linearized qubit-indexed version of `ldpcOverlappedShorCSS H_out d ℓ` on
`Fin ((n_out + d - 1) * (d - ℓ) + ℓ)`. -/
noncomputable def ldpcOverlappedShorCSSFin {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    QuantumCoding.CSSCode (Fin ((n_out + d - 1) * (d - ℓ) + ℓ))
      (m_out ⊕ Fin (d - 1)) (OverlapCheckIdx (ldpcKi n_out d) d ℓ) :=
  cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_ldpcShorCoord n_out d ℓ))
    (ldpcOverlappedShorCSS H_out d ℓ)

/-- Definitional expansion of `ldpcOverlappedShorCSSFin`. -/
theorem ldpcOverlappedShorCSSFin_def {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    ldpcOverlappedShorCSSFin H_out d ℓ =
      cssCodeReindexQubits (Fintype.equivFinOfCardEq (card_ldpcShorCoord n_out d ℓ))
        (ldpcOverlappedShorCSS H_out d ℓ) := by
  rfl

/-- The stabilizer codespace of `ldpcOverlappedShorCSSFin H_out d ℓ` is nontrivial (`≠ ⊥`) whenever
`m_out` is finite, $1 \le d - \ell$, and $1 \le \ell$. -/
theorem ldpcOverlappedShorCSS_codespace_ne_bot {m_out : Type*} [Finite m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (ldpcOverlappedShorCSSFin H_out d ℓ).cssCodespace ≠ ⊥ :=
  QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot
    (cssCodeReindexQubits_commutes _ (ldpcOverlappedShorCSS_commutes H_out hdℓ hℓ))

/-- **Section IV.B Collective Coherent Error Immunity for the Outer-Overlapped Shor Code**:
whenever $d$ is even (`hd : Even d`, $1 \le d$), the complement dual-rail mask
`outerShorDualRailMask k d ℓ` maps the entire stabilizer codespace of the outer-overlapped Shor
code into the zero-eigenspace (decoherence-free subspace) of the collective coherent Hamiltonian
$\sum_j Z_j$ with zero qubit overhead. -/
theorem collectiveCoherentZHamiltonian_outerOverlappedShorCSS {k d ℓ : ℕ}
    (hd : Even d) (hd1 : 1 ≤ d) :
    let M : ℕ := (d * (k * (d - ℓ) + ℓ)) / 2
    let e : OuterShorCoord k d ℓ ≃ Fin (2 * M) :=
      Fintype.equivFinOfCardEq (card_outerShorCoord_eq_two_mul hd)
    let C := cssCodeReindexQubits e (outerOverlappedShorCSS k d ℓ)
    let mask : Fin (2 * M) → ZMod 2 := outerShorDualRailMask k d ℓ ∘ e.symm
    C.cssCodespace ≠ ⊥ ∧
      ∀ ψ ∈ C.cssCodespace, collectiveCoherentZHamiltonian (2 * M) (pauliXProd mask ψ) = 0 := by
  intro M e C mask
  refine ⟨QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot
      (cssCodeReindexQubits_commutes e (outerOverlappedShorCSS_commutes k d ℓ)), ?_⟩
  intro ψ hψ
  refine collectiveCoherentZHamiltonian_pauliXProd_eq_zero_of_mem_cssCodespace (M := M)
    (C := C) (mask := mask) ?_ hψ
  intro c hc
  have hc' : (c ∘ e) ∈ (outerOverlappedShorCSS k d ℓ).xNormalizerCode :=
    (mem_xNormalizerCode_cssCodeReindexQubits_iff e _ c).mp hc
  rw [CSSCode.xNormalizerCode_def, outerOverlappedShorCSS_hZ,
    checkedBy_outerShorZMatrix hd1, LinearMap.mem_range] at hc'
  rcases hc' with ⟨x, hx⟩
  have hcomp : ((c + mask) ∘ e) = (fun p : OuterShorCoord k d ℓ ↦ x p.1) +
      outerShorDualRailMask k d ℓ := by
    ext p
    have hp : outerBlockRepeatLinearMap k d ℓ x p = c (e p) := congrFun hx p
    simp only [Function.comp_apply, Pi.add_apply, mask, Equiv.symm_apply_apply]
    rw [← hp, outerBlockRepeatLinearMap_apply]
  rw [← hammingNorm_comp_equiv e (c + mask), hcomp]
  exact hammingNorm_outerShorConstantExcitation hd x

/-- **Section IV.B Collective Coherent Error Immunity for the Inner-Overlapped Shor Code**:
whenever both $d - \ell$ and $\ell$ are even ($1 \le d - \ell$, $1 \le \ell$), the complement
dual-rail mask `overlapDualRailMask (innerKi k d) d ℓ` maps the entire stabilizer codespace of the
inner-overlapped Shor code into the zero-eigenspace (decoherence-free subspace) of the collective
coherent Hamiltonian $\sum_j Z_j$ with zero qubit overhead. -/
theorem collectiveCoherentZHamiltonian_innerOverlappedShorCSS {k d ℓ : ℕ}
    (hdℓ : Even (d - ℓ)) (hℓ : Even ℓ) (hdℓ1 : 1 ≤ d - ℓ) (hℓ1 : 1 ≤ ℓ) :
    let M : ℕ := (innerKi k d * (d - ℓ) + ℓ) / 2
    let e : InnerShorCoord k d ℓ ≃ Fin (2 * M) :=
      Fintype.equivFinOfCardEq (card_overlapCoord_eq_two_mul hdℓ hℓ)
    let C := cssCodeReindexQubits e (innerOverlappedShorCSS k d ℓ)
    let mask : Fin (2 * M) → ZMod 2 := overlapDualRailMask (innerKi k d) d ℓ ∘ e.symm
    C.cssCodespace ≠ ⊥ ∧
      ∀ ψ ∈ C.cssCodespace, collectiveCoherentZHamiltonian (2 * M) (pauliXProd mask ψ) = 0 := by
  intro M e C mask
  refine ⟨QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot
      (cssCodeReindexQubits_commutes e (innerOverlappedShorCSS_commutes hdℓ1 hℓ1)), ?_⟩
  intro ψ hψ
  refine collectiveCoherentZHamiltonian_pauliXProd_eq_zero_of_mem_cssCodespace (M := M)
    (C := C) (mask := mask) ?_ hψ
  intro c hc
  have hc' : (c ∘ e) ∈ (innerOverlappedShorCSS k d ℓ).xNormalizerCode :=
    (mem_xNormalizerCode_cssCodeReindexQubits_iff e _ c).mp hc
  rw [CSSCode.xNormalizerCode_def, innerOverlappedShorCSS_hZ, innerShorZMatrix_def,
    checkedBy_overlapParityCheckMatrix hdℓ1 hℓ1, mem_overlappedRepetitionCode_iff] at hc'
  rcases hc' with ⟨u, hu⟩
  have hcomp : ((c + mask) ∘ e) =
      overlapEncodeLinearMap (innerKi k d) d ℓ u + overlapDualRailMask (innerKi k d) d ℓ := by
    ext p
    have hp : overlapEncodeLinearMap (innerKi k d) d ℓ u p = c (e p) := congrFun hu p
    simp only [Function.comp_apply, Pi.add_apply, mask, Equiv.symm_apply_apply, hp]
  rw [← hammingNorm_comp_equiv e (c + mask), hcomp]
  exact hammingNorm_overlapEncodeLinearMap_add_overlapDualRailMask hdℓ hℓ u

/-- **Section IV.B Collective Coherent Error Immunity for the Dual Overlapped-Repetition Shor
Code**: whenever both $d - \ell$ and $\ell$ are even ($1 \le d - \ell$, $1 \le \ell$), the
complement dual-rail mask `overlapDualRailMask (bothKi k d ℓ) d ℓ` maps the entire stabilizer
codespace of `bothOverlappedShorCSS k d ℓ` into the zero-eigenspace (decoherence-free subspace) of
the collective coherent Hamiltonian $\sum_j Z_j$ with zero qubit overhead. -/
theorem collectiveCoherentZHamiltonian_bothOverlappedShorCSS {k d ℓ : ℕ}
    (hdℓ : Even (d - ℓ)) (hℓ : Even ℓ) (hdℓ1 : 1 ≤ d - ℓ) (hℓ1 : 1 ≤ ℓ) :
    let M : ℕ := (bothKi k d ℓ * (d - ℓ) + ℓ) / 2
    let e : BothShorCoord k d ℓ ≃ Fin (2 * M) :=
      Fintype.equivFinOfCardEq (card_overlapCoord_eq_two_mul hdℓ hℓ)
    let C := cssCodeReindexQubits e (bothOverlappedShorCSS k d ℓ)
    let mask : Fin (2 * M) → ZMod 2 := overlapDualRailMask (bothKi k d ℓ) d ℓ ∘ e.symm
    C.cssCodespace ≠ ⊥ ∧
      ∀ ψ ∈ C.cssCodespace, collectiveCoherentZHamiltonian (2 * M) (pauliXProd mask ψ) = 0 := by
  intro M e C mask
  refine ⟨QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot
      (cssCodeReindexQubits_commutes e (bothOverlappedShorCSS_commutes k d ℓ)), ?_⟩
  intro ψ hψ
  refine collectiveCoherentZHamiltonian_pauliXProd_eq_zero_of_mem_cssCodespace (M := M)
    (C := C) (mask := mask) ?_ hψ
  intro c hc
  have hc' : (c ∘ e) ∈ (bothOverlappedShorCSS k d ℓ).xNormalizerCode :=
    (mem_xNormalizerCode_cssCodeReindexQubits_iff e _ c).mp hc
  rw [bothOverlappedShorCSS_xNormalizerCode hdℓ1 hℓ1, mem_overlappedRepetitionCode_iff] at hc'
  rcases hc' with ⟨u, hu⟩
  have hcomp : ((c + mask) ∘ e) =
      overlapEncodeLinearMap (bothKi k d ℓ) d ℓ u + overlapDualRailMask (bothKi k d ℓ) d ℓ := by
    ext p
    have hp : overlapEncodeLinearMap (bothKi k d ℓ) d ℓ u p = c (e p) := congrFun hu p
    simp only [Function.comp_apply, Pi.add_apply, mask, Equiv.symm_apply_apply, hp]
  rw [← hammingNorm_comp_equiv e (c + mask), hcomp]
  exact hammingNorm_overlapEncodeLinearMap_add_overlapDualRailMask hdℓ hℓ u

end CodespaceInstantiations

end Papers.arxiv_2510_21030
