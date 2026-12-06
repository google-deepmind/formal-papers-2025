module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2507_05719.BelowThreshold
public import Papers.arxiv_2507_05719.BoltzmannDist

/-!
# Boltzmann-on-Energy Distribution

This module formalizes the Boltzmann-on-energy distribution from Section 7 of Bart Jacobs
(`arXiv:2507.05719`), its closed multichoose form, the Eisberg-Resnick evaluation, uniformity at
`K = 2`, and its exact mean, second moment, and variance.

## Main declarations

* `Papers.arxiv_2507_05719.boltzmannEne`: The Boltzmann-on-energy distribution on `Fin (E + 1)`
  for total energy `E ≥ 1` and `K ≥ 2` particles, with `Papers.arxiv_2507_05719.boltzmannEne_def`,
  `Papers.arxiv_2507_05719.boltzmannEne_apply`, and
  `Papers.arxiv_2507_05719.boltzmannEne_eisberg_example`.
* `Papers.arxiv_2507_05719.boltzmannEne_two_apply`,
  `Papers.arxiv_2507_05719.boltzmannEne_two_eq_uniform`: Uniformity of `boltzmannEne` for
  `K = 2` particles against `PMF.uniformFintype (Fin (E + 1))`.
* `Papers.arxiv_2507_05719.boltzmannEne_mean`,
  `Papers.arxiv_2507_05719.boltzmannEne_second_moment`,
  `Papers.arxiv_2507_05719.boltzmannEne_var`: Exact mean, second moment, and variance of
  `boltzmannEne`.

## Source correspondence

Formalizes Section 7 (after Theorem `\label{BelowThm}`) of Bart Jacobs, *"Discrete Boltzmann
distributions via multisets and their coefficients"*, `arXiv:2507.05719`
(`boltzmann-coefficients.tex`):

* Definition `\label{BoltzmannEneDef}`, equation `\label{BoltzmannEneEqn}`:
  `Papers.arxiv_2507_05719.boltzmannEne`, `Papers.arxiv_2507_05719.boltzmannEne_def`,
  `Papers.arxiv_2507_05719.boltzmannEne_apply`.
* Example `\label{PhysicsEneEx}`: `Papers.arxiv_2507_05719.boltzmannEne_eisberg_example`.
* Proposition `\label{BoltzmannEneProp}` item `\label{BoltzmannEnePropUnif}`:
  `Papers.arxiv_2507_05719.boltzmannEne_two_apply`,
  `Papers.arxiv_2507_05719.boltzmannEne_two_eq_uniform`.
* Proposition `\label{BoltzmannEneProp}` item `\label{BoltzmannEnePropMean}`:
  `Papers.arxiv_2507_05719.boltzmannEne_mean`.
* Proposition `\label{BoltzmannEneProp}` item `\label{BoltzmannEnePropVar}`:
  `Papers.arxiv_2507_05719.boltzmannEne_second_moment`,
  `Papers.arxiv_2507_05719.boltzmannEne_var`.

## Formalization Notes

In the proof of Proposition `\label{BoltzmannEneProp}`, lowercase `e` occasionally appears for `E`,
and the factorial expansion of the second-moment sum writes `(E - 2)!`, which requires `E ≥ 2`;
the resulting closed formulas in `Papers.arxiv_2507_05719.boltzmannEne_second_moment` and
`Papers.arxiv_2507_05719.boltzmannEne_var` hold for all `E ≥ 1` and `K ≥ 2`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### Boltzmann-on-energy distribution -/

/-- The Boltzmann-on-energy distribution `boltzmannEne hE hK : PMF (Fin (E + 1))` for total energy
`E ≥ 1` and `K ≥ 2` particles, defined as `boltzmannNum` with `N = E + 1` and `i = E`. -/
noncomputable def boltzmannEne {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) : PMF (Fin (E + 1)) :=
  boltzmannNum (N := E + 1) (K := K) (i := E) (Nat.le_trans hE (Nat.le_succ E)) (by omega)
    (by rw [Nat.add_sub_cancel]; nlinarith)

/-- Definitional unfolding of `boltzmannEne` into `boltzmannNum`. -/
theorem boltzmannEne_def {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) :
    boltzmannEne hE hK =
      boltzmannNum (N := E + 1) (K := K) (i := E) (Nat.le_trans hE (Nat.le_succ E)) (by omega)
        (by rw [Nat.add_sub_cancel]; nlinarith) := by
  rfl

/-- Closed-form multichoose evaluation of `boltzmannEne hE hK` at energy level `j`. -/
@[simp]
theorem boltzmannEne_apply {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) (j : Fin (E + 1)) :
    boltzmannEne hE hK j =
      (Nat.multichoose (K - 1) (E - j.val) : ℝ≥0∞) / (Nat.multichoose K E : ℝ≥0∞) := by
  rw [boltzmannEne_def, boltzmannNum_apply_eq_nnomial_div]
  have hj : j.val ≤ E := Nat.lt_succ_iff.mp j.isLt
  rw [ite_eq_left hj, nnomial_eq_multichoose (Nat.succ_pos E) (by omega) (by omega),
    nnomial_eq_multichoose (Nat.succ_pos E) (by omega) (by omega)]

private lemma ennreal_nat_div_eq {x y a b : ℕ} (hy : y ≠ 0) (hb : b ≠ 0) (h : x * b = a * y) :
    (x : ℝ≥0∞) / (y : ℝ≥0∞) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  calc
    (x : ℝ≥0∞) / (y : ℝ≥0∞)
      = ((b : ℝ≥0∞) * (x : ℝ≥0∞)) / ((b : ℝ≥0∞) * (y : ℝ≥0∞)) :=
        (ENNReal.mul_div_mul_left (x : ℝ≥0∞) (y : ℝ≥0∞) (Nat.cast_ne_zero.mpr hb)
          (ENNReal.natCast_ne_top b)).symm
    _ = ((y : ℝ≥0∞) * (a : ℝ≥0∞)) / ((y : ℝ≥0∞) * (b : ℝ≥0∞)) := by
        have h' : b * x = y * a := by linarith
        have hx : (b : ℝ≥0∞) * (x : ℝ≥0∞) = (y : ℝ≥0∞) * (a : ℝ≥0∞) := by exact_mod_cast h'
        rw [hx, mul_comm (b : ℝ≥0∞) (y : ℝ≥0∞)]
    _ = (a : ℝ≥0∞) / (b : ℝ≥0∞) :=
        ENNReal.mul_div_mul_left (a : ℝ≥0∞) (b : ℝ≥0∞) (Nat.cast_ne_zero.mpr hy)
          (ENNReal.natCast_ne_top y)

private lemma boltzmannEne_eval_decide {E K a b : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K)
    (j : Fin (E + 1)) (hb : b ≠ 0)
    (h : (K - 1 + (E - j.val) - 1).choose (E - j.val) * b = a * (K + E - 1).choose E) :
    boltzmannEne hE hK j = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  rw [boltzmannEne_apply]
  rw [← Nat.multichoose_eq, ← Nat.multichoose_eq] at h
  exact ennreal_nat_div_eq (multichoose_pos (by omega) E).ne' hb h

/-- Eisberg-Resnick Boltzmann-on-energy example (`E = 3`, `K = 4`): evaluates on `0, 1, 2, 3`
to `1 / 2`, `3 / 10`, `3 / 20`, and `1 / 20`. -/
theorem boltzmannEne_eisberg_example :
    boltzmannEne (E := 3) (K := 4) (by omega) (by omega) 0 = 1 / 2 ∧
      boltzmannEne (E := 3) (K := 4) (by omega) (by omega) 1 = 3 / 10 ∧
      boltzmannEne (E := 3) (K := 4) (by omega) (by omega) 2 = 3 / 20 ∧
      boltzmannEne (E := 3) (K := 4) (by omega) (by omega) 3 = 1 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using boltzmannEne_eval_decide (E := 3) (K := 4) (a := 1) (b := 2)
      (by omega) (by omega) 0 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 3) (K := 4) (a := 3) (b := 10)
      (by omega) (by omega) 1 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 3) (K := 4) (a := 3) (b := 20)
      (by omega) (by omega) 2 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 3) (K := 4) (a := 1) (b := 20)
      (by omega) (by omega) 3 (by decide) (by decide)

/-! ### Uniform specialization, mean, second moment, and variance -/

/-- For `K = 2` particles and `E ≥ 1`, `boltzmannEne hE (le_refl 2)` assigns probability
`(E + 1)⁻¹` to every level `j : Fin (E + 1)`. -/
theorem boltzmannEne_two_apply {E : ℕ} (hE : 1 ≤ E) (j : Fin (E + 1)) :
    boltzmannEne hE (le_refl 2) j = ((E + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [boltzmannEne_apply]
  have hnum : Nat.multichoose (2 - 1) (E - j.val) = 1 := by simp
  have hden : Nat.multichoose 2 E = E + 1 := by
    rw [Nat.multichoose_eq]
    have hsub : 2 + E - 1 = E + 1 := by omega
    rw [hsub, Nat.choose_succ_self_right]
  rw [hnum, hden, Nat.cast_one, one_div]

/-- For `K = 2` particles and `E ≥ 1`, `boltzmannEne` equals the canonical uniform distribution
`PMF.uniformFintype (Fin (E + 1))`. -/
theorem boltzmannEne_two_eq_uniform {E : ℕ} (hE : 1 ≤ E) :
    boltzmannEne hE (le_refl 2) = PMF.uniformFintype (Fin (E + 1)) := by
  refine PMF.ext fun j ↦ ?_
  rw [boltzmannEne_two_apply hE j, PMF.uniformFintype_apply, Fintype.card_fin]

/-- Mean of the Boltzmann-on-energy distribution: `pmfMean (boltzmannEne hE hK) = E / K`. -/
theorem boltzmannEne_mean {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) :
    pmfMean (boltzmannEne hE hK) = (E : ℝ) / (K : ℝ) := by
  rw [boltzmannEne_def, boltzmannNum_mean]

private lemma multichoose_succ_symm (a b : ℕ) :
    Nat.multichoose (a + 1) b = Nat.multichoose (b + 1) a := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  have h1 : a + 1 + b - 1 = a + b := by omega
  have h2 : b + 1 + a - 1 = a + b := by omega
  rw [h1, h2]
  exact Nat.choose_symm_add.symm

private lemma mul_multichoose_pred_succ {E K : ℕ} (hE : 1 ≤ E) :
    K * (K + 1) * Nat.multichoose (E - 1) (K + 1) = (E - 1) * E * Nat.multichoose K E := by
  have h1 : (K + 1) * Nat.multichoose (E - 1) (K + 1) =
      (E - 1) * Nat.multichoose (K + 1) (E - 1) :=
    mul_multichoose_comm (E - 1) (K + 1)
  have h2 : Nat.multichoose K E * E = K * Nat.multichoose (K + 1) (E - 1) := by
    have hsucc := multichoose_succ_mul K (E - 1)
    have hsub : E - 1 + 1 = E := by omega
    rwa [hsub] at hsucc
  calc
    K * (K + 1) * Nat.multichoose (E - 1) (K + 1)
      = K * ((K + 1) * Nat.multichoose (E - 1) (K + 1)) := by ring
    _ = (E - 1) * (K * Nat.multichoose (K + 1) (E - 1)) := by rw [h1]; ring
    _ = (E - 1) * (Nat.multichoose K E * E) := by rw [← h2]
    _ = (E - 1) * E * Nat.multichoose K E := by ring

/-- Second moment of the Boltzmann-on-energy distribution for all `E ≥ 1` and `K ≥ 2`. -/
theorem boltzmannEne_second_moment {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) :
    ∑ j : Fin (E + 1), (boltzmannEne hE hK j).toReal * (j.val : ℝ) ^ 2 =
      (E : ℝ) * ((K : ℝ) - 1 + 2 * (E : ℝ)) / ((K : ℝ) * ((K : ℝ) + 1)) := by
  have hterm :
      ∀ j : Fin (E + 1),
        (boltzmannEne hE hK j).toReal * (j.val : ℝ) ^ 2 =
          (Nat.multichoose (K - 1) (E - j.val) : ℝ) * (j.val : ℝ) ^ 2 /
            (Nat.multichoose K E : ℝ) := by
    intro j
    rw [boltzmannEne_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.multichoose (K - 1) (E - j) : ℝ) * (j : ℝ) ^ 2)
      (E + 1)]
  have hrefl :
      ∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) (E - j) : ℝ) * (j : ℝ) ^ 2 =
        ∑ j ∈ Finset.range (E + 1),
          (Nat.multichoose (K - 1) j : ℝ) * ((E : ℝ) - (j : ℝ)) ^ 2 := by
    have h := Finset.sum_range_reflect
      (fun j ↦ (Nat.multichoose (K - 1) j : ℝ) * ((E : ℝ) - (j : ℝ)) ^ 2) (E + 1)
    rw [← h]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub1 : E + 1 - 1 - j = E - j := by omega
    rw [hsub1, Nat.cast_sub (by omega)]
    ring_nf
  have hexpand :
      ∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * ((E : ℝ) - (j : ℝ)) ^ 2 =
        (E : ℝ) ^ 2 * (∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ)) -
          2 * (E : ℝ) *
            (∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ)) +
          ∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ) ^ 2 := by
    have hpt :
        ∀ j : ℕ,
          (Nat.multichoose (K - 1) j : ℝ) * ((E : ℝ) - (j : ℝ)) ^ 2 =
            (E : ℝ) ^ 2 * (Nat.multichoose (K - 1) j : ℝ) -
              2 * (E : ℝ) * ((Nat.multichoose (K - 1) j : ℝ) * (j : ℝ)) +
              (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ) ^ 2 := by
      intro j
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs0 :
      ∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) =
        (Nat.multichoose K E : ℝ) := by
    have hnat : ∑ j ∈ Finset.range (E + 1), Nat.multichoose (K - 1) j = Nat.multichoose K E := by
      rw [sum_range_multichoose_eq (by omega) (by omega), multichoose_succ_symm]
      have hK' : K - 1 + 1 = K := by omega
      rw [hK']
    exact_mod_cast hnat
  have hs1 :
      ∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ) =
        ((K : ℝ) - 1) * (Nat.multichoose E K : ℝ) := by
    have hnat :
        ∑ j ∈ Finset.range (E + 1), Nat.multichoose (K - 1) j * j =
          (K - 1) * Nat.multichoose E K := by
      rw [sum_range_multichoose_mul (by omega) (by omega)]
      have h1 : E + 1 - 1 = E := by omega
      have h2 : K - 1 + 1 = K := by omega
      rw [h1, h2]
    have hcast :
        (∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ)) =
          ((K - 1 : ℕ) : ℝ) * (Nat.multichoose E K : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hs2 :
      ∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ) ^ 2 =
        ((K : ℝ) - 1) * (K : ℝ) * (Nat.multichoose (E - 1) (K + 1) : ℝ) +
          ((K : ℝ) - 1) * (Nat.multichoose E K : ℝ) := by
    have hnat :
        ∑ j ∈ Finset.range (E + 1), Nat.multichoose (K - 1) j * j ^ 2 =
          (K - 1) * K * Nat.multichoose (E - 1) (K + 1) + (K - 1) * Nat.multichoose E K := by
      rw [sum_range_multichoose_mul_sq_of_two_le (by omega) (by omega)]
      have h1 : K - 1 + 1 = K := by omega
      have h2 : K - 1 + 2 = K + 1 := by omega
      have h3 : E + 1 - 2 = E - 1 := by omega
      have h4 : E + 1 - 1 = E := by omega
      rw [h1, h2, h3, h4]
    have hcast :
        (∑ j ∈ Finset.range (E + 1), (Nat.multichoose (K - 1) j : ℝ) * (j : ℝ) ^ 2) =
          ((K - 1 : ℕ) : ℝ) * (K : ℝ) * (Nat.multichoose (E - 1) (K + 1) : ℝ) +
            ((K - 1 : ℕ) : ℝ) * (Nat.multichoose E K : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hrel1 : (K : ℝ) * (Nat.multichoose E K : ℝ) = (E : ℝ) * (Nat.multichoose K E : ℝ) := by
    exact_mod_cast (mul_multichoose_comm K E).symm
  have hrel2 :
      (K : ℝ) * ((K : ℝ) + 1) * (Nat.multichoose (E - 1) (K + 1) : ℝ) =
        ((E : ℝ) - 1) * (E : ℝ) * (Nat.multichoose K E : ℝ) := by
    have hcast :
        ((K : ℝ) * ((K : ℝ) + 1) * (Nat.multichoose (E - 1) (K + 1) : ℝ)) =
          ((E - 1 : ℕ) : ℝ) * (E : ℝ) * (Nat.multichoose K E : ℝ) := by
      exact_mod_cast mul_multichoose_pred_succ hE
    rwa [Nat.cast_sub hE, Nat.cast_one] at hcast
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  have hM_ne : (Nat.multichoose K E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multichoose_pos (by omega) E).ne'
  have hEK_eq : (Nat.multichoose E K : ℝ) = (E : ℝ) * (Nat.multichoose K E : ℝ) / (K : ℝ) := by
    rw [eq_div_iff hK_ne, mul_comm, hrel1]
  have hEK2_eq :
      (Nat.multichoose (E - 1) (K + 1) : ℝ) =
        ((E : ℝ) - 1) * (E : ℝ) * (Nat.multichoose K E : ℝ) / ((K : ℝ) * ((K : ℝ) + 1)) := by
    rw [eq_div_iff (mul_ne_zero hK_ne hK1_ne), mul_comm, hrel2]
  rw [hrefl, hexpand, hs0, hs1, hs2, hEK_eq, hEK2_eq]
  field_simp
  ring

/-- Variance of the Boltzmann-on-energy distribution for `E ≥ 1` and `K ≥ 2`. -/
theorem boltzmannEne_var {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) :
    pmfVar (boltzmannEne hE hK) =
      (E : ℝ) * ((E : ℝ) + (K : ℝ)) * ((K : ℝ) - 1) / ((K : ℝ) ^ 2 * ((K : ℝ) + 1)) := by
  rw [pmfVar_eq_sum_sq_sub_mean_sq, boltzmannEne_second_moment hE hK, boltzmannEne_mean hE hK]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end Papers.arxiv_2507_05719
