module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.ReducedInvariants
public import Papers.arxiv_2511_07617.TensorInvariants

import Mathlib.Analysis.Complex.Trigonometric
import Papers.arxiv_2511_07617.SingleQubitSVD
import TauCeti.Analysis.Complex.Sqrt

/-!
# Acín Local-Unitary Canonical Form and Canonical Entanglement Measures

Defines the five-parameter Acín $\mathrm{LU}$-canonical state `acinCanonical` and phase defect
`acinDelta`, proves that every three-qubit vector is $\mathrm{LU}$-equivalent to an Acín canonical
representative with $\eta_i \ge 0$ and $\theta \in [0, \pi]$, and establishes the closed-form
expressions for `concurrence`, `wMeasure`, and `threeTangle` in the canonical coordinates.

## Main declarations

- `Papers.arxiv_2511_07617.acinCanonical`, `Papers.arxiv_2511_07617.acinCanonical_def`,
  `Papers.arxiv_2511_07617.acinCanonical_apply`,
  `Papers.arxiv_2511_07617.norm_sq_acinCanonical`,
  `Papers.arxiv_2511_07617.isNormalizedState_acinCanonical`
- `Papers.arxiv_2511_07617.exists_lu_acinCanonical`,
  `Papers.arxiv_2511_07617.exists_lu_acinCanonical_of_isNormalizedState`
- `Papers.arxiv_2511_07617.acinDelta`, `Papers.arxiv_2511_07617.acinDelta_def`,
  `Papers.arxiv_2511_07617.concurrence_zero_sq_acinCanonical`,
  `Papers.arxiv_2511_07617.concurrence_one_sq_acinCanonical`,
  `Papers.arxiv_2511_07617.concurrence_two_sq_acinCanonical`,
  `Papers.arxiv_2511_07617.wMeasure_sq_acinCanonical`,
  `Papers.arxiv_2511_07617.threeTangle_sq_acinCanonical`,
  `Papers.arxiv_2511_07617.threeTangle_acinCanonical`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`), standard Lean
axioms: Appendix A.3 (`\label{sec:Proofs.iii}`, lines 1168--1198), `\eqref{eq:canonical}` and
`\eqref{eq:invsbyI.canonical}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. Acín Canonical Form and Normalization -/

/-- The five-parameter Acín local-unitary canonical three-qubit vector
$\sqrt{\eta_0}|000\rangle + e^{i\theta}\sqrt{\eta_1}|100\rangle + \sqrt{\eta_2}|101\rangle +
\sqrt{\eta_3}|110\rangle + \sqrt{\eta_4}|111\rangle$. -/
def acinCanonical (η : Fin 5 → ℝ) (θ : ℝ) : ThreeQubitVec :=
  ((Real.sqrt (η 0) : ℝ) : ℂ) • ket₃ 0 0 0 +
    (Complex.exp (Complex.I * (θ : ℂ)) * (Real.sqrt (η 1) : ℂ)) • ket₃ 1 0 0 +
    ((Real.sqrt (η 2) : ℝ) : ℂ) • ket₃ 1 0 1 +
    ((Real.sqrt (η 3) : ℝ) : ℂ) • ket₃ 1 1 0 +
    ((Real.sqrt (η 4) : ℝ) : ℂ) • ket₃ 1 1 1

lemma acinCanonical_def (η : Fin 5 → ℝ) (θ : ℝ) :
    acinCanonical η θ =
      ((Real.sqrt (η 0) : ℝ) : ℂ) • ket₃ 0 0 0 +
        (Complex.exp (Complex.I * (θ : ℂ)) * (Real.sqrt (η 1) : ℂ)) • ket₃ 1 0 0 +
        ((Real.sqrt (η 2) : ℝ) : ℂ) • ket₃ 1 0 1 +
        ((Real.sqrt (η 3) : ℝ) : ℂ) • ket₃ 1 1 0 +
        ((Real.sqrt (η 4) : ℝ) : ℂ) • ket₃ 1 1 1 := by
  rfl

@[simp, grind =]
lemma acinCanonical_apply (η : Fin 5 → ℝ) (θ : ℝ) (i j k : Fin 2) :
    (acinCanonical η θ).ofLp (idx₃ i j k) =
      if i = 0 ∧ j = 0 ∧ k = 0 then (Real.sqrt (η 0) : ℂ)
      else if i = 1 ∧ j = 0 ∧ k = 0 then
        Complex.exp (Complex.I * (θ : ℂ)) * (Real.sqrt (η 1) : ℂ)
      else if i = 1 ∧ j = 0 ∧ k = 1 then (Real.sqrt (η 2) : ℂ)
      else if i = 1 ∧ j = 1 ∧ k = 0 then (Real.sqrt (η 3) : ℂ)
      else if i = 1 ∧ j = 1 ∧ k = 1 then (Real.sqrt (η 4) : ℂ)
      else 0 := by
  rw [acinCanonical_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket₃_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [funext_iff, Fin.forall_fin_succ]

private lemma sum_fin3_fin2_real (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ τ : Fin 3 → Fin 2, f τ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, f (idx₃ i j k) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨fun p ↦ idx₃ p.1 p.2.1 p.2.2, fun τ ↦ (τ 0, τ 1, τ 2), fun ⟨_, _, _⟩ ↦ rfl,
      fun τ ↦ funext fun a ↦ by fin_cases a <;> rfl⟩
  rw [← Equiv.sum_comp e f]; simp only [Fintype.sum_prod_type]; rfl

/-- Squared Euclidean norm of the Acín canonical vector equals `∑ i : Fin 5, η i`. -/
theorem norm_sq_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    ‖acinCanonical η θ‖ ^ 2 = ∑ i : Fin 5, η i := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_real]
  simp only [Fin.sum_univ_two, acinCanonical_apply]; norm_num
  rw [Real.sq_sqrt (hη 0), Real.sq_sqrt (hη 1), Real.sq_sqrt (hη 2), Real.sq_sqrt (hη 3),
    Real.sq_sqrt (hη 4), Fin.sum_univ_five]
  ring

/-- Normalization criterion for the Acín canonical vector. -/
theorem isNormalizedState_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hsum : ∑ i : Fin 5, η i = 1) (θ : ℝ) :
    QuantumInformation.IsNormalizedState (acinCanonical η θ) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖acinCanonical η θ‖ ^ 2 = 1 := by rw [norm_sq_acinCanonical hη θ, hsum]
  nlinarith [norm_nonneg (acinCanonical η θ)]

/-! ### 2. Canonical Formulas for Concurrences, W-Measure, and Three-Tangle -/

/-- The canonical phase combination
$\delta = \sqrt{\eta_1 \eta_4} e^{i\theta} - \sqrt{\eta_2 \eta_3}$. -/
def acinDelta (η : Fin 5 → ℝ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (η 1 * η 4) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
    ((Real.sqrt (η 2 * η 3) : ℝ) : ℂ)

lemma acinDelta_def (η : Fin 5 → ℝ) (θ : ℝ) :
    acinDelta η θ =
      ((Real.sqrt (η 1 * η 4) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
        ((Real.sqrt (η 2 * η 3) : ℝ) : ℂ) := by
  rfl

private lemma exp_mul_conj_exp (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]; norm_num

private lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) :
    (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]

private lemma coe_sqrt_sq {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

private lemma acinDelta_eq_sqrt_mul (η : Fin 5 → ℝ) (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    acinDelta η θ =
      (Real.sqrt (η 1) : ℂ) * (Real.sqrt (η 4) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
        (Real.sqrt (η 2) : ℂ) * (Real.sqrt (η 3) : ℂ) := by
  rw [acinDelta_def, Real.sqrt_mul (hη 1), Real.sqrt_mul (hη 2)]; push_cast; ring

/-- Bipartite concurrence squared across split `0 | 12` in Acín canonical form. -/
theorem concurrence_zero_sq_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    concurrence 0 (acinCanonical η θ) ^ 2 = 4 * η 0 * (η 2 + η 3 + η 4) := by
  rw [concurrence_sq_eq_four_det]
  have hdet : (reduced₁ 0 (acinCanonical η θ)).det =
      ((η 0 * (η 2 + η 3 + η 4) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [reduced₁_zero_apply, Fin.sum_univ_two, acinCanonical_apply]
    norm_num
    rw [← coe_sqrt_sq (hη 0), ← coe_sqrt_sq (hη 2), ← coe_sqrt_sq (hη 3), ← coe_sqrt_sq (hη 4)]
    ring
  rw [hdet, RCLike.re_to_complex, Complex.ofReal_re]; ring

/-- Bipartite concurrence squared across split `1 | 02` in Acín canonical form. -/
theorem concurrence_one_sq_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    concurrence 1 (acinCanonical η θ) ^ 2 =
      4 * η 0 * (η 3 + η 4) + 4 * ‖acinDelta η θ‖ ^ 2 := by
  rw [concurrence_sq_eq_four_det]
  have hdet : (reduced₁ 1 (acinCanonical η θ)).det =
      ((η 0 * (η 3 + η 4) + ‖acinDelta η θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [reduced₁_one_apply, Fin.sum_univ_two, acinCanonical_apply]
    norm_num; rw [ofReal_norm_sq_eq_mul_conj, acinDelta_eq_sqrt_mul η hη θ]
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    rw [← coe_sqrt_sq (hη 0), ← coe_sqrt_sq (hη 3), ← coe_sqrt_sq (hη 4)]; ring
  rw [hdet, RCLike.re_to_complex, Complex.ofReal_re]; ring

/-- Bipartite concurrence squared across split `2 | 01` in Acín canonical form. -/
theorem concurrence_two_sq_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    concurrence 2 (acinCanonical η θ) ^ 2 =
      4 * η 0 * (η 2 + η 4) + 4 * ‖acinDelta η θ‖ ^ 2 := by
  rw [concurrence_sq_eq_four_det]
  have hdet : (reduced₁ 2 (acinCanonical η θ)).det =
      ((η 0 * (η 2 + η 4) + ‖acinDelta η θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [reduced₁_two_apply, Fin.sum_univ_two, acinCanonical_apply]
    norm_num; rw [ofReal_norm_sq_eq_mul_conj, acinDelta_eq_sqrt_mul η hη θ]
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    rw [← coe_sqrt_sq (hη 0), ← coe_sqrt_sq (hη 2), ← coe_sqrt_sq (hη 4)]; ring
  rw [hdet, RCLike.re_to_complex, Complex.ofReal_re]; ring

private lemma sum_three_eps (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
      epsilon l l' * (epsilon m m' * (epsilon n n' * g l l' m m' n n'))) =
    (g 0 1 0 1 0 1 - g 0 1 0 1 1 0 - (g 0 1 1 0 0 1 - g 0 1 1 0 1 0)) -
      (g 1 0 0 1 0 1 - g 1 0 0 1 1 0 - (g 1 0 1 0 0 1 - g 1 0 1 0 1 0)) := by
  simp [Fin.sum_univ_two]; ring

private lemma cubicTensor_acinCanonical (η : Fin 5 → ℝ) (θ : ℝ) (i j k : Fin 2) :
    (cubicTensor (acinCanonical η θ)).ofLp (idx₃ i j k) =
      let s0 : ℂ := Real.sqrt (η 0); let s1 : ℂ := Real.sqrt (η 1)
      let s2 : ℂ := Real.sqrt (η 2); let s3 : ℂ := Real.sqrt (η 3)
      let s4 : ℂ := Real.sqrt (η 4); let z := Complex.exp (Complex.I * (θ : ℂ))
      if i = 0 ∧ j = 0 ∧ k = 0 then s0 ^ 2 * s4
      else if i = 1 ∧ j = 0 ∧ k = 0 then s0 * (s1 * s4 * z - 2 * s2 * s3)
      else if i = 1 ∧ j = 0 ∧ k = 1 then -(s0 * s2 * s4)
      else if i = 1 ∧ j = 1 ∧ k = 0 then -(s0 * s3 * s4)
      else if i = 1 ∧ j = 1 ∧ k = 1 then -(s0 * s4 ^ 2)
      else 0 := by
  rw [cubicTensor_apply]; simp only [Finset.sum_neg_distrib, mul_assoc, sum_three_eps]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring

/-- Squared $\mathrm{W}$-measure in Acín canonical form. -/
theorem wMeasure_sq_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    wMeasure (acinCanonical η θ) ^ 2 =
      4 * η 0 * η 4 * ‖acinCanonical η θ‖ ^ 2 -
        16 * η 0 * Real.sqrt (η 2 * η 3) * (acinDelta η θ).re := by
  rw [wMeasure_def, norm_sq_acinCanonical hη θ, Fin.sum_univ_five]
  have hz := exp_mul_conj_exp θ
  have hre : ((acinDelta η θ).re : ℂ) =
      (acinDelta η θ + (starRingEnd ℂ) (acinDelta η θ)) / 2 := by
    have h := Complex.add_conj (acinDelta η θ)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h; linear_combination -h / 2
  have hnorm : ((‖cubicTensor (acinCanonical η θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        (cubicTensor (acinCanonical η θ)).ofLp (idx₃ i j k) *
          (starRingEnd ℂ) ((cubicTensor (acinCanonical η θ)).ofLp (idx₃ i j k)) := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_real]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ofReal_norm_sq_eq_mul_conj _
  have hid : ((4 * ‖cubicTensor (acinCanonical η θ)‖ ^ 2 : ℝ) : ℂ) =
      ((4 * η 0 * η 4 * (η 0 + η 1 + η 2 + η 3 + η 4) -
        16 * η 0 * Real.sqrt (η 2 * η 3) * (acinDelta η θ).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hnorm]
    simp only [cubicTensor_acinCanonical, Fin.sum_univ_two]; norm_num
    rw [Real.sqrt_mul (hη 2)]; push_cast; rw [hre, acinDelta_eq_sqrt_mul η hη θ]
    simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal]
    rw [← coe_sqrt_sq (hη 0), ← coe_sqrt_sq (hη 1), ← coe_sqrt_sq (hη 2), ← coe_sqrt_sq (hη 3),
      ← coe_sqrt_sq (hη 4)]
    linear_combination 4 * (Real.sqrt (η 0) : ℂ) ^ 2 * (Real.sqrt (η 1) : ℂ) ^ 2 *
      (Real.sqrt (η 4) : ℂ) ^ 2 * hz
  have hid_re := congrArg Complex.re hid; simp only [Complex.ofReal_re] at hid_re; nlinarith

/-- Three-tangle in Acín canonical form: $\tau(\psi_{\mathrm{C}}) = 4\eta_0\eta_4$. -/
theorem threeTangle_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    threeTangle (acinCanonical η θ) = 4 * η 0 * η 4 := by
  rw [threeTangle_eq_four_norm_hyperdet]
  have hdet : cayleyHyperdet (acinCanonical η θ) = ((η 0 * η 4 : ℝ) : ℂ) := by
    rw [cayleyHyperdet_def]; simp only [acinCanonical_apply]; norm_num
    rw [← coe_sqrt_sq (hη 0), ← coe_sqrt_sq (hη 4)]; ring
  rw [hdet, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hη 0) (hη 4))]; ring

/-- Three-tangle squared in Acín canonical form:
$\tau^2(\psi_{\mathrm{C}}) = 16\eta_0^2\eta_4^2$. -/
theorem threeTangle_sq_acinCanonical {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ) :
    threeTangle (acinCanonical η θ) ^ 2 = 16 * η 0 ^ 2 * η 4 ^ 2 := by
  rw [threeTangle_acinCanonical hη θ]; ring

/-! ### 3. Unitary Building Blocks and Acín Canonical Reduction -/

private def rowsMatrix (v₀ v₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![v₀, v₁], ![-star v₁, star v₀]]

private def rowsUnitary (v₀ v₁ : ℂ) (hv : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = 1) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨rowsMatrix v₀ v₁, by
    have h0 : v₀ * (starRingEnd ℂ) v₀ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : v₁ * (starRingEnd ℂ) v₁ = ((‖v₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_; revert i j
    simp only [Fin.forall_fin_two, rowsMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte, Complex.star_def, map_neg,
      Complex.conj_conj, mul_neg, neg_mul, neg_neg]
    refine ⟨⟨?_, by ring⟩, by ring, ?_⟩
    · rw [h0, h1, ← Complex.ofReal_add, hv, Complex.ofReal_one]
    · rw [mul_comm _ v₁, mul_comm _ v₀, add_comm (v₁ * _), h0, h1, ← Complex.ofReal_add, hv,
        Complex.ofReal_one]⟩

private def diagUnitary (u₀ u₁ : ℂ) (h₀ : ‖u₀‖ = 1) (h₁ : ‖u₁‖ = 1) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![u₀, u₁], by
    have hc0 : u₀ * (starRingEnd ℂ) u₀ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₀]; norm_num
    have hc1 : u₁ * (starRingEnd ℂ) u₁ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]; norm_num
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_zero, mul_zero, zero_mul,
      add_zero, zero_add, hc0, hc1, and_self]⟩

private lemma diag_neg_mul_rows (v₀ v₁ : ℂ) (hv : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = 1) :
    ((diagUnitary 1 (-1) (by simp) (by simp) * rowsUnitary v₀ v₁ hv :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![v₀, v₁], ![star v₁, -star v₀]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnitary, rowsUnitary, rowsMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private def swapUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(0 : ℂ), 1], ![1, 0]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def transposeUnitary (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    ext i j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      eq_comm, mul_comm] using congrFun (congrFun hU j) i⟩

private def invPhase (z : ℂ) : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma norm_invPhase (z : ℂ) : ‖invPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [invPhase, hz]
  · simp [invPhase, hz, norm_ne_zero_iff.mpr hz]

private lemma invPhase_mul (z : ℂ) : invPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [invPhase, hz]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [invPhase, hz, ↓reduceIte, div_mul_eq_mul_div]
    rw [Complex.star_def, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnz]

private lemma mul_star_eq_one_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

private lemma mul_mul_star_eq {a b : ℂ} (ha : ‖a‖ = 1) : a * (b * star a) = b := by
  rw [mul_left_comm, mul_star_eq_one_of_norm_eq_one ha, mul_one]

private lemma norm_mul_star {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a * star b‖ = 1 := by
  rw [norm_mul, norm_star, ha, hb, mul_one]

private lemma luEquiv_localAction (U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    LUEquiv ψ (localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) ψ) :=
  lUEquiv_equivalence.symm ((lUEquiv_iff _ ψ).mpr ⟨U, rfl⟩)

private def slice (i : Fin 2) (ψ : ThreeQubitVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦ ψ.ofLp (idx₃ i j k)

private lemma slice_zero_singleLocalOp_zero (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    slice 0 (localAction (singleLocalOp 0 U₀) ψ) =
      U₀ 0 0 • slice 0 ψ + U₀ 0 1 • slice 1 ψ := by
  ext j k; rw [slice, Matrix.of_apply, localAction_singleLocalOp_zero, Fin.sum_univ_two]
  simp [slice]

private lemma slice_localAction_one_two (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (i : Fin 2) :
    slice i (localAction ![1, U₁, U₂] ψ) = U₁ * slice i ψ * U₂ᵀ := by
  ext j k; rw [slice, Matrix.of_apply, localAction_idx₃]
  fin_cases i <;> simp [slice, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

private lemma exists_lu_slice0_det_zero (ψ : ThreeQubitVec) :
    ∃ ψ₁ : ThreeQubitVec, LUEquiv ψ ψ₁ ∧ (slice 0 ψ₁).det = 0 := by
  let M₀ := slice 0 ψ; let M₁ := slice 1 ψ; let A := M₀.det; let C := M₁.det
  let B := M₀ 0 0 * M₁ 1 1 + M₁ 0 0 * M₀ 1 1 - M₀ 0 1 * M₁ 1 0 - M₁ 0 1 * M₀ 1 0
  have hpoly (x₀ x₁ : ℂ) :
      (x₀ • M₀ + x₁ • M₁).det = A * x₀ ^ 2 + B * (x₀ * x₁) + C * x₁ ^ 2 := by
    simp only [A, B, C, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hroot : ∃ x₀ x₁ : ℂ, (x₀ ≠ 0 ∨ x₁ ≠ 0) ∧ (x₀ • M₀ + x₁ • M₁).det = 0 := by
    by_cases hA : A = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩; rw [hpoly, hA]; ring
    · refine ⟨-B + Complex.sqrt (B ^ 2 - 4 * A * C), 2 * A, Or.inr (mul_ne_zero two_ne_zero hA),
        ?_⟩
      rw [hpoly]; linear_combination A * Complex.sq_sqrt (B ^ 2 - 4 * A * C)
  obtain ⟨x₀, x₁, hne, hdet⟩ := hroot
  have hpos : 0 < ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 := by
    rcases hne with hx | hx
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr hx), sq_nonneg ‖x₁‖]
    · linarith [sq_nonneg ‖x₀‖, sq_pos_of_pos (norm_pos_iff.mpr hx)]
  let n : ℝ := Real.sqrt (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2); have hn_pos : 0 < n := Real.sqrt_pos.mpr hpos
  let u₀ : ℂ := x₀ / (n : ℂ); let u₁ : ℂ := x₁ / (n : ℂ)
  have hu : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 1 := by
    simp only [u₀, u₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_pow]
    rw [← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
  let U₀ := rowsUnitary u₀ u₁ hu; let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ := ![U₀, 1, 1]
  refine ⟨localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) ψ, luEquiv_localAction U ψ, ?_⟩
  rw [show (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) =
      singleLocalOp 0 (U₀ : Matrix (Fin 2) (Fin 2) ℂ) by funext a; fin_cases a <;> simp [U],
    slice_zero_singleLocalOp_zero]
  have hsmul : u₀ • M₀ + u₁ • M₁ = ((n : ℂ)⁻¹) • (x₀ • M₀ + x₁ • M₁) := by
    ext j k; simp only [u₀, u₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  rw [show (U₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = u₀ from rfl,
    show (U₀ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = u₁ from rfl, hsmul, Matrix.det_smul,
    Fintype.card_fin, hdet, mul_zero]

private lemma unitary_conj_svd (U₁ V₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (D : Matrix (Fin 2) (Fin 2) ℂ) :
    (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) * D * (V₂ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
      (V₂ : Matrix (Fin 2) (Fin 2) ℂ) = D := by
  have hU₁ : (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U₁ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₁
  have hV₂ : (V₂ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V₂ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V₂
  simp only [Matrix.mul_assoc]; rw [hV₂, Matrix.mul_one, ← Matrix.mul_assoc, hU₁, Matrix.one_mul]

private lemma swap_mul_diag_mul_swap_transpose (σ : Fin 2 → ℝ) (hσ0 : σ 0 = 0) :
    (swapUnitary : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
      (swapUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = Matrix.diagonal ![(σ 1 : ℂ), 0] := by
  refine Matrix.ext fun i j ↦ ?_; revert i j
  simp [Fin.forall_fin_two, swapUnitary, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, hσ0]

private lemma exists_lu_upper_reduced {ψ₁ : ThreeQubitVec} (hdet : (slice 0 ψ₁).det = 0) :
    ∃ (ψ₂ : ThreeQubitVec) (r : ℝ),
      LUEquiv ψ₁ ψ₂ ∧ 0 ≤ r ∧ ψ₂.ofLp (idx₃ 0 0 0) = (r : ℂ) ∧
        ψ₂.ofLp (idx₃ 0 0 1) = 0 ∧ ψ₂.ofLp (idx₃ 0 1 0) = 0 ∧
        ψ₂.ofLp (idx₃ 0 1 1) = 0 := by
  obtain ⟨U₁, V₂, σ, hσ, hsvd⟩ := exists_svd_fin_two (slice 0 ψ₁)
  have hU₁ : (U₁ : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_det_of_mem_unitaryGroup U₁]; norm_num)
  have hV₂ : (V₂ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [norm_det_of_mem_unitaryGroup V₂]; norm_num))
  have hσprod : σ 0 = 0 ∨ σ 1 = 0 := by
    have hdet_mul : (U₁ : Matrix (Fin 2) (Fin 2) ℂ).det * ((σ 0 : ℂ) * (σ 1 : ℂ)) *
        (V₂ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.det = 0 := by
      rw [← hdet, hsvd, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    rcases mul_eq_zero.mp hdet_mul with h1 | h2
    · exact_mod_cast mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hU₁)
    · exact absurd h2 hV₂
  have hbase : (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * slice 0 ψ₁ * (V₂ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) := by rw [hsvd]; exact unitary_conj_svd U₁ V₂ _
  have hstep : ∃ (W₁ W₂ : Matrix.unitaryGroup (Fin 2) ℂ) (r : ℝ),
      0 ≤ r ∧ (W₁ : Matrix (Fin 2) (Fin 2) ℂ) * slice 0 ψ₁ *
        (W₂ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = Matrix.diagonal ![(r : ℂ), 0] := by
    rcases hσprod with hσ0 | hσ1
    · refine ⟨swapUnitary * U₁⁻¹, swapUnitary * transposeUnitary V₂, σ 1, hσ 1, ?_⟩
      have hW₁ : ((swapUnitary * U₁⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = (swapUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by simp [Matrix.star_eq_conjTranspose]
      have hW₂T : ((swapUnitary * transposeUnitary V₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)ᵀ = (V₂ : Matrix (Fin 2) (Fin 2) ℂ) *
          (swapUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := by
        simp [transposeUnitary, Matrix.transpose_mul]
      have ha (S A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
          S * A * B * (C * D) = S * (A * B * C) * D := by simp only [Matrix.mul_assoc]
      rw [hW₁, hW₂T, ha, hbase, swap_mul_diag_mul_swap_transpose σ hσ0]
    · refine ⟨U₁⁻¹, transposeUnitary V₂, σ 0, hσ 0, ?_⟩
      rw [show ((U₁⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ by simp [Matrix.star_eq_conjTranspose],
        show ((transposeUnitary V₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)ᵀ = (V₂ : Matrix (Fin 2) (Fin 2) ℂ) by simp [transposeUnitary],
        hbase]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hσ1]
  obtain ⟨W₁, W₂, r, hr, hdiag⟩ := hstep
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ := ![1, W₁, W₂]
  let ψ₂ := localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) ψ₁
  have hslice : slice 0 ψ₂ = Matrix.diagonal ![(r : ℂ), 0] := by
    dsimp only [ψ₂]
    rw [show (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) =
        ![1, (W₁ : Matrix (Fin 2) (Fin 2) ℂ), (W₂ : Matrix (Fin 2) (Fin 2) ℂ)] by
      funext a; fin_cases a <;> rfl, slice_localAction_one_two, hdiag]
  exact ⟨ψ₂, r, luEquiv_localAction U ψ₁, hr, congrFun (congrFun hslice 0) 0,
    congrFun (congrFun hslice 0) 1, congrFun (congrFun hslice 1) 0,
    congrFun (congrFun hslice 1) 1⟩

private lemma fin5_vec_nonneg {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) : ∀ i : Fin 5, 0 ≤ ![a, b, c, d, e] i
  | 0 => ha | 1 => hb | 2 => hc | 3 => hd | 4 => he

private lemma exists_lu_acinCanonical_of_slice0_zero {φ : ThreeQubitVec}
    (h000 : φ.ofLp (idx₃ 0 0 0) = 0) (h001 : φ.ofLp (idx₃ 0 0 1) = 0)
    (h010 : φ.ofLp (idx₃ 0 1 0) = 0) (h011 : φ.ofLp (idx₃ 0 1 1) = 0) :
    ∃ (η : Fin 5 → ℝ) (θ : ℝ),
      (∀ i, 0 ≤ η i) ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧ LUEquiv φ (acinCanonical η θ) := by
  obtain ⟨U₁, V₂, σ, hσ, hsvd⟩ := exists_svd_fin_two (slice 1 φ)
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ := ![1, U₁⁻¹, transposeUnitary V₂]
  let φ' := localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) φ
  have hact : (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) =
      ![1, (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, (V₂ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ] := by
    funext a; fin_cases a <;> simp [U, transposeUnitary, Matrix.star_eq_conjTranspose]
  have hs0 : slice 0 φ' = 0 := by
    have hs : slice 0 φ = 0 := by
      ext j k; fin_cases j <;> fin_cases k <;> simp [slice, h000, h001, h010, h011]
    dsimp only [φ']; rw [hact, slice_localAction_one_two, hs, Matrix.mul_zero, Matrix.zero_mul]
  have hs1 : slice 1 φ' = Matrix.diagonal (fun i ↦ (σ i : ℂ)) := by
    dsimp only [φ']; rw [hact, slice_localAction_one_two, hsvd, Matrix.transpose_transpose]
    exact unitary_conj_svd U₁ V₂ _
  let η : Fin 5 → ℝ := ![0, σ 0 ^ 2, 0, 0, σ 1 ^ 2]
  have heq : φ' = acinCanonical η 0 := by
    refine PiLp.ext fun τ ↦ ?_; rw [idx₃_eta τ]
    generalize τ 0 = i; generalize τ 1 = j; generalize τ 2 = k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [show ∀ j k, φ'.ofLp (idx₃ 0 j k) = (slice 0 φ') j k from fun _ _ ↦ rfl,
        show ∀ j k, φ'.ofLp (idx₃ 1 j k) = (slice 1 φ') j k from fun _ _ ↦ rfl,
        hs0, hs1, η, Real.sqrt_sq (hσ 0), Real.sqrt_sq (hσ 1)]
  exact ⟨η, 0, fin5_vec_nonneg le_rfl (sq_nonneg _) le_rfl le_rfl (sq_nonneg _), le_rfl,
    Real.pi_nonneg, heq ▸ luEquiv_localAction U φ⟩

private lemma acinCanonical_eq_of_entries {φ : ThreeQubitVec} {η : Fin 5 → ℝ} {θ : ℝ}
    (h000 : φ.ofLp (idx₃ 0 0 0) = (Real.sqrt (η 0) : ℂ))
    (h001 : φ.ofLp (idx₃ 0 0 1) = 0) (h010 : φ.ofLp (idx₃ 0 1 0) = 0)
    (h011 : φ.ofLp (idx₃ 0 1 1) = 0)
    (h100 : φ.ofLp (idx₃ 1 0 0) = Complex.exp (Complex.I * (θ : ℂ)) * (Real.sqrt (η 1) : ℂ))
    (h101 : φ.ofLp (idx₃ 1 0 1) = (Real.sqrt (η 2) : ℂ))
    (h110 : φ.ofLp (idx₃ 1 1 0) = (Real.sqrt (η 3) : ℂ))
    (h111 : φ.ofLp (idx₃ 1 1 1) = (Real.sqrt (η 4) : ℂ)) :
    φ = acinCanonical η θ := by
  refine PiLp.ext fun τ ↦ ?_; rw [idx₃_eta τ]
  generalize τ 0 = i; generalize τ 1 = j; generalize τ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [h000, h001, h010, h011, h100, h101, h110, h111]

private lemma luEquiv_diag_to_acinCanonical {φ : ThreeQubitVec} {r : ℝ} (hr : 0 ≤ r)
    (h000 : φ.ofLp (idx₃ 0 0 0) = (r : ℂ)) (h001 : φ.ofLp (idx₃ 0 0 1) = 0)
    (h010 : φ.ofLp (idx₃ 0 1 0) = 0) (h011 : φ.ofLp (idx₃ 0 1 1) = 0)
    {β₀ β₁ β₂ : ℂ} (h0 : ‖β₀‖ = 1) (h1 : ‖β₁‖ = 1) (h2 : ‖β₂‖ = 1) {θ : ℝ}
    (hc100 : β₀ * φ.ofLp (idx₃ 1 0 0) =
      Complex.exp (Complex.I * (θ : ℂ)) * (‖φ.ofLp (idx₃ 1 0 0)‖ : ℂ))
    (hc101 : β₀ * β₂ * φ.ofLp (idx₃ 1 0 1) = (‖φ.ofLp (idx₃ 1 0 1)‖ : ℂ))
    (hc110 : β₀ * β₁ * φ.ofLp (idx₃ 1 1 0) = (‖φ.ofLp (idx₃ 1 1 0)‖ : ℂ))
    (hc111 : β₀ * β₁ * β₂ * φ.ofLp (idx₃ 1 1 1) = (‖φ.ofLp (idx₃ 1 1 1)‖ : ℂ)) :
    let η : Fin 5 → ℝ :=
      ![r ^ 2, ‖φ.ofLp (idx₃ 1 0 0)‖ ^ 2, ‖φ.ofLp (idx₃ 1 0 1)‖ ^ 2,
        ‖φ.ofLp (idx₃ 1 1 0)‖ ^ 2, ‖φ.ofLp (idx₃ 1 1 1)‖ ^ 2]
    LUEquiv φ (acinCanonical η θ) := by
  intro η
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ :=
    ![diagUnitary 1 β₀ (by simp) h0, diagUnitary 1 β₁ (by simp) h1,
      diagUnitary 1 β₂ (by simp) h2]
  have hl : let φ' := localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) φ
      φ'.ofLp (idx₃ 0 0 0) = φ.ofLp (idx₃ 0 0 0) ∧ φ'.ofLp (idx₃ 0 0 1) = β₂ * φ.ofLp (idx₃ 0 0 1) ∧
      φ'.ofLp (idx₃ 0 1 0) = β₁ * φ.ofLp (idx₃ 0 1 0) ∧
      φ'.ofLp (idx₃ 0 1 1) = β₁ * β₂ * φ.ofLp (idx₃ 0 1 1) ∧
      φ'.ofLp (idx₃ 1 0 0) = β₀ * φ.ofLp (idx₃ 1 0 0) ∧
      φ'.ofLp (idx₃ 1 0 1) = β₀ * β₂ * φ.ofLp (idx₃ 1 0 1) ∧
      φ'.ofLp (idx₃ 1 1 0) = β₀ * β₁ * φ.ofLp (idx₃ 1 1 0) ∧
      φ'.ofLp (idx₃ 1 1 1) = β₀ * β₁ * β₂ * φ.ofLp (idx₃ 1 1 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [localAction_idx₃]; simp [U, diagUnitary, Fin.sum_univ_two]
  have heq : localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) φ = acinCanonical η θ :=
    acinCanonical_eq_of_entries (by rw [hl.1, h000]; simp [η, Real.sqrt_sq hr])
      (by rw [hl.2.1, h001, mul_zero]) (by rw [hl.2.2.1, h010, mul_zero])
      (by rw [hl.2.2.2.1, h011, mul_zero]) (by rw [hl.2.2.2.2.1, hc100]; simp [η])
      (by rw [hl.2.2.2.2.2.1, hc101]; simp [η]) (by rw [hl.2.2.2.2.2.2.1, hc110]; simp [η])
      (by rw [hl.2.2.2.2.2.2.2, hc111]; simp [η])
  rw [← heq]; exact luEquiv_localAction U φ

private lemma exists_lu_acinCanonical_diag_phase {φ : ThreeQubitVec} {r : ℝ} (hrpos : 0 < r)
    (h000 : φ.ofLp (idx₃ 0 0 0) = (r : ℂ)) (h001 : φ.ofLp (idx₃ 0 0 1) = 0)
    (h010 : φ.ofLp (idx₃ 0 1 0) = 0) (h011 : φ.ofLp (idx₃ 0 1 1) = 0) :
    ∃ (η : Fin 5 → ℝ) (θ : ℝ),
      (∀ i, 0 ≤ η i) ∧ -Real.pi < θ ∧ θ ≤ Real.pi ∧
        (θ < 0 → ∀ i, 0 < η i) ∧ LUEquiv φ (acinCanonical η θ) := by
  let p100 := invPhase (φ.ofLp (idx₃ 1 0 0)); let p101 := invPhase (φ.ofLp (idx₃ 1 0 1))
  let p110 := invPhase (φ.ofLp (idx₃ 1 1 0)); let p111 := invPhase (φ.ofLp (idx₃ 1 1 1))
  have hp100 : ‖p100‖ = 1 := norm_invPhase _; have hp101 : ‖p101‖ = 1 := norm_invPhase _
  have hp110 : ‖p110‖ = 1 := norm_invPhase _; have hp111 : ‖p111‖ = 1 := norm_invPhase _
  let η : Fin 5 → ℝ := ![r ^ 2, ‖φ.ofLp (idx₃ 1 0 0)‖ ^ 2, ‖φ.ofLp (idx₃ 1 0 1)‖ ^ 2,
    ‖φ.ofLp (idx₃ 1 1 0)‖ ^ 2, ‖φ.ofLp (idx₃ 1 1 1)‖ ^ 2]
  have hη : ∀ i, 0 ≤ η i :=
    fin5_vec_nonneg (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  have hneg_pi : -Real.pi < (0 : ℝ) := by linarith [Real.pi_pos]
  let β₀d := p101 * p110 * star p111; let β₁d := p111 * star p101; let β₂d := p111 * star p110
  have hd0 : ‖β₀d‖ = 1 := by simp [β₀d, hp101, hp110, hp111]
  have hd1 : ‖β₁d‖ = 1 := norm_mul_star hp111 hp101
  have hd2 : ‖β₂d‖ = 1 := norm_mul_star hp111 hp110
  have h111 : star p111 * p111 = 1 := by rw [mul_comm]; exact mul_star_eq_one_of_norm_eq_one hp111
  have hbd02 : β₀d * β₂d = p101 := by
    dsimp only [β₀d, β₂d]
    linear_combination (p101 * p110 * star p110) * h111 +
      p101 * mul_star_eq_one_of_norm_eq_one hp110
  have hbd01 : β₀d * β₁d = p110 := by
    dsimp only [β₀d, β₁d]
    linear_combination (p101 * p110 * star p101) * h111 +
      p110 * mul_star_eq_one_of_norm_eq_one hp101
  have hbd012 : β₀d * β₁d * β₂d = p111 := by rw [hbd01]; exact mul_mul_star_eq hp110
  have hres {β₀ β₁ β₂ : ℂ} (h0 : ‖β₀‖ = 1) (h1 : ‖β₁‖ = 1) (h2 : ‖β₂‖ = 1)
      (c0 : β₀ * φ.ofLp (idx₃ 1 0 0) =
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (‖φ.ofLp (idx₃ 1 0 0)‖ : ℂ))
      (c1 : β₀ * β₂ * φ.ofLp (idx₃ 1 0 1) = (‖φ.ofLp (idx₃ 1 0 1)‖ : ℂ))
      (c2 : β₀ * β₁ * φ.ofLp (idx₃ 1 1 0) = (‖φ.ofLp (idx₃ 1 1 0)‖ : ℂ))
      (c3 : β₀ * β₁ * β₂ * φ.ofLp (idx₃ 1 1 1) = (‖φ.ofLp (idx₃ 1 1 1)‖ : ℂ)) :
      ∃ (η' : Fin 5 → ℝ) (θ' : ℝ), (∀ i, 0 ≤ η' i) ∧ -Real.pi < θ' ∧ θ' ≤ Real.pi ∧
        (θ' < 0 → ∀ i, 0 < η' i) ∧ LUEquiv φ (acinCanonical η' θ') :=
    ⟨η, 0, hη, hneg_pi, Real.pi_nonneg, fun h ↦ absurd h (lt_irrefl 0),
      luEquiv_diag_to_acinCanonical hrpos.le h000 h001 h010 h011 h0 h1 h2 c0 c1 c2 c3⟩
  have h100m : p100 * φ.ofLp (idx₃ 1 0 0) =
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (‖φ.ofLp (idx₃ 1 0 0)‖ : ℂ) := by
    simpa [p100] using invPhase_mul (φ.ofLp (idx₃ 1 0 0))
  by_cases z100 : φ.ofLp (idx₃ 1 0 0) = 0
  · exact hres hd0 hd1 hd2 (by simp [z100]) (by rw [hbd02, invPhase_mul])
      (by rw [hbd01, invPhase_mul]) (by rw [hbd012, invPhase_mul])
  · by_cases z101 : φ.ofLp (idx₃ 1 0 1) = 0
    · exact hres hp100 (norm_mul_star hp110 hp100) (norm_mul_star hp111 hp110) h100m
        (by simp [z101]) (by rw [mul_mul_star_eq hp100, invPhase_mul])
        (by rw [mul_mul_star_eq hp100, mul_mul_star_eq hp110, invPhase_mul])
    · by_cases z110 : φ.ofLp (idx₃ 1 1 0) = 0
      · have hb012 : p100 * (p111 * star p101) * (p101 * star p100) = p111 := by
          rw [mul_right_comm p100, mul_mul_star_eq hp100]; exact mul_mul_star_eq hp101
        exact hres hp100 (norm_mul_star hp111 hp101) (norm_mul_star hp101 hp100) h100m
          (by rw [mul_mul_star_eq hp100, invPhase_mul]) (by simp [z110])
          (by rw [hb012, invPhase_mul])
      · by_cases z111 : φ.ofLp (idx₃ 1 1 1) = 0
        · exact hres hp100 (norm_mul_star hp110 hp100) (norm_mul_star hp101 hp100) h100m
            (by rw [mul_mul_star_eq hp100, invPhase_mul])
            (by rw [mul_mul_star_eq hp100, invPhase_mul]) (by simp [z111])
        · let w := β₀d * φ.ofLp (idx₃ 1 0 0); let θ := w.arg
          have hw_eq : β₀d * φ.ofLp (idx₃ 1 0 0) =
              Complex.exp (Complex.I * (θ : ℂ)) * (‖φ.ofLp (idx₃ 1 0 0)‖ : ℂ) := by
            have hn : ‖w‖ = ‖φ.ofLp (idx₃ 1 0 0)‖ := by rw [norm_mul, hd0, one_mul]
            change w = _; rw [← hn, mul_comm Complex.I (θ : ℂ), mul_comm]
            exact (Complex.norm_mul_exp_arg_mul_I w).symm
          have hpos_all : ∀ i, 0 < η i := fun i ↦ by
            fin_cases i <;> [exact sq_pos_of_pos hrpos; exact sq_pos_of_pos (norm_pos_iff.mpr z100);
              exact sq_pos_of_pos (norm_pos_iff.mpr z101);
              exact sq_pos_of_pos (norm_pos_iff.mpr z110);
              exact sq_pos_of_pos (norm_pos_iff.mpr z111)]
          exact ⟨η, θ, hη, Complex.neg_pi_lt_arg w, Complex.arg_le_pi w, fun _ ↦ hpos_all,
            luEquiv_diag_to_acinCanonical hrpos.le h000 h001 h010 h011 hd0 hd1 hd2 hw_eq
              (by rw [hbd02, invPhase_mul]) (by rw [hbd01, invPhase_mul])
              (by rw [hbd012, invPhase_mul])⟩

private lemma unit_complex_pair {z : ℂ} {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r)
    (hrsq : r ^ 2 = ‖z‖ ^ 2 + y ^ 2) :
    ‖z / (r : ℂ)‖ ^ 2 + ‖(y : ℂ) / (r : ℂ)‖ ^ 2 = 1 := by
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hy,
    div_pow]
  rw [← add_div, ← hrsq, div_self (by positivity)]

private lemma exists_lu_acinCanonical_flip_neg_theta {η : Fin 5 → ℝ} (hη : ∀ i, 0 < η i)
    {θ : ℝ} (hθ0 : θ < 0) (hθpi : -Real.pi < θ) :
    ∃ (η' : Fin 5 → ℝ) (θ' : ℝ),
      (∀ i, 0 ≤ η' i) ∧ 0 ≤ θ' ∧ θ' ≤ Real.pi ∧
        LUEquiv (acinCanonical η θ) (acinCanonical η' θ') := by
  let a := Real.sqrt (η 0); let b := Real.sqrt (η 1); let c := Real.sqrt (η 2)
  let d := Real.sqrt (η 3); let e := Real.sqrt (η 4)
  have ha : 0 < a := Real.sqrt_pos.mpr (hη 0); have hb : 0 < b := Real.sqrt_pos.mpr (hη 1)
  have hc : 0 < c := Real.sqrt_pos.mpr (hη 2); have hd : 0 < d := Real.sqrt_pos.mpr (hη 3)
  have he : 0 < e := Real.sqrt_pos.mpr (hη 4); let z := Complex.exp (Complex.I * (θ : ℂ))
  let δ : ℂ := ((b * e : ℝ) : ℂ) * z - ((c * d : ℝ) : ℂ)
  let nsq : ℝ := ‖δ‖ ^ 2 + (a * e) ^ 2; let n := Real.sqrt nsq
  let r₁sq : ℝ := c ^ 2 + e ^ 2; let r₁ := Real.sqrt r₁sq
  let r₂sq : ℝ := d ^ 2 + e ^ 2; let r₂ := Real.sqrt r₂sq
  have hn : 0 < n := Real.sqrt_pos.mpr (by positivity)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have hu0 : ‖-δ / (n : ℂ)‖ ^ 2 + ‖(((a * e : ℝ) : ℂ) / (n : ℂ))‖ ^ 2 = 1 :=
    unit_complex_pair (mul_nonneg ha.le he.le) hn (by
      rw [norm_neg]; simpa [nsq] using Real.sq_sqrt (by positivity : 0 ≤ nsq))
  have ho1 : ‖(c : ℂ) / (r₁ : ℂ)‖ ^ 2 + ‖(e : ℂ) / (r₁ : ℂ)‖ ^ 2 = 1 := by
    simpa only [Complex.norm_real] using
      unit_complex_pair he.le hr₁ (by simpa [r₁sq] using Real.sq_sqrt (by positivity : 0 ≤ r₁sq))
  have ho2 : ‖(d : ℂ) / (r₂ : ℂ)‖ ^ 2 + ‖(e : ℂ) / (r₂ : ℂ)‖ ^ 2 = 1 := by
    simpa only [Complex.norm_real] using
      unit_complex_pair he.le hr₂ (by simpa [r₂sq] using Real.sq_sqrt (by positivity : 0 ≤ r₂sq))
  let D := diagUnitary 1 (-1) (by simp) (by simp)
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ :=
    ![D * rowsUnitary (-δ / (n : ℂ)) (((a * e : ℝ) : ℂ) / (n : ℂ)) hu0,
      D * rowsUnitary ((c : ℂ) / (r₁ : ℂ)) ((e : ℂ) / (r₁ : ℂ)) ho1,
      D * rowsUnitary ((d : ℂ) / (r₂ : ℂ)) ((e : ℂ) / (r₂ : ℂ)) ho2]
  let ψ' := localAction (fun k ↦ (U k : Matrix (Fin 2) (Fin 2) ℂ)) (acinCanonical η θ)
  have hden_ne : (n : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) ≠ 0 := by positivity
  have hnsq_c : ((n : ℂ) ^ 2) = δ * (starRingEnd ℂ) δ + ((a * e : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; dsimp only [nsq]; push_cast
    rw [ofReal_norm_sq_eq_mul_conj]
  have hr₁_c : ((r₁ : ℂ) ^ 2) = (c : ℂ) ^ 2 + (e : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; dsimp only [r₁sq]; push_cast; rfl
  have hr₂_c : ((r₂ : ℂ) ^ 2) = (d : ℂ) ^ 2 + (e : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; dsimp only [r₂sq]; push_cast; rfl
  have hmul_eq (lhs rhs : ℂ)
      (h : lhs * ((n : ℂ) * (r₁ : ℂ) * (r₂ : ℂ)) = rhs * ((n : ℂ) * (r₁ : ℂ) * (r₂ : ℂ))) :
      lhs = rhs := mul_right_cancel₀ hden_ne h
  have hU0 : (U 0 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![-δ / (n : ℂ),
      ((a * e : ℝ) : ℂ) / (n : ℂ)], ![star (((a * e : ℝ) : ℂ) / (n : ℂ)), -star (-δ / (n : ℂ))]] :=
    diag_neg_mul_rows _ _ hu0
  have hU1 : (U 1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(c : ℂ) / (r₁ : ℂ),
      (e : ℂ) / (r₁ : ℂ)], ![star ((e : ℂ) / (r₁ : ℂ)), -star ((c : ℂ) / (r₁ : ℂ))]] :=
    diag_neg_mul_rows _ _ ho1
  have hU2 : (U 2 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(d : ℂ) / (r₂ : ℂ),
      (e : ℂ) / (r₂ : ℂ)], ![star ((e : ℂ) / (r₂ : ℂ)), -star ((d : ℂ) / (r₂ : ℂ))]] :=
    diag_neg_mul_rows _ _ ho2
  have hentries :
      ψ'.ofLp (idx₃ 0 0 0) = ((a * r₁ * r₂ / n : ℝ) : ℂ) ∧
      ψ'.ofLp (idx₃ 0 0 1) = 0 ∧ ψ'.ofLp (idx₃ 0 1 0) = 0 ∧ ψ'.ofLp (idx₃ 0 1 1) = 0 ∧
      ψ'.ofLp (idx₃ 1 0 1) = ((c * n / (r₁ * r₂) : ℝ) : ℂ) ∧
      ψ'.ofLp (idx₃ 1 1 0) = ((d * n / (r₁ * r₂) : ℝ) : ℂ) ∧
      ψ'.ofLp (idx₃ 1 1 1) = ((e * n / (r₁ * r₂) : ℝ) : ℂ) ∧
      ψ'.ofLp (idx₃ 1 0 0) = (((n * r₁ * r₂ : ℝ) : ℂ)⁻¹) *
        (((a ^ 2 * c * d * e : ℝ) : ℂ) + star δ *
          (((b * c * d : ℝ) : ℂ) * z + ((e * (c ^ 2 + d ^ 2 + e ^ 2) : ℝ) : ℂ))) := by
    have hs0 : (Real.sqrt (η 0) : ℂ) = a := rfl; have hs1 : (Real.sqrt (η 1) : ℂ) = b := rfl
    have hs2 : (Real.sqrt (η 2) : ℂ) = c := rfl; have hs3 : (Real.sqrt (η 3) : ℂ) = d := rfl
    have hs4 : (Real.sqrt (η 4) : ℂ) = e := rfl
    refine ⟨hmul_eq _ _ ?_, ?_, ?_, ?_, hmul_eq _ _ ?_, hmul_eq _ _ ?_, hmul_eq _ _ ?_,
      hmul_eq _ _ ?_⟩ <;>
    · simp only [ψ', localAction_idx₃, Fin.sum_univ_two, acinCanonical_apply]; norm_num
      simp only [hU0, hU1, hU2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, map_neg, map_div₀, Complex.conj_ofReal, Complex.ofReal_mul, hs0, hs1,
        hs2, hs3, hs4]
      field_simp
      (try left); (try rw [hr₁_c, hr₂_c]); (try rw [hnsq_c])
      simp only [δ, z, map_sub, map_mul, Complex.conj_ofReal]; push_cast; ring
  have him : 0 < (ψ'.ofLp (idx₃ 1 0 0)).im := by
    rw [hentries.2.2.2.2.2.2.2]
    have hsin : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ0 hθpi
    have hz_eq : z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm], Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hstz_eq : star z = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [hz_eq]
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
    have hzmul : star z * z = 1 := by rw [mul_comm]; exact exp_mul_conj_exp θ
    have hnum_im : (((a ^ 2 * c * d * e : ℝ) : ℂ) + star δ *
        (((b * c * d : ℝ) : ℂ) * z + ((e * (c ^ 2 + d ^ 2 + e ^ 2) : ℝ) : ℂ))).im =
        -b * Real.sin θ * r₁sq * r₂sq := by
      have hsd : star δ = ((b * e : ℝ) : ℂ) * star z - ((c * d : ℝ) : ℂ) := by
        simp [δ, Complex.conj_ofReal]
      have hsub : ((a ^ 2 * c * d * e : ℝ) : ℂ) + star δ *
          (((b * c * d : ℝ) : ℂ) * z + ((e * (c ^ 2 + d ^ 2 + e ^ 2) : ℝ) : ℂ)) =
          ((a ^ 2 * c * d * e + b ^ 2 * c * d * e -
              c * d * e * (c ^ 2 + d ^ 2 + e ^ 2) : ℝ) : ℂ) +
            ((b * e ^ 2 * (c ^ 2 + d ^ 2 + e ^ 2) : ℝ) : ℂ) * star z -
            ((b * c ^ 2 * d ^ 2 : ℝ) : ℂ) * z := by
        rw [hsd]; push_cast
        linear_combination ((b : ℂ) ^ 2 * (c : ℂ) * (d : ℂ) * (e : ℂ)) * hzmul
      rw [hsub, hstz_eq, hz_eq]
      simp only [r₁sq, r₂sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, hnum_im, show -b * Real.sin θ * r₁sq * r₂sq =
        b * (-Real.sin θ) * r₁sq * r₂sq by ring]
    exact mul_pos (inv_pos.mpr (mul_pos (mul_pos hn hr₁) hr₂)) (mul_pos (mul_pos
      (mul_pos hb (neg_pos.mpr hsin)) (by positivity : 0 < r₁sq)) (by positivity : 0 < r₂sq))
  let w := ψ'.ofLp (idx₃ 1 0 0); let θ' := w.arg
  let η' : Fin 5 → ℝ := ![(a * r₁ * r₂ / n) ^ 2, ‖w‖ ^ 2,
    (c * n / (r₁ * r₂)) ^ 2, (d * n / (r₁ * r₂)) ^ 2, (e * n / (r₁ * r₂)) ^ 2]
  have heq : ψ' = acinCanonical η' θ' := acinCanonical_eq_of_entries
    (by rw [hentries.1]; simp [η', Real.sqrt_sq (by positivity : 0 ≤ a * r₁ * r₂ / n)])
    hentries.2.1 hentries.2.2.1 hentries.2.2.2.1
    (by rw [show (Real.sqrt (η' 1) : ℂ) = (‖w‖ : ℂ) by simp [η'], mul_comm Complex.I (θ' : ℂ),
        mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I w).symm)
    (by rw [hentries.2.2.2.2.1]; simp [η', Real.sqrt_sq (by positivity : 0 ≤ c * n / (r₁ * r₂))])
    (by rw [hentries.2.2.2.2.2.1]; simp [η', Real.sqrt_sq (by positivity : 0 ≤ d * n / (r₁ * r₂))])
    (by
      rw [hentries.2.2.2.2.2.2.1]; simp [η', Real.sqrt_sq (by positivity : 0 ≤ e * n / (r₁ * r₂))])
  exact ⟨η', θ', fin5_vec_nonneg (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _), Complex.arg_nonneg_iff.mpr him.le, Complex.arg_le_pi w,
    heq ▸ luEquiv_localAction U (acinCanonical η θ)⟩

/-- Every three-qubit state vector is locally unitarily equivalent to an Acín canonical vector
with nonnegative weights `η i ≥ 0` summing to `‖ψ‖ ^ 2` and phase `0 ≤ θ ≤ π`. -/
theorem exists_lu_acinCanonical (ψ : ThreeQubitVec) :
    ∃ (η : Fin 5 → ℝ) (θ : ℝ),
      (∀ i, 0 ≤ η i) ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
        ∑ i : Fin 5, η i = ‖ψ‖ ^ 2 ∧ LUEquiv ψ (acinCanonical η θ) := by
  obtain ⟨ψ₁, hlu1, hdet⟩ := exists_lu_slice0_det_zero ψ
  obtain ⟨ψ₂, r, hlu2, hr, h000, h001, h010, h011⟩ := exists_lu_upper_reduced hdet
  have hmain : ∃ (η : Fin 5 → ℝ) (θ : ℝ),
      (∀ i, 0 ≤ η i) ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧ LUEquiv ψ₂ (acinCanonical η θ) := by
    by_cases hr0 : r = 0
    · rw [hr0, Complex.ofReal_zero] at h000
      exact exists_lu_acinCanonical_of_slice0_zero h000 h001 h010 h011
    · obtain ⟨η, θ, hη, hθpi, hθle, hpos, hlu3⟩ :=
        exists_lu_acinCanonical_diag_phase (lt_of_le_of_ne hr (Ne.symm hr0)) h000 h001 h010 h011
      by_cases hθ0 : 0 ≤ θ
      · exact ⟨η, θ, hη, hθ0, hθle, hlu3⟩
      · have hθlt : θ < 0 := lt_of_not_ge hθ0
        obtain ⟨η', θ', hη', hθ0', hθle', hlu4⟩ :=
          exists_lu_acinCanonical_flip_neg_theta (hpos hθlt) hθlt hθpi
        exact ⟨η', θ', hη', hθ0', hθle', lUEquiv_equivalence.trans hlu3 hlu4⟩
  obtain ⟨η, θ, hη, hθ0, hθle, hlu3⟩ := hmain
  have hlu : LUEquiv ψ (acinCanonical η θ) :=
    lUEquiv_equivalence.trans (lUEquiv_equivalence.trans hlu1 hlu2) hlu3
  exact ⟨η, θ, hη, hθ0, hθle, by rw [← norm_sq_acinCanonical hη θ, lUEquiv_norm_eq hlu], hlu⟩

/-- Every normalized three-qubit state vector is locally unitarily equivalent to an Acín canonical
vector with `∑ i, η i = 1` and `0 ≤ θ ≤ π`. -/
theorem exists_lu_acinCanonical_of_isNormalizedState {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∃ (η : Fin 5 → ℝ) (θ : ℝ),
      (∀ i, 0 ≤ η i) ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
        ∑ i : Fin 5, η i = 1 ∧ LUEquiv ψ (acinCanonical η θ) := by
  obtain ⟨η, θ, hη, hθ0, hθle, hsum, hlu⟩ := exists_lu_acinCanonical ψ
  rw [(QuantumInformation.isNormalizedState_iff ψ).mp hψ, one_pow] at hsum
  exact ⟨η, θ, hη, hθ0, hθle, hsum, hlu⟩

end Papers.arxiv_2511_07617

end

end
