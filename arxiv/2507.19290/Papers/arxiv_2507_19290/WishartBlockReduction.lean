module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_19290.QueryModel

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Wishart Frobenius Second Moment, Orthogonal Contraction, and Grid Embeddings

Reusable technical building blocks for the two-sided Wishart lower bounds in Section 5 of
`arXiv:2507.19290v2`:

1. **Markov and Frobenius orthogonal projection lemmas**: `markov_real_le`,
   `frobenius_norm_sq_eq_sum_sq`, `frobenius_norm_sq_mul_orth_conj`, and
   `frobenius_sub_transpose_mul_le` (`‖W - Vᵀ * T * V‖_F ≤ ‖V * W * Vᵀ - T‖_F` whenever
   `Vᵀ * V = 1`).
2. **Wishart Frobenius second moment**: `integral_frobenius_norm_sq_wishart` proving
   `𝔼[‖G * Gᵀ‖_F^2] = 2 * z ^ 3 + z ^ 2` for `G ~ stdGaussianMatrix z z` and its Markov tail
   bound `prob_wishart_frobenius_gt_le`.
3. **Two-sided grid embedding & algorithm simulation**: `extractGridVec`, `padGridVec`,
   `embedGridMat`, `extractGridMat`, `embedGridAlg`, proving exact matvec simulation on arbitrary
   `(rEmb, cEmb : Fin z ↪ Fin n)` grids (`embedGridAlg_run`), measurability preservation, and
   Frobenius distance preservation/contraction.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_19290

section MarkovAndFrobenius

/-- Markov's inequality for a nonnegative integrable real random variable under a finite measure. -/
theorem markov_real_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P)
    (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 < C) :
    P.real {x | C ≤ f x} ≤ (∫ x, f x ∂P) / C := by
  let S : Set Ω := {x | C ≤ f x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf_meas
  have hconst_int : IntegrableOn (fun _ : Ω ↦ C) S P :=
    integrableOn_const (hs := measure_ne_top P S)
  have h1 : C * P.real S ≤ ∫ x in S, f x ∂P := by
    calc C * P.real S
        = ∫ _ in S, C ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, f x ∂P :=
          setIntegral_mono_on hconst_int hf_int.integrableOn hS fun _ hx ↦ hx
  have h2 : ∫ x in S, f x ∂P ≤ ∫ x, f x ∂P := by
    have hadd := MeasureTheory.integral_add_compl hS hf_int
    have hcomp_nn : 0 ≤ ∫ x in Sᶜ, f x ∂P := setIntegral_nonneg hS.compl fun x _ ↦ hf_nn x
    linarith
  exact (le_div_iff₀ hC).mpr (by linarith)

/-- The squared real Frobenius norm equals the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) =
      ∑ i : Fin a, ∑ j : Fin b, A i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

/-- Conjugating a matrix `M` by `V` with orthonormal columns (`Vᵀ * V = 1`) preserves the squared
Frobenius norm. -/
theorem frobenius_norm_sq_mul_orth_conj {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (M : Matrix (Fin r) (Fin r) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖V * M * Vᵀ‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  have hprod : (V * M * Vᵀ)ᵀ * (V * M * Vᵀ) = V * (Mᵀ * M) * Vᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- Orthogonal projection contraction in Frobenius norm: if `Vᵀ * V = 1`, then
`‖W - Vᵀ * T * V‖_F ≤ ‖V * W * Vᵀ - T‖_F`. -/
theorem frobenius_sub_transpose_mul_le {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (W : Matrix (Fin r) (Fin r) ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖W - Vᵀ * T * V‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖V * W * Vᵀ - T‖) := by
  open scoped Matrix.Norms.Frobenius in
  let P : Matrix (Fin n) (Fin n) ℝ := V * Vᵀ
  let D : Matrix (Fin n) (Fin n) ℝ := V * W * Vᵀ - T
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPP : P * P = P := by
    calc P * P = V * (Vᵀ * V) * Vᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hV, Matrix.mul_one]
  have hPDP : P * D * P = V * (W - Vᵀ * T * V) * Vᵀ := by
    have hleft : P * (V * W * Vᵀ) * P = V * W * Vᵀ := by
      calc (V * Vᵀ) * (V * W * Vᵀ) * (V * Vᵀ)
          = V * (Vᵀ * V) * W * (Vᵀ * V) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * W * Vᵀ := by rw [hV, Matrix.mul_one, Matrix.mul_one]
    calc P * (V * W * Vᵀ - T) * P
        = P * (V * W * Vᵀ) * P - P * T * P := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = V * W * Vᵀ - V * (Vᵀ * T * V) * Vᵀ := by
          rw [hleft]; simp only [P, Matrix.mul_assoc]
      _ = V * (W - Vᵀ * T * V) * Vᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
  let X : Matrix (Fin n) (Fin n) ℝ := P * D * P
  let Y : Matrix (Fin n) (Fin n) ℝ := D - P * D * P
  have hD_eq : D = X + Y := by simp [X, Y]
  have hinner : ⟪X, Y⟫ = 0 := by
    have hconj : (Xᴴ * Y).trace = (Xᵀ * Y).trace := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    change inner ℝ X Y = 0
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hconj]
    have hXT : Xᵀ = P * Dᵀ * P := by
      simp [X, Matrix.transpose_mul, hP_symm, Matrix.mul_assoc]
    rw [hXT]
    change (P * Dᵀ * P * (D - P * D * P)).trace = 0
    rw [Matrix.mul_sub, Matrix.trace_sub]
    have hcyc : (P * Dᵀ * P * (P * D * P)).trace = (P * Dᵀ * P * D).trace := by
      calc (P * Dᵀ * P * (P * D * P)).trace
          = (P * Dᵀ * (P * P) * D * P).trace := by simp only [Matrix.mul_assoc]
        _ = (P * Dᵀ * P * D * P).trace := by rw [hPP]
        _ = (P * (P * Dᵀ * P * D)).trace := Matrix.trace_mul_comm _ P
        _ = ((P * P) * Dᵀ * P * D).trace := by simp only [Matrix.mul_assoc]
        _ = (P * Dᵀ * P * D).trace := by rw [hPP]
    rw [hcyc, sub_self]
  have hsq : ‖X‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [hD_eq]
    have hinner_yx : ⟪Y, X⟫ = 0 := by rw [real_inner_comm, hinner]
    have hpyth : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        hinner, hinner_yx, add_zero, zero_add,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [hpyth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hX_norm : ‖X‖ ^ 2 = ‖W - Vᵀ * T * V‖ ^ 2 := by
    rw [show X = V * (W - Vᵀ * T * V) * Vᵀ from hPDP]
    exact frobenius_norm_sq_mul_orth_conj hV _
  rw [hX_norm] at hsq
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end MarkovAndFrobenius

section WishartSecondMoment

private lemma integral_pow_le_four_gaussianReal :
    (∫ t : ℝ, t ^ 0 ∂gaussianReal 0 1 = 1) ∧
    (∫ t : ℝ, t ^ 1 ∂gaussianReal 0 1 = 0) ∧
    (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1) ∧
    (∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0) ∧
    (∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3) := by
  have h0 : ∫ t : ℝ, t ^ 0 ∂gaussianReal 0 1 = 1 := by simp
  have h1 : ∫ t : ℝ, t ^ 1 ∂gaussianReal 0 1 = 0 := by
    simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero, Nat.mul_zero, zero_add] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 0
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have h3 : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma integrable_pow_le_four_gaussianReal (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h2 : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
    simpa [sq] using h4.fun_mul h4
  rcases k with _ | _ | _ | _ | _ | _
  · exact integrable_const (1 : ℝ)
  · exact ((h4.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).integrable le_rfl).congr
      (ae_of_all _ fun t ↦ (pow_one t).symm)
  · exact h2.integrable (by norm_num)
  · refine (h2.integrable_mul (h4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).congr
      (ae_of_all _ fun t ↦ ?_)
    change t ^ 2 * t = t ^ 3; ring
  · refine (h2.integrable_mul h2).congr (ae_of_all _ fun t ↦ ?_)
    change t ^ 2 * t ^ 2 = t ^ 4; ring
  · omega

private lemma integral_quad_pi_gaussianReal {z : ℕ} (i j a b : Fin z) :
    let μ := Measure.pi fun _ : Fin z × Fin z ↦ gaussianReal (0 : ℝ) 1
    Integrable (fun M : Fin z × Fin z → ℝ ↦
        M (i, a) * M (j, a) * (M (i, b) * M (j, b))) μ ∧
      ∫ M : Fin z × Fin z → ℝ, M (i, a) * M (j, a) * (M (i, b) * M (j, b)) ∂μ =
        if i = j then (if a = b then (3 : ℝ) else 1) else (if a = b then 1 else 0) := by
  intro μ
  let deg : Fin z × Fin z → ℕ := fun p ↦
    (if p = (i, a) then 1 else 0) + (if p = (j, a) then 1 else 0) +
      (if p = (i, b) then 1 else 0) + (if p = (j, b) then 1 else 0)
  let f : Fin z × Fin z → ℝ → ℝ := fun p t ↦ t ^ deg p
  have hdeg_le (p : Fin z × Fin z) : deg p ≤ 4 := by
    dsimp [deg]; split_ifs <;> omega
  have hfac (M : Fin z × Fin z → ℝ) :
      M (i, a) * M (j, a) * (M (i, b) * M (j, b)) = ∏ p : Fin z × Fin z, f p (M p) := by
    have hsingle (q p : Fin z × Fin z) :
        M p ^ (if p = q then 1 else 0) = if q = p then M q else 1 := by
      by_cases h : q = p
      · subst h; simp
      · simp [h, ne_comm.mp h]
    have hpow_eq (p : Fin z × Fin z) : f p (M p) =
        ((if (i, a) = p then M (i, a) else 1) * (if (j, a) = p then M (j, a) else 1)) *
          ((if (i, b) = p then M (i, b) else 1) * (if (j, b) = p then M (j, b) else 1)) := by
      dsimp [f, deg]
      rw [pow_add, pow_add, pow_add, hsingle (i, a) p, hsingle (j, a) p,
        hsingle (i, b) p, hsingle (j, b) p]
      ring
    simp_rw [hpow_eq, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  have hint_f (p : Fin z × Fin z) : Integrable (f p) (gaussianReal 0 1) :=
    integrable_pow_le_four_gaussianReal (deg p) (hdeg_le p)
  have hint : Integrable (fun M : Fin z × Fin z → ℝ ↦
      M (i, a) * M (j, a) * (M (i, b) * M (j, b))) μ :=
    (Integrable.fintype_prod hint_f).congr (ae_of_all _ fun M ↦ (hfac M).symm)
  refine ⟨hint, ?_⟩
  simp_rw [hfac]
  rw [MeasureTheory.integral_fintype_prod_eq_prod f]
  obtain ⟨h0, h1, h2, _, h4⟩ := integral_pow_le_four_gaussianReal
  by_cases hij : i = j <;> by_cases hab : a = b
  · subst hij; subst hab
    simp only [↓reduceIte]
    have hdeg_eq (p : Fin z × Fin z) : deg p = if p = (i, a) then 4 else 0 := by
      dsimp [deg]; split_ifs <;> ring
    have hterm (p : Fin z × Fin z) :
        ∫ t, f p t ∂gaussianReal 0 1 = if p = (i, a) then (3 : ℝ) else 1 := by
      dsimp [f]; rw [hdeg_eq p]; split_ifs <;> [exact h4; exact h0]
    simp_rw [hterm]; simp
  · subst hij
    simp only [↓reduceIte, hab]
    have hne : (i, a) ≠ (i, b) := fun h ↦ hab (Prod.ext_iff.mp h).2
    have hdeg_eq (p : Fin z × Fin z) :
        deg p = (if p = (i, a) then 2 else 0) + (if p = (i, b) then 2 else 0) := by
      dsimp [deg]; split_ifs <;> ring
    have hterm (p : Fin z × Fin z) : ∫ t, f p t ∂gaussianReal 0 1 = 1 := by
      dsimp [f]; rw [hdeg_eq p]
      by_cases hpa : p = (i, a)
      · subst hpa; simp [hne, h2]
      · by_cases hpb : p = (i, b)
        · subst hpb; simp [hpa, h2]
        · simp [hpa, hpb]
    simp_rw [hterm]; simp
  · subst hab
    simp only [hij, ↓reduceIte]
    have hne : (i, a) ≠ (j, a) := fun h ↦ hij (Prod.ext_iff.mp h).1
    have hdeg_eq (p : Fin z × Fin z) :
        deg p = (if p = (i, a) then 2 else 0) + (if p = (j, a) then 2 else 0) := by
      dsimp [deg]; split_ifs <;> ring
    have hterm (p : Fin z × Fin z) : ∫ t, f p t ∂gaussianReal 0 1 = 1 := by
      dsimp [f]; rw [hdeg_eq p]
      by_cases hpa : p = (i, a)
      · subst hpa; simp [hne, h2]
      · by_cases hpj : p = (j, a)
        · subst hpj; simp [hpa, h2]
        · simp [hpa, hpj]
    simp_rw [hterm]; simp
  · simp only [hij, hab, ↓reduceIte]
    have hdeg_ia : deg (i, a) = 1 := by
      have h12 : (i, a) ≠ (j, a) := fun h ↦ hij (Prod.ext_iff.mp h).1
      have h13 : (i, a) ≠ (i, b) := fun h ↦ hab (Prod.ext_iff.mp h).2
      have h14 : (i, a) ≠ (j, b) := fun h ↦ hij (Prod.ext_iff.mp h).1
      simp [deg, h12, h13, h14]
    have hzero : ∫ t, f (i, a) t ∂gaussianReal 0 1 = 0 := by
      dsimp [f]; rw [hdeg_ia]; exact h1
    exact Finset.prod_eq_zero (Finset.mem_univ (i, a)) hzero

/-- Exact Wishart Frobenius second moment: for `G ~ stdGaussianMatrix z z`,
`‖G * Gᵀ‖_F ^ 2` is integrable and `𝔼[‖G * Gᵀ‖_F ^ 2] = 2 * z ^ 3 + z ^ 2`. -/
theorem integral_frobenius_norm_sq_wishart (z : ℕ) :
    Integrable
        (fun G : Matrix (Fin z) (Fin z) ℝ ↦
          open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖ ^ 2)
        (TauCeti.Probability.stdGaussianMatrix z z) ∧
      ∫ G : Matrix (Fin z) (Fin z) ℝ,
          (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖ ^ 2)
          ∂(TauCeti.Probability.stdGaussianMatrix z z) =
        2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2 := by
  let μ_mat := Measure.pi fun _ : Fin z × Fin z ↦ gaussianReal (0 : ℝ) 1
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix z z
  let e_equiv : Matrix (Fin z) (Fin z) ℝ ≃ᵐ (Fin z × Fin z → ℝ) :=
    ⟨⟨fun G p ↦ G p.1 p.2, fun M ↦ Matrix.of fun i j ↦ M (i, j), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      hmp.measurable, by rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply _⟩
  let Q_pi : (Fin z × Fin z → ℝ) → ℝ := fun M ↦
    ∑ i : Fin z, ∑ j : Fin z, ∑ a : Fin z, ∑ b : Fin z,
      M (i, a) * M (j, a) * (M (i, b) * M (j, b))
  have hQ_eq (G : Matrix (Fin z) (Fin z) ℝ) :
      (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖ ^ 2) = Q_pi (e_equiv G) := by
    rw [frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, e_equiv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; rfl
  have hint_G : Integrable (fun G : Matrix (Fin z) (Fin z) ℝ ↦
      open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix z z) := by
    have hint_Q : Integrable Q_pi μ_mat :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ (integral_quad_pi_gaussianReal i j a b).1
    exact ((hmp.integrable_comp_emb e_equiv.measurableEmbedding).mpr hint_Q).congr
      (ae_of_all _ fun G ↦ (hQ_eq G).symm)
  refine ⟨hint_G, ?_⟩
  have he_int : ∫ G, Q_pi (e_equiv G) ∂(TauCeti.Probability.stdGaussianMatrix z z) =
      ∫ M, Q_pi M ∂μ_mat := hmp.integral_comp' (g := Q_pi)
  have hQ_int : ∫ G, (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖ ^ 2)
      ∂(TauCeti.Probability.stdGaussianMatrix z z) = ∫ M, Q_pi M ∂μ_mat := by
    rw [← he_int]; exact integral_congr_ae (ae_of_all _ hQ_eq)
  rw [hQ_int]
  dsimp only [Q_pi]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (integral_quad_pi_gaussianReal i j a b).1]
  have hsum_ij (i j : Fin z) :
      ∫ M, (∑ a : Fin z, ∑ b : Fin z, M (i, a) * M (j, a) * (M (i, b) * M (j, b))) ∂μ_mat =
        if i = j then (z : ℝ) ^ 2 + 2 * (z : ℝ) else (z : ℝ) := by
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (integral_quad_pi_gaussianReal i j a b).1]
    have hinner_a (a : Fin z) :
        ∫ M, (∑ b : Fin z, M (i, a) * M (j, a) * (M (i, b) * M (j, b))) ∂μ_mat =
          ∑ b : Fin z, if i = j then (if a = b then (3 : ℝ) else 1)
            else (if a = b then 1 else 0) := by
      rw [integral_finsetSum Finset.univ fun b _ ↦ (integral_quad_pi_gaussianReal i j a b).1]
      exact Finset.sum_congr rfl fun b _ ↦ (integral_quad_pi_gaussianReal i j a b).2
    rw [Finset.sum_congr rfl fun a _ ↦ hinner_a a]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have hrow (a : Fin z) : ∑ b : Fin z, (if a = b then (3 : ℝ) else 1) = (z : ℝ) + 2 := by
        have hrw (b : Fin z) :
            (if a = b then (3 : ℝ) else 1) = (1 : ℝ) + if b = a then 2 else 0 := by
          by_cases h : a = b <;> [ (subst h; simp; norm_num); simp [h, ne_comm.mp h] ]
        simp_rw [hrw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · simp only [hij, ↓reduceIte]
      have hrow (a : Fin z) : ∑ b : Fin z, (if a = b then (1 : ℝ) else 0) = 1 := by simp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_i (i : Fin z) :
      ∫ M, (∑ j : Fin z, ∑ a : Fin z, ∑ b : Fin z,
          M (i, a) * M (j, a) * (M (i, b) * M (j, b))) ∂μ_mat =
        2 * (z : ℝ) ^ 2 + (z : ℝ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (integral_quad_pi_gaussianReal i j a b).1,
      Finset.sum_congr rfl fun j _ ↦ hsum_ij i j]
    have hrw (j : Fin z) :
        (if i = j then (z : ℝ) ^ 2 + 2 * (z : ℝ) else (z : ℝ)) =
          (z : ℝ) + if j = i then (z : ℝ) ^ 2 + (z : ℝ) else 0 := by
      by_cases h : i = j <;> [ (subst h; simp; ring); simp [h, ne_comm.mp h] ]
    simp_rw [hrw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hsum_i i]
  simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Markov tail bound on the Wishart Frobenius norm: for `0 < z` and
`R = √(25 * (2 * z ^ 3 + z ^ 2))`, `Pr[‖G * Gᵀ‖_F > R] ≤ 1 / 25`. -/
theorem prob_wishart_frobenius_gt_le {z : ℕ} (hz : 0 < z) :
    let R : ℝ := Real.sqrt (25 * (2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2))
    (TauCeti.Probability.stdGaussianMatrix z z).real
        {G : Matrix (Fin z) (Fin z) ℝ |
          R < (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ‖)} ≤ 1 / 25 := by
  intro R
  open scoped Matrix.Norms.Frobenius in
  have hmom := integral_frobenius_norm_sq_wishart z
  have hE_pos : 0 < 2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2 := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 25 * (2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2) := Real.sq_sqrt (by positivity)
  let sumSq : Matrix (Fin z) (Fin z) ℝ → ℝ :=
    fun G ↦ ∑ i : Fin z, ∑ j : Fin z, (G * Gᵀ) i j ^ 2
  have hsum_eq (G : Matrix (Fin z) (Fin z) ℝ) : ‖G * Gᵀ‖ ^ 2 = sumSq G :=
    frobenius_norm_sq_eq_sum_sq _
  have hsub : {G : Matrix (Fin z) (Fin z) ℝ | R < ‖G * Gᵀ‖} ⊆
      {G : Matrix (Fin z) (Fin z) ℝ | R ^ 2 ≤ sumSq G} := by
    intro G hG
    have hlt : R < ‖G * Gᵀ‖ := hG
    change R ^ 2 ≤ sumSq G
    rw [← hsum_eq G]
    exact (sq_le_sq₀ hR_pos.le (norm_nonneg _)).mpr hlt.le
  have hmeas_sq : Measurable sumSq := by
    have hA : Measurable (fun G : Matrix (Fin z) (Fin z) ℝ ↦ G * Gᵀ) :=
      TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk (by
        rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply))
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hA).pow_const 2
  have hint_sq : Integrable sumSq (TauCeti.Probability.stdGaussianMatrix z z) :=
    hmom.1.congr (ae_of_all _ hsum_eq)
  have he_sq : ∫ G, sumSq G ∂(TauCeti.Probability.stdGaussianMatrix z z) =
      2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2 :=
    (integral_congr_ae (ae_of_all _ fun G ↦ (hsum_eq G).symm)).trans hmom.2
  have hmono := measureReal_mono (μ := TauCeti.Probability.stdGaussianMatrix z z) hsub
    (measure_ne_top _ _)
  have hmk := markov_real_le hmeas_sq hint_sq
    (fun G ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    (sq_pos_of_pos hR_pos)
  refine hmono.trans (hmk.trans_eq ?_)
  rw [he_sq, hR_sq]
  have hne : 2 * (z : ℝ) ^ 3 + (z : ℝ) ^ 2 ≠ 0 := hE_pos.ne'
  field_simp [hne]

end WishartSecondMoment

section GridEmbedding

/-- Extract the coordinates at an embedding `emb : Fin z ↪ Fin n`. -/
def extractGridVec {z n : ℕ} (emb : Fin z ↪ Fin n) (x : Fin n → ℝ) : Fin z → ℝ :=
  fun a ↦ x (emb a)

/-- Pad a `z`-vector to `ℝ^n` along `emb : Fin z ↪ Fin n`, placing `0` outside `range emb`. -/
def padGridVec {z n : ℕ} (emb : Fin z ↪ Fin n) (v : Fin z → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ a : Fin z, if emb a = i then v a else 0

/-- Embed a `z × z` matrix into `n × n` at `(rEmb a, cEmb b)` with zeros elsewhere. -/
def embedGridMat {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (W : Matrix (Fin z) (Fin z) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ a : Fin z, ∑ b : Fin z, if rEmb a = i ∧ cEmb b = j then W a b else 0

/-- Extract the `z × z` submatrix at positions `(rEmb a, cEmb b)`. -/
def extractGridMat {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin z) (Fin z) ℝ :=
  Matrix.of fun a b ↦ B (rEmb a) (cEmb b)

@[simp] theorem extractGridMat_apply {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin z) :
    extractGridMat rEmb cEmb B a b = B (rEmb a) (cEmb b) := by rfl

@[simp] theorem embedGridMat_apply_emb {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (W : Matrix (Fin z) (Fin z) ℝ) (a b : Fin z) :
    embedGridMat rEmb cEmb W (rEmb a) (cEmb b) = W a b := by
  simp only [embedGridMat, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [cEmb.injective.ne hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    simp [rEmb.injective.ne ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem embedGridMat_apply_eq_zero {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (W : Matrix (Fin z) (Fin z) ℝ) {i j : Fin n}
    (hnot : (∀ a : Fin z, rEmb a ≠ i) ∨ (∀ b : Fin z, cEmb b ≠ j)) :
    embedGridMat rEmb cEmb W i j = 0 := by
  simp only [embedGridMat, Matrix.of_apply]
  rcases hnot with hi | hj
  · exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hi a]
  · exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hj b]

/-- Left/right matvec action on `embedGridMat rEmb cEmb W` reduces to a matvec on `W`. -/
theorem matvecSide_embedGridMat_mulVec {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (side : Bool) (W : Matrix (Fin z) (Fin z) ℝ) (x : Fin n → ℝ) :
    matvecSide side (embedGridMat rEmb cEmb W) *ᵥ x =
      padGridVec (if side then cEmb else rEmb)
        (matvecSide side W *ᵥ extractGridVec (if side then rEmb else cEmb) x) := by
  ext idx
  cases side
  · simp only [matvecSide_false, Bool.false_eq_true, ↓reduceIte, padGridVec, extractGridVec,
      Matrix.mulVec, dotProduct, embedGridMat, Matrix.of_apply]
    trans ∑ j : Fin n, ∑ a : Fin z, ∑ b : Fin z,
        (if rEmb a = idx ∧ cEmb b = j then W a b * x j else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : rEmb a = idx
      · simp only [ha, ↓reduceIte, true_and]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (cEmb b)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hm; exact absurd (Finset.mem_univ (cEmb b)) hm
      · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
  · simp only [matvecSide_true, ↓reduceIte, padGridVec, extractGridVec,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, embedGridMat, Matrix.of_apply]
    trans ∑ i : Fin n, ∑ a : Fin z, ∑ b : Fin z,
        (if rEmb a = i ∧ cEmb b = idx then W a b * x i else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      have hswap : (∑ a : Fin z, ∑ i : Fin n, ∑ b : Fin z,
            if rEmb a = i ∧ cEmb b = idx then W a b * x i else 0) =
          ∑ b : Fin z, ∑ a : Fin z, ∑ i : Fin n,
            if rEmb a = i ∧ cEmb b = idx then W a b * x i else 0 := by
        calc (∑ a : Fin z, ∑ i : Fin n, ∑ b : Fin z,
              if rEmb a = i ∧ cEmb b = idx then W a b * x i else 0)
            = ∑ a : Fin z, ∑ b : Fin z, ∑ i : Fin n,
                if rEmb a = i ∧ cEmb b = idx then W a b * x i else 0 :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ b : Fin z, ∑ a : Fin z, ∑ i : Fin n,
                if rEmb a = i ∧ cEmb b = idx then W a b * x i else 0 := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : cEmb b = idx
      · simp only [hb, ↓reduceIte, and_true]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (rEmb a)]
        · simp
        · intro i _ hi
          have hne : rEmb a ≠ i := fun h ↦ hi h.symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ (rEmb a)) hm
      · simp only [hb, and_false, ↓reduceIte, Finset.sum_const_zero]

/-- Frobenius distance on the embedded subgrid bounds `‖W - extractGridMat rEmb cEmb B‖_F`. -/
theorem frobenius_extractGridMat_sub_le {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (W : Matrix (Fin z) (Fin z) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖W - extractGridMat rEmb cEmb B‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖embedGridMat rEmb cEmb W - B‖) := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖W - extractGridMat rEmb cEmb B‖ ^ 2 ≤ ‖embedGridMat rEmb cEmb W - B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    simp_rw [Matrix.sub_apply]
    have hmap : ∑ a : Fin z, ∑ b : Fin z, (W a b - extractGridMat rEmb cEmb B a b) ^ 2 =
        ∑ p : Fin z × Fin z,
          (embedGridMat rEmb cEmb W (rEmb p.1) (cEmb p.2) - B (rEmb p.1) (cEmb p.2)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [extractGridMat]
    rw [hmap, ← Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦
      (embedGridMat rEmb cEmb W p.1 p.2 - B p.1 p.2) ^ 2)]
    let e : Fin z × Fin z ↪ Fin n × Fin n :=
      ⟨fun p ↦ (rEmb p.1, cEmb p.2), fun p q h ↦
        Prod.ext (rEmb.injective (Prod.ext_iff.mp h).1) (cEmb.injective (Prod.ext_iff.mp h).2)⟩
    calc ∑ p : Fin z × Fin z,
          (embedGridMat rEmb cEmb W (e p).1 (e p).2 - B (e p).1 (e p).2) ^ 2
        = ∑ q ∈ Finset.univ.map e,
            (embedGridMat rEmb cEmb W q.1 q.2 - B q.1 q.2) ^ 2 := by
          rw [Finset.sum_map]
      _ ≤ ∑ q : Fin n × Fin n,
            (embedGridMat rEmb cEmb W q.1 q.2 - B q.1 q.2) ^ 2 := by
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- `embedGridMat` is an isometric linear embedding in Frobenius norm. -/
theorem frobenius_embedGridMat_sub {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n)
    (W₁ W₂ : Matrix (Fin z) (Fin z) ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖embedGridMat rEmb cEmb W₁ - embedGridMat rEmb cEmb W₂‖) =
      (open scoped Matrix.Norms.Frobenius in ‖W₁ - W₂‖) := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : ‖W₁ - W₂‖ ≤ ‖embedGridMat rEmb cEmb W₁ - embedGridMat rEmb cEmb W₂‖ := by
    have hle := frobenius_extractGridMat_sub_le rEmb cEmb W₁ (embedGridMat rEmb cEmb W₂)
    have hext : extractGridMat rEmb cEmb (embedGridMat rEmb cEmb W₂) = W₂ := by
      ext a b; simp
    rwa [hext] at hle
  have h2 : ‖embedGridMat rEmb cEmb W₁ - embedGridMat rEmb cEmb W₂‖ ≤ ‖W₁ - W₂‖ := by
    have hsq : ‖embedGridMat rEmb cEmb W₁ - embedGridMat rEmb cEmb W₂‖ ^ 2 ≤ ‖W₁ - W₂‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
      simp_rw [Matrix.sub_apply]
      let f : Fin n × Fin n → ℝ := fun q ↦
        (embedGridMat rEmb cEmb W₁ q.1 q.2 - embedGridMat rEmb cEmb W₂ q.1 q.2) ^ 2
      let e : Fin z × Fin z ↪ Fin n × Fin n :=
        ⟨fun p ↦ (rEmb p.1, cEmb p.2), fun p q h ↦
          Prod.ext (rEmb.injective (Prod.ext_iff.mp h).1) (cEmb.injective (Prod.ext_iff.mp h).2)⟩
      rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type
        (f := fun p : Fin z × Fin z ↦ (W₁ p.1 p.2 - W₂ p.1 p.2) ^ 2)]
      have hzero : ∑ q ∈ (Finset.univ \ Finset.univ.map e), f q = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hnot : q ∉ Finset.univ.map e := (Finset.mem_sdiff.mp hq).2
        have hdisj : (∀ a : Fin z, rEmb a ≠ q.1) ∨ (∀ b : Fin z, cEmb b ≠ q.2) := by
          by_contra hcon
          push Not at hcon
          obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
          exact hnot (Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, Prod.ext ha hb⟩)
        simp [f, embedGridMat_apply_eq_zero rEmb cEmb _ hdisj]
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e)), hzero, zero_add,
        Finset.sum_map]
      refine le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      change (embedGridMat rEmb cEmb W₁ (rEmb p.1) (cEmb p.2) -
        embedGridMat rEmb cEmb W₂ (rEmb p.1) (cEmb p.2)) ^ 2 = (W₁ p.1 p.2 - W₂ p.1 p.2) ^ 2
      rw [embedGridMat_apply_emb, embedGridMat_apply_emb]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  exact le_antisymm h2 h1

theorem measurable_embedGridMat {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n) :
    Measurable (embedGridMat rEmb cEmb) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [embedGridMat, Matrix.of_apply]
  refine Finset.measurable_sum Finset.univ fun a _ ↦
    Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  by_cases hij : rEmb a = i ∧ cEmb b = j
  · simp only [hij, and_self, ↓reduceIte]
    exact Matrix.measurable_apply
  · simp only [hij, ↓reduceIte]
    exact measurable_const

private lemma measurable_extractGridVec {z n : ℕ} (emb : Fin z ↪ Fin n) :
    Measurable (extractGridVec emb) :=
  measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (emb a)

private lemma measurable_padGridVec {z n : ℕ} (emb : Fin z ↪ Fin n) :
    Measurable (padGridVec emb) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [padGridVec]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  by_cases ha : emb a = i
  · simp only [ha, ↓reduceIte]; exact measurable_pi_apply a
  · simp only [ha, ↓reduceIte]; exact measurable_const

/-- Reconstruct `n`-dimensional padded transcripts from `z`-dimensional subgrid transcripts. -/
def gridPadPrefix {z n m : ℕ} {Ω Out : Type*} (rEmb cEmb : Fin z ↪ Fin n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) :
    (k : ℕ) → k ≤ m → (Fin k → Fin z → ℝ) → (Fin k → Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | k + 1, hk, ans =>
    let prevN := gridPadPrefix rEmb cEmb alg ω k (Nat.le_of_succ_le hk) fun j ↦ ans j.castSucc
    let side := (alg.step ⟨k, hk⟩ ω prevN).1
    let outEmb := if side then cEmb else rEmb
    @Fin.snoc k (fun _ ↦ Fin n → ℝ) prevN (padGridVec outEmb (ans (Fin.last k)))

private lemma measurable_gridPadPrefix {z n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out]
    (rEmb cEmb : Fin z ↪ Fin n) {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable) :
    ∀ (k : ℕ) (hk : k ≤ m),
      Measurable (fun p : Ω × (Fin k → Fin z → ℝ) ↦ gridPadPrefix rEmb cEmb alg p.1 k hk p.2)
  | 0, _ => measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    let hk' : k ≤ m := Nat.le_of_succ_le hk
    have hprev_in : Measurable (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
        (p.1, fun j : Fin k ↦ p.2 j.castSucc)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply j.castSucc).comp measurable_snd)
    have hprev := (measurable_gridPadPrefix rEmb cEmb halg k hk').comp hprev_in
    have hside : Measurable (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
        (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
          (fun j ↦ p.2 j.castSucc))).1) :=
      measurable_fst.comp ((halg.step_measurable ⟨k, hk⟩).comp (measurable_fst.prodMk hprev))
    have hlast : Measurable (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
        p.2 (Fin.last k)) := (measurable_pi_apply (Fin.last k)).comp measurable_snd
    have hset : MeasurableSet {p : Ω × (Fin (k + 1) → Fin z → ℝ) |
        (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
          (fun j ↦ p.2 j.castSucc))).1 = true} :=
      (measurableSet_singleton true).preimage hside
    have hif : (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
        padGridVec (if (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
          (fun j ↦ p.2 j.castSucc))).1 then cEmb else rEmb) (p.2 (Fin.last k))) =
        fun p ↦ if (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
          (fun j ↦ p.2 j.castSucc))).1 = true then
          padGridVec cEmb (p.2 (Fin.last k)) else padGridVec rEmb (p.2 (Fin.last k)) := by
      funext p
      by_cases h : (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
        (fun j ↦ p.2 j.castSucc))).1 = true <;> simp [h]
    have hvec : Measurable (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
        padGridVec (if (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
          (fun j ↦ p.2 j.castSucc))).1 then cEmb else rEmb) (p.2 (Fin.last k))) := by
      rw [hif]
      exact Measurable.ite hset
        ((measurable_padGridVec cEmb).comp hlast)
        ((measurable_padGridVec rEmb).comp hlast)
    refine measurable_pi_iff.mpr fun j ↦ ?_
    cases j using Fin.lastCases with
    | last =>
      have hlast_eq : (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
          gridPadPrefix rEmb cEmb alg p.1 (k + 1) hk p.2 (Fin.last k)) =
          fun p ↦ padGridVec (if (alg.step ⟨k, hk⟩ p.1 (gridPadPrefix rEmb cEmb alg p.1 k hk'
            (fun j ↦ p.2 j.castSucc))).1 then cEmb else rEmb) (p.2 (Fin.last k)) :=
        funext fun p ↦ by simp [gridPadPrefix, Fin.snoc_last]
      rw [hlast_eq]
      exact hvec
    | cast j' =>
      have hcast_eq : (fun p : Ω × (Fin (k + 1) → Fin z → ℝ) ↦
          gridPadPrefix rEmb cEmb alg p.1 (k + 1) hk p.2 j'.castSucc) =
          fun p ↦ gridPadPrefix rEmb cEmb alg p.1 k hk' (fun j ↦ p.2 j.castSucc) j' :=
        funext fun p ↦ by simp [gridPadPrefix, Fin.snoc_castSucc]
      rw [hcast_eq]
      exact (measurable_pi_apply j').comp hprev

/-- Pull back an `n × n` adaptive matvec algorithm along `(rEmb, cEmb : Fin z ↪ Fin n)` to an
adaptive matvec algorithm on `z × z` matrices. -/
def embedGridAlg {z n m : ℕ} {Ω Out : Type*} (rEmb cEmb : Fin z ↪ Fin n)
    (alg : AdaptiveMatvecAlg n m Ω Out) : AdaptiveMatvecAlg z m Ω Out where
  step k ω ansZ :=
    let prevN := gridPadPrefix rEmb cEmb alg ω k.1 k.isLt.le ansZ
    let q := alg.step k ω prevN
    let inEmb := if q.1 then rEmb else cEmb
    (q.1, extractGridVec inEmb q.2)
  output ω ansZ :=
    alg.output ω (gridPadPrefix rEmb cEmb alg ω m le_rfl ansZ)

private lemma embedGridAlg_step {z n m : ℕ} {Ω Out : Type*} (rEmb cEmb : Fin z ↪ Fin n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (k : Fin m) (ω : Ω) (ansZ : Fin k.1 → Fin z → ℝ) :
    (embedGridAlg rEmb cEmb alg).step k ω ansZ =
      let prevN := gridPadPrefix rEmb cEmb alg ω k.1 k.isLt.le ansZ
      let q := alg.step k ω prevN
      (q.1, extractGridVec (if q.1 then rEmb else cEmb) q.2) := by rfl

private lemma embedGridAlg_output {z n m : ℕ} {Ω Out : Type*} (rEmb cEmb : Fin z ↪ Fin n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (ansZ : Fin m → Fin z → ℝ) :
    (embedGridAlg rEmb cEmb alg).output ω ansZ =
      alg.output ω (gridPadPrefix rEmb cEmb alg ω m le_rfl ansZ) := by rfl

/-- Pulling back a measurable algorithm along `(rEmb, cEmb)` preserves measurability. -/
theorem isMeasurable_embedGridAlg {z n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out]
    (rEmb cEmb : Fin z ↪ Fin n) {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable) :
    (embedGridAlg rEmb cEmb alg).IsMeasurable where
  step_measurable k := by
    have hprev := measurable_gridPadPrefix rEmb cEmb halg k.1 k.isLt.le
    have hq := (halg.step_measurable k).comp (measurable_fst.prodMk hprev)
    have hset : MeasurableSet {p : Ω × (Fin k.1 → Fin z → ℝ) |
        (alg.step k p.1 (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).1 = true} :=
      (measurableSet_singleton true).preimage (measurable_fst.comp hq)
    have hif : (fun p : Ω × (Fin k.1 → Fin z → ℝ) ↦
        extractGridVec (if (alg.step k p.1
          (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).1 then rEmb else cEmb)
          (alg.step k p.1 (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).2) =
        fun p ↦ if (alg.step k p.1
          (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).1 = true then
          extractGridVec rEmb (alg.step k p.1
            (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).2
        else extractGridVec cEmb (alg.step k p.1
            (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).2 := by
      funext p
      by_cases h : (alg.step k p.1
        (gridPadPrefix rEmb cEmb alg p.1 k.1 k.isLt.le p.2)).1 = true <;> simp [h]
    simp_rw [embedGridAlg_step]
    refine Measurable.prodMk (measurable_fst.comp hq) ?_
    rw [hif]
    exact Measurable.ite hset
      ((measurable_extractGridVec rEmb).comp (measurable_snd.comp hq))
      ((measurable_extractGridVec cEmb).comp (measurable_snd.comp hq))
  output_measurable := by
    simp_rw [embedGridAlg_output]
    exact halg.output_measurable.comp (measurable_fst.prodMk
      (measurable_gridPadPrefix rEmb cEmb halg m le_rfl))

private theorem gridPadPrefix_embedGridAlg_evalPrefix {z n m : ℕ} {Ω Out : Type*}
    (rEmb cEmb : Fin z ↪ Fin n) (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω)
    (W : Matrix (Fin z) (Fin z) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      gridPadPrefix rEmb cEmb alg ω k hk ((embedGridAlg rEmb cEmb alg).evalPrefix ω W k hk) =
        alg.evalPrefix ω (embedGridMat rEmb cEmb W) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    let hk' : k ≤ m := Nat.le_of_succ_le hk
    have ih := gridPadPrefix_embedGridAlg_evalPrefix rEmb cEmb alg ω W k hk'
    have hcast : (fun j : Fin k ↦
        (embedGridAlg rEmb cEmb alg).evalPrefix ω W (k + 1) hk j.castSucc) =
        (embedGridAlg rEmb cEmb alg).evalPrefix ω W k hk' :=
      funext fun j ↦ (embedGridAlg rEmb cEmb alg).evalPrefix_castSucc ω W hk j
    ext idx j
    cases idx using Fin.lastCases with
    | last =>
      rw [gridPadPrefix, Fin.snoc_last, AdaptiveMatvecAlg.evalPrefix_last,
        AdaptiveMatvecAlg.evalPrefix_last, embedGridAlg_step]
      dsimp only
      rw [hcast, ih]
      exact congrFun
        (matvecSide_embedGridMat_mulVec rEmb cEmb
          (alg.step ⟨k, hk⟩ ω (alg.evalPrefix ω (embedGridMat rEmb cEmb W) k hk')).1 W
          (alg.step ⟨k, hk⟩ ω (alg.evalPrefix ω (embedGridMat rEmb cEmb W) k hk')).2).symm j
    | cast idx' =>
      rw [gridPadPrefix, Fin.snoc_castSucc, hcast, ih, AdaptiveMatvecAlg.evalPrefix_castSucc]

/-- Running `embedGridAlg rEmb cEmb alg` on `W` matches running `alg` on
`embedGridMat rEmb cEmb W`. -/
@[simp] theorem embedGridAlg_run {z n m : ℕ} {Ω Out : Type*} (rEmb cEmb : Fin z ↪ Fin n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (W : Matrix (Fin z) (Fin z) ℝ) :
    (embedGridAlg rEmb cEmb alg).run ω W = alg.run ω (embedGridMat rEmb cEmb W) := by
  rw [AdaptiveMatvecAlg.run_def, AdaptiveMatvecAlg.run_def, embedGridAlg_output]
  exact congrArg (alg.output ω) (gridPadPrefix_embedGridAlg_evalPrefix rEmb cEmb alg ω W m le_rfl)

end GridEmbedding

end Papers.arxiv_2507_19290

end
