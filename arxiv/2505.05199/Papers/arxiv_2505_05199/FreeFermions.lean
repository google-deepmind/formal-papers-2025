module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.HermitianSpectrum
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Papers.arxiv_2505_05199.GaussianCLT
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Free-Fermion Spectral Form Factors: Log-Normal Limit and Exact Moments

Formalizes the integrable free-fermion spectral form factor analysis of Campos Venuti, Odavić,
and Hamma (`arXiv:2505.05199v3`), proving partition-function factorization and the general
Hermitian free-fermion Hamiltonian trace bridge, exact fractional moments and the non-degenerate
average distance `(4 / π)^L`, single-mode log-cosine moments matching the variance `π^2 / 3` of
`Unif[0, 2π]`, the Gaussian and log-normal limit laws under the degeneracy Lyapunov condition
(Theorem 5), and the exact integer moments via binomial expansion (Theorem 6).

## Source correspondence

- `SFF_v5.tex` §IV (L685–752: `thm:free_fermion`, `eq:generic_integrable`, `eq:moments_free`),
  Appendix F (L1273–1338: `eq:frac_moments`, cumulant and CLT derivation),
  Appendix G (L1339–1368: binomial expansion of integer moments).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Free-fermion spectrum, partition-function factorization, and SFF -/

/-- Many-body eigenenergy `E_n = E₀ + ∑_k n_k Λ_k` of a free-fermion Hamiltonian on `L` modes. -/
def freeFermionEnergy (E₀ : ℝ) {L : ℕ} (Λ : Fin L → ℝ) (n : Fin L → Bool) : ℝ :=
  E₀ + ∑ k : Fin L, if n k then Λ k else 0

lemma freeFermionEnergy_def (E₀ : ℝ) {L : ℕ} (Λ : Fin L → ℝ) (n : Fin L → Bool) :
    freeFermionEnergy E₀ Λ n = E₀ + ∑ k : Fin L, if n k then Λ k else 0 := rfl

/-- Complex partition function `Z(z) = ∑_n exp(-z E_n)` of a free-fermion Hamiltonian. -/
noncomputable def freeFermionPartition (E₀ : ℝ) {L : ℕ} (Λ : Fin L → ℝ) (z : ℂ) : ℂ :=
  ∑ n : Fin L → Bool, Complex.exp (-z * (freeFermionEnergy E₀ Λ n : ℂ))

lemma freeFermionPartition_def (E₀ : ℝ) {L : ℕ} (Λ : Fin L → ℝ) (z : ℂ) :
    freeFermionPartition E₀ Λ z =
      ∑ n : Fin L → Bool, Complex.exp (-z * (freeFermionEnergy E₀ Λ n : ℂ)) := rfl

/-- Product factorization `Z(z) = exp(-z E₀) ∏_k (1 + exp(-z Λ_k))`. -/
theorem freeFermionPartition_eq_prod (E₀ : ℝ) {L : ℕ} (Λ : Fin L → ℝ) (z : ℂ) :
    freeFermionPartition E₀ Λ z =
      Complex.exp (-z * (E₀ : ℂ)) * ∏ k : Fin L, (1 + Complex.exp (-z * (Λ k : ℂ))) := by
  have hprod : ∏ k : Fin L, (1 + Complex.exp (-z * (Λ k : ℂ))) =
      ∑ n : Fin L → Bool, ∏ k : Fin L, if n k then Complex.exp (-z * (Λ k : ℂ)) else 1 := by
    rw [← Fintype.prod_sum (fun (k : Fin L) (b : Bool) ↦
      if b then Complex.exp (-z * (Λ k : ℂ)) else 1)]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [add_comm]
  rw [freeFermionPartition_def, hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : ∏ k : Fin L, (if n k then Complex.exp (-z * (Λ k : ℂ)) else 1) =
      Complex.exp (∑ k : Fin L, -z * ((if n k then Λ k else 0 : ℝ) : ℂ)) := by
    rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun k _ ↦ by cases n k <;> simp
  rw [hexp, ← Complex.exp_add, freeFermionEnergy_def]; congr 1; rw [← Finset.mul_sum]
  push_cast; ring

/-- Trace of `exp(-z • H)` for any Hermitian free-fermion Hamiltonian `H` on a
`2^L`-dimensional Hilbert space whose eigenvalues match `freeFermionEnergy E₀ Λ`. -/
theorem trace_exp_freeFermionHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E₀ : ℝ) {L : ℕ} (Λ : Fin L → ℝ)
    (hSpec : ∃ e : (Fin L → Bool) ≃ ι,
      ∀ m : Fin L → Bool, hH.eigenvalues (e m) = freeFermionEnergy E₀ Λ m)
    (z : ℂ) :
    (NormedSpace.exp (-z • H)).trace = freeFermionPartition E₀ Λ z := by
  obtain ⟨e, he⟩ := hSpec
  rw [trace_exp_of_isHermitian hH z, ← e.sum_comp, freeFermionPartition_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [he m]

/-- Any unitary conjugate `U * diag(E_n) * star U` is Hermitian. -/
lemma isHermitian_unitary_conj_diagonal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (e₀ : α ≃ ι) (d : α → ℝ) (U : Matrix.unitaryGroup ι ℂ) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (d (e₀.symm i) : ℂ)) *
      star (U : Matrix ι ι ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hD : (star fun i : ι ↦ (d (e₀.symm i) : ℂ)) = fun i ↦ (d (e₀.symm i) : ℂ) :=
    funext fun _ ↦ Complex.conj_ofReal _
  rw [hD]

private lemma exists_perm_of_map_val_eq {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm ι, ∀ i, f (σ i) = g i := by
  classical
  have hcard : ∀ r : ℝ,
      Fintype.card {x : ι // f x = r} = Fintype.card {y : ι // g y = r} := fun r ↦ by
    have hcount : ∀ h : ι → ℝ,
        Fintype.card {x : ι // h x = r} = Multiset.count r (Finset.univ.val.map h) := fun h ↦ by
      rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val,
        Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      congr 1
      exact Multiset.filter_congr fun x _ ↦ by constructor <;> intro hx <;> simp_all
    rw [hcount f, hcount g, hmap]
  let e_fiber : ∀ r : ℝ, {x : ι // f x = r} ≃ {y : ι // g y = r} := fun r ↦
    Fintype.equivOfCardEq (hcard r)
  let σ : Equiv.Perm ι :=
    ((Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight (fun r ↦ (e_fiber r).symm))).trans
      (Equiv.sigmaFiberEquiv f)
  refine ⟨σ, fun i ↦ ?_⟩
  change f (Equiv.sigmaFiberEquiv f
    ⟨g i, (e_fiber (g i)).symm ⟨i, rfl⟩⟩) = g i
  rw [Equiv.sigmaFiberEquiv_apply]
  exact ((e_fiber (g i)).symm ⟨i, rfl⟩).2

/-- Any unitary conjugate `H = U * diag(d ∘ e₀⁻¹) * star U` has `hH.eigenvalues` equal to `d`
up to a bijection `e : α ≃ ι`. -/
lemma exists_equiv_eigenvalues_eq_of_unitary_conj {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (e₀ : α ≃ ι) (d : α → ℝ) (U : Matrix.unitaryGroup ι ℂ)
    (hH : ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (d (e₀.symm i) : ℂ)) *
      star (U : Matrix ι ι ℂ)).IsHermitian) :
    ∃ e : α ≃ ι, ∀ m : α, hH.eigenvalues (e m) = d m := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d (e₀.symm i) : ℂ))
  have hchar : ((U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ)).charpoly = D.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hroots :
      Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val =
        Multiset.map (fun i : ι ↦ (d (e₀.symm i) : ℂ)) Finset.univ.val := by
    rw [← hH.roots_charpoly_eq_eigenvalues, hchar, Matrix.charpoly_diagonal,
      Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmap : Finset.univ.val.map hH.eigenvalues =
      Finset.univ.val.map (fun i : ι ↦ d (e₀.symm i)) := by
    have hre := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hre
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_val_eq hH.eigenvalues (fun i ↦ d (e₀.symm i)) hmap
  refine ⟨e₀.trans σ, fun m ↦ ?_⟩
  simpa using hσ (e₀ m)

/-- Infinite-temperature free-fermion SFF `∏_j (2 cos(t ε_j / 2))^(2 g_j)`. -/
noncomputable def freeFermionSff {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (t : ℝ) : ℝ :=
  ∏ j : Fin L_B, (2 * Real.cos (t * ε j / 2)) ^ (2 * g j)

lemma freeFermionSff_def {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (t : ℝ) :
    freeFermionSff g ε t = ∏ j : Fin L_B, (2 * Real.cos (t * ε j / 2)) ^ (2 * g j) := rfl

@[simp]
lemma freeFermionSff_nonneg {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (t : ℝ) :
    0 ≤ freeFermionSff g ε t :=
  Finset.prod_nonneg fun _ _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _

lemma continuous_freeFermionSff {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) :
    Continuous (freeFermionSff g ε) := by
  rw [show freeFermionSff g ε =
      fun t ↦ ∏ j : Fin L_B, (2 * Real.cos (t * ε j / 2)) ^ (2 * g j) from
    funext (freeFermionSff_def g ε)]
  fun_prop

/-- Torus representation `θ ↦ ∏_j ‖1 + e^{-2π i θ_j}‖^(2 g_j)` of the free-fermion SFF. -/
noncomputable def torusFreeFermionSff {L_B : ℕ} (g : Fin L_B → ℕ)
    (θ : UnitAddTorus (Fin L_B)) : ℝ :=
  ∏ j : Fin L_B, ‖1 + fourier (-1 : ℤ) (θ j)‖ ^ (2 * g j)

lemma torusFreeFermionSff_def {L_B : ℕ} (g : Fin L_B → ℕ) (θ : UnitAddTorus (Fin L_B)) :
    torusFreeFermionSff g θ = ∏ j : Fin L_B, ‖1 + fourier (-1 : ℤ) (θ j)‖ ^ (2 * g j) := rfl

@[simp]
lemma torusFreeFermionSff_nonneg {L_B : ℕ} (g : Fin L_B → ℕ) (θ : UnitAddTorus (Fin L_B)) :
    0 ≤ torusFreeFermionSff g θ :=
  Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _

lemma continuous_torusFreeFermionSff {L_B : ℕ} (g : Fin L_B → ℕ) :
    Continuous (torusFreeFermionSff g) := by
  rw [show torusFreeFermionSff g =
    fun θ ↦ ∏ j : Fin L_B, ‖1 + fourier (-1 : ℤ) (θ j)‖ ^ (2 * g j) from
    funext (torusFreeFermionSff_def g)]
  fun_prop

/-- Squared modulus identity `‖1 + exp(-i x)‖ ^ 2 = (2 cos(x / 2)) ^ 2`. -/
lemma norm_one_add_cexp_neg_I_sq (x : ℝ) :
    ‖1 + Complex.exp (-(Complex.I * (x : ℂ)))‖ ^ 2 = (2 * Real.cos (x / 2)) ^ 2 := by
  have hexp : Complex.exp (-(Complex.I * (x : ℂ))) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
      sub_eq_add_neg]
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_sub]
  have hcos : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ x (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (x / 2)
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Squared modulus identity `‖1 + e^{-2π i x}‖ ^ 2 = (2 cos(π x)) ^ 2` on `UnitAddCircle`. -/
lemma norm_one_add_fourier_neg_one_sq (x : ℝ) :
    ‖1 + fourier (-1 : ℤ) (x : UnitAddCircle)‖ ^ 2 = (2 * Real.cos (Real.pi * x)) ^ 2 := by
  rw [fourier_coe_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℤ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      -(Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) by push_cast; ring,
    norm_one_add_cexp_neg_I_sq (2 * Real.pi * x),
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]

private lemma norm_one_add_fourier_neg_one (x : ℝ) :
    ‖1 + fourier (-1 : ℤ) (x : UnitAddCircle)‖ = |2 * Real.cos (Real.pi * x)| := by
  have hsq : ‖1 + fourier (-1 : ℤ) (x : UnitAddCircle)‖ ^ 2 =
      |2 * Real.cos (Real.pi * x)| ^ 2 := by
    rw [norm_one_add_fourier_neg_one_sq, sq_abs]
  nlinarith [norm_nonneg (1 + fourier (-1 : ℤ) (x : UnitAddCircle)),
    abs_nonneg (2 * Real.cos (Real.pi * x))]

/-- Degeneracy-grouping identity
`‖freeFermionPartition E₀ Λ (i t)‖ ^ 2 = freeFermionSff g ε t`. -/
theorem norm_freeFermionPartition_sq_eq_freeFermionSff (E₀ : ℝ) {L L_B : ℕ}
    (Λ : Fin L → ℝ) (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (φ : Fin L → Fin L_B)
    (hΛ : ∀ k, Λ k = ε (φ k))
    (hg : ∀ j, (Finset.univ.filter fun k ↦ φ k = j).card = g j) (t : ℝ) :
    ‖freeFermionPartition E₀ Λ (Complex.I * (t : ℂ))‖ ^ 2 = freeFermionSff g ε t := by
  classical
  rw [freeFermionPartition_eq_prod, norm_mul, mul_pow,
    show ‖Complex.exp (-(Complex.I * (t : ℂ)) * (E₀ : ℂ))‖ = 1 by
      rw [show -(Complex.I * (t : ℂ)) * (E₀ : ℂ) = ((-(t * E₀) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _,
    one_pow, one_mul, norm_prod, ← Finset.prod_pow,
    show ∏ k : Fin L, ‖1 + Complex.exp (-(Complex.I * (t : ℂ)) * (Λ k : ℂ))‖ ^ 2 =
        ∏ k : Fin L, (2 * Real.cos (t * ε (φ k) / 2)) ^ 2 from
      Finset.prod_congr rfl fun k _ ↦ by
        rw [hΛ k, show -(Complex.I * (t : ℂ)) * (ε (φ k) : ℂ) =
          -(Complex.I * ((t * ε (φ k) : ℝ) : ℂ)) by push_cast; ring, norm_one_add_cexp_neg_I_sq],
    ← Finset.prod_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    freeFermionSff_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hconst :
      ∏ k ∈ Finset.univ.filter (fun k : Fin L ↦ φ k = j), (2 * Real.cos (t * ε (φ k) / 2)) ^ 2 =
        ∏ _k ∈ Finset.univ.filter (fun k : Fin L ↦ φ k = j), (2 * Real.cos (t * ε j / 2)) ^ 2 :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; rw [hk]
  rw [hconst, Finset.prod_const, hg j, ← pow_mul]

/-- Evaluating `torusFreeFermionSff g` along `torusFlow ε t` recovers `freeFermionSff g ε t`. -/
theorem torusFreeFermionSff_torusFlow {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (t : ℝ) :
    torusFreeFermionSff g (torusFlow ε t) = freeFermionSff g ε t := by
  rw [torusFreeFermionSff_def, freeFermionSff_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourier_neg_one_torusFlow, pow_mul, pow_mul,
    show -(Complex.I * (t : ℂ) * (ε j : ℂ)) = -(Complex.I * ((t * ε j : ℝ) : ℂ)) by
      push_cast; ring,
    norm_one_add_cexp_neg_I_sq]

/-! ### Fractional moments and non-degenerate average distance `(4 / π)^L` -/

private lemma integral_two_pi_comp_abs_two_cos_half (F : ℝ → ℝ)
    (hF1 : IntervalIntegrable (fun θ : ℝ ↦ F |2 * Real.cos (θ / 2)|) volume 0 Real.pi)
    (hF2 : IntervalIntegrable (fun θ : ℝ ↦ F |2 * Real.cos (θ / 2)|) volume Real.pi (2 * Real.pi)) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F |2 * Real.cos (θ / 2)| =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos (θ / 2)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2]
  have hsym : ∫ θ in Real.pi..(2 * Real.pi), F |2 * Real.cos (θ / 2)| =
      ∫ θ in (0 : ℝ)..Real.pi, F |2 * Real.cos (θ / 2)| := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ F |2 * Real.cos (u / 2)|) (a := (0 : ℝ)) (b := Real.pi) (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsub]; exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show (2 * Real.pi - u) / 2 = Real.pi - u / 2 by ring, Real.cos_pi_sub, mul_neg, abs_neg]
  rw [hsym, ← two_mul,
    show ∫ θ in (0 : ℝ)..Real.pi, F |2 * Real.cos (θ / 2)| =
        ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos (θ / 2)) from
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        rw [abs_of_nonneg (mul_nonneg zero_le_two
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩))]]
  field_simp [Real.pi_ne_zero]

private lemma integral_haarAddCircle_comp_norm_one_add_fourier (F : ℝ → ℝ)
    (hF1 : IntervalIntegrable (fun θ : ℝ ↦ F |2 * Real.cos (θ / 2)|) volume 0 Real.pi)
    (hF2 : IntervalIntegrable (fun θ : ℝ ↦ F |2 * Real.cos (θ / 2)|) volume Real.pi (2 * Real.pi)) :
    ∫ u : UnitAddCircle, F ‖1 + fourier (-1 : ℤ) u‖ ∂AddCircle.haarAddCircle =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos (θ / 2)) := by
  rw [integral_haarAddCircle_unit]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ ↦ F |2 * Real.cos (θ / 2)|) (a := (0 : ℝ)) (b := (1 : ℝ))
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [show ∫ x in (0 : ℝ)..1, F ‖1 + fourier (-1 : ℤ) (x : UnitAddCircle)‖ =
      ∫ x in (0 : ℝ)..1, F |2 * Real.cos (2 * Real.pi * x / 2)| from
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [norm_one_add_fourier_neg_one, show Real.pi * x = 2 * Real.pi * x / 2 by ring], hsub]
  exact integral_two_pi_comp_abs_two_cos_half F hF1 hF2

private lemma intervalIntegrable_abs_two_mul_cos_half_rpow {α : ℝ} (hα : -1 < α) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ |2 * Real.cos (θ / 2)| ^ α) volume a b := by
  have h := (Real.intervalIntegrable_abs_two_mul_sin_half_rpow hα (a + Real.pi)
    (b + Real.pi)).comp_add_right Real.pi
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact h.congr fun θ _ ↦ by rw [add_div, Real.sin_add_pi_div_two]

private lemma pi_inv_mul_integral_two_cos_half_rpow {r : ℝ} (hr : -(1 / 2 : ℝ) < r) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos (θ / 2)) ^ (2 * r) =
      4 ^ r * Real.Gamma (1 / 2 + r) / (Real.sqrt Real.pi * Real.Gamma (1 + r)) := by
  have h2r : -1 < 2 * r := by linarith
  rw [show ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos (θ / 2)) ^ (2 * r) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (2 * Real.sin (θ / 2)) ^ (0 : ℝ) * (2 * Real.cos (θ / 2)) ^ (2 * r) from
      intervalIntegral.integral_congr fun _ _ ↦ by rw [Real.rpow_zero, one_mul],
    Real.integral_two_sin_half_rpow_mul_two_cos_half_rpow (by norm_num) h2r]
  have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ (0 + 2 * r) := by
    rw [zero_add, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; norm_cast
  rw [show Real.Gamma ((1 + 0) / 2) = Real.sqrt Real.pi by rw [add_zero, Real.Gamma_one_half_eq],
    show (1 + 2 * r) / 2 = 1 / 2 + r by ring, show 1 + (0 + 2 * r) / 2 = 1 + r by ring, ← h4]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [Real.pi_ne_zero, hsqrt_ne]; rw [Real.sq_sqrt Real.pi_pos.le]

/-- Exact fractional moment on the unit circle for `(g : ℝ) * s > -1 / 2`. -/
theorem integral_norm_one_add_fourier_rpow {g : ℕ} {s : ℝ} (hs : -(1 / 2 : ℝ) < (g : ℝ) * s) :
    ∫ u : UnitAddCircle, (‖1 + fourier (-1 : ℤ) u‖ ^ 2) ^ ((g : ℝ) * s)
        ∂AddCircle.haarAddCircle =
      4 ^ ((g : ℝ) * s) * Real.Gamma (1 / 2 + (g : ℝ) * s) /
        (Real.sqrt Real.pi * Real.Gamma (1 + (g : ℝ) * s)) := by
  have h2r : -1 < 2 * ((g : ℝ) * s) := by linarith
  rw [show (fun u : UnitAddCircle ↦ (‖1 + fourier (-1 : ℤ) u‖ ^ 2) ^ ((g : ℝ) * s)) =
      fun u ↦ ‖1 + fourier (-1 : ℤ) u‖ ^ (2 * ((g : ℝ) * s)) from funext fun u ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_cast,
    integral_haarAddCircle_comp_norm_one_add_fourier (fun t ↦ t ^ (2 * ((g : ℝ) * s)))
      (intervalIntegrable_abs_two_mul_cos_half_rpow h2r 0 Real.pi)
      (intervalIntegrable_abs_two_mul_cos_half_rpow h2r Real.pi (2 * Real.pi))]
  exact pi_inv_mul_integral_two_cos_half_rpow hs

/-- Exact fractional moment in `[0, 2π]` angular form for `(g : ℝ) * s > -1 / 2`. -/
theorem integral_two_cos_sq_rpow {g : ℕ} {s : ℝ} (hs : -(1 / 2 : ℝ) < (g : ℝ) * s) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ((2 * Real.cos θ) ^ 2) ^ ((g : ℝ) * s) =
      4 ^ ((g : ℝ) * s) * Real.Gamma (1 / 2 + (g : ℝ) * s) /
        (Real.sqrt Real.pi * Real.Gamma (1 + (g : ℝ) * s)) := by
  have h2r : -1 < 2 * ((g : ℝ) * s) := by linarith
  have hint_cos : ∀ a b : ℝ,
      IntervalIntegrable (fun θ : ℝ ↦ ((2 * Real.cos θ) ^ 2) ^ ((g : ℝ) * s)) volume a b :=
    fun a b ↦ by
      have h1 := (intervalIntegrable_abs_two_mul_cos_half_rpow h2r (2 * a) (2 * b)).comp_mul_left
        (c := 2)
      rw [mul_div_cancel_left₀ a two_ne_zero, mul_div_cancel_left₀ b two_ne_zero] at h1
      exact h1.congr fun θ _ ↦ by
        rw [mul_div_cancel_left₀ θ two_ne_zero, ← sq_abs (2 * Real.cos θ), ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _)]; norm_cast
  have hper : ∫ θ in Real.pi..(2 * Real.pi), ((2 * Real.cos θ) ^ 2) ^ ((g : ℝ) * s) =
      ∫ θ in (0 : ℝ)..Real.pi, ((2 * Real.cos θ) ^ 2) ^ ((g : ℝ) * s) := by
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ ↦ ((2 * Real.cos θ) ^ 2) ^ ((g : ℝ) * s)) (a := (0 : ℝ)) (b := Real.pi)
      Real.pi
    rw [zero_add] at hshift; rw [two_mul, ← hshift]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [Real.cos_add_pi, mul_neg, neg_sq]
  have hscale := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ |2 * Real.cos (u / 2)| ^ (2 * ((g : ℝ) * s)))
    (a := (0 : ℝ)) (b := Real.pi) (two_ne_zero : (2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hscale
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_cos 0 Real.pi) (hint_cos Real.pi (2 * Real.pi)), hper, ← two_mul,
    show ∫ x in (0 : ℝ)..Real.pi, ((2 * Real.cos x) ^ 2) ^ ((g : ℝ) * s) =
        ∫ x in (0 : ℝ)..Real.pi, |2 * Real.cos (2 * x / 2)| ^ (2 * ((g : ℝ) * s)) from
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [mul_div_cancel_left₀ x two_ne_zero, ← sq_abs (2 * Real.cos x), ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _)]; norm_cast,
    hscale, ← mul_assoc, ← mul_assoc, show (2 * Real.pi)⁻¹ * 2 * (2 : ℝ)⁻¹ = (2 * Real.pi)⁻¹ by
      ring,
    integral_two_pi_comp_abs_two_cos_half (fun t ↦ t ^ (2 * ((g : ℝ) * s)))
      (intervalIntegrable_abs_two_mul_cos_half_rpow h2r 0 Real.pi)
      (intervalIntegrable_abs_two_mul_cos_half_rpow h2r Real.pi (2 * Real.pi))]
  exact pi_inv_mul_integral_two_cos_half_rpow hs

/-- Non-degenerate average distance on the torus: Haar expectation of `√S` equals `(4 / π) ^ L`. -/
theorem integral_sqrt_torusFreeFermionSff_nondegenerate (L : ℕ) :
    ∫ θ : UnitAddTorus (Fin L), Real.sqrt (torusFreeFermionSff (fun _ : Fin L ↦ 1) θ)
        ∂(torusHaarMeasure L) = (4 / Real.pi) ^ L := by
  have hfun :
      (fun θ : UnitAddTorus (Fin L) ↦ Real.sqrt (torusFreeFermionSff (fun _ : Fin L ↦ 1) θ)) =
      fun θ ↦ ∏ j : Fin L, (‖1 + fourier (-1 : ℤ) (θ j)‖ ^ 2) ^ (((1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
    ext θ; rw [torusFreeFermionSff_def]
    simp only [mul_one, Nat.cast_one, one_mul, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_prod Finset.univ (fun _ _ ↦ sq_nonneg _)
  rw [hfun, integral_prod_torusHaarMeasure
    (fun _ u ↦ (‖1 + fourier (-1 : ℤ) u‖ ^ 2) ^ (((1 : ℕ) : ℝ) * (1 / 2 : ℝ)))]
  have hsingle :
      ∫ u : UnitAddCircle, (‖1 + fourier (-1 : ℤ) u‖ ^ 2) ^ (((1 : ℕ) : ℝ) * (1 / 2 : ℝ))
          ∂AddCircle.haarAddCircle = 4 / Real.pi := by
    rw [integral_norm_one_add_fourier_rpow (g := 1) (s := 1 / 2) (by norm_num)]
    simp only [Nat.cast_one, one_mul]
    rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      show Real.Gamma (1 / 2 + 1 / 2 : ℝ) = 1 by
        rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.Gamma_one],
      show Real.Gamma (1 + 1 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi by
        rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [Real.pi_ne_zero, hsqrt_ne]; rw [Real.sq_sqrt Real.pi_pos.le]; ring
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Infinite time average of `√(freeFermionSff (fun _ ↦ 1) ε t)` equals `(4 / π) ^ L`. -/
theorem hasTimeAvg_sqrt_freeFermionSff_nondegenerate {L : ℕ} {ε : Fin L → ℝ}
    (hε : LinearIndependent ℚ ε) :
    HasTimeAvg (fun t : ℝ ↦ Real.sqrt (freeFermionSff (fun _ : Fin L ↦ 1) ε t))
      ((4 / Real.pi) ^ L) := by
  let F : C(UnitAddTorus (Fin L), ℝ) :=
    ⟨fun θ ↦ Real.sqrt (torusFreeFermionSff (fun _ : Fin L ↦ 1) θ),
      Real.continuous_sqrt.comp (continuous_torusFreeFermionSff _)⟩
  have hkw := hasTimeAvg_continuous_torusFlow_real hε F
  rwa [show (fun t : ℝ ↦ F (torusFlow ε t)) =
      fun t ↦ Real.sqrt (freeFermionSff (fun _ : Fin L ↦ 1) ε t) from
      funext fun t ↦ congrArg Real.sqrt (torusFreeFermionSff_torusFlow _ ε t),
    show ∫ θ : UnitAddTorus (Fin L), F θ ∂(torusHaarMeasure L) = (4 / Real.pi) ^ L from
      integral_sqrt_torusFreeFermionSff_nondegenerate L] at hkw

/-! ### Single-mode log-cosine moments and `Unif[0, 2π]` variance -/

/-- Single-mode log-cosine observable `u ↦ log(‖1 + e^{-2π i u}‖ ^ 2)` on `UnitAddCircle`. -/
noncomputable def logCosSq (u : UnitAddCircle) : ℝ :=
  Real.log (‖1 + fourier (-1 : ℤ) u‖ ^ 2)

lemma logCosSq_def (u : UnitAddCircle) :
    logCosSq u = Real.log (‖1 + fourier (-1 : ℤ) u‖ ^ 2) := rfl

lemma measurable_logCosSq : Measurable logCosSq := by
  rw [show logCosSq = fun u ↦ Real.log (‖1 + fourier (-1 : ℤ) u‖ ^ 2) from funext logCosSq_def]
  exact Real.measurable_log.comp (by fun_prop : Continuous fun u : UnitAddCircle ↦
    ‖1 + fourier (-1 : ℤ) u‖ ^ 2).measurable

private lemma logCosSq_coe (x : ℝ) :
    logCosSq (x : UnitAddCircle) = 2 * Real.log |2 * Real.cos (Real.pi * x)| := by
  rw [logCosSq_def, norm_one_add_fourier_neg_one_sq, ← sq_abs, Real.log_pow]; norm_cast

private lemma volume_unitAddCircle_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]

/-- Every absolute power `|logCosSq u| ^ m` is Haar-integrable on `UnitAddCircle`. -/
theorem integrable_logCosSq_pow (m : ℕ) :
    Integrable (fun u : UnitAddCircle ↦ |logCosSq u| ^ m) AddCircle.haarAddCircle := by
  have hmp : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) AddCircle.haarAddCircle := by
    rw [← volume_unitAddCircle_eq_haarAddCircle]
    simpa [zero_add] using UnitAddCircle.measurePreserving_mk (0 : ℝ)
  have hmeas : Measurable (fun u : UnitAddCircle ↦ |logCosSq u| ^ m) :=
    (continuous_abs.measurable.comp measurable_logCosSq).pow_const m
  rw [← hmp.map_eq, integrable_map_measure hmeas.aestronglyMeasurable
    (AddCircle.measurable_mk' (a := (1 : ℝ))).aemeasurable]
  have hint_log : IntervalIntegrable (fun θ : ℝ ↦ (Real.log |2 * Real.cos (θ / 2)|) ^ m) volume 0
      (2 * Real.pi) := by
    simpa only [pow_zero, one_mul] using
      Real.intervalIntegrable_log_sin_mul_log_cos 0 m 0 (2 * Real.pi)
  have hint_abs :
      IntervalIntegrable (fun x : ℝ ↦ |(Real.log |2 * Real.cos (2 * Real.pi * x / 2)|) ^ m|)
        volume 0 1 := by
    have h := hint_log.norm.comp_mul_left (c := 2 * Real.pi)
    rw [zero_div, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at h
    simpa only [Real.norm_eq_abs] using h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp <|
    (hint_abs.const_mul ((2 : ℝ) ^ m)).congr fun x _ ↦ by
      dsimp only [Function.comp_def]
      rw [logCosSq_coe,
        show abs (2 * Real.log |2 * Real.cos (Real.pi * x)|) =
          2 * abs (Real.log |2 * Real.cos (Real.pi * x)|) by
          rw [abs_mul, abs_of_nonneg zero_le_two],
        mul_pow, abs_pow, show Real.pi * x = 2 * Real.pi * x / 2 by ring]

private lemma integrable_logCosSq_pow_signed (m : ℕ) :
    Integrable (fun u : UnitAddCircle ↦ (logCosSq u) ^ m) AddCircle.haarAddCircle :=
  (integrable_logCosSq_pow m).mono (measurable_logCosSq.pow_const m).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, abs_pow, abs_abs, le_rfl])

private lemma integral_logCosSq_pow_eq (m : ℕ) :
    ∫ u : UnitAddCircle, (logCosSq u) ^ m ∂AddCircle.haarAddCircle =
      -((2 : ℝ) ^ m / Real.pi) * Real.logSine (m + 1) 0 Real.pi := by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun θ : ℝ ↦ (2 * Real.log |2 * Real.cos (θ / 2)|) ^ m) volume a b := fun a b ↦ by
    have h : IntervalIntegrable (fun θ : ℝ ↦ (Real.log |2 * Real.cos (θ / 2)|) ^ m) volume a b := by
      simpa only [pow_zero, one_mul] using Real.intervalIntegrable_log_sin_mul_log_cos 0 m a b
    exact (h.const_mul ((2 : ℝ) ^ m)).congr fun _ _ ↦ (mul_pow _ _ _).symm
  rw [show (fun u : UnitAddCircle ↦ (logCosSq u) ^ m) =
      fun u ↦ (2 * Real.log ‖1 + fourier (-1 : ℤ) u‖) ^ m from funext fun u ↦ by
        rw [logCosSq_def, Real.log_pow]; norm_cast,
    integral_haarAddCircle_comp_norm_one_add_fourier (fun t ↦ (2 * Real.log t) ^ m)
      (hint 0 Real.pi) (hint Real.pi (2 * Real.pi)),
    show ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.log (2 * Real.cos (θ / 2))) ^ m =
        (2 : ℝ) ^ m * ∫ θ in (0 : ℝ)..Real.pi, (Real.log |2 * Real.cos (θ / 2)|) ^ m by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        rw [mul_pow, abs_of_nonneg (mul_nonneg zero_le_two
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩))],
    show ∫ θ in (0 : ℝ)..Real.pi, (Real.log |2 * Real.cos (θ / 2)|) ^ m =
        -Real.logSine (m + 1) 0 Real.pi by
      have hdef := Real.logSineCosine_def 1 (m + 1) Real.pi
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel] at hdef
      have hcomm := Real.logSineCosine_comm_pi 1 (m + 1)
      rw [Real.logSineCosine_one_right, Real.logSineBasic_def] at hcomm; linarith]
  field_simp [Real.pi_ne_zero]

/-- Mean-zero identity `∫ logCosSq u du = 0` on `UnitAddCircle`. -/
theorem integral_logCosSq :
    ∫ u : UnitAddCircle, logCosSq u ∂AddCircle.haarAddCircle = 0 := by
  have h := integral_logCosSq_pow_eq 1
  rw [show (1 : ℕ) + 1 = 2 by rfl, Real.logSine_two_pi, mul_zero] at h
  simpa only [pow_one] using h

/-- Second-moment identity `∫ (logCosSq u) ^ 2 du = π^2 / 3` on `UnitAddCircle`. -/
theorem integral_logCosSq_sq :
    ∫ u : UnitAddCircle, (logCosSq u) ^ 2 ∂AddCircle.haarAddCircle = Real.pi ^ 2 / 3 := by
  rw [integral_logCosSq_pow_eq 2]
  have hrec := Real.logSine_pi_recurrence (n := 1) le_rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, show (1 : ℕ) + 2 = 3 by rfl,
    show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) - 2 = 0 by rfl,
    Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, add_zero,
    Nat.cast_ofNat] at hrec
  have hzeta : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two,
      show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [show Real.logSine 3 0 Real.pi = -(Real.pi ^ 3 / 12) by
    rw [hzeta, zpow_neg_one] at hrec; linarith]
  field_simp [Real.pi_ne_zero]; ring

private lemma ae_smul_measure_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) (c : ENNReal) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff] at hp ⊢; rw [smul_apply, smul_eq_mul, hp, mul_zero]

/-- The variance of the uniform probability distribution on `(0, 2π]` equals `π^2 / 3`. -/
theorem variance_unif_zero_two_pi :
    Var[id; TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)] = Real.pi ^ 2 / 3 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure (by positivity : (0 : ℝ) < 2 * Real.pi),
    sub_zero]
  ring

/-! ### Gaussian and log-normal limit laws for free-fermion SFFs -/

/-- Normalized log-SFF observable `t ↦ log(freeFermionSff g ε t) / √(∑_j g_j^2)`. -/
noncomputable def freeFermionLogNorm {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (t : ℝ) : ℝ :=
  Real.log (freeFermionSff g ε t) / Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2)

lemma freeFermionLogNorm_def {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) (t : ℝ) :
    freeFermionLogNorm g ε t =
      Real.log (freeFermionSff g ε t) / Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2) := rfl

lemma measurable_freeFermionLogNorm {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) :
    Measurable (freeFermionLogNorm g ε) := by
  rw [show freeFermionLogNorm g ε =
    fun t ↦ Real.log (freeFermionSff g ε t) / Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2) from
    funext (freeFermionLogNorm_def g ε)]
  exact (Real.measurable_log.comp (continuous_freeFermionSff g ε).measurable).div_const _

/-- Torus representation `θ ↦ (√(∑_j g_j^2))⁻¹ ∑_j g_j logCosSq(θ_j)` of the log-SFF. -/
noncomputable def torusFreeFermionLogNorm {L_B : ℕ} (g : Fin L_B → ℕ)
    (θ : UnitAddTorus (Fin L_B)) : ℝ :=
  (Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹ * ∑ j : Fin L_B, (g j : ℝ) * logCosSq (θ j)

lemma torusFreeFermionLogNorm_def {L_B : ℕ} (g : Fin L_B → ℕ) (θ : UnitAddTorus (Fin L_B)) :
    torusFreeFermionLogNorm g θ =
      (Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹ * ∑ j : Fin L_B, (g j : ℝ) * logCosSq (θ j) :=
  rfl

lemma measurable_torusFreeFermionLogNorm {L_B : ℕ} (g : Fin L_B → ℕ) :
    Measurable (torusFreeFermionLogNorm g) := by
  rw [show torusFreeFermionLogNorm g = fun θ ↦ (Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹ *
      ∑ j : Fin L_B, (g j : ℝ) * logCosSq (θ j) from funext (torusFreeFermionLogNorm_def g)]
  exact (Finset.measurable_sum _ fun j _ ↦
    (measurable_logCosSq.comp (measurable_pi_apply j)).const_mul _).const_mul _

/-- Limiting centered Gaussian distribution `N(0, π^2 / 3)` for the normalized log-SFF. -/
noncomputable def freeFermionLimitGaussian : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (Real.pi ^ 2 / 3)), inferInstance⟩

@[simp]
lemma coe_freeFermionLimitGaussian :
    (freeFermionLimitGaussian : Measure ℝ) = gaussianReal 0 (Real.toNNReal (Real.pi ^ 2 / 3)) :=
  rfl

/-- Limiting log-normal distribution `LogNormal(0, π^2 / 3)` for the rescaled free-fermion SFF. -/
noncomputable def freeFermionLimitLogNormal : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.logNormalMeasure 0 (Real.toNNReal (Real.pi ^ 2 / 3)), inferInstance⟩

@[simp]
lemma coe_freeFermionLimitLogNormal :
    (freeFermionLimitLogNormal : Measure ℝ) =
      TauCeti.Probability.logNormalMeasure 0 (Real.toNNReal (Real.pi ^ 2 / 3)) := rfl

/-- Vanishing of `S_q^{L_B}` for one `q > 2` is equivalent to vanishing for every `p > 2`. -/
theorem tendsto_integrableLyapunovRatio_of_exists {L_B : ℕ → ℕ} {g : ∀ n, Fin (L_B n) → ℕ} :
    (∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0)) ↔
      (∀ p > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) p) atTop (𝓝 0)) := by
  refine ⟨?_, fun hall ↦ ⟨3, by norm_num, hall 3 (by norm_num)⟩⟩
  rintro ⟨q, hq, hlim⟩ p hp
  have hex : ∃ r > 1, Tendsto (fun n ↦ lyapunovRatio (fun j ↦ (g n j : ℝ)) r) atTop (𝓝 0) :=
    ⟨q / 2, by linarith, by simpa only [← integrableLyapunovRatio_eq_lyapunovRatio] using hlim⟩
  simpa only [← integrableLyapunovRatio_eq_lyapunovRatio] using
    (tendsto_lyapunovRatio_of_exists (N := L_B) (d := fun n j ↦ (g n j : ℝ))).mp hex (p / 2)
      (by linarith)

private lemma norm_one_add_fourier_neg_one_sq_ne_zero {u : UnitAddCircle}
    (hu : u ≠ ((1 / 2 : ℝ) : UnitAddCircle)) : ‖1 + fourier (-1 : ℤ) u‖ ^ 2 ≠ 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [norm_one_add_fourier_neg_one_sq]
  intro hzero
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp
    ((mul_eq_zero.mp (sq_eq_zero_iff.mp hzero)).resolve_left two_ne_zero)
  have h1 : x = (2 * (k : ℝ) + 1) / 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  apply hu
  rw [QuotientAddGroup.eq, show -x + (1 / 2 : ℝ) = (-k) • (1 : ℝ) by
    simp only [zsmul_eq_mul, mul_one]; push_cast; linarith]
  exact AddSubgroup.zsmul_mem_zmultiples _ (-k)

private lemma continuousOn_logCosSq : ContinuousOn logCosSq {((1 / 2 : ℝ) : UnitAddCircle)}ᶜ :=
  fun u hu ↦ by
    have hcont : ContinuousAt (fun v : UnitAddCircle ↦ ‖1 + fourier (-1 : ℤ) v‖ ^ 2) u := by
      fun_prop
    rw [show logCosSq = fun v ↦ Real.log (‖1 + fourier (-1 : ℤ) v‖ ^ 2) from funext logCosSq_def]
    exact (hcont.log (norm_one_add_fourier_neg_one_sq_ne_zero hu)).continuousWithinAt

private lemma cexp_inner_torusFreeFermionLogNorm {L_B : ℕ} (g : Fin L_B → ℕ) (ξ : ℝ)
    (θ : UnitAddTorus (Fin L_B)) :
    Complex.exp ((inner ℝ (torusFreeFermionLogNorm g θ) ξ : ℝ) * Complex.I) =
      ∏ j : Fin L_B, Complex.exp
        (((ξ * (g j : ℝ) / Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)) * logCosSq (θ j) : ℝ) *
          Complex.I) := by
  rw [← Complex.exp_sum]; congr 1
  rw [torusFreeFermionLogNorm_def, RCLike.inner_apply, conj_trivial]
  set σ : ℝ := Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)
  change (((ξ * (σ⁻¹ * ∑ j : Fin L_B, (g j : ℝ) * logCosSq (θ j)) : ℝ) : ℂ) * Complex.I) = _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]; congr 1
  exact_mod_cast (show ξ * (σ⁻¹ * ∑ j : Fin L_B, (g j : ℝ) * logCosSq (θ j)) =
    ∑ j : Fin L_B, (ξ * (g j : ℝ) / σ) * logCosSq (θ j) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma ae_freeFermionLogNorm_eq_torus {L_B : ℕ} (g : Fin L_B → ℕ) {ε : Fin L_B → ℝ}
    (hε : LinearIndependent ℚ ε) :
    freeFermionLogNorm g ε =ᵐ[volume] (torusFreeFermionLogNorm g ∘ torusFlow ε) := by
  let S : Set ℝ := ⋃ (j : Fin L_B) (k : ℤ), {((2 * (k : ℝ) + 1) * Real.pi) / ε j}
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S := by
    rw [ae_iff]; simpa [not_not] using (Set.countable_iUnion fun _ ↦
      Set.countable_iUnion fun _ ↦ Set.countable_singleton _).measure_zero volume
  filter_upwards [hae] with t ht
  have hcos_ne : ∀ j : Fin L_B, Real.cos (t * ε j / 2) ≠ 0 := fun j hcos ↦ by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    have ht_eq : t = ((2 * (k : ℝ) + 1) * Real.pi) / ε j := by
      field_simp [hε.ne_zero j]; linarith
    exact ht (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ht_eq⟩⟩)
  dsimp only [Function.comp_def]
  rw [freeFermionLogNorm_def, torusFreeFermionLogNorm_def, div_eq_inv_mul, freeFermionSff_def]
  congr 1
  rw [show ∏ j : Fin L_B, (2 * Real.cos (t * ε j / 2)) ^ (2 * g j) =
      ∏ j : Fin L_B, ((2 * Real.cos (t * ε j / 2)) ^ 2) ^ (g j) from
      Finset.prod_congr rfl fun j _ ↦ pow_mul _ 2 (g j),
    Real.log_prod fun j _ ↦ pow_ne_zero _ (pow_ne_zero 2 (mul_ne_zero two_ne_zero (hcos_ne j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_pow, logCosSq_def, fourier_neg_one_torusFlow,
    show -(Complex.I * (t : ℂ) * (ε j : ℂ)) = -(Complex.I * ((t * ε j : ℝ) : ℂ)) by
      push_cast; ring,
    norm_one_add_cexp_neg_I_sq]

/-- Finite-time empirical weak convergence for the normalized free-fermion log-SFF under
`ℚ`-linear independence of `ε`. -/
theorem tendsto_timeWindowLaw_freeFermionLogNorm {L_B : ℕ} (g : Fin L_B → ℕ) {ε : Fin L_B → ℝ}
    (hε : LinearIndependent ℚ ε) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_top : Tendsto τ atTop atTop) :
    Tendsto
      (fun k ↦ timeWindowLaw (freeFermionLogNorm g ε)
        (measurable_freeFermionLogNorm g ε) (hτ_pos k))
      atTop
      (𝓝 (torusLaw (torusFreeFermionLogNorm g) (measurable_torusFreeFermionLogNorm g))) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  let f : Fin L_B → UnitAddCircle → ℂ := fun j u ↦ Complex.exp
    (((ξ * (g j : ℝ) / Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)) * logCosSq u : ℝ) * Complex.I)
  have hkw := hasTimeAvg_prod_torusFlow_of_continuousOn_compl hε f
    (fun j ↦ ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const).cexp.measurable.comp
      measurable_logCosSq)
    (fun _ _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    (fun j ↦ ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const).cexp.continuousOn.comp
      continuousOn_logCosSq (Set.mapsTo_univ _ _))
  have hlim_torus :
      charFun (torusLaw (torusFreeFermionLogNorm g) (measurable_torusFreeFermionLogNorm g) :
          Measure ℝ) ξ =
        ∫ θ : UnitAddTorus (Fin L_B), (∏ j : Fin L_B, f j (θ j)) ∂(torusHaarMeasure L_B) := by
    rw [charFun_apply, coe_torusLaw,
      integral_map (measurable_torusFreeFermionLogNorm g).aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall (cexp_inner_torusFreeFermionLogNorm g ξ))
  have hcf_eq : ∀ k : ℕ,
      charFun (timeWindowLaw (freeFermionLogNorm g ε)
        (measurable_freeFermionLogNorm g ε) (hτ_pos k) : Measure ℝ) ξ =
        (τ k)⁻¹ • ∫ t in (0 : ℝ)..(τ k), ∏ j : Fin L_B, f j (torusFlow ε t j) := fun k ↦ by
    have hae : freeFermionLogNorm g ε =ᵐ[timeWindowMeasure (τ k)]
        (torusFreeFermionLogNorm g ∘ torusFlow ε) := by
      rw [timeWindowMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul]
      exact ae_smul_measure_of_ae (ae_restrict_of_ae (ae_freeFermionLogNorm_eq_torus g hε)) _
    have hcomp_m : Measurable (torusFreeFermionLogNorm g ∘ torusFlow ε) :=
      (measurable_torusFreeFermionLogNorm g).comp (continuous_torusFlow ε).measurable
    rw [charFun_apply, coe_timeWindowLaw, Measure.map_congr hae,
      integral_map hcomp_m.aemeasurable (by fun_prop), integral_timeWindowMeasure (hτ_pos k)]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦
      cexp_inner_torusFreeFermionLogNorm g ξ (torusFlow ε t)
  rw [hlim_torus]; simp_rw [hcf_eq]; exact hkw.comp hτ_top

private noncomputable def logCosCharFun (u : ℝ) : ℂ :=
  ∫ θ : UnitAddCircle, Complex.exp ((u * logCosSq θ : ℝ) * Complex.I) ∂AddCircle.haarAddCircle

private lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma norm_logCosCharFun_le_one (u : ℝ) : ‖logCosCharFun u‖ ≤ 1 :=
  (norm_integral_le_integral_norm _).trans_eq <| by
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ Complex.norm_exp_ofReal_mul_I _)]; simp

private lemma norm_logCosCharFun_sub_quadratic_le (u : ℝ) :
    ‖logCosCharFun u - ((1 - Real.pi ^ 2 / 6 * u ^ 2 : ℝ) : ℂ)‖ ≤
      ((∫ θ : UnitAddCircle, |logCosSq θ| ^ 3 ∂AddCircle.haarAddCircle) / 6) * |u| ^ 3 := by
  have hint_exp : Integrable (fun θ : UnitAddCircle ↦
      Complex.exp ((u * logCosSq θ : ℝ) * Complex.I)) AddCircle.haarAddCircle :=
    Integrable.of_bound
      ((((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const).cexp.measurable.comp
        measurable_logCosSq).aestronglyMeasurable)
      1 (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hint_lin : Integrable (fun θ : UnitAddCircle ↦ ((u * logCosSq θ : ℝ) : ℂ) * Complex.I)
      AddCircle.haarAddCircle := by
    have h1 : Integrable (fun θ : UnitAddCircle ↦ u * logCosSq θ) AddCircle.haarAddCircle := by
      simpa only [pow_one] using (integrable_logCosSq_pow_signed 1).const_mul u
    exact (Complex.ofRealCLM.integrable_comp h1).mul_const Complex.I
  have hint_sq : Integrable (fun θ : UnitAddCircle ↦ (((u * logCosSq θ) ^ 2 / 2 : ℝ) : ℂ))
      AddCircle.haarAddCircle := by
    have h2 : Integrable (fun θ : UnitAddCircle ↦ (u * logCosSq θ) ^ 2 / 2)
        AddCircle.haarAddCircle := by
      rw [show (fun θ : UnitAddCircle ↦ (u * logCosSq θ) ^ 2 / 2) =
        fun θ ↦ (u ^ 2 / 2) * (logCosSq θ) ^ 2 from funext fun _ ↦ by ring]
      exact (integrable_logCosSq_pow_signed 2).const_mul (u ^ 2 / 2)
    exact Complex.ofRealCLM.integrable_comp h2
  have hint_add : Integrable (fun θ : UnitAddCircle ↦ (1 : ℂ) +
      ((u * logCosSq θ : ℝ) : ℂ) * Complex.I) AddCircle.haarAddCircle :=
    (integrable_const (1 : ℂ)).add hint_lin
  have hint_poly : Integrable (fun θ : UnitAddCircle ↦ (1 : ℂ) +
      ((u * logCosSq θ : ℝ) : ℂ) * Complex.I - (((u * logCosSq θ) ^ 2 / 2 : ℝ) : ℂ))
      AddCircle.haarAddCircle := hint_add.sub hint_sq
  have hpoly_int : ∫ θ : UnitAddCircle, ((1 : ℂ) + ((u * logCosSq θ : ℝ) : ℂ) * Complex.I -
      (((u * logCosSq θ) ^ 2 / 2 : ℝ) : ℂ)) ∂AddCircle.haarAddCircle =
      ((1 - Real.pi ^ 2 / 6 * u ^ 2 : ℝ) : ℂ) := by
    rw [integral_sub hint_add hint_sq, integral_add (integrable_const (1 : ℂ)) hint_lin,
      show ∫ _ : UnitAddCircle, (1 : ℂ) ∂AddCircle.haarAddCircle = 1 by simp,
      integral_mul_const, integral_ofReal_complex, integral_const_mul, integral_logCosSq,
      mul_zero, Complex.ofReal_zero, zero_mul, add_zero, integral_ofReal_complex,
      show (fun θ : UnitAddCircle ↦ (u * logCosSq θ) ^ 2 / 2) =
        fun θ ↦ (u ^ 2 / 2) * (logCosSq θ) ^ 2 from funext fun _ ↦ by ring,
      integral_const_mul, integral_logCosSq_sq]
    push_cast; ring
  have hcube : (fun θ : UnitAddCircle ↦ |u * logCosSq θ| ^ 3 / 6) =
      fun θ ↦ (|u| ^ 3 / 6) * |logCosSq θ| ^ 3 := funext fun θ ↦ by rw [abs_mul, mul_pow]; ring
  rw [← hpoly_int, logCosCharFun, ← integral_sub hint_exp hint_poly]
  calc
    ‖∫ θ : UnitAddCircle, (Complex.exp ((u * logCosSq θ : ℝ) * Complex.I) - ((1 : ℂ) +
        ((u * logCosSq θ : ℝ) : ℂ) * Complex.I - (((u * logCosSq θ) ^ 2 / 2 : ℝ) : ℂ)))
        ∂AddCircle.haarAddCircle‖
        ≤ ∫ θ : UnitAddCircle, ‖Complex.exp ((u * logCosSq θ : ℝ) * Complex.I) - ((1 : ℂ) +
            ((u * logCosSq θ : ℝ) : ℂ) * Complex.I - (((u * logCosSq θ) ^ 2 / 2 : ℝ) : ℂ))‖
            ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : UnitAddCircle, |u * logCosSq θ| ^ 3 / 6 ∂AddCircle.haarAddCircle :=
      integral_mono (hint_exp.sub hint_poly).norm
        (by rw [hcube]; exact (integrable_logCosSq_pow 3).const_mul _) fun θ ↦ by
          simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using
            ProbabilityTheory.norm_exp_mul_I_sub_quadratic_le_cube (u * logCosSq θ)
    _ = ((∫ θ : UnitAddCircle, |logCosSq θ| ^ 3 ∂AddCircle.haarAddCircle) / 6) * |u| ^ 3 := by
      rw [hcube, integral_const_mul]; ring

private lemma sum_abs_mul_div_sqrt_pow {L_B : ℕ} (g : Fin L_B → ℕ)
    (hg : 0 < ∑ j : Fin L_B, (g j : ℝ) ^ 2) (k : ℝ) (m : ℕ) :
    ∑ j : Fin L_B, |k * (g j : ℝ) / Real.sqrt (∑ i : Fin L_B, (g i : ℝ) ^ 2)| ^ m =
      |k| ^ m * integrableLyapunovRatio g (m : ℝ) := by
  set S : ℝ := ∑ i : Fin L_B, (g i : ℝ) ^ 2
  have hσ_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hg
  have hσm : (Real.sqrt S) ^ m = S ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (S ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul hg.le]
    congr 1; ring
  rw [integrableLyapunovRatio_def, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [abs_div, abs_mul, show |(g j : ℝ)| = (g j : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos hσ_pos, div_pow, mul_pow, hσm, Real.rpow_natCast]

/-- Gaussian limit theorem for free-fermion spectral form factors: under the degeneracy Lyapunov
condition `S_q^{L_B} → 0` for some `q > 2`, the torus pushforward laws of the normalized log-SFF
converge weakly to `N(0, π^2 / 3)`. -/
theorem thm_free_fermion_gaussian {L_B : ℕ → ℕ} (g : ∀ n, Fin (L_B n) → ℕ)
    (hg : ∀ n, 0 < ∑ j : Fin (L_B n), (g n j : ℝ) ^ 2)
    (hlyap : ∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ torusLaw (torusFreeFermionLogNorm (g n))
        (measurable_torusFreeFermionLogNorm (g n)))
      atTop (𝓝 freeFermionLimitGaussian) := by
  have hS3 := (tendsto_integrableLyapunovRatio_of_exists.mp hlyap) 3 (by norm_num)
  have hS4 := (tendsto_integrableLyapunovRatio_of_exists.mp hlyap) 4 (by norm_num)
  set M₃ : ℝ := ∫ θ : UnitAddCircle, |logCosSq θ| ^ 3 ∂AddCircle.haarAddCircle
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun k ↦ ?_
  have hcf_lim : charFun (freeFermionLimitGaussian : Measure ℝ) k =
      Complex.exp (-(((Real.pi ^ 2 / 6 * k ^ 2 : ℝ) : ℂ))) := by
    rw [coe_freeFermionLimitGaussian, charFun_gaussianReal]
    congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 3)]
    push_cast; ring
  rw [hcf_lim, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero, add_zero] using
      (hS3.const_mul (M₃ / 6 * |k| ^ 3)).add (hS4.const_mul (Real.pi ^ 4 / 72 * |k| ^ 4)))
  set S : ℝ := ∑ j : Fin (L_B n), (g n j : ℝ) ^ 2
  let u : Fin (L_B n) → ℝ := fun j ↦ k * (g n j : ℝ) / Real.sqrt S
  have hcf_n : charFun (torusLaw (torusFreeFermionLogNorm (g n))
      (measurable_torusFreeFermionLogNorm (g n)) : Measure ℝ) k =
      ∏ j : Fin (L_B n), logCosCharFun (u j) := by
    rw [charFun_apply, coe_torusLaw,
      integral_map (measurable_torusFreeFermionLogNorm (g n)).aemeasurable (by fun_prop),
      integral_congr_ae (Eventually.of_forall (cexp_inner_torusFreeFermionLogNorm (g n) k)),
      integral_prod_torusHaarMeasure (fun j v ↦
        Complex.exp ((u j * logCosSq v : ℝ) * Complex.I))]
    rfl
  have hexp_prod : Complex.exp (-(((Real.pi ^ 2 / 6 * k ^ 2 : ℝ) : ℂ))) =
      ∏ j : Fin (L_B n), Complex.exp (-(((Real.pi ^ 2 / 6 * u j ^ 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_sum]; congr 1; rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]; congr 1
    have hsum_u : ∑ j : Fin (L_B n), u j ^ 2 = k ^ 2 := by
      calc ∑ j : Fin (L_B n), u j ^ 2
          = (k ^ 2 / Real.sqrt S ^ 2) * S := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [u]; ring
        _ = k ^ 2 := by rw [Real.sq_sqrt (hg n).le, div_mul_cancel₀ _ (hg n).ne']
    exact_mod_cast (show Real.pi ^ 2 / 6 * k ^ 2 = ∑ j : Fin (L_B n), Real.pi ^ 2 / 6 * u j ^ 2 by
      rw [← Finset.mul_sum, hsum_u])
  rw [hcf_n, hexp_prod]
  have htele := TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.univ : Finset (Fin (L_B n)))
    (a := fun j ↦ logCosCharFun (u j))
    (b := fun j ↦ Complex.exp (-(((Real.pi ^ 2 / 6 * u j ^ 2 : ℝ) : ℂ))))
    (fun j _ ↦ norm_logCosCharFun_le_one (u j))
    (fun j _ ↦ by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hterm : ∀ j : Fin (L_B n),
      ‖logCosCharFun (u j) - Complex.exp (-(((Real.pi ^ 2 / 6 * u j ^ 2 : ℝ) : ℂ)))‖ ≤
        (M₃ / 6) * |u j| ^ 3 + (Real.pi ^ 4 / 72) * |u j| ^ 4 := fun j ↦ by
    set w : ℝ := Real.pi ^ 2 / 6 * u j ^ 2
    have h1 := norm_logCosCharFun_sub_quadratic_le (u j)
    have h2 : ‖((1 - w : ℝ) : ℂ) - Complex.exp (-(w : ℂ))‖ ≤ w ^ 2 / 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact ProbabilityTheory.abs_one_sub_sub_exp_neg_le (by positivity)
    have htri : ‖logCosCharFun (u j) - Complex.exp (-(w : ℂ))‖ ≤
        ‖logCosCharFun (u j) - ((1 - w : ℝ) : ℂ)‖ +
          ‖((1 - w : ℝ) : ℂ) - Complex.exp (-(w : ℂ))‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (logCosCharFun (u j) - ((1 - w : ℝ) : ℂ))
          (((1 - w : ℝ) : ℂ) - Complex.exp (-(w : ℂ)))
    have hw2 : w ^ 2 / 2 = Real.pi ^ 4 / 72 * |u j| ^ 4 := by
      have h4 : |u j| ^ 4 = u j ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      dsimp only [w]; rw [h4]; ring
    linarith
  have h3 := sum_abs_mul_div_sqrt_pow (g n) (hg n) k 3
  have h4 := sum_abs_mul_div_sqrt_pow (g n) (hg n) k 4
  norm_num at h3 h4
  calc ‖∏ j : Fin (L_B n), logCosCharFun (u j) -
        ∏ j : Fin (L_B n), Complex.exp (-(((Real.pi ^ 2 / 6 * u j ^ 2 : ℝ) : ℂ)))‖
      ≤ ∑ j : Fin (L_B n), ((M₃ / 6) * |u j| ^ 3 + (Real.pi ^ 4 / 72) * |u j| ^ 4) :=
        htele.trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = (M₃ / 6 * |k| ^ 3) * integrableLyapunovRatio (g n) 3 +
          (Real.pi ^ 4 / 72 * |k| ^ 4) * integrableLyapunovRatio (g n) 4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h4]; ring

lemma continuous_torusFreeFermionSff_rpow {L_B : ℕ} (g : Fin L_B → ℕ) :
    Continuous (fun θ : UnitAddTorus (Fin L_B) ↦
      (torusFreeFermionSff g θ) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹)) :=
  (Real.continuous_rpow_const (inv_nonneg.mpr (Real.sqrt_nonneg _))).comp
    (continuous_torusFreeFermionSff g)

lemma continuous_freeFermionSff_rpow {L_B : ℕ} (g : Fin L_B → ℕ) (ε : Fin L_B → ℝ) :
    Continuous (fun t : ℝ ↦
      (freeFermionSff g ε t) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹)) :=
  (Real.continuous_rpow_const (inv_nonneg.mpr (Real.sqrt_nonneg _))).comp
    (continuous_freeFermionSff g ε)

/-- Finite-time empirical weak convergence for the power-rescaled free-fermion SFF. -/
theorem tendsto_timeWindowLaw_freeFermionSff_rpow {L_B : ℕ} (g : Fin L_B → ℕ) {ε : Fin L_B → ℝ}
    (hε : LinearIndependent ℚ ε) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_top : Tendsto τ atTop atTop) :
    Tendsto
      (fun k ↦ timeWindowLaw
        (fun t : ℝ ↦ (freeFermionSff g ε t) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹))
        (continuous_freeFermionSff_rpow g ε).measurable (hτ_pos k))
      atTop
      (𝓝 (torusLaw
        (fun θ : UnitAddTorus (Fin L_B) ↦
          (torusFreeFermionSff g θ) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹))
        (continuous_torusFreeFermionSff_rpow g).measurable)) := by
  have hcomp :
      (fun θ : UnitAddTorus (Fin L_B) ↦
          (torusFreeFermionSff g θ) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹)) ∘
        torusFlow ε =
      fun t : ℝ ↦ (freeFermionSff g ε t) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹) :=
    funext fun t ↦ congrArg (· ^ _) (torusFreeFermionSff_torusFlow g ε t)
  simpa only [hcomp] using tendsto_timeWindowLaw_torusLaw hε _
    (continuous_torusFreeFermionSff_rpow g) hτ_pos hτ_top

private lemma ae_exp_torusFreeFermionLogNorm_eq_rpow {L_B : ℕ} (g : Fin L_B → ℕ) :
    (fun θ : UnitAddTorus (Fin L_B) ↦ Real.exp (torusFreeFermionLogNorm g θ))
      =ᵐ[torusHaarMeasure L_B]
    (fun θ : UnitAddTorus (Fin L_B) ↦
      (torusFreeFermionSff g θ) ^ ((Real.sqrt (∑ j : Fin L_B, (g j : ℝ) ^ 2))⁻¹)) := by
  have hsing :
      AddCircle.haarAddCircle ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
    rw [← volume_unitAddCircle_eq_haarAddCircle, ← Metric.closedBall_zero,
      AddCircle.volume_closedBall]; simp
  have hcoord : ∀ j : Fin L_B,
      ∀ᵐ θ ∂(torusHaarMeasure L_B), θ j ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun j ↦ by
    have hmp : MeasurePreserving (Function.eval j)
        (torusHaarMeasure L_B) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
      MeasureTheory.measurePreserving_eval
        (fun _ : Fin L_B ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) j
    rw [ae_iff, show {θ : UnitAddTorus (Fin L_B) | ¬ θ j ≠ ((1 / 2 : ℝ) : UnitAddCircle)} =
      (fun θ : UnitAddTorus (Fin L_B) ↦ θ j) ⁻¹'
        ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) by ext θ; simp,
      hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet, hsing]
  filter_upwards [ae_all_iff.mpr hcoord] with θ hθ
  have hpos_j : ∀ j : Fin L_B, 0 < ‖1 + fourier (-1 : ℤ) (θ j)‖ ^ 2 := fun j ↦
    lt_of_le_of_ne (sq_nonneg _) (norm_one_add_fourier_neg_one_sq_ne_zero (hθ j)).symm
  have hpos_sff : 0 < torusFreeFermionSff g θ :=
    Finset.prod_pos fun j _ ↦ by rw [pow_mul]; exact pow_pos (hpos_j j) _
  rw [Real.rpow_def_of_pos hpos_sff, torusFreeFermionLogNorm_def, mul_comm]; congr 2
  rw [torusFreeFermionSff_def,
    show ∏ j : Fin L_B, ‖1 + fourier (-1 : ℤ) (θ j)‖ ^ (2 * g j) =
      ∏ j : Fin L_B, (‖1 + fourier (-1 : ℤ) (θ j)‖ ^ 2) ^ (g j) from
      Finset.prod_congr rfl fun j _ ↦ pow_mul _ 2 (g j),
    Real.log_prod fun j _ ↦ (pow_pos (hpos_j j) _).ne']
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_pow, logCosSq_def]

/-- Log-normal limit theorem for free-fermion spectral form factors: under the degeneracy
Lyapunov condition, the torus pushforward laws of `S^(1 / √(∑_j g_j^2))` converge weakly to
`LogNormal(0, π^2 / 3)`. -/
theorem thm_free_fermion_logNormal {L_B : ℕ → ℕ} (g : ∀ n, Fin (L_B n) → ℕ)
    (hg : ∀ n, 0 < ∑ j : Fin (L_B n), (g n j : ℝ) ^ 2)
    (hlyap : ∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ torusLaw
        (fun θ : UnitAddTorus (Fin (L_B n)) ↦
          (torusFreeFermionSff (g n) θ) ^ ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹))
        (continuous_torusFreeFermionSff_rpow (g n)).measurable)
      atTop (𝓝 freeFermionLimitLogNormal) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (thm_free_fermion_gaussian g hg hlyap) Real.continuous_exp
  have hlim : freeFermionLimitGaussian.map Real.exp = freeFermionLimitLogNormal :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (TauCeti.Probability.logNormalMeasure_map_exp 0
        (Real.toNNReal (Real.pi ^ 2 / 3))).symm
  have hfn : ∀ n,
      (torusLaw (torusFreeFermionLogNorm (g n))
        (measurable_torusFreeFermionLogNorm (g n))).map Real.exp =
      torusLaw
        (fun θ : UnitAddTorus (Fin (L_B n)) ↦
          (torusFreeFermionSff (g n) θ) ^ ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹))
        (continuous_torusFreeFermionSff_rpow (g n)).measurable := fun n ↦
    ProbabilityMeasure.toMeasure_injective <| by
      change ((torusHaarMeasure (L_B n)).map (torusFreeFermionLogNorm (g n))).map Real.exp =
        (torusHaarMeasure (L_B n)).map _
      rw [Measure.map_map Real.continuous_exp.measurable
        (measurable_torusFreeFermionLogNorm (g n))]
      exact Measure.map_congr (ae_exp_torusFreeFermionLogNorm_eq_rpow (g n))
  rw [hlim] at hmap; simpa only [hfn] using hmap

/-! ### Exact integer moments for free-fermion spectra -/

private lemma two_cos_pow_two_mul_eq_sum (x : ℝ) (n : ℕ) :
    (((2 * Real.cos x) ^ (2 * n) : ℝ) : ℂ) =
      ∑ k : Fin (2 * n + 1), (Nat.choose (2 * n) k : ℂ) *
        Complex.exp (-(Complex.I * (2 * ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * x) : ℝ))) := by
  have hcos : ((2 * Real.cos x : ℝ) : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-((x : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, neg_mul]; ring
  rw [Complex.ofReal_pow, hcos, add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    mul_comm _ (Nat.choose _ _ : ℂ)]
  congr 2
  rw [show ((2 * n - (k : ℕ) : ℕ) : ℂ) = 2 * (n : ℂ) - (k : ℂ) by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp k.isLt), Nat.cast_mul, Nat.cast_ofNat]]
  push_cast; ring

/-- Exact integer moments of the infinite-temperature free-fermion SFF: for `ℚ`-linearly
independent `ε` with degeneracies `g`, the infinite time average of `freeFermionSff g ε t ^ M`
equals `∏_j Nat.choose (2 * g_j * M) (g_j * M)`. -/
theorem thm_moments_free {L_B : ℕ} (g : Fin L_B → ℕ) {ε : Fin L_B → ℝ}
    (hε : LinearIndependent ℚ ε) (M : ℕ) :
    HasTimeAvg (fun t : ℝ ↦ freeFermionSff g ε t ^ M)
      (∏ j : Fin L_B, (Nat.choose (2 * g j * M) (g j * M) : ℝ)) := by
  classical
  let K := ∀ j : Fin L_B, Fin (2 * g j * M + 1)
  let c : K → ℂ := fun k ↦ ∏ j : Fin L_B, (Nat.choose (2 * g j * M) (k j) : ℂ)
  let ω : K → ℝ := fun k ↦ ∑ j : Fin L_B, ((((g j * M : ℤ) - (k j : ℤ) : ℤ) : ℝ) * ε j)
  have hexpand : ∀ t : ℝ, ((freeFermionSff g ε t ^ M : ℝ) : ℂ) =
      ∑ k : K, c k * Complex.exp (-(Complex.I * (t : ℂ) * (ω k : ℂ))) := fun t ↦ by
    rw [freeFermionSff_def, ← Finset.prod_pow, Complex.ofReal_prod]
    have hfac : ∏ j : Fin L_B, ((((2 * Real.cos (t * ε j / 2)) ^ (2 * g j)) ^ M : ℝ) : ℂ) =
        ∏ j : Fin L_B, ∑ k : Fin (2 * g j * M + 1), (Nat.choose (2 * g j * M) k : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) *
            (((((g j * M : ℤ) - (k : ℤ) : ℤ) : ℝ) * ε j : ℝ) : ℂ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, show 2 * g j * M = 2 * (g j * M) by ring,
        two_cos_pow_two_mul_eq_sum (t * ε j / 2) (g j * M)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; push_cast; ring
    rw [hfac, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 2
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; dsimp only [ω]; push_cast; rfl
  have havg_c := HasTimeAvg.finset_sum (Finset.univ : Finset K)
    (fun k _ ↦ (hasTimeAvg_cexp_neg_I_mul (ω k)).const_mul_complex (c k))
    (fun k _ T _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
      c k * Complex.exp (-(Complex.I * (t : ℂ) * (ω k : ℂ)))).intervalIntegrable 0 T)
  let k₀ : K := fun j ↦ ⟨g j * M, by rw [mul_assoc, two_mul]; omega⟩
  have hω_zero : ∀ k : K, ω k = 0 ↔ k = k₀ := fun k ↦ by
    refine ⟨fun hsum ↦ ?_, fun h ↦ by subst h; simp [ω, k₀]⟩
    have hq : ∑ j : Fin L_B, ((((g j * M : ℤ) - (k j : ℤ) : ℤ) : ℚ) • ε j) = 0 := by
      simpa only [Rat.smul_def, Rat.cast_intCast, ω] using hsum
    have hcoeff := (Fintype.linearIndependent_iff.mp hε)
      (fun j ↦ (((g j * M : ℤ) - (k j : ℤ) : ℤ) : ℚ)) hq
    funext j; apply Fin.ext
    exact (Int.ofNat.inj (sub_eq_zero.mp (Int.cast_eq_zero.mp (hcoeff j)))).symm
  have hsum_val : ∑ k : K, c k * (if ω k = 0 then (1 : ℂ) else 0) =
      ((∏ j : Fin L_B, (Nat.choose (2 * g j * M) (g j * M) : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single k₀]
    · simp [hω_zero, c, k₀, Complex.ofReal_prod]
    · intro k _ hk; simp [show ω k ≠ 0 from fun h ↦ hk ((hω_zero k).mp h)]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum_val] at havg_c
  have havg_cast : HasTimeAvg (fun t : ℝ ↦ ((freeFermionSff g ε t ^ M : ℝ) : ℂ))
      ((∏ j : Fin L_B, (Nat.choose (2 * g j * M) (g j * M) : ℝ) : ℝ) : ℂ) := by
    simpa only [← hexpand] using havg_c
  simpa only [Complex.ofReal_re] using havg_cast.re (fun T _ ↦
    (Complex.continuous_ofReal.comp
      ((continuous_freeFermionSff g ε).pow M)).intervalIntegrable 0 T)

/-- Non-degenerate `M = 1` moment corollary: the infinite time average equals `2 ^ L`. -/
theorem thm_moments_free_nondegenerate_one {L : ℕ} {ε : Fin L → ℝ}
    (hε : LinearIndependent ℚ ε) :
    HasTimeAvg (fun t : ℝ ↦ freeFermionSff (fun _ : Fin L ↦ 1) ε t) ((2 : ℝ) ^ L) := by
  have h := thm_moments_free (fun _ : Fin L ↦ 1) hε 1
  simp only [pow_one, mul_one] at h
  rwa [show ∏ _j : Fin L, (Nat.choose 2 1 : ℝ) = (2 : ℝ) ^ L by norm_num] at h

/-- Matrix-Hamiltonian limit theorem for free-fermion spectral form factors: for a sequence of
arbitrary Hermitian free-fermion Hamiltonians `H_n` on `2^(L n)`-dimensional Hilbert spaces whose
eigenvalues match `E₀ n + ∑_k m_k Λ_{n,k}` (`m ∈ {0, 1}^{L n}`) and whose distinct one-particle
levels `ε n` have degeneracies `g n` satisfying the degeneracy Lyapunov condition, the finite-time
empirical distributions of `log ‖tr(exp(-i t H_n))‖² / √(∑_j g_{n,j}²)` and
`‖tr(exp(-i t H_n))‖^(2 / √(∑_j g_{n,j}²))` converge weakly to their torus laws, which converge
weakly to `N(0, π² / 3)` and `LogNormal(0, π² / 3)` respectively. -/
theorem thm_free_fermion_hamiltonian {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (H : ∀ n, Matrix (ι n) (ι n) ℂ)
    (hH : ∀ n, (H n).IsHermitian) {L L_B : ℕ → ℕ} (E₀ : ℕ → ℝ)
    (Λ : ∀ n, Fin (L n) → ℝ) (g : ∀ n, Fin (L_B n) → ℕ) (ε : ∀ n, Fin (L_B n) → ℝ)
    (φ : ∀ n, Fin (L n) → Fin (L_B n))
    (hSpec : ∀ n, ∃ e : (Fin (L n) → Bool) ≃ ι n,
      ∀ m : Fin (L n) → Bool, (hH n).eigenvalues (e m) = freeFermionEnergy (E₀ n) (Λ n) m)
    (hΛ : ∀ n k, Λ n k = ε n (φ n k))
    (hg_card : ∀ n j, (Finset.univ.filter fun k ↦ φ n k = j).card = g n j)
    (hε : ∀ n, LinearIndependent ℚ (ε n))
    (hg_pos : ∀ n, 0 < ∑ j : Fin (L_B n), (g n j : ℝ) ^ 2)
    (hlyap : ∃ q > 2, Tendsto (fun n ↦ integrableLyapunovRatio (g n) q) atTop (𝓝 0)) :
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto
        (fun k ↦ timeWindowLaw
          (fun t : ℝ ↦ Real.log (‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2) /
            Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))
          (by
            have heq : (fun t : ℝ ↦ Real.log
                (‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2) /
                Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2)) =
                freeFermionLogNorm (g n) (ε n) := funext fun t ↦ by
              rw [trace_exp_freeFermionHamiltonian (hH n) (E₀ n) (Λ n) (hSpec n),
                norm_freeFermionPartition_sq_eq_freeFermionSff (E₀ n) (Λ n) (g n) (ε n) (φ n)
                  (hΛ n) (hg_card n) t, freeFermionLogNorm_def]
            rw [heq]; exact measurable_freeFermionLogNorm (g n) (ε n))
          (hτ_pos k))
        atTop
        (𝓝 (torusLaw (torusFreeFermionLogNorm (g n))
          (measurable_torusFreeFermionLogNorm (g n))))) ∧
    Tendsto
      (fun n ↦ torusLaw (torusFreeFermionLogNorm (g n))
        (measurable_torusFreeFermionLogNorm (g n)))
      atTop (𝓝 freeFermionLimitGaussian) ∧
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto
        (fun k ↦ timeWindowLaw
          (fun t : ℝ ↦ (‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2) ^
            ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹))
          (by
            have heq : (fun t : ℝ ↦
                (‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2) ^
                ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹)) =
                fun t : ℝ ↦ (freeFermionSff (g n) (ε n) t) ^
                  ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹) := funext fun t ↦ by
              rw [trace_exp_freeFermionHamiltonian (hH n) (E₀ n) (Λ n) (hSpec n),
                norm_freeFermionPartition_sq_eq_freeFermionSff (E₀ n) (Λ n) (g n) (ε n) (φ n)
                  (hΛ n) (hg_card n) t]
            rw [heq]; exact (continuous_freeFermionSff_rpow (g n) (ε n)).measurable)
          (hτ_pos k))
        atTop
        (𝓝 (torusLaw
          (fun θ : UnitAddTorus (Fin (L_B n)) ↦
            (torusFreeFermionSff (g n) θ) ^ ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹))
          (continuous_torusFreeFermionSff_rpow (g n)).measurable))) ∧
    Tendsto
      (fun n ↦ torusLaw
        (fun θ : UnitAddTorus (Fin (L_B n)) ↦
          (torusFreeFermionSff (g n) θ) ^ ((Real.sqrt (∑ j : Fin (L_B n), (g n j : ℝ) ^ 2))⁻¹))
        (continuous_torusFreeFermionSff_rpow (g n)).measurable)
      atTop (𝓝 freeFermionLimitLogNormal) := by
  refine ⟨fun n τ hτ_pos hτ_top ↦ ?_, thm_free_fermion_gaussian g hg_pos hlyap,
    fun n τ hτ_pos hτ_top ↦ ?_, thm_free_fermion_logNormal g hg_pos hlyap⟩
  · have hbridge : ∀ t : ℝ,
        ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2 =
          freeFermionSff (g n) (ε n) t := fun t ↦ by
      rw [trace_exp_freeFermionHamiltonian (hH n) (E₀ n) (Λ n) (hSpec n),
        norm_freeFermionPartition_sq_eq_freeFermionSff (E₀ n) (Λ n) (g n) (ε n) (φ n)
          (hΛ n) (hg_card n) t]
    simpa only [hbridge, ← freeFermionLogNorm_def] using
      tendsto_timeWindowLaw_freeFermionLogNorm (g n) (hε n) hτ_pos hτ_top
  · have hbridge : ∀ t : ℝ,
        ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H n)).trace‖ ^ 2 =
          freeFermionSff (g n) (ε n) t := fun t ↦ by
      rw [trace_exp_freeFermionHamiltonian (hH n) (E₀ n) (Λ n) (hSpec n),
        norm_freeFermionPartition_sq_eq_freeFermionSff (E₀ n) (Λ n) (g n) (ε n) (φ n)
          (hΛ n) (hg_card n) t]
    simpa only [hbridge] using
      tendsto_timeWindowLaw_freeFermionSff_rpow (g n) (hε n) hτ_pos hτ_top

/-- Matrix-Hamiltonian exact integer moments for free-fermion spectral form factors: for any
Hermitian free-fermion Hamiltonian `H` on a `2^L`-dimensional Hilbert space whose eigenvalues match
`E_n = E₀ + ∑_k n_k Λ_k` and whose distinct one-particle levels `ε` (`LinearIndependent ℚ ε`) have
degeneracies `g`, the `2M`-th infinite-time moment of `‖tr(exp(-i t H))‖` equals
`∏_j Nat.choose (2 * g_j * M) (g_j * M)`. -/
theorem thm_moments_free_hamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E₀ : ℝ) {L L_B : ℕ}
    (Λ : Fin L → ℝ) (g : Fin L_B → ℕ) {ε : Fin L_B → ℝ} (φ : Fin L → Fin L_B)
    (hSpec : ∃ e : (Fin L → Bool) ≃ ι,
      ∀ m : Fin L → Bool, hH.eigenvalues (e m) = freeFermionEnergy E₀ Λ m)
    (hΛ : ∀ k, Λ k = ε (φ k))
    (hg : ∀ j, (Finset.univ.filter fun k ↦ φ k = j).card = g j)
    (hε : LinearIndependent ℚ ε) (M : ℕ) :
    HasTimeAvg
      (fun t : ℝ ↦ ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)).trace‖ ^ (2 * M))
      (∏ j : Fin L_B, (Nat.choose (2 * g j * M) (g j * M) : ℝ)) := by
  have hbridge : ∀ t : ℝ,
      ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)).trace‖ ^ (2 * M) =
        freeFermionSff g ε t ^ M := fun t ↦ by
    rw [pow_mul, trace_exp_freeFermionHamiltonian hH E₀ Λ hSpec,
      norm_freeFermionPartition_sq_eq_freeFermionSff E₀ Λ g ε φ hΛ hg t]
  simpa only [hbridge] using thm_moments_free g hε M

end Papers.arxiv_2505_05199
