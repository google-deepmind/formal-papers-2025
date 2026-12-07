module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_17702.ChannelModel
public import Papers.arxiv_2502_17702.ZakharovShabat
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Additive Amplifier Noise Covariance Structure and Gordon–Haus Factorization

Formalization of multi-amplifier Gordon–Haus perturbation algebra, Appendix A white-noise
covariance integrals (with finite-mode and full-`L²` proper complex Gaussian witnesses), and the
block-shear Schur-complement and determinant factorizations of the noise covariance matrix from
Kazakopoulos and Moustakas (`arXiv:2502.17702v1`, Sec. 3, Sec. 6, Appendix A).

## Main declarations

* `ιScat`, `ιSol`, `card_ιScat`, `card_ιSol`: scattering-data and soliton-only index types.
* `gordonHausD1`, `totalCov`, `noGHMeanCov`, `noPropTotalCov`, `noPropReducedCov`,
  `gordonHausVariance`, `det_noPropTotalCov_eq_reduced`, `det_noPropReducedCov_schur`,
  `posDef_noPropReducedCov`, `ampCov`, `ampCov_eq_fromBlocks`, `det_ampCov_of_jacobian`.
-/

public section

namespace Papers.arxiv_2502_17702

open Complex Filter Matrix MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace

/-! ### 1. Multi-Amplifier Gordon–Haus Perturbation Algebra -/

section GordonHausPerturbation

/-- Distance-dependent Gordon–Haus coupling weight `α_k = 8 (K - 1 - k) L_s`. -/
def gordonHausAlpha (K : ℕ) (Ls : ℝ) (k : Fin K) : ℝ := 8 * ((K - 1 - k.val : ℕ) : ℝ) * Ls

theorem gordonHausAlpha_def (K : ℕ) (Ls : ℝ) :
    gordonHausAlpha K Ls = fun k ↦ 8 * ((K - 1 - k.val : ℕ) : ℝ) * Ls := by rfl

@[simp] theorem gordonHausAlpha_apply (K : ℕ) (Ls : ℝ) (k : Fin K) :
    gordonHausAlpha K Ls k = 8 * ((K - 1 - k.val : ℕ) : ℝ) * Ls := by rfl

theorem gordonHausAlpha_nonneg {K : ℕ} {Ls : ℝ} (hLs : 0 ≤ Ls) (k : Fin K) :
    0 ≤ gordonHausAlpha K Ls k := by rw [gordonHausAlpha_apply]; positivity

/-- Accumulated canonical position variation `δμ_n` across `K` amplifiers. -/
def muPertSum {K : ℕ} (dmu0 dlam0 : Fin K → ℂ) (a0Ratio lam0 : ℂ) (Ls : ℝ) : ℂ :=
  ∑ k : Fin K, (dmu0 k - a0Ratio * dlam0 k) - 4 * I * (Ls : ℂ) * ∑ k : Fin K,
    ((lam0 + ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val), dlam0 j) ^ 2 - lam0 ^ 2)

theorem muPertSum_def {K : ℕ} (dmu0 dlam0 : Fin K → ℂ) (a0Ratio lam0 : ℂ) (Ls : ℝ) :
    muPertSum dmu0 dlam0 a0Ratio lam0 Ls = ∑ k : Fin K, (dmu0 k - a0Ratio * dlam0 k) - 4 * I *
      (Ls : ℂ) * ∑ k : Fin K, ((lam0 + ∑ j ∈ Finset.univ.filter
        (fun j : Fin K ↦ j.val < k.val), dlam0 j) ^ 2 - lam0 ^ 2) := by rfl

theorem muPertSum_eq_logBDetEvol {K : ℕ} (dmu0 dlam0 : Fin K → ℂ) (a0Ratio lam0 : ℂ) (Ls : ℝ) :
    muPertSum dmu0 dlam0 a0Ratio lam0 Ls = ∑ k : Fin K, (dmu0 k - a0Ratio * dlam0 k) +
      ∑ k : Fin K, (logBDetEvol 0 (lam0 + ∑ j ∈ Finset.univ.filter
        (fun j : Fin K ↦ j.val < k.val), dlam0 j) (Ls : ℂ) - logBDetEvol 0 lam0 (Ls : ℂ)) := by
  rw [muPertSum_def, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [logBDetEvol_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearized `k`-th amplifier contribution `δμ_k = δμ_k^0 - (i α_k λ_0 + A_0) δλ_k^0`. -/
def linearizedAmpMu {K : ℕ} (dmu0 dlam0 : Fin K → ℂ) (a0Ratio lam0 : ℂ) (Ls : ℝ)
    (k : Fin K) : ℂ := dmu0 k - (I * (gordonHausAlpha K Ls k : ℂ) * lam0 + a0Ratio) * dlam0 k

theorem linearizedAmpMu_def {K : ℕ} (dmu0 dlam0 : Fin K → ℂ) (a0Ratio lam0 : ℂ) (Ls : ℝ)
    (k : Fin K) : linearizedAmpMu dmu0 dlam0 a0Ratio lam0 Ls k =
      dmu0 k - (I * (gordonHausAlpha K Ls k : ℂ) * lam0 + a0Ratio) * dlam0 k := by rfl

/-- Exact triangular double-sum reordering identity over `Fin K`. -/
theorem sum_sum_lt_eq {K : ℕ} (dlam0 : Fin K → ℂ) :
    ∑ k : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val), dlam0 j =
      ∑ j : Fin K, ((K - 1 - j.val : ℕ) : ℂ) * dlam0 j := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilter : (Finset.univ.filter (fun k : Fin K ↦ j.val < k.val)).card = K - 1 - j.val := by
    have himg : (Finset.univ.filter (fun k : Fin K ↦ j.val < k.val)).image Fin.val =
        Finset.Ico (j.val + 1) K := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨fun ⟨k, hk, he⟩ ↦ he ▸ ⟨hk, k.isLt⟩, fun ⟨hm1, hm2⟩ ↦ ⟨⟨m, hm2⟩, hm1, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilter]

/-- Separation of `muPertSum` into its linearized Gordon–Haus sum and quadratic remainder. -/
theorem muPertSum_eq_linearizedAmpMu_sub {K : ℕ} (dmu0 dlam0 : Fin K → ℂ) (a0Ratio lam0 : ℂ)
    (Ls : ℝ) : muPertSum dmu0 dlam0 a0Ratio lam0 Ls =
      (∑ k : Fin K, linearizedAmpMu dmu0 dlam0 a0Ratio lam0 Ls k) - 4 * I * (Ls : ℂ) * ∑ k : Fin K,
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val), dlam0 j) ^ 2 := by
  have hsq : ∑ k : Fin K, ((lam0 + ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
      dlam0 j) ^ 2 - lam0 ^ 2) = 2 * lam0 * ∑ k : Fin K,
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val), dlam0 j + ∑ k : Fin K,
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val), dlam0 j) ^ 2 := by
    have hpt (k : Fin K) : (lam0 + ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
        dlam0 j) ^ 2 - lam0 ^ 2 = 2 * lam0 * (∑ j ∈ Finset.univ.filter
        (fun j : Fin K ↦ j.val < k.val), dlam0 j) + (∑ j ∈ Finset.univ.filter
        (fun j : Fin K ↦ j.val < k.val), dlam0 j) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.mul_sum]
  rw [muPertSum_def, hsq, sum_sum_lt_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [linearizedAmpMu_def, gordonHausAlpha_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib]
  rw [show (∑ k : Fin K, 4 * I * (Ls : ℂ) * (2 * lam0 * (((K - 1 - k.val : ℕ) : ℂ) * dlam0 k))) =
    ∑ k : Fin K, I * (8 * ((K - 1 - k.val : ℕ) : ℂ) * (Ls : ℂ)) * lam0 * dlam0 k from
    Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

end GordonHausPerturbation

/-! ### 2. Proper White-Noise Covariance, Non-Vacuity, and Appendix A Entries -/

section AppendixACovariance

/-- The `ℂ`-submodule of `L²(ℝ; ℂ)` representatives `f : ℝ → ℂ` (`MemLp f 2 volume`). -/
def l2FunSubmodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {f : ℝ → ℂ | MemLp f 2 volume}
  add_mem' hf hg := hf.add hg
  zero_mem' := MemLp.zero
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_l2FunSubmodule_iff {f : ℝ → ℂ} :
    f ∈ l2FunSubmodule ↔ MemLp f 2 volume := Iff.rfl

/-- Proper complex white-noise covariance predicate restricted to a `ℂ`-submodule `V`. -/
def IsProperWhiteNoiseCovOn {Ω : Type*} [MeasurableSpace Ω] (V : Submodule ℂ (ℝ → ℂ))
    (εSq : ℝ) (W : (ℝ → ℂ) → Ω → ℂ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ f ∈ V, MemLp f 2 volume) ∧ (∀ f ∈ V, MemLp (W f) 2 P) ∧
  (∀ f ∈ V, ∀ g ∈ V, ∀ ω, W (fun t ↦ f t + g t) ω = W f ω + W g ω) ∧
  (∀ (c : ℂ), ∀ f ∈ V, ∀ ω, W (fun t ↦ c * f t) ω = c * W f ω) ∧
  (∀ f ∈ V, ∫ ω, W f ω ∂P = 0) ∧
  (∀ f ∈ V, ∀ g ∈ V, ∫ ω, W f ω * star (W g ω) ∂P = (εSq : ℂ) * ∫ t, f t * star (g t)) ∧
  (∀ f ∈ V, ∀ g ∈ V, ∫ ω, W f ω * W g ω ∂P = 0)

/-- Full proper complex white-noise covariance predicate on `MemLp · 2 volume` (`L²(ℝ; ℂ)`). -/
def IsProperWhiteNoiseCov {Ω : Type*} [MeasurableSpace Ω] (εSq : ℝ) (W : (ℝ → ℂ) → Ω → ℂ)
    (P : Measure Ω) : Prop := IsProperWhiteNoiseCovOn l2FunSubmodule εSq W P

theorem isProperWhiteNoiseCov_iff {Ω : Type*} [MeasurableSpace Ω] (εSq : ℝ)
    (W : (ℝ → ℂ) → Ω → ℂ) (P : Measure Ω) :
    IsProperWhiteNoiseCov εSq W P ↔ IsProperWhiteNoiseCovOn l2FunSubmodule εSq W P := Iff.rfl

/-- Scattering noise perturbation functional `∫ (A(t) δu*(t) + B(t) δu(t)) dt`. -/
def pertPair {Ω : Type*} (W : (ℝ → ℂ) → Ω → ℂ) (A B : ℝ → ℂ) (ω : Ω) : ℂ :=
  star (W (fun t ↦ star (A t)) ω) + W B ω

theorem pertPair_def {Ω : Type*} (W : (ℝ → ℂ) → Ω → ℂ) (A B : ℝ → ℂ) :
    pertPair W A B = fun ω ↦ star (W (fun t ↦ star (A t)) ω) + W B ω := by rfl

@[simp] theorem pertPair_apply {Ω : Type*} (W : (ℝ → ℂ) → Ω → ℂ) (A B : ℝ → ℂ) (ω : Ω) :
    pertPair W A B ω = star (W (fun t ↦ star (A t)) ω) + W B ω := by rfl

private lemma integral_star_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (f g : Ω → ℂ) :
    ∫ ω, star (f ω) * g ω ∂P = ∫ ω, g ω * star (f ω) ∂P :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integral_star_mul_star_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (h0 : ∫ ω, f ω * g ω ∂P = 0) : ∫ ω, star (f ω) * star (g ω) ∂P = 0 := by
  have hfun : (fun ω ↦ star (f ω) * star (g ω)) = fun ω ↦ starRingEnd ℂ (f ω * g ω) := by
    ext ω; simp only [Complex.star_def, map_mul]
  rw [hfun, integral_conj, h0, map_zero]

/-- General covariance identity on a subspace `V`. -/
theorem integral_pertPair_mul_star_on {Ω : Type*} [MeasurableSpace Ω]
    {V : Submodule ℂ (ℝ → ℂ)} {εSq : ℝ} {W : (ℝ → ℂ) → Ω → ℂ} {P : Measure Ω}
    (hW : IsProperWhiteNoiseCovOn V εSq W P) {A₁ B₁ A₂ B₂ : ℝ → ℂ}
    (hA₁ : (fun t ↦ star (A₁ t)) ∈ V) (hB₁ : B₁ ∈ V) (hA₂ : (fun t ↦ star (A₂ t)) ∈ V)
    (hB₂ : B₂ ∈ V) : ∫ ω, pertPair W A₁ B₁ ω * star (pertPair W A₂ B₂ ω) ∂P =
      (εSq : ℂ) * ∫ t, (A₁ t * star (A₂ t) + B₁ t * star (B₂ t)) := by
  rcases hW with ⟨_, hL2, hP, _, _, _, hcov, hpseudo⟩
  have h1 := hP _ hA₁; have h2 := hP _ hB₁; have h3 := hP _ hA₂; have h4 := hP _ hB₂
  have hi13 : Integrable (fun ω ↦ star (W (fun t ↦ star (A₁ t)) ω) * W (fun t ↦ star (A₂ t)) ω) P :=
    h1.star.integrable_mul h3
  have hi14 : Integrable (fun ω ↦ star (W (fun t ↦ star (A₁ t)) ω) * star (W B₂ ω)) P :=
    h1.star.integrable_mul h4.star
  have hi23 : Integrable (fun ω ↦ W B₁ ω * W (fun t ↦ star (A₂ t)) ω) P := h2.integrable_mul h3
  have hi24 : Integrable (fun ω ↦ W B₁ ω * star (W B₂ ω)) P := h2.integrable_mul h4.star
  have hi12 : Integrable (fun ω ↦ star (W (fun t ↦ star (A₁ t)) ω) * W (fun t ↦ star (A₂ t)) ω +
      star (W (fun t ↦ star (A₁ t)) ω) * star (W B₂ ω)) P := hi13.add hi14
  have hi34 : Integrable (fun ω ↦ W B₁ ω * W (fun t ↦ star (A₂ t)) ω +
      W B₁ ω * star (W B₂ ω)) P := hi23.add hi24
  have hsplit : (fun ω ↦ pertPair W A₁ B₁ ω * star (pertPair W A₂ B₂ ω)) = fun ω ↦
      (star (W (fun t ↦ star (A₁ t)) ω) * W (fun t ↦ star (A₂ t)) ω + star (W (fun t ↦
        star (A₁ t)) ω) * star (W B₂ ω)) + (W B₁ ω * W (fun t ↦ star (A₂ t)) ω +
        W B₁ ω * star (W B₂ ω)) := by ext ω; simp only [pertPair_apply, star_add, star_star]; ring
  rw [hsplit, integral_add hi12 hi34, integral_add hi13 hi14, integral_add hi23 hi24,
    integral_star_mul_eq, hcov _ hA₂ _ hA₁, integral_star_mul_star_eq_zero (hpseudo _ hA₁ _ hB₂),
    hpseudo _ hB₁ _ hA₂, hcov _ hB₁ _ hB₂, add_zero, zero_add, ← mul_add]
  have hA1 : MemLp A₁ 2 volume := by convert (hL2 _ hA₁).star using 1; ext t; simp
  have hA2 : MemLp A₂ 2 volume := by convert (hL2 _ hA₂).star using 1; ext t; simp
  have hAA : Integrable (fun t ↦ A₁ t * star (A₂ t)) volume := hA1.integrable_mul hA2.star
  have hBB : Integrable (fun t ↦ B₁ t * star (B₂ t)) volume :=
    (hL2 _ hB₁).integrable_mul (hL2 _ hB₂).star
  rw [show (fun t ↦ star (A₂ t) * star (star (A₁ t))) = fun t ↦ A₁ t * star (A₂ t) by
    ext t; simp [mul_comm], ← integral_add hAA hBB]

/-- General pseudocovariance identity on a subspace `V`. -/
theorem integral_pertPair_mul_on {Ω : Type*} [MeasurableSpace Ω]
    {V : Submodule ℂ (ℝ → ℂ)} {εSq : ℝ} {W : (ℝ → ℂ) → Ω → ℂ} {P : Measure Ω}
    (hW : IsProperWhiteNoiseCovOn V εSq W P) {A₁ B₁ A₂ B₂ : ℝ → ℂ}
    (hA₁ : (fun t ↦ star (A₁ t)) ∈ V) (hB₁ : B₁ ∈ V) (hA₂ : (fun t ↦ star (A₂ t)) ∈ V)
    (hB₂ : B₂ ∈ V) : ∫ ω, pertPair W A₁ B₁ ω * pertPair W A₂ B₂ ω ∂P =
      (εSq : ℂ) * ∫ t, (A₁ t * B₂ t + B₁ t * A₂ t) := by
  rcases hW with ⟨_, hL2, hP, _, _, _, hcov, hpseudo⟩
  have h1 := hP _ hA₁; have h2 := hP _ hB₁; have h3 := hP _ hA₂; have h4 := hP _ hB₂
  have hi13 : Integrable (fun ω ↦ star (W (fun t ↦ star (A₁ t)) ω) *
      star (W (fun t ↦ star (A₂ t)) ω)) P := h1.star.integrable_mul h3.star
  have hi14 : Integrable (fun ω ↦ star (W (fun t ↦ star (A₁ t)) ω) * W B₂ ω) P :=
    h1.star.integrable_mul h4
  have hi23 : Integrable (fun ω ↦ W B₁ ω * star (W (fun t ↦ star (A₂ t)) ω)) P :=
    h2.integrable_mul h3.star
  have hi24 : Integrable (fun ω ↦ W B₁ ω * W B₂ ω) P := h2.integrable_mul h4
  have hi12 : Integrable (fun ω ↦ star (W (fun t ↦ star (A₁ t)) ω) *
      star (W (fun t ↦ star (A₂ t)) ω) + star (W (fun t ↦ star (A₁ t)) ω) * W B₂ ω) P :=
    hi13.add hi14
  have hi34 : Integrable (fun ω ↦ W B₁ ω * star (W (fun t ↦ star (A₂ t)) ω) +
      W B₁ ω * W B₂ ω) P := hi23.add hi24
  have hsplit : (fun ω ↦ pertPair W A₁ B₁ ω * pertPair W A₂ B₂ ω) = fun ω ↦
      (star (W (fun t ↦ star (A₁ t)) ω) * star (W (fun t ↦ star (A₂ t)) ω) +
        star (W (fun t ↦ star (A₁ t)) ω) * W B₂ ω) +
        (W B₁ ω * star (W (fun t ↦ star (A₂ t)) ω) + W B₁ ω * W B₂ ω) := by
    ext ω; simp only [pertPair_apply]; ring
  rw [hsplit, integral_add hi12 hi34, integral_add hi13 hi14, integral_add hi23 hi24,
    integral_star_mul_star_eq_zero (hpseudo _ hA₁ _ hA₂), integral_star_mul_eq,
    hcov _ hB₂ _ hA₁, hcov _ hB₁ _ hA₂, hpseudo _ hB₁ _ hB₂, zero_add, add_zero, ← mul_add]
  have hA1 : MemLp A₁ 2 volume := by convert (hL2 _ hA₁).star using 1; ext t; simp
  have hA2 : MemLp A₂ 2 volume := by convert (hL2 _ hA₂).star using 1; ext t; simp
  have hAB : Integrable (fun t ↦ A₁ t * B₂ t) volume := hA1.integrable_mul (hL2 _ hB₂)
  have hBA : Integrable (fun t ↦ B₁ t * A₂ t) volume := (hL2 _ hB₁).integrable_mul hA2
  rw [show (fun t ↦ B₂ t * star (star (A₁ t))) = fun t ↦ A₁ t * B₂ t by ext t; simp [mul_comm],
    show (fun t ↦ B₁ t * star (star (A₂ t))) = fun t ↦ B₁ t * A₂ t by ext t; simp,
    ← integral_add hAB hBA]

theorem integral_pertPair_mul_star {Ω : Type*} [MeasurableSpace Ω] {εSq : ℝ}
    {W : (ℝ → ℂ) → Ω → ℂ} {P : Measure Ω} (hW : IsProperWhiteNoiseCov εSq W P)
    {A₁ B₁ A₂ B₂ : ℝ → ℂ} (hA₁ : MemLp A₁ 2 volume) (hB₁ : MemLp B₁ 2 volume)
    (hA₂ : MemLp A₂ 2 volume) (hB₂ : MemLp B₂ 2 volume) :
    ∫ ω, pertPair W A₁ B₁ ω * star (pertPair W A₂ B₂ ω) ∂P =
      (εSq : ℂ) * ∫ t, (A₁ t * star (A₂ t) + B₁ t * star (B₂ t)) :=
  integral_pertPair_mul_star_on hW hA₁.star hB₁ hA₂.star hB₂

theorem integral_pertPair_mul {Ω : Type*} [MeasurableSpace Ω] {εSq : ℝ}
    {W : (ℝ → ℂ) → Ω → ℂ} {P : Measure Ω} (hW : IsProperWhiteNoiseCov εSq W P)
    {A₁ B₁ A₂ B₂ : ℝ → ℂ} (hA₁ : MemLp A₁ 2 volume) (hB₁ : MemLp B₁ 2 volume)
    (hA₂ : MemLp A₂ 2 volume) (hB₂ : MemLp B₂ 2 volume) :
    ∫ ω, pertPair W A₁ B₁ ω * pertPair W A₂ B₂ ω ∂P =
      (εSq : ℂ) * ∫ t, (A₁ t * B₂ t + B₁ t * A₂ t) :=
  integral_pertPair_mul_on hW hA₁.star hB₁ hA₂.star hB₂

/-- Linearized soliton eigenvalue noise perturbation functional `δλ^0`. -/
noncomputable def pertLambda {Ω : Type*} (W : (ℝ → ℂ) → Ω → ℂ) (psi1 psi2 : ℝ → ℂ)
    (gamma : ℂ) : Ω → ℂ := pertPair W (fun t ↦ psi2 t ^ 2 / gamma) (fun t ↦ -(psi1 t ^ 2 / gamma))

/-- Linearized continuous reflection noise perturbation functional `δρ^0`. -/
noncomputable def pertRho {Ω : Type*} (W : (ℝ → ℂ) → Ω → ℂ) (phi1 phi2 : ℝ → ℂ)
    (aSq : ℂ) : Ω → ℂ :=
  pertPair W (fun t ↦ phi2 t ^ 2 / (I * aSq)) (fun t ↦ phi1 t ^ 2 / (-I * aSq))

/-- Linearized soliton phase/center noise perturbation functional `δμ^0`. -/
noncomputable def pertMu {Ω : Type*} (W : (ℝ → ℂ) → Ω → ℂ) (dpsi1Sq dpsi2Sq : ℝ → ℂ)
    (gamma : ℂ) : Ω → ℂ :=
  pertPair W (fun t ↦ dpsi2Sq t / gamma) (fun t ↦ -(dpsi1Sq t / gamma))

private lemma memLp_div_const {f : ℝ → ℂ} (hf : MemLp f 2 volume) (c : ℂ) :
    MemLp (fun t ↦ f t / c) 2 volume := by
  rw [show (fun t ↦ f t / c) = c⁻¹ • f by ext t; simp [div_eq_mul_inv, mul_comm]]
  exact hf.const_smul c⁻¹

private lemma memLp_neg_div_const {f : ℝ → ℂ} (hf : MemLp f 2 volume) (c : ℂ) :
    MemLp (fun t ↦ -(f t / c)) 2 volume := (memLp_div_const hf c).neg

section AppendixAEntries

variable {Ω : Type*} [MeasurableSpace Ω] {εSq : ℝ} {W : (ℝ → ℂ) → Ω → ℂ} {P : Measure Ω}

/-- Appendix A entry `M^{0k}_{λ1,nm}` (lines 742–760). -/
theorem covLambda1 (hW : IsProperWhiteNoiseCov εSq W P) {psi1n psi2n psi1m psi2m : ℝ → ℂ}
    (gn gm : ℂ) (h1n : MemLp (fun t ↦ psi1n t ^ 2) 2 volume)
    (h2n : MemLp (fun t ↦ psi2n t ^ 2) 2 volume) (h1m : MemLp (fun t ↦ psi1m t ^ 2) 2 volume)
    (h2m : MemLp (fun t ↦ psi2m t ^ 2) 2 volume) :
    ∫ ω, pertLambda W psi1n psi2n gn ω * star (pertLambda W psi1m psi2m gm ω) ∂P = (εSq : ℂ) *
      ∫ t, (psi2n t ^ 2 * star (psi2m t) ^ 2 + psi1n t ^ 2 * star (psi1m t) ^ 2) /
        (gn * star gm) := by
  rw [pertLambda, pertLambda, integral_pertPair_mul_star hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2m _) (memLp_neg_div_const h1m _)]
  congr 2; ext t; simp [star_div₀, div_mul_div_comm]; ring

/-- Appendix A entry `M^{0k}_{λ2,nm}` (lines 742–760). -/
theorem covLambda2 (hW : IsProperWhiteNoiseCov εSq W P) {psi1n psi2n psi1m psi2m : ℝ → ℂ}
    (gn gm : ℂ) (h1n : MemLp (fun t ↦ psi1n t ^ 2) 2 volume)
    (h2n : MemLp (fun t ↦ psi2n t ^ 2) 2 volume) (h1m : MemLp (fun t ↦ psi1m t ^ 2) 2 volume)
    (h2m : MemLp (fun t ↦ psi2m t ^ 2) 2 volume) :
    ∫ ω, pertLambda W psi1n psi2n gn ω * pertLambda W psi1m psi2m gm ω ∂P = -(εSq : ℂ) *
      ∫ t, (psi1n t ^ 2 * psi2m t ^ 2 + psi2n t ^ 2 * psi1m t ^ 2) / (gn * gm) := by
  rw [pertLambda, pertLambda, integral_pertPair_mul hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2m _) (memLp_neg_div_const h1m _),
    show -(εSq : ℂ) * ∫ t, (psi1n t ^ 2 * psi2m t ^ 2 + psi2n t ^ 2 * psi1m t ^ 2) / (gn * gm) =
      (εSq : ℂ) * (-∫ t, (psi1n t ^ 2 * psi2m t ^ 2 + psi2n t ^ 2 * psi1m t ^ 2) / (gn * gm))
      by ring, ← integral_neg]
  congr 2; ext t; ring

/-- Appendix A entry `M^{0k}_{ρ1,ξξ'}` (lines 742–760). -/
theorem covRho1 (hW : IsProperWhiteNoiseCov εSq W P) {phi1x phi2x phi1y phi2y : ℝ → ℂ}
    (axSq aySq : ℂ) (h1x : MemLp (fun t ↦ phi1x t ^ 2) 2 volume)
    (h2x : MemLp (fun t ↦ phi2x t ^ 2) 2 volume) (h1y : MemLp (fun t ↦ phi1y t ^ 2) 2 volume)
    (h2y : MemLp (fun t ↦ phi2y t ^ 2) 2 volume) :
    ∫ ω, pertRho W phi1x phi2x axSq ω * star (pertRho W phi1y phi2y aySq ω) ∂P = (εSq : ℂ) *
      ∫ t, (phi2x t ^ 2 * star (phi2y t) ^ 2 + phi1x t ^ 2 * star (phi1y t) ^ 2) /
        (axSq * star aySq) := by
  rw [pertRho, pertRho, integral_pertPair_mul_star hW (memLp_div_const h2x _)
    (memLp_div_const h1x _) (memLp_div_const h2y _) (memLp_div_const h1y _)]
  congr 2; ext t; simp only [star_div₀, star_mul', star_neg, Complex.star_def, conj_I, star_pow]
  rw [div_mul_div_comm, div_mul_div_comm, show I * axSq * (-I * (starRingEnd ℂ) aySq) =
    -(I * I) * (axSq * (starRingEnd ℂ) aySq) by ring, show -I * axSq * (- -I *
    (starRingEnd ℂ) aySq) = -(I * I) * (axSq * (starRingEnd ℂ) aySq) by ring]; simp [add_div]

/-- Repaired Appendix A entry `M^{0k}_{ρ2,ξξ'}` (without the stray conjugate in line 760). -/
theorem covRho2 (hW : IsProperWhiteNoiseCov εSq W P) {phi1x phi2x phi1y phi2y : ℝ → ℂ}
    (axSq aySq : ℂ) (h1x : MemLp (fun t ↦ phi1x t ^ 2) 2 volume)
    (h2x : MemLp (fun t ↦ phi2x t ^ 2) 2 volume) (h1y : MemLp (fun t ↦ phi1y t ^ 2) 2 volume)
    (h2y : MemLp (fun t ↦ phi2y t ^ 2) 2 volume) :
    ∫ ω, pertRho W phi1x phi2x axSq ω * pertRho W phi1y phi2y aySq ω ∂P = (εSq : ℂ) *
      ∫ t, (phi2x t ^ 2 * phi1y t ^ 2 + phi1x t ^ 2 * phi2y t ^ 2) / (axSq * aySq) := by
  rw [pertRho, pertRho, integral_pertPair_mul hW (memLp_div_const h2x _)
    (memLp_div_const h1x _) (memLp_div_const h2y _) (memLp_div_const h1y _)]
  congr 2; ext t
  rw [div_mul_div_comm, div_mul_div_comm, show I * axSq * (-I * aySq) = -(I * I) * (axSq * aySq)
    by ring, show -I * axSq * (I * aySq) = -(I * I) * (axSq * aySq) by ring]; simp [add_div]

/-- Erratum witness for line 760 (`arXiv:2502.17702v1`): stray conjugate on `φ₂²` disagrees. -/
theorem covRho2_erratum_ne :
    let phi1 : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ 1)
    let phi2 : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ 1 + I)
    (∫ t, (phi2 t ^ 2 * phi1 t ^ 2 + phi1 t ^ 2 * phi2 t ^ 2) / (1 * 1)) ≠
      ∫ t, (phi2 t ^ 2 * phi1 t ^ 2 + phi1 t ^ 2 * star (phi2 t) ^ 2) / (1 * 1) := by
  intro phi1 phi2
  have h1 : (fun t ↦ (phi2 t ^ 2 * phi1 t ^ 2 + phi1 t ^ 2 * phi2 t ^ 2) / ((1 : ℂ) * 1)) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (4 * I : ℂ)) := by
    ext t; by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [phi1, phi2, ht, sq]; ring_nf; simp
  have h2 : (fun t ↦ (phi2 t ^ 2 * phi1 t ^ 2 + phi1 t ^ 2 * star (phi2 t) ^ 2) /
      ((1 : ℂ) * 1)) = 0 := by
    ext t; by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [phi1, phi2, ht, sq]; ring_nf; simp
  rw [h1, h2, integral_indicator measurableSet_Ico, setIntegral_const]
  simp [Measure.real_def, Real.volume_Ico]

/-- Appendix A entry `M^{0k}_{μ1,nm}`. -/
theorem covMu1 (hW : IsProperWhiteNoiseCov εSq W P) {dpsi1n dpsi2n dpsi1m dpsi2m : ℝ → ℂ}
    (gn gm : ℂ) (h1n : MemLp dpsi1n 2 volume) (h2n : MemLp dpsi2n 2 volume)
    (h1m : MemLp dpsi1m 2 volume) (h2m : MemLp dpsi2m 2 volume) :
    ∫ ω, pertMu W dpsi1n dpsi2n gn ω * star (pertMu W dpsi1m dpsi2m gm ω) ∂P = (εSq : ℂ) *
      ∫ t, (dpsi2n t * star (dpsi2m t) + dpsi1n t * star (dpsi1m t)) / (gn * star gm) := by
  rw [pertMu, pertMu, integral_pertPair_mul_star hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2m _) (memLp_neg_div_const h1m _)]
  congr 2; ext t; simp [star_div₀, div_mul_div_comm]; ring

/-- Appendix A entry `M^{0k}_{μ2,nm}`. -/
theorem covMu2 (hW : IsProperWhiteNoiseCov εSq W P) {dpsi1n dpsi2n dpsi1m dpsi2m : ℝ → ℂ}
    (gn gm : ℂ) (h1n : MemLp dpsi1n 2 volume) (h2n : MemLp dpsi2n 2 volume)
    (h1m : MemLp dpsi1m 2 volume) (h2m : MemLp dpsi2m 2 volume) :
    ∫ ω, pertMu W dpsi1n dpsi2n gn ω * pertMu W dpsi1m dpsi2m gm ω ∂P =
      (εSq : ℂ) * ∫ t, (dpsi2n t * dpsi1m t + dpsi1n t * dpsi2m t) / (-(gn * gm)) := by
  rw [pertMu, pertMu, integral_pertPair_mul hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2m _) (memLp_neg_div_const h1m _)]
  congr 2; ext t; ring

/-- Appendix A entry `M^{0k}_{λρ1,nξ}` (lines 797–826). -/
theorem covLambdaRho1 (hW : IsProperWhiteNoiseCov εSq W P) {psi1n psi2n phi1x phi2x : ℝ → ℂ}
    (gn axSq : ℂ) (h1n : MemLp (fun t ↦ psi1n t ^ 2) 2 volume)
    (h2n : MemLp (fun t ↦ psi2n t ^ 2) 2 volume) (h1x : MemLp (fun t ↦ phi1x t ^ 2) 2 volume)
    (h2x : MemLp (fun t ↦ phi2x t ^ 2) 2 volume) :
    ∫ ω, pertLambda W psi1n psi2n gn ω * star (pertRho W phi1x phi2x axSq ω) ∂P = (εSq : ℂ) *
      ∫ t, (psi2n t ^ 2 * star (phi2x t) ^ 2 + psi1n t ^ 2 * star (phi1x t) ^ 2) /
        (-I * gn * star axSq) := by
  rw [pertLambda, pertRho, integral_pertPair_mul_star hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2x _) (memLp_div_const h1x _)]
  congr 2; ext t; simp only [star_div₀, star_mul', star_neg, Complex.star_def, conj_I, star_pow]
  rw [show -(psi1n t ^ 2 / gn) * ((starRingEnd ℂ) (phi1x t) ^ 2 / (- -I * (starRingEnd ℂ) axSq)) =
      (psi1n t ^ 2 * (starRingEnd ℂ) (phi1x t) ^ 2) / (-I * gn * (starRingEnd ℂ) axSq) from by
        rw [neg_mul (psi1n t ^ 2 / gn), div_mul_div_comm, ← div_neg]; congr 1; ring,
    div_mul_div_comm, show gn * (-I * (starRingEnd ℂ) axSq) =
      -I * gn * (starRingEnd ℂ) axSq by ring, ← add_div]

/-- Appendix A entry `M^{0k}_{λρ2,nξ}` (lines 797–826). -/
theorem covLambdaRho2 (hW : IsProperWhiteNoiseCov εSq W P) {psi1n psi2n phi1x phi2x : ℝ → ℂ}
    (gn axSq : ℂ) (h1n : MemLp (fun t ↦ psi1n t ^ 2) 2 volume)
    (h2n : MemLp (fun t ↦ psi2n t ^ 2) 2 volume) (h1x : MemLp (fun t ↦ phi1x t ^ 2) 2 volume)
    (h2x : MemLp (fun t ↦ phi2x t ^ 2) 2 volume) :
    ∫ ω, pertLambda W psi1n psi2n gn ω * pertRho W phi1x phi2x axSq ω ∂P = (εSq : ℂ) *
      ∫ t, (psi2n t ^ 2 * phi1x t ^ 2 + psi1n t ^ 2 * phi2x t ^ 2) / (-I * gn * axSq) := by
  rw [pertLambda, pertRho, integral_pertPair_mul hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2x _) (memLp_div_const h1x _)]
  congr 2; ext t; ring

/-- Appendix A entry `M^{0k}_{ρμ1,ξn}` (lines 797–826). -/
theorem covRhoMu1 (hW : IsProperWhiteNoiseCov εSq W P) {phi1x phi2x dpsi1n dpsi2n : ℝ → ℂ}
    (axSq gn : ℂ) (h1x : MemLp (fun t ↦ phi1x t ^ 2) 2 volume)
    (h2x : MemLp (fun t ↦ phi2x t ^ 2) 2 volume) (h1n : MemLp dpsi1n 2 volume)
    (h2n : MemLp dpsi2n 2 volume) :
    ∫ ω, pertRho W phi1x phi2x axSq ω * star (pertMu W dpsi1n dpsi2n gn ω) ∂P = (εSq : ℂ) *
      ∫ t, (phi1x t ^ 2 * star (dpsi1n t) + phi2x t ^ 2 * star (dpsi2n t)) /
        (I * axSq * star gn) := by
  rw [pertRho, pertMu, integral_pertPair_mul_star hW (memLp_div_const h2x _)
    (memLp_div_const h1x _) (memLp_div_const h2n _) (memLp_neg_div_const h1n _)]
  congr 2; ext t; simp [star_div₀, div_mul_div_comm]; ring

/-- Appendix A entry `M^{0k}_{ρμ2,ξn}` (lines 797–826). -/
theorem covRhoMu2 (hW : IsProperWhiteNoiseCov εSq W P) {phi1x phi2x dpsi1n dpsi2n : ℝ → ℂ}
    (axSq gn : ℂ) (h1x : MemLp (fun t ↦ phi1x t ^ 2) 2 volume)
    (h2x : MemLp (fun t ↦ phi2x t ^ 2) 2 volume) (h1n : MemLp dpsi1n 2 volume)
    (h2n : MemLp dpsi2n 2 volume) :
    ∫ ω, pertRho W phi1x phi2x axSq ω * pertMu W dpsi1n dpsi2n gn ω ∂P = (εSq : ℂ) *
      ∫ t, (phi1x t ^ 2 * dpsi2n t + phi2x t ^ 2 * dpsi1n t) / (-I * axSq * gn) := by
  rw [pertRho, pertMu, integral_pertPair_mul hW (memLp_div_const h2x _)
    (memLp_div_const h1x _) (memLp_div_const h2n _) (memLp_neg_div_const h1n _)]
  congr 2; ext t; ring

/-- Appendix A entry `M^{0k}_{λμ1,nm}`. -/
theorem covLambdaMu1 (hW : IsProperWhiteNoiseCov εSq W P) {psi1n psi2n dpsi1m dpsi2m : ℝ → ℂ}
    (gn gm : ℂ) (h1n : MemLp (fun t ↦ psi1n t ^ 2) 2 volume)
    (h2n : MemLp (fun t ↦ psi2n t ^ 2) 2 volume) (h1m : MemLp dpsi1m 2 volume)
    (h2m : MemLp dpsi2m 2 volume) :
    ∫ ω, pertLambda W psi1n psi2n gn ω * star (pertMu W dpsi1m dpsi2m gm ω) ∂P = (εSq : ℂ) *
      ∫ t, (psi2n t ^ 2 * star (dpsi2m t) + psi1n t ^ 2 * star (dpsi1m t)) / (gn * star gm) := by
  rw [pertLambda, pertMu, integral_pertPair_mul_star hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2m _) (memLp_neg_div_const h1m _)]
  congr 2; ext t; simp [star_div₀, div_mul_div_comm]; ring

/-- Appendix A entry `M^{0k}_{λμ2,nm}`. -/
theorem covLambdaMu2 (hW : IsProperWhiteNoiseCov εSq W P) {psi1n psi2n dpsi1m dpsi2m : ℝ → ℂ}
    (gn gm : ℂ) (h1n : MemLp (fun t ↦ psi1n t ^ 2) 2 volume)
    (h2n : MemLp (fun t ↦ psi2n t ^ 2) 2 volume) (h1m : MemLp dpsi1m 2 volume)
    (h2m : MemLp dpsi2m 2 volume) :
    ∫ ω, pertLambda W psi1n psi2n gn ω * pertMu W dpsi1m dpsi2m gm ω ∂P = (εSq : ℂ) *
      ∫ t, (psi2n t ^ 2 * dpsi1m t + psi1n t ^ 2 * dpsi2m t) / (-(gn * gm)) := by
  rw [pertLambda, pertMu, integral_pertPair_mul hW (memLp_div_const h2n _)
    (memLp_neg_div_const h1n _) (memLp_div_const h2m _) (memLp_neg_div_const h1m _)]
  congr 2; ext t; ring

end AppendixAEntries

/-! #### 2a. Finite-Mode and Full-`L²` Proper Complex Gaussian Instantiations -/

/-- Finite-mode white-noise linear functional projected onto an orthonormal family `e`. -/
noncomputable def finiteModeNoise {M : ℕ} (e : Fin M → ℝ → ℂ) (f : ℝ → ℂ)
    (ω : Fin M → ℂ) : ℂ := ∑ m : Fin M, (∫ t : ℝ, f t * star (e m t)) * ω m

private lemma memLp_finset_sum_modes {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin M → Ω → ℂ} (hZ : ∀ m, MemLp (Z m) 2 P) (c : Fin M → ℂ) :
    MemLp (fun ω ↦ ∑ m : Fin M, c m * Z m ω) 2 P := by
  classical
  have hsum (s : Finset (Fin M)) : MemLp (fun ω ↦ ∑ m ∈ s, c m * Z m ω) 2 P := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact ((hZ a).const_smul (c a)).add ih
  exact hsum Finset.univ

/-- Finite-mode proper complex Gaussian instantiation of `IsProperWhiteNoiseCovOn`. -/
theorem isProperWhiteNoiseCovOn_finiteModeGaussian {M : ℕ} {εSq : ℝ} (hε : 0 ≤ εSq)
    {e : Fin M → ℝ → ℂ} (he_mem : ∀ m, MemLp (e m) 2 volume)
    (he_ortho : ∀ m n, ∫ t, e m t * star (e n t) = if m = n then 1 else 0) :
    IsProperWhiteNoiseCovOn (Submodule.span ℂ (Set.range e)) εSq (finiteModeNoise e)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((εSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) := by
  let P := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
    ((εSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  have hPSD : ((εSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε)
  have hcoord (m : Fin M) : MemLp (fun ω : Fin M → ℂ ↦ ω m) 2 P :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ m 2 (by simp)
  have hmean (m : Fin M) : ∫ ω : Fin M → ℂ, ω m ∂P = 0 := by
    have hid := TauCeti.Probability.integral_id_properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((εSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    simpa [P, hid] using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℂ)
      m).integral_comp_id_comm (ProbabilityTheory.IsGaussian.integrable_id (μ := P))
  have hcov_coord (m n : Fin M) :
      ∫ ω : Fin M → ℂ, ω m * star (ω n) ∂P = if m = n then (εSq : ℂ) else 0 := by
    simpa [P, Matrix.smul_apply, Matrix.one_apply] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hPSD m n
  have hpseudo_coord (m n : Fin M) : ∫ ω : Fin M → ℂ, ω m * ω n ∂P = 0 := by
    simpa [P] using TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure 0 hPSD m n
  have span_coeff : ∀ f ∈ Submodule.span ℂ (Set.range e),
      ∃ a : Fin M → ℂ, f = fun t ↦ ∑ m : Fin M, a m * e m t := by
    intro f hf; induction hf using Submodule.span_induction with
    | mem _ hx => obtain ⟨m, rfl⟩ := hx; exact ⟨fun i ↦ if i = m then 1 else 0, by ext t; simp⟩
    | zero => exact ⟨0, by ext t; simp⟩
    | add _ _ _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
                           exact ⟨a + b, by ext t; simp [add_mul, Finset.sum_add_distrib]⟩
    | smul c _ _ hx => obtain ⟨a, rfl⟩ := hx
                       exact ⟨fun i ↦ c * a i, by ext t; simp [Finset.mul_sum, mul_assoc]⟩
  have hmem_span : ∀ f ∈ Submodule.span ℂ (Set.range e), MemLp f 2 volume := fun f hf ↦ by
    obtain ⟨a, rfl⟩ := span_coeff f hf; exact memLp_finset_sum_modes he_mem a
  have hinner_span (a : Fin M → ℂ) (m : Fin M) :
      (∫ t : ℝ, (∑ i : Fin M, a i * e i t) * star (e m t)) = a m := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ (((he_mem i).integrable_mul (he_mem m).star).const_mul
      (a i)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)]
    simp_rw [mul_assoc, integral_const_mul, he_ortho _ m, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    simp
  refine ⟨inferInstance, hmem_span, fun _ _ ↦ memLp_finset_sum_modes hcoord _, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf g hg ω; simp only [finiteModeNoise, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : Integrable (fun t ↦ f t * star (e m t)) volume :=
      (hmem_span f hf).integrable_mul (he_mem m).star
    have h2 : Integrable (fun t ↦ g t * star (e m t)) volume :=
      (hmem_span g hg).integrable_mul (he_mem m).star
    simp_rw [add_mul]; rw [integral_add h1 h2, add_mul]
  · intro c f _ ω; simp only [finiteModeNoise, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; simp_rw [mul_assoc, integral_const_mul, mul_assoc]
  · intro f _; simp only [finiteModeNoise]
    rw [integral_finsetSum _ fun m _ ↦ ((hcoord m).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hmean]
  · intro f hf g hg; obtain ⟨a, rfl⟩ := span_coeff f hf; obtain ⟨b, rfl⟩ := span_coeff g hg
    simp only [finiteModeNoise, hinner_span]
    have hWint (m n : Fin M) : Integrable (fun ω : Fin M → ℂ ↦
        a m * ω m * (star (b n) * star (ω n))) P :=
      ((hcoord m).const_smul (a m)).integrable_mul ((hcoord n).star.const_smul (star (b n)))
    have hprod : (fun ω : Fin M → ℂ ↦ (∑ m : Fin M, a m * ω m) * star (∑ n : Fin M, b n * ω n)) =
        fun ω ↦ ∑ m : Fin M, ∑ n : Fin M, a m * ω m * (star (b n) * star (ω n)) := by
      ext ω; simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hprod, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hWint m n]
    have hsumL : (∑ m : Fin M, ∫ ω : Fin M → ℂ, ∑ n : Fin M, a m * ω m * (star (b n) *
        star (ω n)) ∂P) = (εSq : ℂ) * ∑ m : Fin M, a m * star (b m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ hWint m n]
      have hterm (n : Fin M) : ∫ ω : Fin M → ℂ, a m * ω m * (star (b n) * star (ω n)) ∂P =
          if m = n then (εSq : ℂ) * (a m * star (b m)) else 0 := by
        rw [show (fun ω : Fin M → ℂ ↦ a m * ω m * (star (b n) * star (ω n))) =
            fun ω ↦ (a m * star (b n)) * (ω m * star (ω n)) by ext ω; ring,
          integral_const_mul, hcov_coord m n]
        by_cases hmn : m = n <;> simp [hmn, mul_comm]
      simp_rw [hterm]; simp
    have hfg : ∫ t : ℝ, (∑ m : Fin M, a m * e m t) * star (∑ n : Fin M, b n * e n t) =
        ∑ m : Fin M, a m * star (b m) := by
      simp_rw [Finset.sum_mul, star_sum, Finset.mul_sum, star_mul']
      have hint (m n : Fin M) : Integrable (fun t ↦ a m * e m t * (star (b n) * star (e n t)))
          volume := (((he_mem m).integrable_mul (he_mem n).star).const_mul (a m * star (b n))).congr
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
      rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint m n]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [integral_finsetSum _ fun n _ ↦ hint m n]
      have hterm (n : Fin M) : ∫ t : ℝ, a m * e m t * (star (b n) * star (e n t)) =
          if m = n then a m * star (b m) else 0 := by
        rw [show (fun t : ℝ ↦ a m * e m t * (star (b n) * star (e n t))) =
            fun t ↦ (a m * star (b n)) * (e m t * star (e n t)) by ext t; ring,
          integral_const_mul, he_ortho m n]
        by_cases hmn : m = n <;> simp [hmn]
      simp_rw [hterm]; simp
    rw [hsumL, hfg]
  · intro f _ g _; simp only [finiteModeNoise]
    have hWint (m n : Fin M) : Integrable (fun ω : Fin M → ℂ ↦
        ((∫ t, f t * star (e m t)) * ω m) * ((∫ t, g t * star (e n t)) * ω n)) P :=
      (((hcoord m).const_smul (∫ t, f t * star (e m t))).integrable_mul
        ((hcoord n).const_smul (∫ t, g t * star (e n t)))).congr
        (Eventually.of_forall fun _ ↦ by dsimp)
    have hprod : (fun ω : Fin M → ℂ ↦ (∑ m : Fin M, (∫ t, f t * star (e m t)) * ω m) *
          (∑ n : Fin M, (∫ t, g t * star (e n t)) * ω n)) = fun ω ↦ ∑ m : Fin M, ∑ n : Fin M,
          ((∫ t, f t * star (e m t)) * ω m) * ((∫ t, g t * star (e n t)) * ω n) := by
      ext ω; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hprod, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hWint m n]
    refine Finset.sum_eq_zero fun m _ ↦ ?_; rw [integral_finsetSum _ fun n _ ↦ hWint m n]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [show (fun ω : Fin M → ℂ ↦ ((∫ t, f t * star (e m t)) * ω m) *
        ((∫ t, g t * star (e n t)) * ω n)) = fun ω ↦ ((∫ t, f t * star (e m t)) *
        (∫ t, g t * star (e n t))) * (ω m * ω n) by ext ω; ring, integral_const_mul,
      hpseudo_coord m n, mul_zero]

/-- Explicit orthonormal system of unit-interval indicator modes on `ℝ` for `Fin M`. -/
noncomputable def indicatorOrthoMode (M : ℕ) (m : Fin M) (t : ℝ) : ℂ :=
  Set.indicator (Set.Ico (m : ℝ) ((m : ℝ) + 1)) (fun _ ↦ (1 : ℂ)) t

theorem memLp_indicatorOrthoMode (M : ℕ) (m : Fin M) : MemLp (indicatorOrthoMode M m) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [Real.volume_Ico]; simp))

theorem integral_indicatorOrthoMode_mul_star (M : ℕ) (m n : Fin M) :
    ∫ t : ℝ, indicatorOrthoMode M m t * star (indicatorOrthoMode M n t) =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    have hfun : (fun t : ℝ ↦ indicatorOrthoMode M m t * star (indicatorOrthoMode M m t)) =
        Set.indicator (Set.Ico (m : ℝ) ((m : ℝ) + 1)) (fun _ ↦ (1 : ℂ)) := by
      ext t; by_cases ht : t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) <;> simp [indicatorOrthoMode, ht]
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const]
    simp [Measure.real_def, Real.volume_Ico]
  · have hdisj : Disjoint (Set.Ico (m : ℝ) ((m : ℝ) + 1)) (Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
      rw [Set.disjoint_left]; rintro t ⟨hm1, hm2⟩ ⟨hn1, hn2⟩
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hmn) with hlt | hgt
      · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        linarith
    have hfun : (fun t : ℝ ↦ indicatorOrthoMode M m t * star (indicatorOrthoMode M n t)) = 0 := by
      ext t; by_cases hm : t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)
      · simp [indicatorOrthoMode, hm, Set.disjoint_left.mp hdisj hm]
      · simp [indicatorOrthoMode, hm]
    rw [hfun]; simp [hmn]

private lemma lp_coeFn_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (c : ι → ℂ) (g : ι → Lp ℂ 2 P) :
    ((∑ i ∈ s, c i • g i : Lp ℂ 2 P) : Ω → ℂ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * (g i : Ω → ℂ) ω := by
  classical
  induction s using Finset.induction with
  | empty => exact (Lp.coeFn_zero ℂ 2 P).trans (Eventually.of_forall fun _ ↦ rfl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i), Lp.coeFn_smul (c a) (g a),
      ih] with ω hadd hsmul hih
    simp only [Finset.sum_insert ha]
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]

/-- Full `L²(ℝ; ℂ)` non-vacuity of `IsProperWhiteNoiseCov` for any `0 ≤ ε²`. -/
theorem exists_isProperWhiteNoiseCov {εSq : ℝ} (hε : 0 ≤ εSq) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : (ℝ → ℂ) → Ω → ℂ) (P : Measure Ω),
      IsProperWhiteNoiseCov εSq W P := by
  classical
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact ⟨PUnit, inferInstance, fun _ _ ↦ 0, Measure.dirac PUnit.unit, inferInstance,
      fun _ hf ↦ hf, fun _ _ ↦ MemLp.zero, fun _ _ _ _ _ ↦ by simp,
      fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  · let H := Lp ℂ 2 (volume : Measure ℝ)
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
    let μ0 : Measure (Fin 1 → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0
      ((εSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    have hPSD : ((εSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε_pos.le)
    let μ₁ : Measure ℂ := μ0.map (fun z : Fin 1 → ℂ ↦ z 0)
    have heval : Measurable (fun z : Fin 1 → ℂ ↦ z 0) := continuous_apply 0 |>.measurable
    have hμ₁_prob : IsProbabilityMeasure μ₁ :=
      (Measure.isProbabilityMeasure_map_iff heval.aemeasurable).mpr inferInstance
    have hμ₁_mem : MemLp (id : ℂ → ℂ) 2 μ₁ := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id heval.aemeasurable]
      exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ 0 2 (by simp)
    have hμ₁_mean : ∫ z : ℂ, z ∂μ₁ = 0 := by
      change ∫ z : ℂ, id z ∂(μ0.map fun z : Fin 1 → ℂ ↦ z 0) = 0
      rw [integral_map heval.aemeasurable aestronglyMeasurable_id]
      have hid := TauCeti.Probability.integral_id_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((εSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      simpa [μ0, hid] using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ)
        0).integral_comp_id_comm (ProbabilityTheory.IsGaussian.integrable_id (μ := μ0))
    have hμ₁_cov : ∫ z : ℂ, z * star z ∂μ₁ = (εSq : ℂ) := by
      dsimp only [μ₁]; rw [integral_map heval.aemeasurable (by fun_prop)]
      simpa [μ0] using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) hPSD 0 0
    have hμ₁_pseudo : ∫ z : ℂ, z * z ∂μ₁ = 0 := by
      dsimp only [μ₁]; rw [integral_map heval.aemeasurable (by fun_prop)]
      simpa [μ0] using TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) hPSD 0 0
    let Ω := w → ℂ; let P : Measure Ω := Measure.infinitePi (fun _ : w ↦ μ₁)
    have hP_prob : IsProbabilityMeasure P := inferInstance
    have hmp (i : w) : P.map (fun ω : Ω ↦ ω i) = μ₁ :=
      (measurePreserving_eval_infinitePi (fun _ : w ↦ μ₁) i).map_eq
    have hint_eval (i : w) (g : ℂ → ℂ) (hg : Continuous g) :
        ∫ ω : Ω, g (ω i) ∂P = ∫ z : ℂ, g z ∂μ₁ := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp i]; exact hg.aestronglyMeasurable), hmp i]
    have hint_pair (i j : w) (hij : i ≠ j) (g : ℂ × ℂ → ℂ) (hg : Continuous g) :
        ∫ ω : Ω, g (ω i, ω j) ∂P = ∫ p : ℂ × ℂ, g p ∂(μ₁.prod μ₁) := by
      have hmp2 : P.map (fun ω : Ω ↦ (ω i, ω j)) = μ₁.prod μ₁ :=
        Measure.infinitePi_map_eval_prod (P := fun _ : w ↦ μ₁) hij
      rw [← integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
        (by rw [hmp2]; exact hg.aestronglyMeasurable), hmp2]
    have hZ_mem (i : w) : MemLp (fun ω : Ω ↦ ω i) 2 P :=
      hμ₁_mem.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : w ↦ μ₁) i)
    let Z : w → Lp ℂ 2 P := fun i ↦ (hZ_mem i).toLp (fun ω : Ω ↦ ω i)
    have hZ_mean (i : w) : ∫ ω : Ω, (Z i : Ω → ℂ) ω ∂P = 0 := by
      rw [integral_congr_ae (hZ_mem i).coeFn_toLp]
      exact (hint_eval i id continuous_id).trans hμ₁_mean
    have hZ_inner (i j : w) : ⟪Z i, Z j⟫_ℂ = if i = j then (εSq : ℂ) else 0 := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun ω : Ω ↦ ⟪(Z i : Ω → ℂ) ω, (Z j : Ω → ℂ) ω⟫_ℂ) =ᵐ[P]
          fun ω ↦ ω j * star (ω i) := by
        filter_upwards [(hZ_mem i).coeFn_toLp, (hZ_mem j).coeFn_toLp] with ω hi hj
        dsimp only [Z]; simp [hi, hj, RCLike.inner_apply]
      rw [integral_congr_ae hae]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact (hint_eval i (fun z : ℂ ↦ z * star z) (by fun_prop)).trans hμ₁_cov
      · rw [hint_pair j i (Ne.symm hij) (fun p ↦ p.1 * star p.2) (by fun_prop)]
        change ∫ p : ℂ × ℂ, id p.1 * (fun z : ℂ ↦ star z) p.2 ∂(μ₁.prod μ₁) = _
        rw [integral_prod_mul, show (∫ x : ℂ, id x ∂μ₁) = 0 from hμ₁_mean, zero_mul]
        simp [hij]
    have hZ_pseudo (i j : w) : ∫ ω : Ω, (Z i : Ω → ℂ) ω * (Z j : Ω → ℂ) ω ∂P = 0 := by
      have hae : (fun ω : Ω ↦ (Z i : Ω → ℂ) ω * (Z j : Ω → ℂ) ω) =ᵐ[P] fun ω ↦ ω i * ω j := by
        filter_upwards [(hZ_mem i).coeFn_toLp, (hZ_mem j).coeFn_toLp] with ω hi hj
        dsimp only [Z]; rw [hi, hj]
      rw [integral_congr_ae hae]
      by_cases hij : i = j
      · subst hij; exact (hint_eval i (fun z : ℂ ↦ z * z) (by fun_prop)).trans hμ₁_pseudo
      · rw [hint_pair i j hij (fun p ↦ p.1 * p.2) (by fun_prop)]
        change ∫ p : ℂ × ℂ, id p.1 * id p.2 ∂(μ₁.prod μ₁) = 0
        rw [integral_prod_mul, show (∫ x : ℂ, id x ∂μ₁) = 0 from hμ₁_mean, zero_mul]
    let invS : ℝ := (Real.sqrt εSq)⁻¹
    let Z' : w → Lp ℂ 2 P := fun i ↦ (invS : ℂ) • Z i
    have hs_ne : (Real.sqrt εSq : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε_pos).ne'
    have hZ'_ortho : Orthonormal ℂ Z' := by
      rw [orthonormal_iff_ite]; intro i j
      simp only [Z', inner_smul_left, inner_smul_right, hZ_inner i j, Complex.conj_ofReal]
      split_ifs with hij
      · have hinv : invS * invS * εSq = 1 := by
          dsimp [invS]; field_simp [(Real.sqrt_pos.mpr hε_pos).ne']
          exact (Real.sq_sqrt hε_pos.le).symm
        have hinvC : (invS : ℂ) * ((invS : ℂ) * (εSq : ℂ)) = 1 := by
          rw [← mul_assoc]; exact_mod_cast hinv
        exact hinvC
      · simp
    let T : H →L[ℂ] Lp ℂ 2 P := (Real.sqrt εSq : ℂ) •
      (hZ'_ortho.orthogonalFamily.linearIsometry.toContinuousLinearMap.comp
        b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
    have hT_basis (i : w) : T (b i) = Z i := by
      change (Real.sqrt εSq : ℂ) •
        (hZ'_ortho.orthogonalFamily.linearIsometry (b.repr (b i))) = Z i
      rw [b.repr_self i, OrthogonalFamily.linearIsometry_apply_single,
        LinearIsometry.toSpanSingleton_apply, one_smul]
      simp [Z', invS, smul_smul, mul_inv_cancel₀ hs_ne]
    have hT_inner (h₁ h₂ : H) : ⟪T h₁, T h₂⟫_ℂ = (εSq : ℂ) * ⟪h₁, h₂⟫_ℂ := by
      simp only [T, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometry.coe_toContinuousLinearMap, inner_smul_left, inner_smul_right,
        LinearIsometry.inner_map_map, b.repr.inner_map_map, Complex.conj_ofReal]
      have hsq : (Real.sqrt εSq : ℂ) * (Real.sqrt εSq : ℂ) = (εSq : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hε_pos.le
      rw [← mul_assoc, hsq]
    have hbasis_zero (L : H →L[ℂ] ℂ) (hL : ∀ i : w, L (b i) = 0) (h : H) : L h = 0 := by
      have hvan : ∀ x ∈ (Submodule.span ℂ (Set.range b) : Set H), L x = 0 := by
        intro x hx; induction hx using Submodule.span_induction with
        | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hL i
        | zero => simp
        | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
        | smul _ _ _ hx => rw [map_smul, hx, smul_zero]
      have hclosed : IsClosed {x : H | L x = 0} := isClosed_eq L.continuous continuous_const
      have hmem : h ∈ closure (Submodule.span ℂ (Set.range b) : Set H) := by
        rw [← Submodule.topologicalClosure_coe, b.dense_span]; trivial
      exact hclosed.closure_subset_iff.mpr hvan hmem
    let oneLp : Lp ℂ 2 P := (memLp_const (1 : ℂ)).toLp (fun _ : Ω ↦ (1 : ℂ))
    have hT_mean (h : H) : ∫ ω : Ω, (T h : Ω → ℂ) ω ∂P = 0 := by
      let L : H →L[ℂ] ℂ := (innerSL ℂ oneLp).comp T
      have hL (x : H) : L x = ∫ ω : Ω, (T x : Ω → ℂ) ω ∂P := by
        simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with ω hω
        change (oneLp : Ω → ℂ) ω = 1 at hω
        rw [RCLike.inner_apply, hω, map_one, mul_one]
      rw [← hL h]; exact hbasis_zero L (fun i ↦ by rw [hL, hT_basis, hZ_mean]) h
    have hpair (Y X : Lp ℂ 2 P) : innerSL ℂ ((Lp.memLp Y).star.toLp (star (Y : Ω → ℂ))) X =
        ∫ ω : Ω, (X : Ω → ℂ) ω * (Y : Ω → ℂ) ω ∂P := by
      rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp Y).star.coeFn_toLp] with ω hω
      rw [RCLike.inner_apply, hω, Pi.star_apply, ← Complex.star_def, star_star, mul_comm]
    have hT_pseudo (h₁ h₂ : H) : ∫ ω : Ω, (T h₁ : Ω → ℂ) ω * (T h₂ : Ω → ℂ) ω ∂P = 0 := by
      have hleft (i : w) (x : H) : ∫ ω : Ω, (T (b i) : Ω → ℂ) ω * (T x : Ω → ℂ) ω ∂P = 0 := by
        let L : H →L[ℂ] ℂ := (innerSL ℂ ((Lp.memLp (T (b i))).star.toLp
          (star (T (b i) : Ω → ℂ)))).comp T
        have hL (y : H) : L y = ∫ ω : Ω, (T (b i) : Ω → ℂ) ω * (T y : Ω → ℂ) ω ∂P := by
          simp only [L, ContinuousLinearMap.comp_apply, hpair]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
        rw [← hL x]; exact hbasis_zero L (fun j ↦ by rw [hL, hT_basis, hT_basis, hZ_pseudo]) x
      let L : H →L[ℂ] ℂ :=
        (innerSL ℂ ((Lp.memLp (T h₂)).star.toLp (star (T h₂ : Ω → ℂ)))).comp T
      have hL (y : H) : L y = ∫ ω : Ω, (T y : Ω → ℂ) ω * (T h₂ : Ω → ℂ) ω ∂P := hpair _ _
      rw [← hL h₁]; exact hbasis_zero L (fun i ↦ by rw [hL, hleft i h₂]) h₁
    let hb := Module.Basis.ofVectorSpace ℂ H
    let W₀ : H →ₗ[ℂ] (Ω → ℂ) := hb.constr ℂ fun i ω ↦ (T (hb i) : Ω → ℂ) ω
    have hW₀_ae (h : H) : W₀ h =ᵐ[P] (T h : Ω → ℂ) := by
      have hrep : (∑ i ∈ (hb.repr h).support, hb.repr h i • hb i) = h := by
        change (hb.repr h).sum (fun i a ↦ a • hb i) = h
        exact hb.linearCombination_repr h
      have hTeq : T h = ∑ i ∈ (hb.repr h).support, hb.repr h i • T (hb i) := by
        conv_lhs => rw [← hrep]
        simp [map_sum, map_smul]
      have hW0 : W₀ h = fun ω ↦ ∑ i ∈ (hb.repr h).support, hb.repr h i * (T (hb i) : Ω → ℂ) ω := by
        ext ω; simp [W₀, Module.Basis.constr_apply, Finsupp.sum]
      rw [hW0, hTeq]
      exact (lp_coeFn_sum (hb.repr h).support (fun i ↦ hb.repr h i) (fun i ↦ T (hb i))).symm
    let W : (ℝ → ℂ) → Ω → ℂ := fun f ω ↦ if hf : MemLp f 2 volume then W₀ (hf.toLp f) ω else 0
    have hW_eq {u : ℝ → ℂ} (hu : MemLp u 2 volume) (ω : Ω) : W u ω = W₀ (hu.toLp u) ω := by
      dsimp only [W]; split_ifs; rfl
    refine ⟨Ω, inferInstance, W, P, hP_prob, fun f hf ↦ hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have hf2 : MemLp f 2 volume := hf
      have heq : W f = W₀ (hf2.toLp f) := funext (hW_eq hf2)
      rw [heq]; exact (Lp.memLp (T (hf2.toLp f))).ae_eq (hW₀_ae _).symm
    · intro f hf g hg ω
      have hf2 : MemLp f 2 volume := hf
      have hg2 : MemLp g 2 volume := hg
      change W (f + g) ω = W f ω + W g ω
      rw [hW_eq (hf2.add hg2), hW_eq hf2, hW_eq hg2, MemLp.toLp_add hf2 hg2, map_add, Pi.add_apply]
    · intro c f hf ω
      have hf2 : MemLp f 2 volume := hf
      change W (c • f) ω = c * W f ω
      rw [hW_eq (hf2.const_smul c), hW_eq hf2, MemLp.toLp_const_smul c hf2, map_smul, Pi.smul_apply,
        smul_eq_mul]
    · intro f hf
      have hf2 : MemLp f 2 volume := hf
      simp_rw [hW_eq hf2]; rw [integral_congr_ae (hW₀_ae _), hT_mean]
    · intro f hf g hg
      have hf2 : MemLp f 2 volume := hf
      have hg2 : MemLp g 2 volume := hg
      simp_rw [hW_eq hf2, hW_eq hg2]
      have hae : (fun ω ↦ W₀ (hf2.toLp f) ω * star (W₀ (hg2.toLp g) ω)) =ᵐ[P]
          fun ω ↦ (T (hf2.toLp f) : Ω → ℂ) ω * star ((T (hg2.toLp g) : Ω → ℂ) ω) := by
        filter_upwards [hW₀_ae (hf2.toLp f), hW₀_ae (hg2.toLp g)] with ω h1 h2; rw [h1, h2]
      rw [integral_congr_ae hae]
      have hinner : ∫ ω : Ω, (T (hf2.toLp f) : Ω → ℂ) ω *
          star ((T (hg2.toLp g) : Ω → ℂ) ω) ∂P = ⟪T (hg2.toLp g), T (hf2.toLp f)⟫_ℂ := by
        rw [MeasureTheory.L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [RCLike.inner_apply]; rfl)
      rw [hinner, hT_inner, MeasureTheory.L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with t ht1 ht2
      rw [RCLike.inner_apply, ht1, ht2, ← Complex.star_def]
    · intro f hf g hg
      have hf2 : MemLp f 2 volume := hf
      have hg2 : MemLp g 2 volume := hg
      simp_rw [hW_eq hf2, hW_eq hg2]
      have hae : (fun ω ↦ W₀ (hf2.toLp f) ω * W₀ (hg2.toLp g) ω) =ᵐ[P]
          fun ω ↦ (T (hf2.toLp f) : Ω → ℂ) ω * (T (hg2.toLp g) : Ω → ℂ) ω := by
        filter_upwards [hW₀_ae (hf2.toLp f), hW₀_ae (hg2.toLp g)] with ω h1 h2; rw [h1, h2]
      rw [integral_congr_ae hae, hT_pseudo]

end AppendixACovariance

/-! ### 3. Block Matrix Structure, Schur Complements, and Section 6 Reduction -/

section BlockCovarianceStructure

/-- Index type for complex soliton eigenvalues `λ_n` and conjugates `λ_n*`. -/
abbrev ιLam (N : ℕ) := Fin N ⊕ Fin N

/-- Index type for soliton norming-constant variations `δμ_n` and conjugates `δμ_n*`. -/
abbrev ιMu (N : ℕ) := Fin N ⊕ Fin N

/-- Index type for continuous reflection-coefficient variations `δρ_ξ` and conjugates. -/
abbrev ιRho (Nc : ℕ) := Fin Nc ⊕ Fin Nc

/-- Full scattering-data index type `(λ, (μ, ρ))` of cardinality `4 N + 2 N_c`. -/
abbrev ιScat (N Nc : ℕ) := ιLam N ⊕ (ιMu N ⊕ ιRho Nc)

/-- Soliton-only scattering index type `(λ, μ)` of cardinality `4 N`. -/
abbrev ιSol (N : ℕ) := ιLam N ⊕ ιMu N

/-- Real cardinality `4 N + 2 N_c` of the full scattering-data index type `ιScat N Nc`. -/
theorem card_ιScat (N Nc : ℕ) : Fintype.card (ιScat N Nc) = 4 * N + 2 * Nc := by simp; omega

/-- Real cardinality `4 N` of the soliton-only scattering index type `ιSol N`. -/
theorem card_ιSol (N : ℕ) : Fintype.card (ιSol N) = 4 * N := by simp; omega

private lemma card_ιScat_eq_two_mul {M N Nc : ℕ} (h : 2 * M = 4 * N + 2 * Nc) :
    Fintype.card (ιScat N Nc) = 2 * M := by rw [card_ιScat, h]

/-- Block-diagonal Gordon–Haus shear coefficient `D₁ = diag(i Δ_λ, -i Δ_λ*)`. -/
def gordonHausD1 {N : ℕ} (Δlam : Matrix (Fin N) (Fin N) ℂ) : Matrix (ιMu N) (ιLam N) ℂ :=
  Matrix.fromBlocks (I • Δlam) 0 0 ((-I) • Δlam.map star)

theorem gordonHausD1_def {N : ℕ} (Δlam : Matrix (Fin N) (Fin N) ℂ) :
    gordonHausD1 Δlam = Matrix.fromBlocks (I • Δlam) 0 0 ((-I) • Δlam.map star) := by rfl

/-- Block-diagonal initial-scattering shear coefficient `D₀ = diag(A₀, A₀*)`. -/
def gordonHausD0 {N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℂ) : Matrix (ιMu N) (ιLam N) ℂ :=
  Matrix.fromBlocks A0 0 0 (A0.map star)

/-- Amplifier-dependent shear matrix `D^k = diag(i α Δ_λ + A₀, -i α Δ_λ* + A₀*)`. -/
def gordonHausD {N : ℕ} (α : ℝ) (Δlam A0 : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (ιMu N) (ιLam N) ℂ :=
  Matrix.fromBlocks ((I * (α : ℂ)) • Δlam + A0) 0 0 ((-I * (α : ℂ)) • Δlam.map star + A0.map star)

theorem gordonHausD_def {N : ℕ} (α : ℝ) (Δlam A0 : Matrix (Fin N) (Fin N) ℂ) :
    gordonHausD α Δlam A0 = Matrix.fromBlocks ((I * (α : ℂ)) • Δlam + A0) 0 0
      ((-I * (α : ℂ)) • Δlam.map star + A0.map star) := by rfl

theorem gordonHausD_eq_smul_add {N : ℕ} (α : ℝ) (Δlam A0 : Matrix (Fin N) (Fin N) ℂ) :
    gordonHausD α Δlam A0 = (α : ℂ) • gordonHausD1 Δlam + gordonHausD0 A0 := by
  rw [gordonHausD_def, gordonHausD1, gordonHausD0, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp [smul_smul, mul_comm (α : ℂ)]

/-- Unit-determinant block lower-triangular shear matrix implementing `δμ ↦ δμ - D δλ`. -/
def ampShear {N Nc : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) :
    Matrix (ιScat N Nc) (ιScat N Nc) ℂ :=
  Matrix.blockLowerShear (-(Matrix.fromRows D (0 : Matrix (ιRho Nc) (ιLam N) ℂ)))

theorem ampShear_def {N Nc : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) :
    ampShear (Nc := Nc) D =
      Matrix.blockLowerShear (-(Matrix.fromRows D (0 : Matrix (ιRho Nc) (ιLam N) ℂ))) := by rfl

@[simp] theorem ampShear_zero (N Nc : ℕ) : ampShear (N := N) (Nc := Nc) 0 = 1 := by
  have hz : -(Matrix.fromRows (0 : Matrix (ιMu N) (ιLam N) ℂ)
      (0 : Matrix (ιRho Nc) (ιLam N) ℂ)) = 0 := by ext i j; cases i <;> simp
  rw [ampShear_def, hz, Matrix.blockLowerShear_zero]

theorem ampShear_add {N Nc : ℕ} (D₁ D₂ : Matrix (ιMu N) (ιLam N) ℂ) :
    ampShear (Nc := Nc) (D₁ + D₂) = ampShear (Nc := Nc) D₁ * ampShear (Nc := Nc) D₂ := by
  have hrow : -(Matrix.fromRows (D₁ + D₂) (0 : Matrix (ιRho Nc) (ιLam N) ℂ)) =
      -(Matrix.fromRows D₁ (0 : Matrix (ιRho Nc) (ιLam N) ℂ)) +
        -(Matrix.fromRows D₂ (0 : Matrix (ιRho Nc) (ιLam N) ℂ)) := by
    ext i j; cases i <;> simp [add_comm]
  rw [ampShear_def, hrow, Matrix.blockLowerShear_add, ampShear_def, ampShear_def]

@[simp] theorem det_ampShear {N Nc : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) :
    (ampShear (Nc := Nc) D).det = 1 := by rw [ampShear_def, Matrix.det_blockLowerShear]

theorem isUnit_ampShear {N Nc : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) :
    IsUnit (ampShear (Nc := Nc) D) := ⟨Matrix.blockLowerShearUnit _, rfl⟩

/-- Single-amplifier normalized covariance matrix `M^k = S_shear(D) M^{0k} S_shear(D)ᴴ`. -/
def ampCov {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (D : Matrix (ιMu N) (ιLam N) ℂ) : Matrix (ιScat N Nc) (ιScat N Nc) ℂ :=
  ampShear D * M0 * (ampShear D)ᴴ

theorem ampCov_def {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (D : Matrix (ιMu N) (ιLam N) ℂ) : ampCov M0 D = ampShear D * M0 * (ampShear D)ᴴ := by rfl

@[simp] theorem ampCov_zero {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ) :
    ampCov M0 0 = M0 := by simp [ampCov_def]

theorem ampCov_add {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (D₁ D₂ : Matrix (ιMu N) (ιLam N) ℂ) :
    ampCov M0 (D₁ + D₂) = ampShear D₁ * ampCov M0 D₂ * (ampShear D₁)ᴴ := by
  simp only [ampCov_def, ampShear_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact block decomposition of `ampCov M0 D`, repairing line 400's `^T` to `ᴴ`. -/
theorem ampCov_eq_fromBlocks {N Nc : ℕ} {M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (D : Matrix (ιMu N) (ιLam N) ℂ) (hHerm : M0.IsHermitian) (hUnit : IsUnit M0.toBlocks₁₁) :
    let Mll := M0.toBlocks₁₁; let B₂₁ := M0.toBlocks₂₁; let B₂₂ := M0.toBlocks₂₂
    let Mlm : Matrix (ιMu N) (ιLam N) ℂ := fun i j ↦ B₂₁ (Sum.inl i) j
    let Mlr : Matrix (ιRho Nc) (ιLam N) ℂ := fun i j ↦ B₂₁ (Sum.inr i) j
    let Z := Matrix.fromRows (Mlm - D * Mll) Mlr
    let X := B₂₂ + Z * Mll⁻¹ * Zᴴ - B₂₁ * Mll⁻¹ * B₂₁ᴴ
    ampCov M0 D = Matrix.fromBlocks Mll Zᴴ Z X := by
  intro Mll B₂₁ B₂₂ Mlm Mlr Z X
  have hB12 : M0.toBlocks₁₂ = B₂₁ᴴ := by
    ext i j; simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply, B₂₁] using
      (congr_fun (congr_fun hHerm.eq (Sum.inl i)) (Sum.inr j)).symm
  have hM0_eq : M0 = Matrix.fromBlocks Mll B₂₁ᴴ B₂₁ B₂₂ := by
    rw [← hB12]; exact (Matrix.fromBlocks_toBlocks M0).symm
  have hMll_herm : Mllᴴ = Mll := (hHerm.submatrix Sum.inl).eq
  let C : Matrix (ιMu N ⊕ ιRho Nc) (ιLam N) ℂ := Matrix.fromRows D 0
  have hZ : Z = B₂₁ - C * Mll := by
    ext i j; cases i with
    | inl i => simp only [Z, C, Matrix.fromRows_apply_inl, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type]; rfl
    | inr i =>
        simp only [Z, C, Mlr, Matrix.fromRows_apply_inr, Matrix.sub_apply, Matrix.mul_apply,
          Fintype.sum_sum_type]; simp; rfl
  have hS : ampShear (Nc := Nc) D = Matrix.fromBlocks 1 0 (-C) 1 := by rfl
  have hSH : (ampShear (Nc := Nc) D)ᴴ = Matrix.fromBlocks 1 (-Cᴴ) 0 1 := by
    rw [hS, Matrix.fromBlocks_conjTranspose]; simp
  have hmul : ampCov M0 D = Matrix.fromBlocks Mll (B₂₁ᴴ - Mll * Cᴴ) (B₂₁ - C * Mll)
      (B₂₂ - C * B₂₁ᴴ - B₂₁ * Cᴴ + C * Mll * Cᴴ) := by
    rw [ampCov_def, hSH, hS, hM0_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    · abel
    · abel
    · simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h12 : B₂₁ᴴ - Mll * Cᴴ = Zᴴ := by
    rw [hZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hMll_herm]
  have hdetU : IsUnit Mll.det := (Matrix.isUnit_iff_isUnit_det Mll).mp hUnit
  have h22 : B₂₂ - C * B₂₁ᴴ - B₂₁ * Cᴴ + C * Mll * Cᴴ = X := by
    have hZ_exp : Z * Mll⁻¹ * Zᴴ =
        B₂₁ * Mll⁻¹ * B₂₁ᴴ - B₂₁ * Cᴴ - C * B₂₁ᴴ + C * Mll * Cᴴ := by
      rw [hZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hMll_herm]
      calc (B₂₁ - C * Mll) * Mll⁻¹ * (B₂₁ᴴ - Mll * Cᴴ)
          = (B₂₁ * Mll⁻¹ - C * (Mll * Mll⁻¹)) * (B₂₁ᴴ - Mll * Cᴴ) := by
            simp [Matrix.sub_mul, Matrix.mul_assoc]
        _ = (B₂₁ * Mll⁻¹ - C) * (B₂₁ᴴ - Mll * Cᴴ) := by
            rw [Matrix.mul_nonsing_inv _ hdetU, Matrix.mul_one]
        _ = B₂₁ * Mll⁻¹ * B₂₁ᴴ - B₂₁ * (Mll⁻¹ * Mll) * Cᴴ - C * B₂₁ᴴ + C * Mll * Cᴴ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = B₂₁ * Mll⁻¹ * B₂₁ᴴ - B₂₁ * Cᴴ - C * B₂₁ᴴ + C * Mll * Cᴴ := by
            rw [Matrix.nonsing_inv_mul _ hdetU, Matrix.mul_one]
    dsimp [X]; rw [hZ_exp]; abel
  rw [hmul, h12, hZ, h22]

theorem det_ampCov {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (D : Matrix (ιMu N) (ιLam N) ℂ) : (ampCov M0 D).det = M0.det := by
  rw [ampCov_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_ampShear,
    star_one, one_mul, mul_one]

/-- Schur-complement factorization of `det(ampCov M0 D)`. -/
theorem det_ampCov_eq_schur {N Nc : ℕ} {M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (D : Matrix (ιMu N) (ιLam N) ℂ) (hHerm : M0.IsHermitian) (hUnit : IsUnit M0.toBlocks₁₁) :
    let Mll := M0.toBlocks₁₁; let B₂₁ := M0.toBlocks₂₁; let B₂₂ := M0.toBlocks₂₂
    let Mlm : Matrix (ιMu N) (ιLam N) ℂ := fun i j ↦ B₂₁ (Sum.inl i) j
    let Mlr : Matrix (ιRho Nc) (ιLam N) ℂ := fun i j ↦ B₂₁ (Sum.inr i) j
    let Z := Matrix.fromRows (Mlm - D * Mll) Mlr
    let X := B₂₂ + Z * Mll⁻¹ * Zᴴ - B₂₁ * Mll⁻¹ * B₂₁ᴴ
    (ampCov M0 D).det = Mll.det * (X - Z * Mll⁻¹ * Zᴴ).det ∧
      X - Z * Mll⁻¹ * Zᴴ = B₂₂ - B₂₁ * Mll⁻¹ * B₂₁ᴴ := by
  intro Mll B₂₁ B₂₂ Mlm Mlr Z X
  refine ⟨?_, by dsimp [X]; abel⟩
  rw [ampCov_eq_fromBlocks D hHerm hUnit]
  exact Matrix.det_fromBlocks_of_mul_eq_left Zᴴ X
    (Matrix.nonsing_inv_mul_cancel_right Mll Z ((Matrix.isUnit_iff_isUnit_det Mll).mp hUnit))

/-- Canonical Jacobian unit-determinant identity: `M0 = J * Jᴴ` with `‖det J‖ = 1`. -/
theorem det_ampCov_of_jacobian {N Nc : ℕ} {M0 J : Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (D : Matrix (ιMu N) (ιLam N) ℂ) (hJ : M0 = J * Jᴴ) (hdet : ‖J.det‖ = 1) (εSq : ℝ) :
    (ampCov M0 D).det = 1 ∧
      ((εSq : ℂ) • ampCov M0 D).det = (εSq : ℂ) ^ Fintype.card (ιScat N Nc) := by
  have hM0_det : M0.det = 1 := by
    rw [hJ, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hdet]; norm_num
  have hamp : (ampCov M0 D).det = 1 := by rw [det_ampCov, hM0_det]
  exact ⟨hamp, by rw [Matrix.det_smul, hamp, mul_one]⟩

/-- Degree-of-freedom scaling `det(ε² M^k) = ε^(4 M)`, correcting line 334's `ε^(2 M)`. -/
theorem det_ampCov_of_jacobian_dof {M N Nc : ℕ} {M0 J : Matrix (ιScat N Nc) (ιScat N Nc) ℂ}
    (D : Matrix (ιMu N) (ιLam N) ℂ) (hdof : 2 * M = 4 * N + 2 * Nc) (hJ : M0 = J * Jᴴ)
    (hdet : ‖J.det‖ = 1) (ε : ℝ) :
    (((ε ^ 2 : ℝ) : ℂ) • ampCov M0 D).det = (ε : ℂ) ^ (4 * M) := by
  rw [(det_ampCov_of_jacobian D hJ hdet (ε ^ 2)).2, card_ιScat_eq_two_mul hdof]
  push_cast; rw [← pow_mul, show 2 * (2 * M) = 4 * M by ring]

/-- Witness that `(ε²)^(2M) = ε^(4M) ≠ ε^(2M)` for `M > 0`, `ε ≠ 0`, `|ε| ≠ 1`. -/
theorem det_ampCov_factor_two_ne {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε0 : ε ≠ 0)
    (hε1 : |ε| ≠ 1) : (ε : ℂ) ^ (4 * M) ≠ (ε : ℂ) ^ (2 * M) := by
  intro heq
  have hpow : |ε| ^ (4 * M) = |ε| ^ (2 * M) := by
    simpa [norm_pow, Complex.norm_real] using congrArg norm heq
  have hdiv : |ε| ^ (2 * M) * |ε| ^ (2 * M) = |ε| ^ (2 * M) * 1 := by
    calc |ε| ^ (2 * M) * |ε| ^ (2 * M) = |ε| ^ (4 * M) := by rw [← pow_add]; ring_nf
      _ = |ε| ^ (2 * M) * 1 := by rw [hpow, mul_one]
  have hsq1 : |ε| ^ (2 * M) = 1 := mul_left_cancel₀ (pow_pos (abs_pos.mpr hε0) _).ne' hdiv
  exact hε1 ((pow_left_inj₀ (abs_nonneg ε) zero_le_one (by omega : 2 * M ≠ 0)).mp
    (by simpa using hsq1))

theorem posDef_ampCov {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (D : Matrix (ιMu N) (ιLam N) ℂ) : (ampCov M0 D).PosDef ↔ M0.PosDef := by
  simpa [ampCov_def, Matrix.star_eq_conjTranspose] using
    (isUnit_ampShear (Nc := Nc) D).posDef_star_right_conjugate_iff (x := M0)

theorem posSemidef_ampCov {N Nc : ℕ} (M0 : Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (D : Matrix (ιMu N) (ιLam N) ℂ) : (ampCov M0 D).PosSemidef ↔ M0.PosSemidef := by
  simpa [ampCov_def, Matrix.star_eq_conjTranspose] using
    (isUnit_ampShear (Nc := Nc) D).posSemidef_star_right_conjugate_iff (x := M0)

/-- Full multi-amplifier scattering noise covariance matrix `S = ε² ∑ M^k` (Section 3.1,
line 305). -/
def totalCov {K N Nc : ℕ} (εSq : ℝ) (M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (α : Fin K → ℝ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) : Matrix (ιScat N Nc) (ιScat N Nc) ℂ :=
  (εSq : ℂ) • ∑ k : Fin K, ampCov (M0 k) ((α k : ℂ) • D1 + D0)

theorem totalCov_def {K N Nc : ℕ} (εSq : ℝ) (M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ)
    (α : Fin K → ℝ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    totalCov εSq M0 α D1 D0 = (εSq : ℂ) • ∑ k : Fin K, ampCov (M0 k) ((α k : ℂ) • D1 + D0) := by rfl

theorem totalCov_eq_conj {K N Nc : ℕ} (εSq : ℝ)
    (M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ) (α : Fin K → ℝ)
    (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    totalCov εSq M0 α D1 D0 =
      ampShear D0 * ((εSq : ℂ) • ∑ k : Fin K, ampCov (M0 k) ((α k : ℂ) • D1)) *
        (ampShear D0)ᴴ := by
  rw [totalCov_def]; simp_rw [add_comm ((α _ : ℂ) • D1) D0, ampCov_add]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]

theorem det_totalCov_elim_D0 {K N Nc : ℕ} (εSq : ℝ)
    (M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ) (α : Fin K → ℝ)
    (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    ((εSq : ℂ) • ∑ k : Fin K, ampCov (M0 k) ((α k : ℂ) • D1 + D0)).det =
      ((εSq : ℂ) • ∑ k : Fin K, ampCov (M0 k) ((α k : ℂ) • D1)).det := by
  change (totalCov εSq M0 α D1 D0).det = _
  rw [totalCov_eq_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_ampShear,
    star_one, one_mul, mul_one]

theorem posDef_totalCov {K N Nc : ℕ} (hK : 0 < K) {εSq : ℝ} (hε : 0 < εSq)
    {M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ} (hM0 : ∀ k, (M0 k).PosDef)
    (α : Fin K → ℝ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) :
    (totalCov εSq M0 α D1 D0).PosDef := by
  rw [totalCov_def]
  exact (Matrix.posDef_sum ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    fun k _ ↦ (posDef_ampCov (M0 k) _).mpr (hM0 k)).smul (Complex.zero_lt_real.mpr hε)

/-- Covariance matrix `\overline{S}_{noGH} = ε² ∑ M^{0k}` omitting Gordon–Haus coupling
(Section 6.1, Eq. (53)). -/
def noGHMeanCov {K N Nc : ℕ} (εSq : ℝ) (M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ) :
    Matrix (ιScat N Nc) (ιScat N Nc) ℂ := (εSq : ℂ) • ∑ k : Fin K, M0 k

theorem noGHMeanCov_def {K N Nc : ℕ} (εSq : ℝ)
    (M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ) :
    noGHMeanCov εSq M0 = (εSq : ℂ) • ∑ k : Fin K, M0 k := by rfl

theorem posDef_noGHMeanCov {K N Nc : ℕ} (hK : 0 < K) {εSq : ℝ} (hε : 0 < εSq)
    {M0 : Fin K → Matrix (ιScat N Nc) (ιScat N Nc) ℂ} (hM0 : ∀ k, (M0 k).PosDef) :
    (noGHMeanCov εSq M0).PosDef := by
  rw [noGHMeanCov_def]
  exact (Matrix.posDef_sum ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ hM0 k).smul
    (Complex.zero_lt_real.mpr hε)

/-! #### 3a. Section 6 Soliton-Only Non-Propagating Reduction (Section 6.1, Eq. (54)) -/

/-- Soliton-only unit-determinant block lower shear matrix `blockLowerShear (-D)`. -/
def solAmpShear {N : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) : Matrix (ιSol N) (ιSol N) ℂ :=
  Matrix.blockLowerShear (-D)

@[simp] theorem solAmpShear_zero (N : ℕ) : solAmpShear (0 : Matrix (ιMu N) (ιLam N) ℂ) = 1 := by
  simp [solAmpShear]

theorem solAmpShear_add {N : ℕ} (D₁ D₂ : Matrix (ιMu N) (ιLam N) ℂ) :
    solAmpShear (D₁ + D₂) = solAmpShear D₁ * solAmpShear D₂ := by
  rw [solAmpShear, neg_add, Matrix.blockLowerShear_add, solAmpShear, solAmpShear]

@[simp] theorem det_solAmpShear {N : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) :
    (solAmpShear D).det = 1 := by rw [solAmpShear, Matrix.det_blockLowerShear]

theorem isUnit_solAmpShear {N : ℕ} (D : Matrix (ιMu N) (ιLam N) ℂ) : IsUnit (solAmpShear D) :=
  ⟨Matrix.blockLowerShearUnit (-D), rfl⟩

/-- Single-amplifier soliton-only covariance matrix `solAmpShear D * M0 * (solAmpShear D)ᴴ`. -/
def solAmpCov {N : ℕ} (M0 : Matrix (ιSol N) (ιSol N) ℂ) (D : Matrix (ιMu N) (ιLam N) ℂ) :
    Matrix (ιSol N) (ιSol N) ℂ := solAmpShear D * M0 * (solAmpShear D)ᴴ

theorem solAmpCov_def {N : ℕ} (M0 : Matrix (ιSol N) (ιSol N) ℂ) (D : Matrix (ιMu N) (ιLam N) ℂ) :
    solAmpCov M0 D = solAmpShear D * M0 * (solAmpShear D)ᴴ := by rfl

theorem solAmpCov_add {N : ℕ} (M0 : Matrix (ιSol N) (ιSol N) ℂ)
    (D₁ D₂ : Matrix (ιMu N) (ιLam N) ℂ) :
    solAmpCov M0 (D₁ + D₂) = solAmpShear D₁ * solAmpCov M0 D₂ * (solAmpShear D₁)ᴴ := by
  simp only [solAmpCov_def, solAmpShear_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Non-propagating multi-amplifier soliton covariance sum `ε² ∑ solAmpCov M0 (α_k D₁ + D₀)`. -/
def noPropTotalCov {N : ℕ} (K : ℕ) (εSq : ℝ) (M0 : Matrix (ιSol N) (ιSol N) ℂ)
    (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) : Matrix (ιSol N) (ιSol N) ℂ :=
  (εSq : ℂ) • ∑ k : Fin K, solAmpCov M0 ((gordonHausAlpha K Ls k : ℂ) • D1 + D0)

/-- Gordon–Haus sample variance `ζ_K = (16 / 3) (K² - 1) L_s²` (Section 6.1, Eq. (54)). -/
noncomputable def gordonHausVariance (K : ℕ) (Ls : ℝ) : ℝ :=
  (16 / 3 : ℝ) * ((K : ℝ) ^ 2 - 1) * Ls ^ 2

theorem gordonHausVariance_def (K : ℕ) (Ls : ℝ) :
    gordonHausVariance K Ls = (16 / 3 : ℝ) * ((K : ℝ) ^ 2 - 1) * Ls ^ 2 := by rfl

theorem gordonHausVariance_nonneg {K : ℕ} (hK : 0 < K) (Ls : ℝ) : 0 ≤ gordonHausVariance K Ls := by
  rw [gordonHausVariance_def]
  have h1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have h2 : 0 ≤ (K : ℝ) ^ 2 - 1 := sub_nonneg.mpr h1
  positivity

/-- Reduced non-propagating Gordon–Haus covariance matrix `\overline{S}_{noProp}`. -/
noncomputable def noPropReducedCov {N : ℕ} (K : ℕ) (εSq : ℝ) (M0 : Matrix (ιSol N) (ιSol N) ℂ)
    (D1 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) : Matrix (ιSol N) (ιSol N) ℂ :=
  ((K : ℝ) * εSq : ℂ) • Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁
    (M0.toBlocks₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ))

theorem noPropReducedCov_def {N : ℕ} (K : ℕ) (εSq : ℝ) (M0 : Matrix (ιSol N) (ιSol N) ℂ)
    (D1 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    noPropReducedCov K εSq M0 D1 Ls =
      ((K : ℝ) * εSq : ℂ) • Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁
        (M0.toBlocks₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) := by
  rfl

private lemma sum_range_nat_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_nat_cast_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_gordonHausAlpha (K : ℕ) (Ls : ℝ) :
    ∑ k : Fin K, gordonHausAlpha K Ls k = 4 * (K : ℝ) * ((K : ℝ) - 1) * Ls := by
  have hrev := Fintype.sum_equiv Fin.revPerm (fun k : Fin K ↦ ((K - 1 - k.val : ℕ) : ℝ))
    (fun k : Fin K ↦ (k.val : ℝ)) fun k ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  have hsum : ∑ k : Fin K, ((K - 1 - k.val : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    rw [hrev, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)), sum_range_nat_cast]
  simp only [gordonHausAlpha_apply, ← Finset.mul_sum, ← Finset.sum_mul, hsum]; ring

private lemma sum_gordonHausAlpha_sq (K : ℕ) (Ls : ℝ) :
    ∑ k : Fin K, gordonHausAlpha K Ls k ^ 2 =
      32 / 3 * ((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) * Ls ^ 2 := by
  have hrev := Fintype.sum_equiv Fin.revPerm (fun k : Fin K ↦ ((K - 1 - k.val : ℕ) : ℝ) ^ 2)
    (fun k : Fin K ↦ (k.val : ℝ) ^ 2) fun k ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2; omega
  have hsum : ∑ k : Fin K, ((K - 1 - k.val : ℕ) : ℝ) ^ 2 =
      ((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) / 6 := by
    rw [hrev, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ) ^ 2), sum_range_nat_cast_sq]
  have hpt (k : Fin K) : gordonHausAlpha K Ls k ^ 2 =
      64 * Ls ^ 2 * ((K - 1 - k.val : ℕ) : ℝ) ^ 2 := by rw [gordonHausAlpha_apply]; ring
  simp_rw [hpt, ← Finset.mul_sum, hsum]; ring

/-- Sample variance identity `ζ_K = (∑ α_k²) / K - ((∑ α_k) / K)² = (16 / 3) (K² - 1) L_s²`. -/
theorem gordonHausVariance_eq_sampleVar {K : ℕ} (hK : 0 < K) (Ls : ℝ) :
    (∑ k : Fin K, gordonHausAlpha K Ls k ^ 2) / (K : ℝ) -
        ((∑ k : Fin K, gordonHausAlpha K Ls k) / (K : ℝ)) ^ 2 = gordonHausVariance K Ls := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [sum_gordonHausAlpha, sum_gordonHausAlpha_sq, gordonHausVariance_def]; field_simp [hK_ne]; ring

/-- Exact congruence between `noPropTotalCov` and `noPropReducedCov` via the mean shear. -/
theorem noPropTotalCov_eq_conj_reduced {K N : ℕ} (hK : 0 < K) (εSq : ℝ)
    (M0 : Matrix (ιSol N) (ιSol N) ℂ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    let αBar := (∑ k : Fin K, gordonHausAlpha K Ls k) / (K : ℝ)
    noPropTotalCov K εSq M0 D1 D0 Ls =
      solAmpShear ((αBar : ℂ) • D1 + D0) * noPropReducedCov K εSq M0 D1 Ls *
        (solAmpShear ((αBar : ℂ) • D1 + D0))ᴴ := by
  intro αBar
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  let c : Fin K → ℝ := fun k ↦ gordonHausAlpha K Ls k - αBar
  have hc_sum : ∑ k : Fin K, (c k : ℂ) = 0 := by
    have hr : ∑ k : Fin K, c k = 0 := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, αBar]
      field_simp [hK_ne]; ring
    exact_mod_cast hr
  have hc_sq : ∑ k : Fin K, (c k : ℂ) ^ 2 = ((K : ℝ) * gordonHausVariance K Ls : ℂ) := by
    have hr : ∑ k : Fin K, c k ^ 2 = (K : ℝ) * gordonHausVariance K Ls := by
      have hvar := gordonHausVariance_eq_sampleVar hK Ls
      have hpt (k : Fin K) : c k ^ 2 =
          gordonHausAlpha K Ls k ^ 2 - 2 * αBar * gordonHausAlpha K Ls k + αBar ^ 2 := by
        dsimp [c]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hmean : ∑ k : Fin K, gordonHausAlpha K Ls k = (K : ℝ) * αBar := by
        simp only [αBar]; rw [mul_div_cancel₀ _ hK_ne]
      rw [← hvar, hmean]; field_simp [hK_ne]; ring
    exact_mod_cast hr
  let Dbar := (αBar : ℂ) • D1 + D0
  have hsplit (k : Fin K) : (gordonHausAlpha K Ls k : ℂ) • D1 + D0 = Dbar + (c k : ℂ) • D1 := by
    dsimp [Dbar, c]; ext i j; simp; ring
  have hM0_eq : M0 = Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁ M0.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M0).symm
  have hterm (k : Fin K) : solAmpCov M0 ((c k : ℂ) • D1) =
      Matrix.fromBlocks M0.toBlocks₁₁ (M0.toBlocks₁₂ - (c k : ℂ) • (M0.toBlocks₁₁ * D1ᴴ))
        (M0.toBlocks₂₁ - (c k : ℂ) • (D1 * M0.toBlocks₁₁))
        (M0.toBlocks₂₂ - (c k : ℂ) • (D1 * M0.toBlocks₁₂ + M0.toBlocks₂₁ * D1ᴴ) +
          (c k : ℂ) ^ 2 • (D1 * M0.toBlocks₁₁ * D1ᴴ)) := by
    have hS : solAmpShear ((c k : ℂ) • D1) = Matrix.fromBlocks 1 0 (-((c k : ℂ) • D1)) 1 := by rfl
    have hSH : (solAmpShear ((c k : ℂ) • D1))ᴴ =
        Matrix.fromBlocks 1 (-((c k : ℂ) • D1)ᴴ) 0 1 := by
      rw [hS, Matrix.fromBlocks_conjTranspose]; simp
    rw [solAmpCov_def, hSH, hS]; conv_lhs => rw [hM0_eq]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    congr 1
    · simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_neg,
        Matrix.mul_smul]; abel
    · simp only [Matrix.neg_mul, Matrix.smul_mul]; abel
    · simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_neg, smul_smul, ← sq, Matrix.mul_assoc, sub_eq_add_neg]; abel
  have hsum_blocks : ∑ k : Fin K, solAmpCov M0 ((c k : ℂ) • D1) =
      Matrix.fromBlocks ((K : ℂ) • M0.toBlocks₁₁) ((K : ℂ) • M0.toBlocks₁₂)
        ((K : ℂ) • M0.toBlocks₂₁) ((K : ℂ) • M0.toBlocks₂₂ +
          ((K : ℝ) * gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) := by
    simp_rw [hterm]; ext i j; cases i <;> cases j <;>
      simp [Matrix.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hc_sum, hc_sq, nsmul_eq_mul, mul_assoc]
  rw [noPropTotalCov]; simp_rw [hsplit, solAmpCov_add]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum_blocks, noPropReducedCov]
  have hpull : Matrix.fromBlocks ((K : ℂ) • M0.toBlocks₁₁) ((K : ℂ) • M0.toBlocks₁₂)
      ((K : ℂ) • M0.toBlocks₂₁) ((K : ℂ) • M0.toBlocks₂₂ +
        ((K : ℝ) * gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) =
      (K : ℂ) • Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁
        (M0.toBlocks₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) := by
    rw [Matrix.fromBlocks_smul, smul_add, smul_smul, Complex.ofReal_natCast]
  rw [hpull, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Complex.ofReal_natCast, mul_comm (εSq : ℂ)]

theorem det_noPropTotalCov_eq_reduced {K N : ℕ} (hK : 0 < K) (εSq : ℝ)
    (M0 : Matrix (ιSol N) (ιSol N) ℂ) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) :
    (noPropTotalCov K εSq M0 D1 D0 Ls).det = (noPropReducedCov K εSq M0 D1 Ls).det := by
  rw [noPropTotalCov_eq_conj_reduced hK, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, det_solAmpShear, star_one, one_mul, mul_one]

theorem posDef_noPropReducedCov {K N : ℕ} (hK : 0 < K) {εSq : ℝ} (hε : 0 < εSq)
    {M0 : Matrix (ιSol N) (ιSol N) ℂ} (hM0 : M0.PosDef) (D1 : Matrix (ιMu N) (ιLam N) ℂ)
    (Ls : ℝ) : (noPropReducedCov K εSq M0 D1 Ls).PosDef := by
  have hM0_sub : M0.toBlocks₁₁.PosDef := hM0.submatrix Sum.inl_injective
  have hadd : (Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁
      (M0.toBlocks₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ))).PosDef := by
    have hsplit : Matrix.fromBlocks M0.toBlocks₁₁ M0.toBlocks₁₂ M0.toBlocks₂₁
        (M0.toBlocks₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) =
        M0 + Matrix.fromBlocks 0 0 0
          ((gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) := by
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks M0]
      simp [Matrix.fromBlocks_add]
    have hterm : ((gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)).PosSemidef :=
      (hM0_sub.posSemidef.mul_mul_conjTranspose_same D1).smul
        (Complex.zero_le_real.mpr (gordonHausVariance_nonneg hK Ls))
    have hpsd_blk : (Matrix.fromBlocks (0 : Matrix (ιLam N) (ιLam N) ℂ) 0 0
        ((gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_fromBlocks_iff.mpr ⟨Matrix.isHermitian_zero, by simp, by simp,
        hterm.isHermitian⟩, fun x ↦ ?_⟩
      have hx : star x ⬝ᵥ (Matrix.fromBlocks (0 : Matrix (ιLam N) (ιLam N) ℂ) 0 0
            ((gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ))) *ᵥ x =
          star (x ∘ Sum.inr) ⬝ᵥ ((gordonHausVariance K Ls : ℂ) • (D1 * M0.toBlocks₁₁ * D1ᴴ)) *ᵥ
            (x ∘ Sum.inr) := by simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      rw [hx]; exact hterm.dotProduct_mulVec_nonneg _
    rw [hsplit]; exact hM0.add_posSemidef hpsd_blk
  rw [noPropReducedCov]
  simpa [Complex.ofReal_mul] using
    hadd.smul (Complex.zero_lt_real.mpr (mul_pos (by exact_mod_cast hK : (0 : ℝ) < K) hε))

theorem posDef_noPropTotalCov {K N : ℕ} (hK : 0 < K) {εSq : ℝ} (hε : 0 < εSq)
    {M0 : Matrix (ιSol N) (ιSol N) ℂ} (hM0 : M0.PosDef) (D1 D0 : Matrix (ιMu N) (ιLam N) ℂ)
    (Ls : ℝ) : (noPropTotalCov K εSq M0 D1 D0 Ls).PosDef := by
  rw [noPropTotalCov_eq_conj_reduced hK]
  exact (isUnit_solAmpShear _).posDef_star_right_conjugate_iff.mpr
    (posDef_noPropReducedCov hK hε hM0 D1 Ls)

/-- Exact Schur-complement determinant factorization of `noPropReducedCov`. -/
theorem det_noPropReducedCov_schur {K N : ℕ} (M0 : Matrix (ιSol N) (ιSol N) ℂ) (εSq : ℝ)
    (D1 : Matrix (ιMu N) (ιLam N) ℂ) (Ls : ℝ) (hHerm : M0.IsHermitian)
    (hA : M0.toBlocks₁₁.PosDef) :
    let A := M0.toBlocks₁₁; let B₂₁ := M0.toBlocks₂₁; let B₂₂ := M0.toBlocks₂₂
    (noPropReducedCov K εSq M0 D1 Ls).det = ((K : ℝ) * εSq : ℂ) ^ (4 * N) * A.det *
      (B₂₂ - B₂₁ * A⁻¹ * B₂₁ᴴ + (gordonHausVariance K Ls : ℂ) • (D1 * A * D1ᴴ)).det := by
  intro A B₂₁ B₂₂
  have hB12 : M0.toBlocks₁₂ = B₂₁ᴴ := by
    ext i j; simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply, B₂₁] using
      (congr_fun (congr_fun hHerm.eq (Sum.inl i)) (Sum.inr j)).symm
  have hschur := Matrix.det_fromBlocks_of_mul_eq_left B₂₁ᴴ
    (B₂₂ + (gordonHausVariance K Ls : ℂ) • (D1 * A * D1ᴴ))
    (Matrix.nonsing_inv_mul_cancel_right A B₂₁ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit))
  rw [noPropReducedCov, Matrix.det_smul, card_ιSol, hB12, hschur, ← mul_assoc, add_sub_right_comm]

/-- Joint channel non-vacuity on canonical `ChannelModel` parameters with a non-diagonal
unit-determinant Jacobian covariance `M₀ = J * Jᴴ`. -/
theorem noPropReducedCov_channel_nonvacuity {L β₂ γ P B σSq R ts : ℝ}
    (hL : 0 < L) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hP : 0 < P) (hB : 0 < B)
    (hσ : 0 < σSq) (hR : 0 < R) (hts : 0 < ts) (D1 : Matrix (ιMu 1) (ιLam 1) ℂ) :
    0 < gordonHausVariance 2 (canonicalRescaledAmpDist L β₂ γ P B) ∧
      (solAmpShear (N := 1) 1 * (solAmpShear (N := 1) 1)ᴴ) = solAmpCov 1 1 ∧
      (solAmpShear (N := 1) 1 * (solAmpShear (N := 1) 1)ᴴ).det = 1 ∧
      (solAmpShear (N := 1) 1 * (solAmpShear (N := 1) 1)ᴴ).PosDef ∧
      (solAmpShear (N := 1) 1 * (solAmpShear (N := 1) 1)ᴴ)
        (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl 0)) ≠ 0 ∧
      (noPropReducedCov 2 (rescaledNoiseVar σSq R ts)
        (solAmpShear (N := 1) 1 * (solAmpShear (N := 1) 1)ᴴ) D1
        (canonicalRescaledAmpDist L β₂ γ P B)).PosDef := by
  let εSq := rescaledNoiseVar σSq R ts; let Ls := canonicalRescaledAmpDist L β₂ γ P B
  let J : Matrix (ιSol 1) (ιSol 1) ℂ := solAmpShear 1; let M0 := J * Jᴴ
  have hε : 0 < εSq := by dsimp only [εSq]; rw [rescaledNoiseVar_def]; positivity
  have hLs : 0 < Ls := canonicalRescaledAmpDist_pos hL hβ₂ hγ hP hB
  have hM0_eq : M0 = solAmpCov 1 1 := by simp [M0, J, solAmpCov_def]
  have hM0_det : M0.det = 1 := by
    simp [M0, J]
  have hM0_pos : M0.PosDef := by
    rw [hM0_eq, solAmpCov_def]
    simpa [Matrix.star_eq_conjTranspose] using
      (isUnit_solAmpShear (N := 1) 1).posDef_star_right_conjugate_iff.mpr Matrix.PosDef.one
  have hM0_nondiag : M0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl 0)) ≠ 0 := by
    have hentry : M0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl 0)) = (-1 : ℂ) := by
      simp [M0, J, solAmpShear, Matrix.blockLowerShear_def, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    rw [hentry]; norm_num
  refine ⟨?_, hM0_eq, hM0_det, hM0_pos, hM0_nondiag,
    posDef_noPropReducedCov (by norm_num) hε hM0_pos D1 Ls⟩
  rw [gordonHausVariance_def]; norm_num; positivity

/-- Non-diagonal unit-determinant `M0 = J * Jᴴ` witness for full `ιScat 1 0` block
factorization and degree-of-freedom scaling `det(ε² M^k) = ε^(4 M)`. -/
theorem det_ampCov_of_jacobian_nondiag_witness (ε : ℝ) :
    let J : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := ampShear (N := 1) (Nc := 0) 1
    let M0 : Matrix (ιScat 1 0) (ιScat 1 0) ℂ := J * Jᴴ
    M0.PosDef ∧ M0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl (Sum.inl 0))) ≠ 0 ∧
      (((ε ^ 2 : ℝ) : ℂ) • ampCov M0 (1 : Matrix (ιMu 1) (ιLam 1) ℂ)).det = (ε : ℂ) ^ 8 := by
  intro J M0
  have hM0_eq : M0 = ampCov (N := 1) (Nc := 0) 1 1 := by simp [M0, J, ampCov_def]
  have hM0_pos : M0.PosDef := by
    rw [hM0_eq]; exact (posDef_ampCov (1 : Matrix (ιScat 1 0) (ιScat 1 0) ℂ) 1).mpr
      Matrix.PosDef.one
  have hM0_nondiag : M0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl (Sum.inl 0))) ≠ 0 := by
    have hentry : M0 (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl (Sum.inl 0))) = (-1 : ℂ) := by
      simp [M0, J, ampShear, Matrix.blockLowerShear_def, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.fromRows_apply_inl]
    rw [hentry]; norm_num
  have hJ_det : ‖J.det‖ = 1 := by simp [J]
  have hdof : (2 * 2 : ℕ) = 4 * 1 + 2 * 0 := by norm_num
  exact ⟨hM0_pos, hM0_nondiag, by
    simpa using det_ampCov_of_jacobian_dof (M := 2) (N := 1) (Nc := 0) (M0 := M0) (J := J)
      1 hdof rfl hJ_det ε⟩

private lemma exp_le_cosh_abs {η t : ℝ} (hη : 0 < η) (s : ℝ) (hs : s = -η * t ∨ s = η * t) :
    Real.exp s / Real.cosh (2 * η * t) ≤ 2 * Real.exp (-η * |t|) := by
  have hcosh : Real.exp (2 * η * |t|) / 2 ≤ Real.cosh (2 * η * t) := by
    rw [Real.cosh_eq]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * η * t))]
    · rw [abs_of_nonpos ht]
      have hneg : 2 * η * -t = -(2 * η * t) := by ring
      rw [hneg]; linarith [Real.exp_pos (2 * η * t)]
  have hexp_s : Real.exp s ≤ Real.exp (η * |t|) := by
    refine Real.exp_le_exp.mpr ?_
    rcases hs with rfl | rfl
    · nlinarith [neg_le_abs t, hη.le]
    · nlinarith [le_abs_self t, hη.le]
  calc Real.exp s / Real.cosh (2 * η * t)
      ≤ Real.exp (η * |t|) / (Real.exp (2 * η * |t|) / 2) :=
        div_le_div₀ (by positivity) hexp_s (by positivity) hcosh
    _ = 2 * Real.exp (-η * |t|) := by
        rw [div_div_eq_mul_div, mul_comm (Real.exp (η * |t|)) 2, mul_div_assoc,
          show Real.exp (η * |t|) / Real.exp (2 * η * |t|) = Real.exp (-η * |t|) by
            rw [← Real.exp_sub]; ring_nf]

/-- Square-integrability of `ψ₁²` for the 1-soliton ZS eigenfunction (`η > 0`). -/
theorem memLp_oneSolitonPsi1_sq {η : ℝ} (hη : 0 < η) :
    MemLp (fun t : ℝ ↦ oneSolitonPsi1 η t ^ 2) 2 volume := by
  have hcont : Continuous (fun t : ℝ ↦ oneSolitonPsi1 η t ^ 2) := by
    simp_rw [oneSolitonPsi1_apply]
    exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).div (Real.continuous_cosh.comp
        (continuous_const.mul continuous_id)) fun _ ↦ (Real.cosh_pos _).ne')).pow 2
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ oneSolitonPsi1 η t ^ 2) volume :=
    hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 4 * η)).const_mul 16).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
  have h0 : 0 ≤ Real.exp (-η * t) / Real.cosh (2 * η * t) := by positivity
  have hle := exp_le_cosh_abs hη (-η * t) (Or.inl rfl)
  have h4 : (Real.exp (-η * t) / Real.cosh (2 * η * t)) ^ 4 ≤ (2 * Real.exp (-η * |t|)) ^ 4 :=
    pow_le_pow_left₀ h0 hle 4
  have hnorm : ‖‖oneSolitonPsi1 η t ^ 2‖ ^ 2‖ =
      (Real.exp (-η * t) / Real.cosh (2 * η * t)) ^ 4 := by
    simp only [oneSolitonPsi1_apply, Real.norm_of_nonneg (sq_nonneg _), norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h0]; ring
  rw [hnorm]; refine h4.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- Square-integrability of `ψ₂²` for the 1-soliton ZS eigenfunction (`η > 0`). -/
theorem memLp_oneSolitonPsi2_sq {η : ℝ} (hη : 0 < η) :
    MemLp (fun t : ℝ ↦ oneSolitonPsi2 η t ^ 2) 2 volume := by
  have hcont : Continuous (fun t : ℝ ↦ oneSolitonPsi2 η t ^ 2) := by
    simp_rw [oneSolitonPsi2_apply]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).div (Real.continuous_cosh.comp
        (continuous_const.mul continuous_id)) fun _ ↦ (Real.cosh_pos _).ne'))).pow 2
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ oneSolitonPsi2 η t ^ 2) volume :=
    hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 4 * η)).const_mul 16).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
  have h0 : 0 ≤ Real.exp (η * t) / Real.cosh (2 * η * t) := by positivity
  have hle := exp_le_cosh_abs hη (η * t) (Or.inr rfl)
  have h4 : (Real.exp (η * t) / Real.cosh (2 * η * t)) ^ 4 ≤ (2 * Real.exp (-η * |t|)) ^ 4 :=
    pow_le_pow_left₀ h0 hle 4
  have hnorm : ‖‖oneSolitonPsi2 η t ^ 2‖ ^ 2‖ =
      (Real.exp (η * t) / Real.cosh (2 * η * t)) ^ 4 := by
    simp only [oneSolitonPsi2_apply, Real.norm_of_nonneg (sq_nonneg _), norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]; ring
  rw [hnorm]; refine h4.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- Non-vacuity instantiation of Appendix A `covLambda1` and `covLambda2` on the exact
1-soliton Zakharov–Shabat eigenpair `(oneSolitonPsi1 η, oneSolitonPsi2 η)` (`η > 0`). -/
theorem covLambda_oneSoliton_witness {Ω : Type*} [MeasurableSpace Ω] {εSq : ℝ}
    {W : (ℝ → ℂ) → Ω → ℂ} {P : Measure Ω} (hW : IsProperWhiteNoiseCov εSq W P)
    {η : ℝ} (hη : 0 < η) :
    let psi1 := oneSolitonPsi1 η
    let psi2 := oneSolitonPsi2 η
    let g := zsNormalization psi1 psi2
    (∫ ω, pertLambda W psi1 psi2 g ω * star (pertLambda W psi1 psi2 g ω) ∂P = (εSq : ℂ) *
      ∫ t, (psi2 t ^ 2 * star (psi2 t) ^ 2 + psi1 t ^ 2 * star (psi1 t) ^ 2) / (g * star g)) ∧
    (∫ ω, pertLambda W psi1 psi2 g ω * pertLambda W psi1 psi2 g ω ∂P = -(εSq : ℂ) *
      ∫ t, (psi1 t ^ 2 * psi2 t ^ 2 + psi2 t ^ 2 * psi1 t ^ 2) / (g * g)) := by
  have h1 := memLp_oneSolitonPsi1_sq hη
  have h2 := memLp_oneSolitonPsi2_sq hη
  exact ⟨covLambda1 hW _ _ h1 h2 h1 h2, covLambda2 hW _ _ h1 h2 h1 h2⟩

end BlockCovarianceStructure

end Papers.arxiv_2502_17702

end
