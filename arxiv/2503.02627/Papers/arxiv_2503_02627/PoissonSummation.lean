module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.Defs

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Results Related to the Poisson Summation Formula

Formalization of the first half of Section 6 of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`: `IsSmoothLocalized`, multivariate Poisson summation,
iterated Fourier convolution, and perturbed-lattice Poisson
summation.
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Smooth Localized Functions -/

/-- Smooth localized function class of Lemmas 6.1 and 6.2: $f \in C^\infty(\mathbb{R}^d)$ with
bounded and integrable derivatives of all orders and $|f(x)| \le C (1 + \|x\|^{2d})^{-1}$. -/
def IsSmoothLocalized {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ k : ℕ, (∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M) ∧
      Integrable (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) volume) ∧
    (∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ (2 * d))⁻¹)

theorem isSmoothLocalized_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothLocalized f =
      (ContDiff ℝ (⊤ : ℕ∞) f ∧
        (∀ k : ℕ, (∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M) ∧
          Integrable (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) volume) ∧
        (∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ (2 * d))⁻¹)) := by rfl

/-- Characterization of `IsSmoothLocalized` as a 3-part smoothness and decay condition. -/
theorem isSmoothLocalized_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothLocalized f ↔
      ContDiff ℝ (⊤ : ℕ∞) f ∧
        (∀ k : ℕ, (∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M) ∧
          Integrable (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) volume) ∧
        (∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ (2 * d))⁻¹) := by rfl

/-- Constant scalar multiples preserve `IsSmoothLocalized`. -/
theorem IsSmoothLocalized.const_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalized f) (c : ℝ) : IsSmoothLocalized (fun x ↦ c * f x) := by
  rcases hf with ⟨hcd, hderiv, ⟨C, hC0, hdecay⟩⟩
  refine ⟨contDiff_const.mul hcd, fun k ↦ ?_, ⟨|c| * C, by positivity, fun x ↦ ?_⟩⟩
  · rcases hderiv k with ⟨⟨M, hM⟩, hint⟩
    have hnorm : ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ c * f y) x‖ =
        |c| * ‖iteratedFDeriv ℝ k f x‖ := fun x ↦ by
      have heq : (fun y ↦ c * f y) = fun y ↦ c • f y := funext fun y ↦ smul_eq_mul c (f y)
      rw [heq, iteratedFDeriv_const_smul_apply' (hcd.contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
    exact ⟨⟨|c| * max M 0, fun x ↦ by rw [hnorm]; gcongr; exact (hM x).trans (le_max_left M 0)⟩,
      by simp_rw [hnorm]; exact hint.const_mul |c|⟩
  · rw [abs_mul, mul_assoc]; gcongr; exact hdecay x

/-- Every real-valued Schwartz function on $\mathbb{R}^d$ belongs to `IsSmoothLocalized`. -/
theorem isSmoothLocalized_schwartz {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    IsSmoothLocalized f := by
  refine ⟨f.smooth ⊤, fun k ↦ ⟨⟨SchwartzMap.seminorm ℝ 0 k f, fun x ↦ by
    simpa using SchwartzMap.le_seminorm ℝ 0 k f x⟩, SchwartzMap.integrable_norm_iteratedFDeriv f k⟩,
    ⟨SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (2 * d) 0 f, by positivity, fun x ↦ ?_⟩⟩
  have h0 : |f x| ≤ SchwartzMap.seminorm ℝ 0 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 0 0 f x
  have h2d : ‖x‖ ^ (2 * d) * |f x| ≤ SchwartzMap.seminorm ℝ (2 * d) 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ (2 * d) 0 f x
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith

private noncomputable def smoothDecay {d : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 + ‖x‖ ^ 2) ^ m)⁻¹

private theorem contDiff_smoothDecay {d : ℕ} (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothDecay (d := d) m) :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).pow m).inv fun _ ↦ by positivity

private theorem fderiv_smoothDecay {d : ℕ} (m : ℕ) :
    fderiv ℝ (smoothDecay (d := d) m) =
      fun x ↦ ((-2 * (m : ℝ)) * smoothDecay (m + 1) x) • innerSL ℝ x := by
  ext x v; rcases m with _ | m
  · have h0 : smoothDecay (d := d) 0 = fun _ ↦ 1 := funext fun _ ↦ by simp [smoothDecay]
    rw [h0]; simp
  · have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
        (2 • innerSL ℝ x) x := by
      simpa using (TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x).const_add 1
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hpow := HasDerivAt.inv (c := fun t : ℝ ↦ t ^ (m + 1))
      (hasDerivAt_pow (m + 1) (1 + ‖x‖ ^ 2)) (pow_ne_zero _ hpos.ne')
    have heq : smoothDecay (d := d) (m + 1) =
        ((fun t : ℝ ↦ t ^ (m + 1))⁻¹) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2 := rfl
    rw [heq, (hpow.comp_hasFDerivAt x hnsq).fderiv]
    simp only [smoothDecay, Nat.add_sub_cancel, smul_apply, smul_eq_mul]
    push_cast; field_simp [hpos.ne']; ring

private theorem exists_norm_iteratedFDeriv_smoothDecay_le {d : ℕ} :
    ∀ (k m : ℕ), ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (smoothDecay m) x‖ ≤ C * smoothDecay m x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m; rcases k with _ | k
    · refine ⟨1, zero_le_one, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, one_mul,
        Real.norm_of_nonneg (by unfold smoothDecay; positivity)]
    · choose C hC0 hC using fun i (hi : i < k + 1) ↦ ih i hi (m + 1)
      refine ⟨∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * (2 * (m : ℝ) * C i.1 i.2) * max 1 ‖L‖,
        Finset.sum_nonneg fun i _ ↦ by have := hC0 i.1 i.2; positivity, fun x ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, fderiv_smoothDecay]
      refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ)
        (contDiff_const.mul (contDiff_smoothDecay (m + 1))) L.contDiff x (n := k)
        (by simp)).trans ?_
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heq : (fun y ↦ (-2 * (m : ℝ)) * smoothDecay (d := d) (m + 1) y) =
          fun y ↦ (-2 * (m : ℝ)) • smoothDecay (d := d) (m + 1) y := funext fun _ ↦ smul_eq_mul _ _
      rw [heq, iteratedFDeriv_const_smul_apply'
        ((contDiff_smoothDecay (m + 1)).contDiffAt.of_le (by simp)), norm_smul,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_nonneg (Nat.cast_nonneg m)]
      have hi_b := hC i.1 i.2 x; have hCi0 := hC0 i.1 i.2
      have h1_le : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      have hsd0 : 0 ≤ smoothDecay (m + 1) x := by unfold smoothDecay; positivity
      have hsdm0 : 0 ≤ smoothDecay m x := by unfold smoothDecay; positivity
      have hpair : ‖iteratedFDeriv ℝ (k - i.1) L x‖ * smoothDecay (m + 1) x ≤
          max 1 ‖L‖ * smoothDecay m x := by
        rcases Nat.eq_zero_or_pos (k - i.1) with hki | hki
        · rw [hki, norm_iteratedFDeriv_zero, innerSL_apply_norm]
          have hnx : ‖x‖ * (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith [sq_nonneg (‖x‖ - 1)]
          have hdec : ‖x‖ * smoothDecay (m + 1) x ≤ smoothDecay m x := by
            simp only [smoothDecay, pow_succ, mul_inv]
            calc ‖x‖ * (((1 + ‖x‖ ^ 2) ^ m)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹)
                = ((1 + ‖x‖ ^ 2) ^ m)⁻¹ * (‖x‖ * (1 + ‖x‖ ^ 2)⁻¹) := by ring
              _ ≤ ((1 + ‖x‖ ^ 2) ^ m)⁻¹ * 1 := by gcongr
              _ = ((1 + ‖x‖ ^ 2) ^ m)⁻¹ := mul_one _
          exact hdec.trans (le_mul_of_one_le_left hsdm0 (le_max_left 1 ‖L‖))
        · exact mul_le_mul
            ((ContinuousLinearMap.norm_iteratedFDeriv_le_norm L hki x).trans (le_max_right 1 ‖L‖))
            (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1_le (Nat.le_succ m)))
            hsd0 (by positivity)
      calc (k.choose i.1 : ℝ) * ((2 * (m : ℝ)) * ‖iteratedFDeriv ℝ i.1 (smoothDecay (m + 1)) x‖) *
            ‖iteratedFDeriv ℝ (k - i.1) L x‖
          ≤ (k.choose i.1 : ℝ) * ((2 * (m : ℝ)) * (C i.1 i.2 * smoothDecay (m + 1) x)) *
              ‖iteratedFDeriv ℝ (k - i.1) L x‖ := by gcongr
        _ = (k.choose i.1 : ℝ) * (2 * (m : ℝ) * C i.1 i.2) *
              (‖iteratedFDeriv ℝ (k - i.1) L x‖ * smoothDecay (m + 1) x) := by ring
        _ ≤ (k.choose i.1 : ℝ) * (2 * (m : ℝ) * C i.1 i.2) * (max 1 ‖L‖ * smoothDecay m x) := by
            gcongr
        _ = (k.choose i.1 : ℝ) * (2 * (m : ℝ) * C i.1 i.2) * max 1 ‖L‖ * smoothDecay m x := by ring

/-- Smooth algebraic-decay majorant $((1 + \|x\|^2)^{d l})^{-1}$ belongs to `IsSmoothLocalized`
for $d \ge 1$ and $l \ge 1$. -/
theorem isSmoothLocalized_inv_one_add_norm_sq_pow {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l) :
    IsSmoothLocalized (fun x : EuclideanSpace ℝ (Fin d) ↦ ((1 + ‖x‖ ^ 2) ^ (d * l))⁻¹) := by
  change IsSmoothLocalized (smoothDecay (d := d) (d * l))
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (2 * (d * l) : ℕ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; exact_mod_cast (by nlinarith : d < 2 * (d * l))
  have hint_base : Integrable (smoothDecay (d := d) (d * l)) volume := by
    refine (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d))
      (μ := volume) hdim).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [smoothDecay]
    have hexp : -(((2 * (d * l) : ℕ) : ℝ)) / 2 = -((d * l : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨contDiff_smoothDecay (d * l), fun k ↦ ?_, ⟨2, by positivity, fun x ↦ ?_⟩⟩
  · rcases exists_norm_iteratedFDeriv_smoothDecay_le (d := d) k (d * l) with ⟨C, hC0, hC⟩
    exact ⟨⟨C, fun x ↦ (hC x).trans (mul_le_of_le_one_right hC0
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [sq_nonneg ‖x‖]))))⟩,
      (hint_base.const_mul C).mono'
        (((contDiff_smoothDecay (d * l)).continuous_iteratedFDeriv
          (by simp)).norm).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC x)⟩
  · dsimp only [smoothDecay]; rw [abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    refine (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ h1 (Nat.le_mul_of_pos_right d hl))).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have ha : 1 ≤ (1 + ‖x‖ ^ 2) ^ d := one_le_pow₀ h1
    have hb : ‖x‖ ^ (2 * d) ≤ (1 + ‖x‖ ^ 2) ^ d := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    linarith

/-! ### 2. Multivariate Poisson Summation Formula (Theorem 6.1) -/

/-- Supremum norm of a lattice vector `m : Fin d → ℤ` is bounded by its Euclidean norm. -/
theorem norm_pi_int_le_intLatticeVec {d : ℕ} (m : Fin d → ℤ) : ‖m‖ ≤ ‖intLatticeVec m‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
    rw [← Int.norm_cast_real (m i), ← intLatticeVec_apply]; exact PiLp.norm_apply_le _ i

/-- Summability of `‖intLatticeVec m‖ ^ r` on `Fin d → ℤ` for `r < -d`. -/
theorem summable_norm_intLatticeVec_rpow {d : ℕ} {r : ℝ} (hr : r < -(d : ℝ)) :
    Summable fun m : Fin d → ℤ ↦ ‖intLatticeVec m‖ ^ r := by
  refine Summable.of_norm_bounded_eventually
    (TauCeti.summable_pi_int_norm_rpow r (by simpa using hr)) ?_
  filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).compl_mem_cofinite] with m hm
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hm) (norm_pi_int_le_intLatticeVec m)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

private theorem summable_one_add_norm_intLatticeVec_rpow {d : ℕ} {r : ℝ} (hr : r < -(d : ℝ)) :
    Summable fun m : Fin d → ℤ ↦ (1 + ‖intLatticeVec m‖) ^ r := by
  refine Summable.of_norm_bounded_eventually (summable_norm_intLatticeVec_rpow hr) ?_
  filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).compl_mem_cofinite] with m hm
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos
    (lt_of_lt_of_le (norm_pos_iff.2 hm) (norm_pi_int_le_intLatticeVec m))
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- Complex-valued multivariate Poisson summation formula (Theorem 6.1). -/
theorem thm_poisson_complex {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_cont : Continuous g)
    (hg_decay : ∃ C ≥ 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - δ))
    (hg_fourier : Summable fun x : Fin d → ℤ ↦ ‖fourierPaper g (intLatticeVec x)‖) :
    Summable (fun x : Fin d → ℤ ↦ g (intLatticeVec x)) ∧
      ∑' x : Fin d → ℤ, g (intLatticeVec x) =
        ∑' x : Fin d → ℤ, fourierPaper g (intLatticeVec x) := by
  rcases hg_decay with ⟨C, hC0, δ, hδ, hbound⟩
  have hsum_base : Summable fun m : Fin d → ℤ ↦ (1 + ‖intLatticeVec m‖) ^ (-(d : ℝ) - δ) :=
    summable_one_add_norm_intLatticeVec_rpow (by linarith)
  have hball_bound : ∀ R ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → ∀ m : Fin d → ℤ,
      ‖g (x + intLatticeVec m)‖ ≤
        C * (1 + R) ^ ((d : ℝ) + δ) * (1 + ‖intLatticeVec m‖) ^ (-(d : ℝ) - δ) := by
    intro R hR0 x hx m
    have htri : 1 + ‖intLatticeVec m‖ ≤ (1 + R) * (1 + ‖x + intLatticeVec m‖) := by
      have h1 : ‖intLatticeVec m‖ ≤ ‖x + intLatticeVec m‖ + ‖x‖ := by
        simpa using norm_sub_le (x + intLatticeVec m) x
      nlinarith [norm_nonneg (x + intLatticeVec m)]
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity) htri
      (by linarith [Nat.cast_nonneg (α := ℝ) d] : -(d : ℝ) - δ ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hle
    have hinv : (1 + R) ^ ((d : ℝ) + δ) * (1 + R) ^ (-(d : ℝ) - δ) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      have hexp0 : (d : ℝ) + δ + (-(d : ℝ) - δ) = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    have hrpow : (1 + ‖x + intLatticeVec m‖) ^ (-(d : ℝ) - δ) ≤
        (1 + R) ^ ((d : ℝ) + δ) * (1 + ‖intLatticeVec m‖) ^ (-(d : ℝ) - δ) := by
      calc (1 + ‖x + intLatticeVec m‖) ^ (-(d : ℝ) - δ)
          = (1 + R) ^ ((d : ℝ) + δ) * ((1 + R) ^ (-(d : ℝ) - δ) *
              (1 + ‖x + intLatticeVec m‖) ^ (-(d : ℝ) - δ)) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (1 + R) ^ ((d : ℝ) + δ) * (1 + ‖intLatticeVec m‖) ^ (-(d : ℝ) - δ) := by gcongr
    exact (hbound _).trans (by rw [mul_assoc]; gcongr)
  refine ⟨Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ hbound (intLatticeVec m)) (hsum_base.mul_left C)), ?_⟩
  let P : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑' m : Fin d → ℤ, g (x + intLatticeVec m)
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]; intro x₀
    have hmem : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (‖x₀‖ + 1) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    refine (continuousOn_tsum (fun m ↦ (hg_cont.comp (continuous_add_const _)).continuousOn)
      (hsum_base.mul_left (C * (1 + (‖x₀‖ + 1)) ^ ((d : ℝ) + δ))) fun m x hx ↦
      hball_bound (‖x₀‖ + 1) (by positivity) x
        (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)) m).continuousAt
      (Metric.isOpen_ball.mem_nhds hmem)
  have hper : ∀ k : Fin d → ℤ,
      Function.Periodic (fun y : Fin d → ℝ ↦ P (WithLp.toLp 2 y)) (fun i ↦ (k i : ℝ)) := by
    intro k y
    have hadd : WithLp.toLp 2 (y + fun i ↦ (k i : ℝ)) = WithLp.toLp 2 y + intLatticeVec k := by
      ext i; simp
    simp only [P, hadd, add_assoc, ← intLatticeVec_add]
    exact (Equiv.addLeft k).tsum_eq fun m ↦ g (WithLp.toLp 2 y + intLatticeVec m)
  obtain ⟨G_fn, hG_cont, hG_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (hP_cont.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous) hper
  let G : C(UnitAddTorus (Fin d), ℂ) := ⟨G_fn, hG_cont⟩
  have hg_int : Integrable g volume :=
    ((integrable_one_add_norm
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith :
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + δ)).const_mul C).mono'
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have hexp : -((d : ℝ) + δ) = -(d : ℝ) - δ := by ring
        rw [hexp]; exact hbound x)
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let L := Submodule.span ℤ (Set.range o.toBasis)
  let latEquiv : (Fin d → ℤ) ≃ₗ[ℤ] L := (o.toBasis.restrictScalars ℤ).equivFun.symm
  have hlat_coe : ∀ m : Fin d → ℤ, (latEquiv m : EuclideanSpace ℝ (Fin d)) = intLatticeVec m := by
    intro m; ext i
    have hrepr : o.repr (latEquiv m : EuclideanSpace ℝ (Fin d)) i = m i := by
      rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
        ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp
    simpa [o] using hrepr
  have hcoeff : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff G n = fourierPaper g (intLatticeVec (-n)) := by
    intro n; rw [UnitAddTorus.mFourierCoeff_eq_integral G n 0]
    let coords : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hcube_ae : coords ⁻¹' {y : Fin d → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin d → ℝ) i)
        ((0 : Fin d → ℝ) i + 1)} =ᵐ[volume] ZSpan.fundamentalDomain o.toBasis := by
      have hcube : {y : Fin d → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin d → ℝ) i)
          ((0 : Fin d → ℝ) i + 1)} =ᵐ[volume] univ.pi fun _ : Fin d ↦ Ico (0 : ℝ) 1 := by
        have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
          (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
        simpa [Set.pi, volume_pi] using this
      have hset : coords ⁻¹' (univ.pi fun _ : Fin d ↦ Ico (0 : ℝ) 1) =
          ZSpan.fundamentalDomain o.toBasis := by
        ext x; simp [coords, ZSpan.mem_fundamentalDomain, o, EuclideanSpace.basisFun_repr]
      rw [← hset]; exact hmp.quasiMeasurePreserving.preimage_ae_eq hcube
    rw [← hmp.setIntegral_preimage_emb coords.measurableEmbedding, setIntegral_congr_set hcube_ae]
    set D := ZSpan.fundamentalDomain o.toBasis
    have hD_bdd := ZSpan.fundamentalDomain_isBounded o.toBasis
    obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall 0
    have hchar_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        UnitAddTorus.mFourier (-n) (fun i ↦ (coords x i : UnitAddCircle)) =
          Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫) := by
      intro x; rw [TauCeti.UnitAddTorus.mFourier_coe_apply]; congr 1
      have hinner : ⟪intLatticeVec (-n), x⟫ = ∑ i : Fin d, ((-n i : ℤ) : ℝ) * coords x i := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [coords, mul_comm]
      rw [Finset.mul_sum, hinner, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Pi.neg_apply]; push_cast; ring
    have hcongr_D :
        (∫ x in D, UnitAddTorus.mFourier (-n) (fun i ↦ (coords x i : UnitAddCircle)) •
            G (fun i ↦ (coords x i : UnitAddCircle))) =
          ∫ x in D, ∑' m : Fin d → ℤ,
            g (x + intLatticeVec m) *
              Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫) := by
      refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
      dsimp only [G, ContinuousMap.coe_mk]
      rw [hG_eq, hchar_eq, smul_eq_mul, Function.comp_apply]
      have htoLp : (EuclideanSpace.equiv (Fin d) ℝ).symm (coords x) = x := rfl
      rw [htoLp]; dsimp only [P]; rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ mul_comm _ _
    rw [hcongr_D]
    let R' := max R 0
    have hR' : D ⊆ Metric.closedBall 0 R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
    have hnorm_exp : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫)‖ = 1 := fun x ↦ by
      have : 2 * Real.pi * Complex.I * (⟪intLatticeVec (-n), x⟫ : ℂ) =
          ((2 * Real.pi * ⟪intLatticeVec (-n), x⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hint_term : ∀ m : Fin d → ℤ,
        Integrable (fun x ↦ g (x + intLatticeVec m) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫)) (volume.restrict D) :=
      fun m ↦ (((hg_cont.comp (continuous_add_const _)).mul
        (by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall 0 R')).mono_set hR'
    have hsum_int : Summable fun m : Fin d → ℤ ↦
        ∫ x in D, ‖g (x + intLatticeVec m) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((hsum_base.mul_left (C * (1 + R') ^ ((d : ℝ) + δ))).mul_right (volume.real D))
      have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
        (f := fun x ↦ ‖g (x + intLatticeVec m) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫)‖)
        (C := C * (1 + R') ^ ((d : ℝ) + δ) * (1 + ‖intLatticeVec m‖) ^ (-(d : ℝ) - δ))
        hD_bdd.measure_lt_top fun x hx ↦ by
          rw [norm_mul, hnorm_exp, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
          have hd0 := Metric.mem_closedBall.mp (hR' hx); rw [dist_zero_right] at hd0
          exact hball_bound R' (le_max_right R 0) x hd0 m
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hle
    rw [(integral_tsum_of_summable_integral_norm hint_term hsum_int).symm, fourierPaper_def]
    have : VAddInvariantMeasure L (EuclideanSpace ℝ (Fin d)) volume :=
      inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (EuclideanSpace ℝ (Fin d)) volume)
    have hint_fourier : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        g x * Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫)) volume :=
      hg_int.norm.mono' (hg_cont.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (2 * Real.pi * Complex.I * ⟪intLatticeVec (-n), x⟫)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [norm_mul, hnorm_exp, mul_one])
    rw [(ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _ hint_fourier,
      ← latEquiv.toEquiv.tsum_eq]
    refine tsum_congr fun m ↦ setIntegral_congr_fun
      (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
    dsimp only [LinearEquiv.coe_toEquiv]
    rw [Submodule.vadd_def, vadd_eq_add, hlat_coe, add_comm (intLatticeVec m) x]
    congr 1; rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨∑ i : Fin d, n i * m i, ?_⟩
    rw [inner_add_right, PiLp.inner_apply (intLatticeVec (-n)) (intLatticeVec m)]
    simp only [intLatticeVec_apply, Pi.neg_apply, RCLike.inner_apply, conj_trivial]; push_cast
    have hcomm : ∑ i : Fin d, (m i : ℂ) * -(n i : ℂ) = -(∑ i : Fin d, (n i : ℂ) * (m i : ℂ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomm]; ring
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff G) :=
    Summable.of_norm (by simp_rw [hcoeff]; exact (Equiv.neg (Fin d → ℤ)).summable_iff.2 hg_fourier)
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff 0
  have h0_coe : (0 : UnitAddTorus (Fin d)) = fun i ↦ (((0 : Fin d → ℝ) i : ℝ) : UnitAddCircle) :=
    funext fun _ ↦ by simp
  have hG0 : G 0 = ∑' x : Fin d → ℤ, g (intLatticeVec x) := by
    rw [h0_coe]; dsimp only [G, ContinuousMap.coe_mk]
    rw [hG_eq, Function.comp_apply, map_zero]; dsimp only [P]; simp_rw [zero_add]
  have hmF0 : ∀ i : Fin d → ℤ, UnitAddTorus.mFourier i 0 = 1 := fun i ↦ by
    rw [h0_coe, TauCeti.UnitAddTorus.mFourier_coe_apply]; simp
  rw [← hG0, ← hseries.tsum_eq]
  simp_rw [hmF0, smul_eq_mul, mul_one, hcoeff]
  exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun m ↦ fourierPaper g (intLatticeVec m)

/-- Real-valued multivariate Poisson summation formula (Theorem 6.1). -/
theorem thm_poisson {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g)
    (hg_decay : ∃ C ≥ 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |g x| ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - δ))
    (hg_fourier : Summable fun x : Fin d → ℤ ↦ ‖fourierPaperReal g (intLatticeVec x)‖) :
    Summable (fun x : Fin d → ℤ ↦ g (intLatticeVec x)) ∧
      ((∑' x : Fin d → ℤ, g (intLatticeVec x) : ℝ) : ℂ) =
        ∑' x : Fin d → ℤ, fourierPaperReal g (intLatticeVec x) := by
  rcases hg_decay with ⟨C, hC0, δ, hδ, hbound⟩
  have h := thm_poisson_complex (g := fun x ↦ (g x : ℂ)) (Complex.continuous_ofReal.comp hg_cont)
    ⟨C, hC0, δ, hδ, fun x ↦ by simpa [Complex.norm_real] using hbound x⟩
    (by simpa [fourierPaperReal_def] using hg_fourier)
  refine ⟨Complex.summable_ofReal.mp h.1, ?_⟩
  rw [Complex.ofReal_tsum]; simpa [fourierPaperReal_def] using h.2

/-! ### 3. Iterated Fourier Convolution of Smoothed Perturbations (Lemma 6.1) -/

private theorem one_add_norm_pow_mul_le_of_pow_mul_le {d : ℕ} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) {a : ℝ} (ha0 : 0 ≤ a) (y : EuclideanSpace ℝ (Fin d))
    (h0 : a ≤ M₀) (hd1 : ‖y‖ ^ (d + 1) * a ≤ M₁) :
    (1 + ‖y‖) ^ (d + 1) * a ≤ 2 ^ (d + 1) * (M₀ + M₁) := by
  rcases le_total ‖y‖ 1 with hy | hy
  · calc (1 + ‖y‖) ^ (d + 1) * a ≤ 2 ^ (d + 1) * M₀ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) h0 ha0 (by positivity)
      _ ≤ 2 ^ (d + 1) * (M₀ + M₁) := by gcongr; linarith
  · have h1 : (1 + ‖y‖) ^ (d + 1) ≤ 2 ^ (d + 1) * ‖y‖ ^ (d + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc (1 + ‖y‖) ^ (d + 1) * a ≤ (2 ^ (d + 1) * ‖y‖ ^ (d + 1)) * a :=
          mul_le_mul_of_nonneg_right h1 ha0
      _ = 2 ^ (d + 1) * (‖y‖ ^ (d + 1) * a) := by ring
      _ ≤ 2 ^ (d + 1) * M₁ := by gcongr
      _ ≤ 2 ^ (d + 1) * (M₀ + M₁) := by gcongr; linarith

private theorem smoothLocalized_shiftedExpectation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalized f)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P) :
    let Ef : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((∫ ω, f (x + ξ ω) ∂P : ℝ) : ℂ)
    ContDiff ℝ (⊤ : ℕ∞) Ef ∧
      (∀ k : ℕ, (∃ M ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k Ef x‖ ≤ M) ∧
        Integrable (iteratedFDeriv ℝ k Ef) volume) ∧
      (∀ y : EuclideanSpace ℝ (Fin d),
        𝓕 Ef y = starRingEnd ℂ (fourierPaperReal f y) * perturbationCharFun ξ P y) := by
  rcases hf with ⟨hcd, hderiv, _⟩
  let E_real : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ ω, f (x + ξ ω) ∂P
  let Ef : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (E_real x : ℂ)
  choose M_raw hM_raw using fun k ↦ (hderiv k).1
  let M : ℕ → ℝ := fun k ↦ max (M_raw k) 0
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦ le_max_right _ _
  have hM : ∀ k z, ‖iteratedFDeriv ℝ k f z‖ ≤ M k :=
    fun k z ↦ (hM_raw k z).trans (le_max_left _ _)
  have hmeas_jet : ∀ k x, AEStronglyMeasurable (fun ω ↦ iteratedFDeriv ℝ k f (x + ξ ω)) P :=
    fun k x ↦ ((hcd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable).comp_aemeasurable
      (hξ.const_add x)
  have hhasFDeriv : ∀ k x, HasFDerivAt (fun z ↦ ∫ ω, iteratedFDeriv ℝ k f (z + ξ ω) ∂P)
      (∫ ω, (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ)
        (iteratedFDeriv ℝ (k + 1) f (x + ξ ω)) ∂P) x := by
    intro k x
    let C_eq := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) Filter.univ_mem
      (Eventually.of_forall fun z ↦ hmeas_jet k z)
      (Integrable.of_bound (hmeas_jet k x) (M k) (Eventually.of_forall fun ω ↦ hM k _))
      (F' := fun z ω ↦ C_eq (iteratedFDeriv ℝ (k + 1) f (z + ξ ω)))
      (C_eq.isometry.continuous.comp_aestronglyMeasurable (hmeas_jet (k + 1) x))
      (Eventually.of_forall fun ω z _ ↦ by
        rw [LinearIsometryEquiv.norm_map]; exact hM (k + 1) (z + ξ ω))
      (integrable_const (M (k + 1))) (Eventually.of_forall fun ω z _ ↦ ?_)
    have hlt : (k : WithTop ℕ∞) < (⊤ : ℕ∞) := by exact_mod_cast ENat.natCast_lt_top k
    have h1 := (hcd.differentiable_iteratedFDeriv hlt (z + ξ ω)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (ξ ω))
    have h2 : fderiv ℝ (iteratedFDeriv ℝ k f) (z + ξ ω) =
        C_eq (iteratedFDeriv ℝ (k + 1) f (z + ξ ω)) := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    simpa [Function.comp_def, ContinuousLinearMap.comp_id, h2] using h1
  have hjet_eq : ∀ k : ℕ, iteratedFDeriv ℝ k E_real =
      fun x ↦ ∫ ω, iteratedFDeriv ℝ k f (x + ξ ω) ∂P := by
    intro k; induction k with
    | zero =>
      ext x m
      have hint0 : Integrable (fun ω ↦ f (x + ξ ω)) P :=
        Integrable.of_bound (hcd.continuous.aestronglyMeasurable.comp_aemeasurable (hξ.const_add x))
          (M 0) (Eventually.of_forall fun ω ↦ by
            simpa [norm_iteratedFDeriv_zero] using hM 0 (x + ξ ω))
      have hcomm := ((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
        ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm hint0
      simpa [E_real, iteratedFDeriv_zero_eq_comp] using congrArg (fun g ↦ g m) hcomm.symm
    | succ k ih =>
      ext x m
      let C_eq := continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hhasFDeriv k x).fderiv]
      have hint_k1 : Integrable (fun ω ↦ iteratedFDeriv ℝ (k + 1) f (x + ξ ω)) P :=
        Integrable.of_bound (hmeas_jet (k + 1) x) (M (k + 1))
          (Eventually.of_forall fun ω ↦ hM (k + 1) _)
      let C_clm : (EuclideanSpace ℝ (Fin d) [×k + 1]→L[ℝ] ℝ) →L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) [×k]→L[ℝ] ℝ) :=
        C_eq.toContinuousLinearEquiv.toContinuousLinearMap
      have hint_c : Integrable (fun ω ↦ C_clm (iteratedFDeriv ℝ (k + 1) f (x + ξ ω))) P :=
        ContinuousLinearMap.integrable_comp C_clm hint_k1
      let evR : (EuclideanSpace ℝ (Fin d) [×k + 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ m
      let evL : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ
          (Fin.tail m)).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) [×k]→L[ℝ] ℝ) (m 0))
      have hR := evR.integral_comp_comm hint_k1
      have hL := evL.integral_comp_comm hint_c
      have hpt : ∀ ω, evR (iteratedFDeriv ℝ (k + 1) f (x + ξ ω)) =
          evL (C_clm (iteratedFDeriv ℝ (k + 1) f (x + ξ ω))) := fun ω ↦ by
        simp [evR, evL, C_clm, C_eq]
      calc (C_eq.symm (∫ ω, C_eq (iteratedFDeriv ℝ (k + 1) f (x + ξ ω)) ∂P)) m
          = evL (∫ ω, C_clm (iteratedFDeriv ℝ (k + 1) f (x + ξ ω)) ∂P) := by
            simp [evL, C_clm, C_eq]
        _ = ∫ ω, evL (C_clm (iteratedFDeriv ℝ (k + 1) f (x + ξ ω))) ∂P := hL.symm
        _ = ∫ ω, evR (iteratedFDeriv ℝ (k + 1) f (x + ξ ω)) ∂P := by simp_rw [hpt]
        _ = evR (∫ ω, iteratedFDeriv ℝ (k + 1) f (x + ξ ω) ∂P) := hR
  have hE_smooth : ContDiff ℝ (⊤ : ℕ∞) E_real :=
    contDiff_infty.2 fun N ↦ contDiff_iff_continuous_differentiable.2
      ⟨fun k _ ↦ by
        rw [hjet_eq k]
        exact continuous_of_dominated (fun x ↦ hmeas_jet k x)
          (fun _ ↦ Eventually.of_forall fun _ ↦ hM k _) (integrable_const (M k))
          (Eventually.of_forall fun _ ↦ (hcd.continuous_iteratedFDeriv (by simp)).comp
            (continuous_add_const _)),
      fun k _ ↦ by rw [hjet_eq k]; exact fun x ↦ (hhasFDeriv k x).differentiableAt⟩
  have hEf_smooth : ContDiff ℝ (⊤ : ℕ∞) Ef := Complex.ofRealCLM.contDiff.comp hE_smooth
  have hm_add : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ p.1 + ξ p.2)
      (volume.prod P) :=
    measurable_fst.aemeasurable.add
      (hξ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hprod_jet_int : ∀ k : ℕ, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ iteratedFDeriv ℝ k f (p.1 + ξ p.2))
      (volume.prod P) := by
    intro k
    have hasm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ iteratedFDeriv ℝ k f (p.1 + ξ p.2))
        (volume.prod P) :=
      ((hcd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable).comp_aemeasurable hm_add
    rw [integrable_prod_iff' hasm]
    refine ⟨Eventually.of_forall fun ω ↦ by
      dsimp only
      exact ((hderiv k).2.comp_add_right (ξ ω)).mono'
        (((hcd.continuous_iteratedFDeriv (by simp)).comp
          (continuous_add_const _)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ le_rfl), ?_⟩
    have hshift_eq : (fun ω : Ω ↦ ∫ x, ‖iteratedFDeriv ℝ k f (x + ξ ω)‖) =
        fun _ ↦ ∫ u, ‖iteratedFDeriv ℝ k f u‖ :=
      funext fun ω ↦ integral_add_right_eq_self (fun u ↦ ‖iteratedFDeriv ℝ k f u‖) (ξ ω)
    rw [hshift_eq]; exact integrable_const _
  have hEf_deriv : ∀ k : ℕ, (∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k Ef x‖ ≤ B) ∧
      Integrable (iteratedFDeriv ℝ k Ef) volume := by
    intro k
    have hle : ∀ x, ‖iteratedFDeriv ℝ k Ef x‖ ≤ ∫ ω, ‖iteratedFDeriv ℝ k f (x + ξ ω)‖ ∂P := by
      intro x
      have h1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left Complex.ofRealCLM
        (hE_smooth.contDiffAt (x := x)) (x := x) (n := k) (by simp)
      have h2 : ‖Complex.ofRealCLM‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
      calc ‖iteratedFDeriv ℝ k Ef x‖ ≤ 1 * ‖iteratedFDeriv ℝ k E_real x‖ := h1.trans (by gcongr)
        _ = ‖∫ ω, iteratedFDeriv ℝ k f (x + ξ ω) ∂P‖ := by rw [one_mul, hjet_eq k]
        _ ≤ ∫ ω, ‖iteratedFDeriv ℝ k f (x + ξ ω)‖ ∂P := norm_integral_le_integral_norm _
    refine ⟨⟨M k, hM0 k, fun x ↦ (hle x).trans ((integral_mono
      (Integrable.of_bound (hmeas_jet k x).norm (M k) (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM k _))
      (integrable_const _) (fun _ ↦ hM k _)).trans_eq (by simp))⟩,
      ((hprod_jet_int k).norm.integral_prod_left).mono'
        (hEf_smooth.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall hle)⟩
  refine ⟨hEf_smooth, hEf_deriv, fun y ↦ ?_⟩
  rw [Real.fourier_eq', conj_fourierPaperReal, Real.fourier_eq', perturbationCharFun_def]
  have hprod_int : Integrable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      Complex.exp ((-2 * Real.pi * ⟪x, y⟫ : ℝ) * Complex.I) * (f (x + ξ ω) : ℂ))
      (volume.prod P) := by
    have hasm_exp : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        Complex.exp ((-2 * Real.pi * ⟪p.1, y⟫ : ℝ) * Complex.I)) (volume.prod P) :=
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((-2 * Real.pi * ⟪x, y⟫ : ℝ) * Complex.I)).aestronglyMeasurable
          ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hasm_f : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ (f (p.1 + ξ p.2) : ℂ)) (volume.prod P) :=
      (Complex.continuous_ofReal.comp hcd.continuous).aestronglyMeasurable.comp_aemeasurable hm_add
    refine (hprod_jet_int 0).norm.mono' (hasm_exp.mul hasm_f) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      norm_iteratedFDeriv_zero]
  have hswap_lhs : (∫ x, Complex.exp ((-2 * Real.pi * ⟪x, y⟫ : ℝ) * Complex.I) • Ef x) =
      ∫ x, ∫ ω, Complex.exp ((-2 * Real.pi * ⟪x, y⟫ : ℝ) * Complex.I) * (f (x + ξ ω) : ℂ) ∂P :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [Ef, E_real, smul_eq_mul]
      have h_ofR : ((∫ ω, f (x + ξ ω) ∂P : ℝ) : ℂ) = ∫ ω, (f (x + ξ ω) : ℂ) ∂P :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [h_ofR, ← integral_const_mul])
  rw [hswap_lhs, integral_integral_swap hprod_int]
  have hinner_eval : ∀ ω,
      (∫ x, Complex.exp ((-2 * Real.pi * ⟪x, y⟫ : ℝ) * Complex.I) * (f (x + ξ ω) : ℂ)) =
        (∫ u, Complex.exp ((-2 * Real.pi * ⟪u, y⟫ : ℝ) * Complex.I) • (f u : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪y, ξ ω⟫) := by
    intro ω
    have hsub := integral_add_right_eq_self (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((-2 * Real.pi * ⟪u - ξ ω, y⟫ : ℝ) * Complex.I) * (f u : ℂ)) (ξ ω)
    simp only [add_sub_cancel_right] at hsub
    rw [hsub, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [smul_eq_mul]
    have hexp : Complex.exp ((-2 * Real.pi * ⟪u - ξ ω, y⟫ : ℝ) * Complex.I) =
        Complex.exp ((-2 * Real.pi * ⟪u, y⟫ : ℝ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪y, ξ ω⟫) := by
      rw [← Complex.exp_add]; congr 1
      rw [inner_sub_left, real_inner_comm y (ξ ω)]; push_cast; ring
    rw [hexp]; ring
  simp_rw [hinner_eval]; exact integral_const_mul _ _

/-- Iterated Fourier convolution properties (Lemma 6.1). -/
theorem lemma_fourier_convol {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, IsSmoothLocalized (f i))
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P) :
    let s : EuclideanSpace ℝ (Fin d) → ℂ :=
      iteratedConv n
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y)
    Continuous s ∧ Integrable s volume ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        fourierPaper s x = ∏ i : Fin n, ((∫ ω, f i (x + ξ ω) ∂P : ℝ) : ℂ)) ∧
      (∀ k : ℕ, ∃ M ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ k * ‖s y‖ ≤ M) := by
  let Ef : Fin n → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i x ↦ ((∫ ω, f i (x + ξ ω) ∂P : ℝ) : ℂ)
  let g : Fin n → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y
  have hEf := fun i ↦ smoothLocalized_shiftedExpectation (hf i) hξ
  have hg_eq : ∀ i y, g i y = 𝓕 (Ef i) y := fun i y ↦ ((hEf i).2.2 y).symm
  have hg_props : ∀ i : Fin n, Continuous (g i) ∧ BddAbove (range fun y ↦ ‖g i y‖) ∧
      Integrable (g i) volume ∧ ∀ x, fourierPaper (g i) x = Ef i x := by
    intro i; have hEf_i := hEf i
    have hEf_int : Integrable (Ef i) volume :=
      (((hEf_i.2.1 0).2).norm).mono' hEf_i.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          dsimp only [Ef]; rw [Complex.norm_real, norm_iteratedFDeriv_zero, Complex.norm_real])
    have hg_fun : g i = 𝓕 (Ef i) := funext (hg_eq i)
    have hcont : Continuous (g i) := by
      rw [hg_fun, ← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hEf_int)]
      exact (Real.Lp.fourierTransform _).continuous
    have h0 : ∀ y, ‖g i y‖ ≤ ∫ v, ‖Ef i v‖ := fun y ↦ by
      rw [hg_eq]; exact Real.norm_fourier_le_integral_norm _ _
    let C₀ := ∫ v, ‖Ef i v‖; let C₁ := ∫ v, ‖iteratedFDeriv ℝ (d + 1) (Ef i) v‖
    have hg_int : Integrable (g i) volume := by
      refine ((integrable_one_add_norm
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self d :
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < ((d + 1 : ℕ) : ℝ))).const_mul
        (2 ^ (d + 1) * (C₀ + C₁))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀' (by positivity)]
      refine one_add_norm_pow_mul_le_of_pow_mul_le
        (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
        (norm_nonneg _) y (h0 y) ?_
      have hN := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := d + 1)
        (fun n _ ↦ hEf_i.1.differentiable_iteratedFDeriv (m := n)
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)))
        (fun m _ ↦ (hEf_i.2.1 m).2) y
      rw [← hg_eq i y] at hN
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y)
        (le_mul_of_one_le_left (norm_nonneg y) (by linarith [Real.two_le_pi])) _)
        (norm_nonneg _)).trans hN
    exact ⟨hcont, ⟨C₀, by rintro _ ⟨y, rfl⟩; exact h0 y⟩, hg_int, fun x ↦ by
      rw [fourierPaper_eq_fourierInv, hg_fun]
      exact congrFun (hEf_i.1.continuous.fourierInv_fourier_eq hEf_int (hg_fun ▸ hg_int)) x⟩
  have hconv_ind : ∀ (m : ℕ) (g' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℂ)
      (Ef' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ i, Continuous (g' i) ∧ BddAbove (range fun y ↦ ‖g' i y‖) ∧
        Integrable (g' i) volume ∧ ∀ x, fourierPaper (g' i) x = Ef' i x) →
      Continuous (iteratedConv (m + 1) g') ∧
        BddAbove (range fun y ↦ ‖iteratedConv (m + 1) g' y‖) ∧
        Integrable (iteratedConv (m + 1) g') volume ∧
        ∀ x, fourierPaper (iteratedConv (m + 1) g') x = ∏ i : Fin (m + 1), Ef' i x := by
    intro m; induction m with
    | zero =>
      intro g' Ef' h'; rw [iteratedConv_one]
      exact ⟨(h' 0).1, (h' 0).2.1, (h' 0).2.2.1, fun x ↦ by
        rw [Fin.prod_univ_one]; exact (h' 0).2.2.2 x⟩
    | succ m ih =>
      intro g' Ef' h'; rw [iteratedConv_succ_succ]
      have hlast := h' (Fin.last (m + 1))
      have hinit := ih (Fin.init g') (Fin.init Ef') (fun j ↦ h' j.castSucc)
      rcases hlast.2.1 with ⟨B, hB⟩
      refine ⟨BddAbove.continuous_convolution_left_of_integrable
          (L := ContinuousLinearMap.mul ℂ ℂ) ⟨B, hB⟩ hlast.1 hinit.2.2.1,
        ⟨B * ∫ t, ‖iteratedConv (m + 1) (Fin.init g') t‖, ?_⟩,
        Integrable.integrable_convolution
          (L := ContinuousLinearMap.mul ℂ ℂ) hlast.2.2.1 hinit.2.2.1, fun x ↦ ?_⟩
      · rintro _ ⟨y, rfl⟩; dsimp only; rw [MeasureTheory.convolution_mul]
        have hint_dom := (hinit.2.2.1.norm.comp_sub_left y).const_mul B
        calc ‖∫ t, g' (Fin.last (m + 1)) t * iteratedConv (m + 1) (Fin.init g') (y - t)‖
            ≤ ∫ t, ‖g' (Fin.last (m + 1)) t * iteratedConv (m + 1) (Fin.init g') (y - t)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t, B * ‖iteratedConv (m + 1) (Fin.init g') (y - t)‖ :=
              integral_mono (hint_dom.mono'
                ((hlast.1.aestronglyMeasurable.mul
                  (hinit.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm)
                (Eventually.of_forall fun t ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
                  exact mul_le_mul_of_nonneg_right (hB ⟨t, rfl⟩) (norm_nonneg _)))
                hint_dom fun t ↦ by
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB ⟨t, rfl⟩) (norm_nonneg _)
          _ = B * ∫ t, ‖iteratedConv (m + 1) (Fin.init g') t‖ := by
              rw [integral_const_mul,
                integral_sub_left_eq_self (fun t ↦ ‖iteratedConv (m + 1) (Fin.init g') t‖)
                  volume y]
      · rw [fourierPaper_eq_fourier_neg,
          Real.fourier_mul_convolution_eq hlast.2.2.1 hinit.2.2.1 (-x),
          ← fourierPaper_eq_fourier_neg, ← fourierPaper_eq_fourier_neg,
          hlast.2.2.2 x, hinit.2.2.2 x, mul_comm, Fin.prod_univ_castSucc (f := fun i ↦ Ef' i x)]
        rfl
  have hint_fsum : ∀ (S : Finset ℕ) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j ∈ S, Integrable (φ j) volume) → Integrable (fun x ↦ ∑ j ∈ S, φ j x) volume := by
    intro S φ; induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert j S hj ihS =>
      intro hS; simp_rw [Finset.sum_insert hj]
      exact (hS j (Finset.mem_insert_self j S)).add
        (ihS fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
  have hprod_smooth_int : ∀ (m : ℕ) (Ef' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (Ef' i) ∧
        ∀ k, (∃ B ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k (Ef' i) x‖ ≤ B) ∧
          Integrable (iteratedFDeriv ℝ k (Ef' i)) volume) →
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∏ i : Fin (m + 1), Ef' i x) ∧
        ∀ k, Integrable (iteratedFDeriv ℝ k fun x ↦ ∏ i : Fin (m + 1), Ef' i x) volume := by
    intro m; induction m with
    | zero =>
      intro Ef' h'
      have heq : (fun x ↦ ∏ i : Fin 1, Ef' i x) = Ef' 0 := funext fun _ ↦ Fin.prod_univ_one _
      rw [heq]; exact ⟨(h' 0).1, fun k ↦ ((h' 0).2 k).2⟩
    | succ m ih =>
      intro Ef' h'
      have heq : (fun x ↦ ∏ i : Fin (m + 2), Ef' i x) =
          fun x ↦ (∏ i : Fin (m + 1), Ef' i.castSucc x) * Ef' (Fin.last (m + 1)) x :=
        funext fun _ ↦ Fin.prod_univ_castSucc _
      rw [heq]
      have hA := ih (fun i ↦ Ef' i.castSucc) (fun i ↦ h' i.castSucc)
      have hB := h' (Fin.last (m + 1))
      refine ⟨hA.1.mul hB.1, fun k ↦ ?_⟩
      choose MB hMB0 hMB using fun j ↦ (hB.2 j).1
      let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
        (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun z ↦ ∏ i : Fin (m + 1), Ef' i.castSucc z) x‖ *
          MB (k - j)
      refine (hint_fsum (Finset.range (k + 1)) φ fun j _ ↦
        (((hA.2 j).norm.const_mul (k.choose j : ℝ)).mul_const (MB (k - j)))).mono'
        ((hA.1.mul hB.1).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦
          (norm_iteratedFDeriv_mul_le hA.1 hB.1 x (n := k) (by simp)).trans
            (Finset.sum_le_sum fun j _ ↦ by
              dsimp only [φ]
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left (hMB (k - j) x) (norm_nonneg _)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs_all := hconv_ind m g Ef hg_props
  let s := iteratedConv (m + 1) g
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∏ i : Fin (m + 1), Ef i x
  rcases hprod_smooth_int m Ef (fun i ↦ ⟨(hEf i).1, (hEf i).2.1⟩) with ⟨hG_smooth, hG_deriv_int⟩
  have hG_int : Integrable G volume :=
    ((hG_deriv_int 0).norm).mono' hG_smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by dsimp only [G]; simp [norm_iteratedFDeriv_zero])
  have hs_eq_fourierG : s = 𝓕 G := by
    have hinv_s : 𝓕⁻ s = G := funext fun x ↦ by
      rw [← fourierPaper_eq_fourierInv]; exact hs_all.2.2.2 x
    have hFs : 𝓕 s = fun x ↦ G (-x) := funext fun x ↦ by
      have h := Real.fourierInv_eq_fourier_neg s (-x); rw [neg_neg, hinv_s] at h; exact h.symm
    rw [← hinv_s, hs_all.1.fourier_fourierInv_eq hs_all.2.2.1 (hFs ▸ hG_int.comp_neg)]
  refine ⟨hs_all.1, hs_all.2.2.1, hs_all.2.2.2, fun k ↦
    ⟨(2 * Real.pi)⁻¹ ^ k * ∫ x, ‖iteratedFDeriv ℝ k G x‖,
      mul_nonneg (pow_nonneg (by positivity) k) (integral_nonneg fun _ ↦ norm_nonneg _),
      fun y ↦ ?_⟩⟩
  have hN := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := k)
    (fun n _ ↦ hG_smooth.differentiable_iteratedFDeriv (m := n)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)))
    (fun r _ ↦ hG_deriv_int r) y
  change ‖y‖ ^ k * ‖s y‖ ≤ (2 * Real.pi)⁻¹ ^ k * ∫ x, ‖iteratedFDeriv ℝ k G x‖
  have hs_y : s y = 𝓕 G y := congrFun hs_eq_fourierG y
  rw [hs_y, inv_pow, ← div_eq_inv_mul, le_div_iff₀' (by positivity), ← mul_assoc, ← mul_pow]
  exact hN

/-! ### 4. Perturbed-Lattice Poisson Summation (Lemma 6.2) -/

/-- Uniform upper bound on the shifted lattice sum
`$\sum_{x \in \mathbb{Z}^d} (1 + \|x + y\|^{2d})^{-1}$` across all $y \in \mathbb{R}^d$. -/
theorem uniform_tsum_inv_one_add_norm_pow_two_mul {d : ℕ} :
    ∃ B ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d),
      Summable (fun x : Fin d → ℤ ↦ (1 + ‖intLatticeVec x + y‖ ^ (2 * d))⁻¹) ∧
        (∑' x : Fin d → ℤ, (1 + ‖intLatticeVec x + y‖ ^ (2 * d))⁻¹) ≤ B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_le_one, fun y ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fintype.sum_unique]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  · have hlt_exp : -((2 * d : ℕ) : ℝ) < -(d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hsum_k : Summable fun k : Fin d → ℤ ↦ (1 + ‖intLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)) :=
      summable_one_add_norm_intLatticeVec_rpow hlt_exp
    let A : ℝ := (2 * (1 + Real.sqrt d)) ^ (2 * d)
    refine ⟨A * ∑' k : Fin d → ℤ, (1 + ‖intLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)),
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity), fun y ↦ ?_⟩
    let m₀ : Fin d → ℤ := fun j ↦ ⌊y j⌋
    let z : EuclideanSpace ℝ (Fin d) := y - intLatticeVec m₀
    have hz_norm : ‖z‖ ≤ Real.sqrt d := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
      refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp)
      have hj0 : 0 ≤ y j - (⌊y j⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (y j))
      have hj1 : y j - (⌊y j⌋ : ℝ) ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (y j)).le
      rw [Real.norm_eq_abs, sq_abs]; dsimp only [z]
      rw [PiLp.sub_apply, intLatticeVec_apply]; nlinarith
    have hterm_le : ∀ k : Fin d → ℤ,
        (1 + ‖intLatticeVec k + z‖ ^ (2 * d))⁻¹ ≤
          A * (1 + ‖intLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)) := by
      intro k
      have h1 : 1 + ‖intLatticeVec k‖ ≤ (1 + Real.sqrt d) * (1 + ‖intLatticeVec k + z‖) := by
        have htri : ‖intLatticeVec k‖ ≤ ‖intLatticeVec k + z‖ + ‖z‖ := norm_le_add_norm_add _ _
        have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
        nlinarith [norm_nonneg (intLatticeVec k + z)]
      have h2 : 1 + ‖intLatticeVec k + z‖ ≤ 2 * max 1 ‖intLatticeVec k + z‖ := by
        rcases le_total 1 ‖intLatticeVec k + z‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have h3 : (max 1 ‖intLatticeVec k + z‖) ^ (2 * d) ≤ 1 + ‖intLatticeVec k + z‖ ^ (2 * d) := by
        rcases le_total 1 ‖intLatticeVec k + z‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]
          linarith [pow_nonneg (norm_nonneg (intLatticeVec k + z)) (2 * d)]
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      calc (1 + ‖intLatticeVec k‖) ^ (2 * d)
          ≤ ((1 + Real.sqrt d) * (2 * max 1 ‖intLatticeVec k + z‖)) ^ (2 * d) :=
            pow_le_pow_left₀ (by positivity)
              (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) _
        _ = A * (max 1 ‖intLatticeVec k + z‖) ^ (2 * d) := by
            dsimp only [A]
            have : (1 + Real.sqrt d) * (2 * max 1 ‖intLatticeVec k + z‖) =
                (2 * (1 + Real.sqrt d)) * max 1 ‖intLatticeVec k + z‖ := by ring
            rw [this, mul_pow]
        _ ≤ (1 + ‖intLatticeVec k + z‖ ^ (2 * d)) * A := by rw [mul_comm]; gcongr
    have hsum_z : Summable fun k : Fin d → ℤ ↦ (1 + ‖intLatticeVec k + z‖ ^ (2 * d))⁻¹ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_k.mul_left A)
    have hshift : ∀ x : Fin d → ℤ, intLatticeVec x + y = intLatticeVec (x + m₀) + z := fun x ↦ by
      dsimp only [z]; rw [intLatticeVec_add]; abel
    simp_rw [hshift]
    refine ⟨(Equiv.addRight m₀).summable_iff.2 hsum_z, ?_⟩
    calc ∑' x : Fin d → ℤ, (1 + ‖intLatticeVec (x + m₀) + z‖ ^ (2 * d))⁻¹
        = ∑' k : Fin d → ℤ, (1 + ‖intLatticeVec k + z‖ ^ (2 * d))⁻¹ :=
          (Equiv.addRight m₀).tsum_eq fun k ↦ (1 + ‖intLatticeVec k + z‖ ^ (2 * d))⁻¹
      _ ≤ ∑' k : Fin d → ℤ, A * (1 + ‖intLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)) :=
          hsum_z.tsum_le_tsum hterm_le (hsum_k.mul_left A)
      _ = A * ∑' k : Fin d → ℤ, (1 + ‖intLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)) := tsum_mul_left

/-- Perturbed-lattice Poisson summation formula (Lemma 6.2). -/
theorem lemma_poisson_k {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, IsSmoothLocalized (f i))
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P) :
    Summable (fun x : Fin d → ℤ ↦ ∏ i : Fin n, ∫ ω, f i (intLatticeVec x + ξ ω) ∂P) ∧
      Summable (fun x : Fin d → ℤ ↦
        iteratedConv n
          (fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y)
          (intLatticeVec x)) ∧
      ((∑' x : Fin d → ℤ, ∏ i : Fin n, ∫ ω, f i (intLatticeVec x + ξ ω) ∂P : ℝ) : ℂ) =
        ∑' x : Fin d → ℤ,
          iteratedConv n
            (fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y)
            (intLatticeVec x) := by
  let s := iteratedConv n
    (fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y)
  rcases lemma_fourier_convol hn hf hξ with ⟨hs_cont, _, hs_fourier, hs_decay⟩
  rcases hs_decay 0 with ⟨M₀, hM₀, h0⟩; rcases hs_decay (d + 1) with ⟨M₁, hM₁, hd1⟩
  have hs_rpow : ∃ C ≥ 0, ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖s y‖ ≤ C * (1 + ‖y‖) ^ (-(d : ℝ) - δ) := by
    refine ⟨2 ^ (d + 1) * (M₀ + M₁), by positivity, 1, zero_lt_one, fun y ↦ ?_⟩
    have hexp : -(d : ℝ) - 1 = -(((d + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
    have hs0 := h0 y; rw [pow_zero, one_mul] at hs0
    exact one_add_norm_pow_mul_le_of_pow_mul_le hM₀ hM₁ (norm_nonneg _) y hs0 (hd1 y)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases (hf 0).2.2 with ⟨C₀, hC₀, hdecay0⟩
  choose B_raw hB_raw using fun i : Fin (m + 1) ↦ ((hf i).2.1 0).1
  let B : Fin (m + 1) → ℝ := fun i ↦ max (B_raw i) 0
  have hBi : ∀ (i : Fin (m + 1)) x, |∫ ω, f i (intLatticeVec x + ξ ω) ∂P| ≤ B i := by
    intro i x; rw [← Real.norm_eq_abs]
    calc ‖∫ ω, f i (intLatticeVec x + ξ ω) ∂P‖
        ≤ ∫ ω, ‖f i (intLatticeVec x + ξ ω)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, B i ∂P := integral_mono (Integrable.of_bound
            (((hf i).1.continuous.norm.aestronglyMeasurable).comp_aemeasurable (hξ.const_add _))
            (B i) (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _), ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
              exact (hB_raw i _).trans (le_max_left _ _)))
            (integrable_const _) fun _ ↦ by
              rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact (hB_raw i _).trans (le_max_left _ _)
      _ = B i := by simp
  rcases uniform_tsum_inv_one_add_norm_pow_two_mul (d := d) with ⟨U_b, _, hU_sum⟩
  have hcont_inv : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ (2 * d))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun v ↦ by positivity
  have hint_inv : ∀ x : Fin d → ℤ,
      Integrable (fun ω ↦ (1 + ‖intLatticeVec x + ξ ω‖ ^ (2 * d))⁻¹) P := fun x ↦
    Integrable.of_bound
      (hcont_inv.aestronglyMeasurable.comp_aemeasurable (hξ.const_add (intLatticeVec x))) 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  have hsum_f0 : Summable fun x : Fin d → ℤ ↦ |∫ ω, f 0 (intLatticeVec x + ξ ω) ∂P| := by
    have hpt : ∀ x, |∫ ω, f 0 (intLatticeVec x + ξ ω) ∂P| ≤
        C₀ * ∫ ω, (1 + ‖intLatticeVec x + ξ ω‖ ^ (2 * d))⁻¹ ∂P := fun x ↦ by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      exact (norm_integral_le_integral_norm _).trans (integral_mono
        (((hint_inv x).const_mul C₀).mono'
          ((((hf 0).1.continuous.norm).aestronglyMeasurable).comp_aemeasurable
            (hξ.const_add (intLatticeVec x)))
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact hdecay0 _))
        ((hint_inv x).const_mul C₀) fun _ ↦ by rw [Real.norm_eq_abs]; exact hdecay0 _)
    have hne_top : (∑' x : Fin d → ℤ,
        ENNReal.ofReal (∫ ω, (1 + ‖intLatticeVec x + ξ ω‖ ^ (2 * d))⁻¹ ∂P)) ≠ ⊤ := by
      simp_rw [fun x ↦ ofReal_integral_eq_lintegral_ofReal (hint_inv x)
        (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (by positivity))]
      rw [← lintegral_tsum
        (f := fun (x : Fin d → ℤ) (ω : Ω) ↦
          ENNReal.ofReal (1 + ‖intLatticeVec x + ξ ω‖ ^ (2 * d))⁻¹)
        (fun x ↦ (hcont_inv.measurable.ennreal_ofReal).comp_aemeasurable
          (hξ.const_add (intLatticeVec x)))]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ ENNReal.ofReal U_b) fun ω ↦ ?_)
        (by simp [ENNReal.ofReal_lt_top]))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ inv_nonneg.mpr (by positivity))
        (hU_sum (ξ ω)).1]
      exact ENNReal.ofReal_le_ofReal (hU_sum (ξ ω)).2
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
      (((ENNReal.summable_toReal hne_top).congr fun x ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ inv_nonneg.mpr (by positivity))).mul_left C₀)
  have hsum_prod_abs : Summable fun x : Fin d → ℤ ↦
      |∏ i : Fin (m + 1), ∫ ω, f i (intLatticeVec x + ξ ω) ∂P| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
      (hsum_f0.mul_right (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), B i))
    rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (s := Finset.univ.erase (0 : Fin (m + 1)))
        (f := fun i : Fin (m + 1) ↦ |∫ ω, f i (intLatticeVec x + ξ ω) ∂P|) (g := B)
        (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hBi i x)) (abs_nonneg _)
  have hpoisson := thm_poisson_complex hs_cont hs_rpow (hsum_prod_abs.congr fun x ↦ by
    rw [hs_fourier, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs])
  refine ⟨hsum_prod_abs.of_abs, hpoisson.1, ?_⟩
  rw [hpoisson.2, Complex.ofReal_tsum]
  exact tsum_congr fun x ↦ by rw [hs_fourier, Complex.ofReal_prod]


end Papers.arxiv_2503_02627
