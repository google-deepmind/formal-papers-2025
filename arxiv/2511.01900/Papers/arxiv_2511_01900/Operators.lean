module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2511_01900.RiggedHilbert

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration Quantifiers, Imaginary Sorts, Fourier Duality, and Kernels (`arXiv:2511.01900`)

Formalizes continuous and discrete integration quantifiers, inner-product identities,
generalized continuous predicates, momentum and position imaginary sorts $\mathbb{V}$ and
$\mathbb{U}'$ (including continuous Fourier inversion/Plancherel duality and the reproducing
position-basis identity `\label{uu}`), and integral kernel operators $L_\kappa$ under standard
Lean axioms, following Sections 3–4 (lines 281–315, 342, 548–628, 720–728) of Boris Zilber,
*Dirac - von Neumann axioms in the setting of Continuous Model Theory* (`arXiv:2511.01900`,
`afterDaxioms.tex`).

## Source correspondence (`afterDaxioms.tex`)

* Lines 548–560, 720–728:
  `contWindowQuantifier`, `contQuantifierFun`, `contQuantifier`, `discWindowQuantifier`,
  `discFullQuantifier`, `contQuantifierFun_mul_conj_eq_inner`,
  `discFullQuantifier_mul_conj_eq_inner`.
* Lines 281–310, 563–610: `eq_of_eqOn_symmBoxes`, `genPredToDual`,
  `injective_genPredToDual`, `momentumPred`, `sec3MomentumPred`, `momentumPred_injective`,
  `sec3MomentumPred_injective`, `positionFunctional`, `positionFunctional_injective`,
  `genPredToDual_sec3MomentumPred_eq_fourier`, `tendsto_cont_fourier_inversion_gauss`,
  `cont_fourier_inversion`, `inner_contTestFourierLp`,
  `genPredToDual_eq_integral_positionFunctional`, `contQuantifier_positionFunctional_mul_conj`,
  `tendsto_contQuantifier_positionFunctional_gaussian`, `discPositionKet`,
  `inner_discPositionKet_left`, `sum_smul_discPositionKet`,
  `discFullQuantifier_smul_discPositionKet`.
* Lines 342: `positionFunctional_ne_smul_zero`,
  `positionFunctional_ne_inv_smul_zero`.
* Lines 624–628: `contKernelApply`, `discKernelOp`, `contKernelApply_mem_contTestSubmodule`,
  `exists_contKernelApply_not_mem_testSubmodule`.

## Formalization Notes

* Line 342 asserts $\delta(b) = b^{-1}\delta(0)$ (`positionFunctional_ne_smul_zero`,
  `positionFunctional_ne_inv_smul_zero`, complementing
  `not_tendsto_symmIntervalIntegral_exp_two_pi`).
* Lines 624–627: for $\kappa = 1$, $L_\kappa$ maps a nonzero test function in $\Phi_1(\infty)$
  outside `testSubmodule 1` (`exists_contKernelApply_not_mem_testSubmodule`).
-/

public section

namespace Papers.arxiv_2511_01900

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal FourierTransform NNReal RealInnerProductSpace Topology

/-! ### 1. Continuous and Discrete Integration Quantifiers and Inner Product -/

private lemma lipschitzWith_cons_left {r : ℕ} (y : Fin r → ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ (Fin.cons x y : Fin (r + 1) → ℝ)) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    simpa using (dist_pi_le_iff dist_nonneg).2 fun i ↦
      Fin.cases (by simp) (fun _ ↦ by simp [dist_nonneg]) i

private lemma exists_support_cons_subset {r : ℕ} {ψ : (Fin (r + 1) → ℝ) → ℂ}
    (hsupp : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, ψ (Fin.cons x y) ≠ 0 → |x| ≤ R ∧ dist y 0 ≤ R := by
  obtain ⟨R₀, hR₀⟩ := (hsupp.isBounded.subset (subset_tsupport ψ)).subset_closedBall 0
  refine ⟨max R₀ 0, le_max_right _ _, fun x y hne ↦ ?_⟩
  have hmem := (mem_closedBall.1 (hR₀ (Function.mem_support.2 hne))).trans (le_max_left R₀ 0)
  exact ⟨by simpa [Real.dist_eq] using
      (dist_le_pi_dist (Fin.cons x y : Fin (r + 1) → ℝ) 0 0).trans hmem,
    (dist_pi_le_iff (le_max_right R₀ 0)).2 fun j ↦ by
      simpa using (dist_le_pi_dist (Fin.cons x y : Fin (r + 1) → ℝ) 0 j.succ).trans hmem⟩

private lemma integrable_cons_of_mem_contTestSubmodule (r : ℕ) {ψ : (Fin (r + 1) → ℝ) → ℂ}
    (hψ : ψ ∈ contTestSubmodule (r + 1)) (y : Fin r → ℝ) :
    Integrable (fun x : ℝ ↦ ψ (Fin.cons x y)) volume := by
  rcases hψ with ⟨hsupp, _, hK⟩; obtain ⟨R, _, hR⟩ := exists_support_cons_subset hsupp
  refine (hK.continuous.comp
    (lipschitzWith_cons_left y).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ ?_)
  by_contra hne; exact hx (abs_le.1 (hR x y hne).1)

/-- Bounded-window continuous integration quantifier over `Set.Icc m₁ m₂`. -/
noncomputable def contWindowQuantifier (r : ℕ) (m₁ m₂ : ℝ) (ψ : (Fin (r + 1) → ℝ) → ℂ)
    (y : Fin r → ℝ) : ℂ := ∫ x in Set.Icc m₁ m₂, ψ (Fin.cons x y)

/-- Defining formula for `contWindowQuantifier`. -/
theorem contWindowQuantifier_def (r : ℕ) (m₁ m₂ : ℝ) (ψ : (Fin (r + 1) → ℝ) → ℂ) :
    contWindowQuantifier r m₁ m₂ ψ = fun y ↦ ∫ x in Set.Icc m₁ m₂, ψ (Fin.cons x y) := by rfl

/-- Pointwise evaluation of `contWindowQuantifier`. -/
@[simp] theorem contWindowQuantifier_apply (r : ℕ) (m₁ m₂ : ℝ) (ψ : (Fin (r + 1) → ℝ) → ℂ)
    (y : Fin r → ℝ) :
    contWindowQuantifier r m₁ m₂ ψ y = ∫ x in Set.Icc m₁ m₂, ψ (Fin.cons x y) := by rfl

/-- For `m₁ ≤ m₂`, `contWindowQuantifier` agrees with the interval integral over `m₁..m₂`. -/
theorem contWindowQuantifier_eq_intervalIntegral (r : ℕ) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    (ψ : (Fin (r + 1) → ℝ) → ℂ) (y : Fin r → ℝ) :
    contWindowQuantifier r m₁ m₂ ψ y = ∫ x in m₁..m₂, ψ (Fin.cons x y) := by
  rw [contWindowQuantifier_apply, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hm]

/-- Full-line continuous integration quantifier integrating out the head variable. -/
noncomputable def contQuantifierFun (r : ℕ) (ψ : (Fin (r + 1) → ℝ) → ℂ) (y : Fin r → ℝ) : ℂ :=
  ∫ x : ℝ, ψ (Fin.cons x y)

/-- Pointwise evaluation of `contQuantifierFun`. -/
@[simp] theorem contQuantifierFun_apply (r : ℕ) (ψ : (Fin (r + 1) → ℝ) → ℂ) (y : Fin r → ℝ) :
    contQuantifierFun r ψ y = ∫ x : ℝ, ψ (Fin.cons x y) := by rfl

/-- On functions supported in `|x| ≤ R`, `contQuantifierFun` equals `contWindowQuantifier`. -/
theorem contQuantifier_eq_contWindowQuantifier_of_support (r : ℕ) {R : ℝ}
    {ψ : (Fin (r + 1) → ℝ) → ℂ} (hsupp : ∀ x y, R < |x| → ψ (Fin.cons x y) = 0) (y : Fin r → ℝ) :
    contQuantifierFun r ψ y = contWindowQuantifier r (-R) R ψ y := by
  rw [contQuantifierFun_apply, contWindowQuantifier_apply]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    hsupp x y (not_le.1 fun hle ↦ hx (abs_le.1 hle))).symm

/-- Integrating out the head variable preserves `contTestSubmodule`. -/
theorem contQuantifierFun_mem_contTestSubmodule (r : ℕ) {ψ : (Fin (r + 1) → ℝ) → ℂ}
    (hψ : ψ ∈ contTestSubmodule (r + 1)) : contQuantifierFun r ψ ∈ contTestSubmodule r := by
  obtain ⟨hsupp, K, hK⟩ := hψ; obtain ⟨R, _, hR⟩ := exists_support_cons_subset hsupp
  have hz : ∀ x y, R < |x| → ψ (Fin.cons x y) = 0 := fun x y hx ↦ by
    by_contra hne; linarith [(hR x y hne).1]
  have hcs : HasCompactSupport (contQuantifierFun r ψ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin r → ℝ) R) fun y hy ↦ by
      have hy0 : ∀ x : ℝ, ψ (Fin.cons x y) = 0 := fun x ↦ by
        by_contra hne; linarith [(hR x y hne).2, mem_closedBall.not.1 hy]
      simp [contQuantifierFun_apply, hy0]
  let C : ℝ≥0 := Real.toNNReal (volume.real (Set.Icc (-R) R)) * K
  refine ⟨hcs, C, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hi₁ := (integrable_cons_of_mem_contTestSubmodule r ⟨hsupp, K, hK⟩ y₁).integrableOn
    (s := Set.Icc (-R) R)
  have hi₂ := (integrable_cons_of_mem_contTestSubmodule r ⟨hsupp, K, hK⟩ y₂).integrableOn
    (s := Set.Icc (-R) R)
  rw [contQuantifier_eq_contWindowQuantifier_of_support r hz y₁,
    contQuantifier_eq_contWindowQuantifier_of_support r hz y₂,
    contWindowQuantifier_apply, contWindowQuantifier_apply, Complex.dist_eq,
    ← integral_sub hi₁ hi₂]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi₁.sub hi₂).norm
    (integrableOn_const (C := (K : ℝ) * dist y₁ y₂) isCompact_Icc.measure_ne_top)
    fun x ↦ ?_).trans ?_)
  · have hd := hK.dist_le_mul (Fin.cons x y₁ : Fin (r + 1) → ℝ) (Fin.cons x y₂ : Fin (r + 1) → ℝ)
    have hcons : dist (Fin.cons x y₁ : Fin (r + 1) → ℝ) (Fin.cons x y₂ : Fin (r + 1) → ℝ) ≤
        dist y₁ y₂ := (dist_pi_le_iff dist_nonneg).2 fun i ↦
      Fin.cases (by simp) (fun j ↦ by simpa using dist_le_pi_dist y₁ y₂ j) i
    exact (Complex.dist_eq _ _ ▸ hd).trans (mul_le_mul_of_nonneg_left hcons K.coe_nonneg)
  · rw [setIntegral_const, smul_eq_mul]; dsimp [C]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (mul_nonneg K.coe_nonneg dist_nonneg)

/-- Continuous integration quantifier `contTestSubmodule (r + 1) →ₗ[ℂ] contTestSubmodule r`. -/
noncomputable def contQuantifier (r : ℕ) :
    contTestSubmodule (r + 1) →ₗ[ℂ] contTestSubmodule r where
  toFun ψ := ⟨contQuantifierFun r ψ.1, contQuantifierFun_mem_contTestSubmodule r ψ.2⟩
  map_add' φ ψ := by
    ext y; exact integral_add (integrable_cons_of_mem_contTestSubmodule r φ.2 y)
      (integrable_cons_of_mem_contTestSubmodule r ψ.2 y)
  map_smul' c ψ := by
    ext y; simpa [contQuantifierFun_apply] using
      integral_const_mul c (fun x ↦ ψ.1 (Fin.cons x y))

/-- Pointwise evaluation of `contQuantifier`. -/
@[simp] theorem contQuantifier_coe_apply (r : ℕ) (ψ : contTestSubmodule (r + 1)) (y : Fin r → ℝ) :
    (contQuantifier r ψ : (Fin r → ℝ) → ℂ) y = contQuantifierFun r ψ.1 y := by rfl

/-- Bounded-window discrete Riemann-sum quantifier over lattice coordinates in `[m₁, m₂]`. -/
noncomputable def discWindowQuantifier (r n : ℕ) (m₁ m₂ : ℝ)
    (ψ : (Fin (r + 1) → FiniteLattice n) → ℂ) (p : Fin r → FiniteLattice n) : ℂ :=
  (latticeStep n : ℂ) *
    ∑ k : FiniteLattice n with m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂, ψ (Fin.cons k p)

/-- Defining formula for `discWindowQuantifier`. -/
theorem discWindowQuantifier_def (r n : ℕ) (m₁ m₂ : ℝ) (ψ : (Fin (r + 1) → FiniteLattice n) → ℂ) :
    discWindowQuantifier r n m₁ m₂ ψ = fun p ↦ (latticeStep n : ℂ) *
      ∑ k : FiniteLattice n with m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂,
        ψ (Fin.cons k p) := by rfl

/-- Pointwise evaluation of `discWindowQuantifier`. -/
@[simp] theorem discWindowQuantifier_apply (r n : ℕ) (m₁ m₂ : ℝ)
    (ψ : (Fin (r + 1) → FiniteLattice n) → ℂ) (p : Fin r → FiniteLattice n) :
    discWindowQuantifier r n m₁ m₂ ψ p = (latticeStep n : ℂ) *
      ∑ k : FiniteLattice n with m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂,
        ψ (Fin.cons k p) := by rfl

/-- Full-lattice discrete quantifier weighted by `latticeStep n`. -/
noncomputable def discFullQuantifier (r n : ℕ) (ψ : (Fin (r + 1) → FiniteLattice n) → ℂ)
    (p : Fin r → FiniteLattice n) : ℂ :=
  (latticeStep n : ℂ) * ∑ k : FiniteLattice n, ψ (Fin.cons k p)

/-- Pointwise evaluation of `discFullQuantifier`. -/
@[simp] theorem discFullQuantifier_apply (r n : ℕ) (ψ : (Fin (r + 1) → FiniteLattice n) → ℂ)
    (p : Fin r → FiniteLattice n) :
    discFullQuantifier r n ψ p = (latticeStep n : ℂ) * ∑ k : FiniteLattice n, ψ (Fin.cons k p) :=
  by rfl

/-- When `[m₁, m₂]` contains all lattice coordinates, `discWindowQuantifier` equals
`discFullQuantifier`. -/
theorem discWindowQuantifier_eq_discFullQuantifier (r n : ℕ) {m₁ m₂ : ℝ}
    (hm : ∀ k : FiniteLattice n, m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂)
    (ψ : (Fin (r + 1) → FiniteLattice n) → ℂ) (p : Fin r → FiniteLattice n) :
    discWindowQuantifier r n m₁ m₂ ψ p = discFullQuantifier r n ψ p := by
  rw [discWindowQuantifier_apply, discFullQuantifier_apply,
    Finset.filter_true_of_mem fun k _ ↦ hm k]

/-- Continuous `L²` inner product expressed via `contQuantifierFun`. -/
theorem contQuantifierFun_mul_conj_eq_inner (φ ψ : contTestSubmodule 1) :
    contQuantifierFun 0 (fun x ↦ ψ.1 x * starRingEnd ℂ (φ.1 x)) 0 =
      inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) := by
  rw [contQuantifierFun_apply, testToLp_inner]
  refine (congrArg (fun f : ℝ → ℂ ↦ ∫ x : ℝ, f x) (funext fun x ↦ ?_)).trans
    ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
      (fun z : Fin 1 → ℝ ↦ ψ.1 z * conj (φ.1 z)))
  exact congrArg (fun z : Fin 1 → ℝ ↦ ψ.1 z * conj (φ.1 z))
    (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)

/-- Discrete inner product on `DiscTestSpace n` expressed via `discFullQuantifier`. -/
theorem discFullQuantifier_mul_conj_eq_inner {n : ℕ} (φ ψ : DiscTestSpace n) :
    discFullQuantifier 0 n (fun x ↦ ψ (x 0) * starRingEnd ℂ (φ (x 0))) Fin.elim0 = inner ℂ φ ψ :=
  by rw [discFullQuantifier_apply, discTestSpace_inner_def]; rfl

/-! ### 2. Generalized Predicates and Imaginary Sorts `V` and `U'` -/

private noncomputable def tentContTest (r : ℕ) (x₀ : Fin r → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    contTestSubmodule r := by
  let φ : (Fin r → ℝ) → ℂ := fun x ↦ ((max (0 : ℝ) (1 - dist x x₀ / δ) : ℝ) : ℂ)
  refine ⟨φ, HasCompactSupport.intro (isCompact_closedBall x₀ δ) fun x hx ↦ ?_,
    Real.toNNReal (1 / δ), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · have hgt : 1 < dist x x₀ / δ := (lt_div_iff₀ hδ).2 (by linarith [mem_closedBall.not.1 hx])
    simp [φ, max_eq_left (by linarith : 1 - dist x x₀ / δ ≤ 0)]
  · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmax := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul
      (1 - dist x x₀ / δ) (1 - dist y x₀ / δ)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hmax
    have hsub : |(1 - dist x x₀ / δ) - (1 - dist y x₀ / δ)| ≤ (1 / δ) * dist x y := by
      rw [show (1 - dist x x₀ / δ) - (1 - dist y x₀ / δ) = (dist y x₀ - dist x x₀) / δ by ring,
        abs_div, abs_of_pos hδ, one_div_mul_eq_div, abs_sub_comm]
      exact div_le_div_of_nonneg_right (dist_dist_dist_le_left x y x₀) hδ.le
    exact (hmax.trans hsub).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

private lemma tentContTest_apply (r : ℕ) (x₀ : Fin r → ℝ) (δ : ℝ) (hδ : 0 < δ) (x : Fin r → ℝ) :
    (tentContTest r x₀ δ hδ).1 x = ((max (0 : ℝ) (1 - dist x x₀ / δ) : ℝ) : ℂ) := rfl

private lemma integrable_mul_genPred {r : ℕ} (φ : contTestSubmodule r) (ψ : C(Fin r → ℝ, ℂ)) :
    Integrable (fun x ↦ φ.1 x * ψ x) volume :=
  (φ.2.2.choose_spec.continuous.mul ψ.continuous).integrable_of_hasCompactSupport φ.2.1.mul_right

/-- Continuous generalized predicates agreeing on all symmetric boxes `[-m, m]^r` are equal. -/
theorem eq_of_eqOn_symmBoxes {r : ℕ} {ψ₁ ψ₂ : C(Fin r → ℝ, ℂ)}
    (h : ∀ m : ℕ, Set.EqOn ψ₁ ψ₂ (boxSet (fun _ ↦ -(m : ℝ)) (fun _ ↦ (m : ℝ)))) : ψ₁ = ψ₂ := by
  ext x; exact h ⌈dist x 0⌉₊ (mem_boxSet_of_dist_le (Nat.le_ceil (dist x 0)))

/-- Linear embedding of `C(Fin r → ℝ, ℂ)` into `Module.Dual ℂ (contTestSubmodule r)`. -/
noncomputable def genPredToDual (r : ℕ) :
    C(Fin r → ℝ, ℂ) →ₗ[ℂ] Module.Dual ℂ (contTestSubmodule r) where
  toFun ψ :=
    { toFun := fun φ ↦ ∫ x, φ.1 x * ψ x
      map_add' := fun φ₁ φ₂ ↦ by
        simpa [add_mul] using integral_add (integrable_mul_genPred φ₁ ψ)
          (integrable_mul_genPred φ₂ ψ)
      map_smul' := fun c φ ↦ by
        simpa [mul_assoc] using integral_const_mul c (fun x ↦ φ.1 x * ψ x) }
  map_add' ψ₁ ψ₂ := by
    ext φ; simpa [mul_add] using integral_add (integrable_mul_genPred φ ψ₁)
      (integrable_mul_genPred φ ψ₂)
  map_smul' c ψ := by
    ext φ; have heq : (fun x ↦ φ.1 x * (c * ψ x)) = fun x ↦ c * (φ.1 x * ψ x) :=
      funext fun _ ↦ by ring
    simpa [heq] using integral_const_mul c (fun x ↦ φ.1 x * ψ x)

/-- Pointwise evaluation of `genPredToDual`. -/
@[simp] theorem genPredToDual_apply (r : ℕ) (ψ : C(Fin r → ℝ, ℂ)) (φ : contTestSubmodule r) :
    genPredToDual r ψ φ = ∫ x, φ.1 x * ψ x := by rfl

/-- The dual pairing `genPredToDual r` is injective on continuous generalized predicates. -/
theorem injective_genPredToDual (r : ℕ) : Function.Injective (genPredToDual r) := by
  rw [injective_iff_map_eq_zero]; intro ψ hψ; by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin r → ℝ, ψ x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
  let g : (Fin r → ℝ) → ℝ := fun x ↦ (conj (ψ x₀) * ψ x).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (continuous_const.mul ψ.continuous)
  have hg₀ : g x₀ = ‖ψ x₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [g, Complex.normSq_apply]
  have hpos : 0 < ‖ψ x₀‖ ^ 2 / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hg_cont) x₀
    (by change ‖ψ x₀‖ ^ 2 / 2 < g x₀; rw [hg₀]; linarith)
  let φ := tentContTest r x₀ δ hδ
  have hint_c : Integrable (fun x ↦ conj (ψ x₀) * (φ.1 x * ψ x)) volume :=
    (integrable_mul_genPred φ ψ).const_mul _
  have hzero : ∫ x, (conj (ψ x₀) * (φ.1 x * ψ x)).re = 0 := by
    have hre : ∫ x, (conj (ψ x₀) * (φ.1 x * ψ x)).re =
        (∫ x, conj (ψ x₀) * (φ.1 x * ψ x)).re := integral_re hint_c
    rw [hre, integral_const_mul, (by simpa using LinearMap.congr_fun hψ φ : ∫ x, φ.1 x * ψ x = 0),
      mul_zero, Complex.zero_re]
  let f : (Fin r → ℝ) → ℝ := fun x ↦ max 0 (1 - dist x x₀ / δ) * g x
  have hf_eq : (fun x ↦ (conj (ψ x₀) * (φ.1 x * ψ x)).re) = f := funext fun x ↦ by
    rw [tentContTest_apply, show conj (ψ x₀) *
      (((max (0 : ℝ) (1 - dist x x₀ / δ) : ℝ) : ℂ) * ψ x) =
      ((max (0 : ℝ) (1 - dist x x₀ / δ) : ℝ) : ℂ) * (conj (ψ x₀) * ψ x) by ring]; simp [f, g]
  have hf_nn : 0 ≤ f := fun x ↦ by
    by_cases hx : x ∈ ball x₀ δ
    · exact mul_nonneg (le_max_left _ _) (hpos.le.trans (hball hx).le)
    · have hle : 1 ≤ dist x x₀ / δ := (one_le_div hδ).2 (not_lt.1 (hx ∘ mem_ball.2))
      simp [f, max_eq_left (by linarith : 1 - dist x x₀ / δ ≤ 0)]
  have hf_cont : Continuous f := (continuous_const.max
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))).mul hg_cont
  have hae := (integral_eq_zero_iff_of_nonneg hf_nn (hf_eq ▸ hint_c.re)).1 (hf_eq ▸ hzero)
  have hf0 := congrFun ((Continuous.ae_eq_iff_eq volume hf_cont continuous_zero).1 hae) x₀
  exact hx₀ (norm_eq_zero.1 (sq_eq_zero_iff.1 ((by simp [f, hg₀] : f x₀ = ‖ψ x₀‖ ^ 2).symm.trans
    hf0)))

/-- Continuous momentum eigenfunction `(2 * π)⁻¹/² * exp (I * x * p / ħ)` on `Fin 1 → ℝ`. -/
noncomputable def momentumPred (ħ p : ℝ) : C(Fin 1 → ℝ, ℂ) :=
  ⟨fun x ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    Complex.exp (Complex.I * (x 0 : ℂ) * (p : ℂ) / (ħ : ℂ)), by fun_prop⟩

/-- Pointwise evaluation of `momentumPred`. -/
@[simp] theorem momentumPred_apply (ħ p : ℝ) (x : Fin 1 → ℝ) :
    momentumPred ħ p x = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      Complex.exp (Complex.I * (x 0 : ℂ) * (p : ℂ) / (ħ : ℂ)) := by rfl

/-- For `ħ ≠ 0`, `momentumPred ħ` embeds `ℝ` injectively into `C(Fin 1 → ℝ, ℂ)`. -/
theorem momentumPred_injective {ħ : ℝ} (hħ : ħ ≠ 0) : Function.Injective (momentumPred ħ) := by
  intro p₁ p₂ hp; by_contra hne
  let t : ℝ := Real.pi * ħ / (p₁ - p₂)
  have heval := ContinuousMap.congr_fun hp (fun _ ↦ t); simp only [momentumPred_apply] at heval
  have hpre : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne')
  have hquot : Complex.exp (Complex.I * (t : ℂ) * (p₁ : ℂ) / (ħ : ℂ) -
      Complex.I * (t : ℂ) * (p₂ : ℂ) / (ħ : ℂ)) = 1 := by
    rw [Complex.exp_sub, mul_left_cancel₀ hpre heval, div_self (Complex.exp_ne_zero _)]
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hsubC : (p₁ : ℂ) - (p₂ : ℂ) ≠ 0 :=
    Complex.ofReal_sub p₁ p₂ ▸ Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hne)
  rw [show Complex.I * (t : ℂ) * (p₁ : ℂ) / (ħ : ℂ) -
    Complex.I * (t : ℂ) * (p₂ : ℂ) / (ħ : ℂ) = Real.pi * Complex.I by
      dsimp [t]; push_cast; field_simp, Complex.exp_pi_mul_I] at hquot
  norm_num at hquot

/-- Pointwise evaluation functional `φ ↦ φ x` on `contTestSubmodule r`. -/
def positionFunctional {r : ℕ} (x : Fin r → ℝ) : Module.Dual ℂ (contTestSubmodule r) :=
  { toFun := fun φ ↦ φ.1 x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Pointwise evaluation of `positionFunctional`. -/
@[simp] theorem positionFunctional_apply {r : ℕ} (x : Fin r → ℝ) (φ : contTestSubmodule r) :
    positionFunctional x φ = φ.1 x := by rfl

/-- Distinct points induce distinct evaluation functionals on `contTestSubmodule r`. -/
theorem positionFunctional_injective (r : ℕ) :
    Function.Injective (positionFunctional (r := r)) := by
  intro x y hxy; by_contra hne; have hδ : 0 < dist x y := dist_pos.2 hne
  have heq := LinearMap.congr_fun hxy (tentContTest r x (dist x y) hδ)
  rw [positionFunctional_apply, positionFunctional_apply, tentContTest_apply, tentContTest_apply,
    dist_self, zero_div, sub_zero, dist_comm y x, div_self hδ.ne', sub_self, max_self] at heq
  norm_num at heq

private lemma discTestSpace_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → DiscTestSpace n) (y : FiniteLattice n) : (∑ x ∈ s, f x) y = ∑ x ∈ s, f x y := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, discTestSpace_add_apply, ih]

private lemma latticeStep_coe_ne_zero (n : ℕ) [NeZero n] : (latticeStep n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (latticeStep_pos (NeZero.pos n)).ne'

/-- Discrete position ket on `DiscTestSpace n` scaled by `(latticeStep n)⁻¹`. -/
noncomputable def discPositionKet (n : ℕ) (r : FiniteLattice n) : DiscTestSpace n :=
  ⟨fun k ↦ if k = r then (latticeStep n : ℂ)⁻¹ else 0⟩

/-- Pointwise evaluation of `discPositionKet`. -/
@[simp] theorem discPositionKet_apply (n : ℕ) (r k : FiniteLattice n) :
    discPositionKet n r k = if k = r then (latticeStep n : ℂ)⁻¹ else 0 := by rfl

/-- Pairing a discrete test vector `ψ` against `discPositionKet n r` evaluates `ψ` at `r`. -/
@[simp] theorem inner_discPositionKet_left {n : ℕ} [NeZero n] (r : FiniteLattice n)
    (ψ : DiscTestSpace n) : inner ℂ (discPositionKet n r) ψ = ψ r := by
  rw [discTestSpace_inner_def, Finset.sum_eq_single r (fun k _ hkr ↦ by simp [hkr]) (by simp)]
  simp only [discPositionKet_apply, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
  rw [mul_comm (ψ r), ← mul_assoc, mul_inv_cancel₀ (latticeStep_coe_ne_zero n), one_mul]

/-- Expansion of any discrete test vector over `discPositionKet` weighted by `latticeStep n`. -/
theorem sum_smul_discPositionKet {n : ℕ} [NeZero n] (ψ : DiscTestSpace n) :
    (latticeStep n : ℂ) • ∑ x : FiniteLattice n, ψ x • discPositionKet n x = ψ := by
  ext y; rw [discTestSpace_smul_apply, discTestSpace_sum_apply,
    Finset.sum_eq_single y (fun x _ hxy ↦ by simp [Ne.symm hxy]) (by simp)]
  simp only [discTestSpace_smul_apply, discPositionKet_apply, ↓reduceIte]
  rw [mul_comm (ψ y), ← mul_assoc, mul_inv_cancel₀ (latticeStep_coe_ne_zero n), one_mul]

/-- Discrete quantifier reproducing identity for `discPositionKet`. -/
theorem discFullQuantifier_smul_discPositionKet {n : ℕ} [NeZero n] (ψ : DiscTestSpace n)
    (y : FiniteLattice n) :
    discFullQuantifier 0 n (fun x ↦ ψ (x 0) * discPositionKet n (x 0) y) Fin.elim0 = ψ y := by
  rw [discFullQuantifier_apply,
    Finset.sum_eq_single y (fun k _ hky ↦ by simp [Ne.symm hky]) (by simp)]
  simp only [Fin.cons_zero, discPositionKet_apply, ↓reduceIte]
  rw [mul_comm (ψ y), ← mul_assoc, mul_inv_cancel₀ (latticeStep_coe_ne_zero n), one_mul]

/-! ### 3. Integral Kernel Operators `L_κ` -/

private lemma bounded_of_mem_contTestSubmodule {r : ℕ} {φ : (Fin r → ℝ) → ℂ}
    (hφ : φ ∈ contTestSubmodule r) : ∃ M : ℝ≥0, ∀ x, ‖φ x‖ ≤ (M : ℝ) := by
  rcases hφ with ⟨hsupp, _, hK⟩
  obtain ⟨C, hC⟩ := hsupp.bddAbove_image hK.continuous.norm.continuousOn
  refine ⟨Real.toNNReal C, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (mem_upperBounds.1 hC _ (Set.mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma lipschitzWith_mul_bdd {X : Type*} [PseudoMetricSpace X] {f g : X → ℂ}
    {Kf Kg Mf Mg : ℝ≥0} (hfL : LipschitzWith Kf f) (hgL : LipschitzWith Kg g)
    (hfM : ∀ x, ‖f x‖ ≤ (Mf : ℝ)) (hgM : ∀ x, ‖g x‖ ≤ (Mg : ℝ)) :
    LipschitzWith (Mf * Kg + Kf * Mg) (fun x ↦ f x * g x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hf := Complex.dist_eq (f x) (f y) ▸ hfL.dist_le_mul x y
    have hg := Complex.dist_eq (g x) (g y) ▸ hgL.dist_le_mul x y
    rw [Complex.dist_eq, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by
      ring]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul (hfM x) hg (norm_nonneg _) Mf.coe_nonneg)) ((norm_mul_le _ _).trans
      (mul_le_mul hf (hgM y) (norm_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg)))).trans ?_)
    push_cast; linarith

private lemma lipschitzWith_reindex {m k : ℕ} (σ : Fin m → Fin k) :
    LipschitzWith 1 (fun (w : Fin k → ℝ) i ↦ w (σ i)) :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    simpa using (dist_pi_le_iff dist_nonneg).2 fun i ↦ dist_le_pi_dist w₁ w₂ (σ i)

/-- Continuous integral kernel operator applying `κ(z₀, x)` along the head variable of `ψ`. -/
noncomputable def contKernelApply (r : ℕ) (κ : ℝ → ℝ → ℂ) (ψ : (Fin (r + 1) → ℝ) → ℂ)
    (z : Fin (r + 1) → ℝ) : ℂ := ∫ x : ℝ, κ (z 0) x * ψ (Fin.cons x (Fin.tail z))

/-- Pointwise evaluation of `contKernelApply`. -/
@[simp] theorem contKernelApply_apply (r : ℕ) (κ : ℝ → ℝ → ℂ) (ψ : (Fin (r + 1) → ℝ) → ℂ)
    (z : Fin (r + 1) → ℝ) :
    contKernelApply r κ ψ z = ∫ x : ℝ, κ (z 0) x * ψ (Fin.cons x (Fin.tail z)) := by rfl

/-- Discrete integral kernel operator on `DiscTestSpace n` weighted by `latticeStep n`. -/
noncomputable def discKernelOp (n : ℕ) (κ : FiniteLattice n → FiniteLattice n → ℂ) :
    DiscTestSpace n →ₗ[ℂ] DiscTestSpace n where
  toFun ψ := ⟨fun z ↦ (latticeStep n : ℂ) * ∑ x : FiniteLattice n, κ z x * ψ x⟩
  map_add' φ ψ := by ext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext z; simp only [discTestSpace_smul_apply, RingHom.id_apply]
    rw [show (∑ x : FiniteLattice n, κ z x * (c * ψ x)) = c * ∑ x, κ z x * ψ x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Pointwise evaluation of `discKernelOp`. -/
@[simp] theorem discKernelOp_apply (n : ℕ) (κ : FiniteLattice n → FiniteLattice n → ℂ)
    (ψ : DiscTestSpace n) (z : FiniteLattice n) :
    discKernelOp n κ ψ z = (latticeStep n : ℂ) * ∑ x : FiniteLattice n, κ z x * ψ x := by rfl

/-- When `(z, x) ↦ κ z x` lies in `contTestSubmodule 2`, `contKernelApply` preserves
`contTestSubmodule (r + 1)`. -/
theorem contKernelApply_mem_contTestSubmodule (r : ℕ) {κ : ℝ → ℝ → ℂ}
    (hκ : (fun u : Fin 2 → ℝ ↦ κ (u 0) (u 1)) ∈ contTestSubmodule 2)
    {ψ : (Fin (r + 1) → ℝ) → ℂ} (hψ : ψ ∈ contTestSubmodule (r + 1)) :
    contKernelApply r κ ψ ∈ contTestSubmodule (r + 1) := by
  let κu : (Fin 2 → ℝ) → ℂ := fun u ↦ κ (u 0) (u 1)
  let σ₁ : Fin 2 → Fin (r + 2) := fun i ↦ if i = 0 then 1 else 0
  let σ₂ : Fin (r + 1) → Fin (r + 2) := Fin.cases 0 (fun j ↦ j.succ.succ)
  let p₁ : (Fin (r + 2) → ℝ) → (Fin 2 → ℝ) := fun w i ↦ w (σ₁ i)
  let p₂ : (Fin (r + 2) → ℝ) → (Fin (r + 1) → ℝ) := fun w i ↦ w (σ₂ i)
  obtain ⟨Mκ, hMκ⟩ := bounded_of_mem_contTestSubmodule hκ
  obtain ⟨Mψ, hMψ⟩ := bounded_of_mem_contTestSubmodule hψ
  rcases hκ with ⟨hκs, Kκ, hKκ⟩; rcases hψ with ⟨hψs, Kψ, hKψ⟩
  let Φ : (Fin (r + 2) → ℝ) → ℂ := fun w ↦ κu (p₁ w) * ψ (p₂ w)
  have hΦ_lip := lipschitzWith_mul_bdd (hKκ.comp (lipschitzWith_reindex σ₁))
    (hKψ.comp (lipschitzWith_reindex σ₂)) (fun w ↦ hMκ (p₁ w)) (fun w ↦ hMψ (p₂ w))
  obtain ⟨R₁, hR₁⟩ := (hκs.isBounded.subset (subset_tsupport κu)).subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (hψs.isBounded.subset (subset_tsupport ψ)).subset_closedBall 0
  set R : ℝ := max (max R₁ R₂) 0; have hR0 : 0 ≤ R := le_max_right (max R₁ R₂) 0
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Fin (r + 2) → ℝ) R) fun w hw ↦ by
      rw [mem_closedBall, not_le] at hw; by_contra hne; obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
      have hb₁ : dist (p₁ w) 0 ≤ R := (mem_closedBall.1 (hR₁ (Function.mem_support.2 h₁))).trans
        ((le_max_left R₁ R₂).trans (le_max_left (max R₁ R₂) 0))
      have hb₂ : dist (p₂ w) 0 ≤ R := (mem_closedBall.1 (hR₂ (Function.mem_support.2 h₂))).trans
        ((le_max_right R₁ R₂).trans (le_max_left (max R₁ R₂) 0))
      have hw_le : dist w 0 ≤ R := (dist_pi_le_iff hR0).2 fun i ↦
        Fin.cases (by simpa [p₂, σ₂] using (dist_le_pi_dist (p₂ w) 0 0).trans hb₂)
          (fun j ↦ Fin.cases (by simpa [p₁, σ₁] using (dist_le_pi_dist (p₁ w) 0 0).trans hb₁)
            (fun l ↦ by simpa [p₂, σ₂] using (dist_le_pi_dist (p₂ w) 0 l.succ).trans hb₂) j) i
      linarith
  have heq : contKernelApply r κ ψ = contQuantifierFun (r + 1) Φ := funext fun z ↦
    congrArg (fun f : ℝ → ℂ ↦ ∫ x, f x) (funext fun x ↦ by
      have hp₂_eq : p₂ (Fin.cons x z) = Fin.cons x (Fin.tail z) :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      simp [Φ, κu, p₁, σ₁, hp₂_eq])
  exact heq ▸ contQuantifierFun_mem_contTestSubmodule (r + 1) ⟨hΦ_supp, _, hΦ_lip⟩

/-- For `κ = 1`, `contKernelApply 0` sends a test function outside `testSubmodule 1`. -/
theorem exists_contKernelApply_not_mem_testSubmodule :
    ∃ ψ : contTestSubmodule 1, contKernelApply 0 (fun _ _ ↦ (1 : ℂ)) ψ.1 ∉ testSubmodule 1 := by
  have hdual_ne : genPredToDual 1 1 ≠ 0 := fun h ↦ one_ne_zero (ContinuousMap.congr_fun
    (injective_genPredToDual 1 (h.trans (genPredToDual 1).map_zero.symm)) 0)
  obtain ⟨ψ, hψ_ne⟩ : ∃ ψ : contTestSubmodule 1, genPredToDual 1 1 ψ ≠ 0 := by
    by_contra hall; push Not at hall; exact hdual_ne (LinearMap.ext hall)
  refine ⟨ψ, fun hmem ↦ ?_⟩
  let c : ℂ := ∫ x : ℝ, ψ.1 (Fin.cons x (0 : Fin 0 → ℝ))
  have hc_eq : c = genPredToDual 1 1 ψ := by
    rw [genPredToDual_apply]; simp only [ContinuousMap.one_apply, mul_one]
    exact (congrArg (fun f : ℝ → ℂ ↦ ∫ x : ℝ, f x) (funext fun x ↦ congrArg ψ.1
      (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl))).trans
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' ψ.1)
  have hconst : contKernelApply 0 (fun _ _ ↦ (1 : ℂ)) ψ.1 = fun _ ↦ c :=
    funext fun z ↦ by simp [contKernelApply_apply, Subsingleton.elim (Fin.tail z) 0, c]
  have hint := hconst ▸ testSubmodule_integrable 1 hmem; rw [integrable_const_iff] at hint
  have huniv : (volume : Measure (Fin 1 → ℝ)) Set.univ = ⊤ := by simp
  exact hint.elim (fun hc0 ↦ hψ_ne (hc_eq ▸ hc0))
    (fun hlt ↦ lt_irrefl ⊤ (huniv ▸ hlt.measure_univ_lt_top))

/-! ### 4. Continuous Fourier Duality -/

/-- Section 3 momentum eigenfunction `(2 * π)⁻¹/² * exp (-I * x₀ * p)`. -/
noncomputable def sec3MomentumPred (p : ℝ) : C(Fin 1 → ℝ, ℂ) := momentumPred 1 (-p)

/-- Pointwise evaluation of `sec3MomentumPred`. -/
@[simp] theorem sec3MomentumPred_apply (p : ℝ) (x : Fin 1 → ℝ) :
    sec3MomentumPred p x = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * (x 0 : ℂ) * (p : ℂ)) := by
  simp only [sec3MomentumPred, momentumPred_apply, Complex.ofReal_neg, Complex.ofReal_one, div_one]
  congr 2; ring

/-- `sec3MomentumPred` embeds `ℝ` injectively into `C(Fin 1 → ℝ, ℂ)`. -/
theorem sec3MomentumPred_injective : Function.Injective sec3MomentumPred :=
  (momentumPred_injective one_ne_zero).comp neg_injective

private lemma contTestSubmodule_toReal_continuous {ψ : (Fin 1 → ℝ) → ℂ}
    (hψ : ψ ∈ contTestSubmodule 1) : Continuous (fun y : ℝ ↦ ψ (fun _ ↦ y)) :=
  hψ.2.choose_spec.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma contTestSubmodule_toReal_hasCompactSupport {ψ : (Fin 1 → ℝ) → ℂ}
    (hψ : ψ ∈ contTestSubmodule 1) : HasCompactSupport (fun y : ℝ ↦ ψ (fun _ ↦ y)) := by
  obtain ⟨R₀, hR₀⟩ := (hψ.1.isBounded.subset (subset_tsupport ψ)).subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_Icc (a := -(max R₀ 0)) (b := max R₀ 0)) fun y hy ↦ ?_
  by_contra hne
  have hmem := (mem_closedBall.1 (hR₀ (Function.mem_support.2 hne))).trans (le_max_left R₀ 0)
  have hle : |y| ≤ max R₀ 0 := by
    simpa [Real.dist_eq] using (dist_le_pi_dist (fun _ : Fin 1 ↦ y) 0 0).trans hmem
  exact hy (abs_le.1 hle)

private lemma contTestSubmodule_toReal_integrable (ψ : contTestSubmodule 1) :
    Integrable (fun y : ℝ ↦ ψ.1 (fun _ ↦ y)) volume :=
  (contTestSubmodule_toReal_continuous ψ.2).integrable_of_hasCompactSupport
    (contTestSubmodule_toReal_hasCompactSupport ψ.2)

private lemma contTestSubmodule_toReal_memLp (ψ : contTestSubmodule 1) :
    MemLp (fun y : ℝ ↦ ψ.1 (fun _ ↦ y)) 2 volume :=
  (contTestSubmodule_toReal_continuous ψ.2).memLp_of_hasCompactSupport
    (contTestSubmodule_toReal_hasCompactSupport ψ.2)

private lemma integral_funUnique_finOne (f : (Fin 1 → ℝ) → ℂ) :
    ∫ z : Fin 1 → ℝ, f z = ∫ y : ℝ, f (fun _ ↦ y) := by
  refine ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' f).symm.trans ?_
  refine congrArg (fun g : ℝ → ℂ ↦ ∫ y : ℝ, g y) (funext fun y ↦ congrArg f ?_)
  exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl

/-- Fourier transform characterization of `genPredToDual 1 (sec3MomentumPred p) ψ`. -/
theorem genPredToDual_sec3MomentumPred_eq_fourier (p : ℝ) (ψ : contTestSubmodule 1) :
    genPredToDual 1 (sec3MomentumPred p) ψ =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        𝓕 (fun y : ℝ ↦ ψ.1 (fun _ ↦ y)) (p / (2 * Real.pi)) := by
  rw [genPredToDual_apply, Real.fourier_eq', integral_funUnique_finOne, ← integral_const_mul]
  refine congrArg (fun f : ℝ → ℂ ↦ ∫ y : ℝ, f y) (funext fun y ↦ ?_)
  rw [sec3MomentumPred_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp : Complex.exp (-Complex.I * (y : ℂ) * (p : ℂ)) =
      Complex.exp (((-2 * Real.pi * (p / (2 * Real.pi) * y) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [hexp]; ring

/-- Gaussian-regularized continuous Fourier inversion for every `ψ : contTestSubmodule 1`,
formalizing `\label{xp}` (`afterDaxioms.tex`, line 294). -/
theorem tendsto_cont_fourier_inversion_gauss (ψ : contTestSubmodule 1) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ p : ℝ,
      Complex.exp (-(ε : ℂ) * (p : ℂ) ^ 2) *
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
          genPredToDual 1 (sec3MomentumPred p) ψ))
      (𝓝[>] 0) (𝓝 (ψ.1 (fun _ ↦ x))) := by
  let ψR : ℝ → ℂ := fun y ↦ ψ.1 (fun _ ↦ y)
  have hψ_int : Integrable ψR volume := contTestSubmodule_toReal_integrable ψ
  have hψ_cont : ContinuousAt ψR x := (contTestSubmodule_toReal_continuous ψ.2).continuousAt
  have hlim := Real.tendsto_integral_gaussian_smul' hψ_int hψ_cont
  let cFn : ℝ → ℝ := fun ε ↦ (4 * Real.pi ^ 2 * ε)⁻¹
  have hc_tend : Tendsto cFn (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 (by positivity :
      (0 : ℝ) < 4 * Real.pi ^ 2))).congr fun ε ↦ by
      simp only [cFn, mul_inv_rev, mul_comm]
  refine (hlim.comp hc_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set c : ℝ := cFn ε
  have hc : 0 < c := inv_pos.2 (mul_pos (by positivity) hε)
  let g : ℝ → ℂ := fun w ↦ Complex.exp (-((c⁻¹ : ℝ) : ℂ) * (‖w‖ : ℂ) ^ 2 +
    2 * Real.pi * Complex.I * (⟪x, w⟫ : ℂ))
  have hc_re : (0 : ℝ) < ((c⁻¹ : ℝ) : ℂ).re := by simpa using inv_pos.2 hc
  have hg_int : Integrable g volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hc_re (2 * Real.pi * Complex.I) x
  have hflip := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hg_int hψ_int).symm
  have hflip_eq : ∫ w : ℝ, VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ ℝ) g w • ψR w = ∫ w : ℝ, g w * 𝓕 ψR w := by
    refine hflip.symm.trans (congrArg (fun f : ℝ → ℂ ↦ ∫ w : ℝ, f w) (funext fun w ↦ ?_))
    have hLflip : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
      real_inner_comm a b
    have hFt : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) ψR w = 𝓕 ψR w :=
      rfl
    rw [hLflip, hFt, smul_eq_mul]
  have hfg : (∫ w : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
      Complex.exp (-Real.pi ^ 2 * (c : ℂ) * ‖x - w‖ ^ 2)) • ψR w) =
      ∫ w : ℝ, g w * 𝓕 ψR w := by
    refine (congrArg (fun f : ℝ → ℂ ↦ ∫ w : ℝ, f w) (funext fun w ↦ ?_)).trans hflip_eq
    have hg_fourier := fourier_gaussian_innerProductSpace' (V := ℝ) hc_re x w
    have hfg_eq : 𝓕 g w =
        (Real.pi * (c : ℂ)) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * (c : ℂ) * ‖x - w‖ ^ 2) := by
      change 𝓕 g w = _ at hg_fourier
      simp_rw [hg_fourier, Complex.ofReal_inv, div_inv_eq_mul]
      congr 2; ring
    change _ = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g w • ψR w
    change _ = 𝓕 g w • ψR w
    rw [hfg_eq]
  rw [Function.comp_apply, hfg]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun p : ℝ ↦ Complex.exp (-(ε : ℂ) * (p : ℂ) ^ 2) *
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
        genPredToDual 1 (sec3MomentumPred p) ψ)) (2 * Real.pi)
  rw [abs_inv, abs_of_pos h2pi_pos] at hsub
  have hconj : ∫ w : ℝ, g w * 𝓕 ψR w = (2 * Real.pi : ℝ) •
      ∫ w : ℝ, Complex.exp (-(ε : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ) ^ 2) *
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) *
          genPredToDual 1 (sec3MomentumPred (2 * Real.pi * w)) ψ) := by
    rw [Complex.real_smul, ← integral_const_mul]
    refine congrArg (fun f : ℝ → ℂ ↦ ∫ w : ℝ, f w) (funext fun w ↦ ?_)
    rw [genPredToDual_sec3MomentumPred_eq_fourier,
      show 2 * Real.pi * w / (2 * Real.pi) = w by field_simp [Real.pi_ne_zero]]
    have hpre : ((2 * Real.pi : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) = 1 := by
      have hs := Real.mul_self_sqrt h2pi_pos.le
      rw [← mul_inv, ← Complex.ofReal_mul, hs]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h2pi_pos.ne')
    have hexp_eq : Complex.exp (-(ε : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ) ^ 2) *
        Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) = g w := by
      rw [← Complex.exp_add]; congr 1
      simp only [c, cFn, mul_inv_rev, inv_inv, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
      push_cast; ring
    calc
      g w * 𝓕 ψR w = (Complex.exp (-(ε : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ) ^ 2) *
          Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ))) *
          ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            ((2 * Real.pi : ℝ) : ℂ)) * 𝓕 ψR w := by
          rw [hexp_eq, mul_comm _ ((2 * Real.pi : ℝ) : ℂ), hpre, mul_one]
      _ = ((2 * Real.pi : ℝ) : ℂ) *
          (Complex.exp (-(ε : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ) ^ 2) *
            ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) *
              ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * 𝓕 ψR w))) := by ring
  calc
    ∫ w : ℝ, g w * 𝓕 ψR w = (2 * Real.pi : ℝ) •
        ∫ w : ℝ, Complex.exp (-(ε : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ) ^ 2) *
          ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) *
            genPredToDual 1 (sec3MomentumPred (2 * Real.pi * w)) ψ) := hconj
    _ = ∫ p : ℝ, Complex.exp (-(ε : ℂ) * (p : ℂ) ^ 2) *
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
          genPredToDual 1 (sec3MomentumPred p) ψ) := by
        rw [hsub, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ h2pi_pos.ne', one_smul]

/-- Unregularized pointwise Fourier inversion when the momentum transform of `ψ`
is integrable. -/
theorem cont_fourier_inversion (ψ : contTestSubmodule 1)
    (hint : Integrable (fun p : ℝ ↦ genPredToDual 1 (sec3MomentumPred p) ψ) volume) (x : ℝ) :
    ∫ p : ℝ, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
      genPredToDual 1 (sec3MomentumPred p) ψ = ψ.1 (fun _ ↦ x) := by
  let ψR : ℝ → ℂ := fun y ↦ ψ.1 (fun _ ↦ y)
  have hψ_cont : Continuous ψR := contTestSubmodule_toReal_continuous ψ.2
  have hψ_int : Integrable ψR volume := contTestSubmodule_toReal_integrable ψ
  have hft_eq : ∀ w : ℝ, (Real.sqrt (2 * Real.pi) : ℂ) *
      genPredToDual 1 (sec3MomentumPred (2 * Real.pi * w)) ψ = 𝓕 ψR w := fun w ↦ by
    have hpre : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne'
    rw [genPredToDual_sec3MomentumPred_eq_fourier,
      show 2 * Real.pi * w / (2 * Real.pi) = w by field_simp [Real.pi_ne_zero],
      ← mul_assoc, mul_inv_cancel₀ hpre, one_mul]
  have hft_int : Integrable (𝓕 ψR) volume :=
    ((hint.comp_mul_left' Real.two_pi_pos.ne').const_mul (Real.sqrt (2 * Real.pi) : ℂ)).congr
      (ae_of_all _ hft_eq)
  have hinv := congrFun (hψ_cont.fourierInv_fourier_eq hψ_int hft_int) x
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
      genPredToDual 1 (sec3MomentumPred p) ψ) (2 * Real.pi)
  rw [abs_inv, abs_of_pos Real.two_pi_pos] at hsub
  have heq : 𝓕⁻ (𝓕 ψR) x = (2 * Real.pi : ℝ) •
      ∫ w : ℝ, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) *
        genPredToDual 1 (sec3MomentumPred (2 * Real.pi * w)) ψ := by
    rw [Real.fourierInv_eq', Complex.real_smul, ← integral_const_mul]
    refine congrArg (fun f : ℝ → ℂ ↦ ∫ w : ℝ, f w) (funext fun w ↦ ?_)
    rw [genPredToDual_sec3MomentumPred_eq_fourier,
      show 2 * Real.pi * w / (2 * Real.pi) = w by field_simp [Real.pi_ne_zero],
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hpre : ((2 * Real.pi : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) = 1 := by
      have hs := Real.mul_self_sqrt Real.two_pi_pos.le
      rw [← mul_inv, ← Complex.ofReal_mul, hs]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne')
    calc
      Complex.exp (((2 * Real.pi * (x * w) : ℝ) : ℂ) * Complex.I) * 𝓕 ψR w =
          Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) *
            (((2 * Real.pi : ℝ) : ℂ) *
              ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹)) * 𝓕 ψR w := by
          rw [hpre, mul_one]; congr 2; push_cast; ring
      _ = ((2 * Real.pi : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * w : ℝ) : ℂ)) *
            ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * 𝓕 ψR w)) := by ring
  calc
    ∫ p : ℝ, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
        genPredToDual 1 (sec3MomentumPred p) ψ =
        (2 * Real.pi : ℝ) • ((2 * Real.pi)⁻¹ •
          ∫ p : ℝ, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * Complex.exp (Complex.I * (x : ℂ) * (p : ℂ)) *
            genPredToDual 1 (sec3MomentumPred p) ψ) := by
        rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
    _ = 𝓕⁻ (𝓕 ψR) x := by rw [← hsub, heq]
    _ = ψ.1 (fun _ ↦ x) := hinv

/-- Position functional evaluated via Gaussian-regularized momentum expansion. -/
theorem positionFunctional_eq_tendsto_sec3MomentumPred (ψ : contTestSubmodule 1) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ p : ℝ,
      Complex.exp (-(ε : ℂ) * (p : ℂ) ^ 2) *
        (starRingEnd ℂ (sec3MomentumPred p (fun _ ↦ x)) *
          genPredToDual 1 (sec3MomentumPred p) ψ))
      (𝓝[>] 0) (𝓝 (positionFunctional (fun _ ↦ x) ψ)) := by
  have hlim := tendsto_cont_fourier_inversion_gauss ψ x
  refine hlim.congr fun ε ↦ congrArg (fun f : ℝ → ℂ ↦ ∫ p : ℝ, f p) (funext fun p ↦ ?_)
  rw [sec3MomentumPred_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-- Position functional evaluated via unregularized Fourier inversion
when `p ↦ genPredToDual 1 (sec3MomentumPred p) ψ` is integrable. -/
theorem positionFunctional_eq_fourier_sec3MomentumPred (ψ : contTestSubmodule 1)
    (hint : Integrable (fun p : ℝ ↦ genPredToDual 1 (sec3MomentumPred p) ψ) volume) (x : ℝ) :
    ∫ p : ℝ, starRingEnd ℂ (sec3MomentumPred p (fun _ ↦ x)) *
        genPredToDual 1 (sec3MomentumPred p) ψ = positionFunctional (fun _ ↦ x) ψ := by
  rw [positionFunctional_apply, ← cont_fourier_inversion ψ hint x]
  refine congrArg (fun f : ℝ → ℂ ↦ ∫ p : ℝ, f p) (funext fun p ↦ ?_)
  rw [sec3MomentumPred_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-- Embedding `contTestSubmodule 1` into `Lp ℂ 2 volume` on `ℝ`. -/
noncomputable def contTestToRealLp (ψ : contTestSubmodule 1) : Lp (α := ℝ) ℂ 2 volume :=
  (contTestSubmodule_toReal_memLp ψ).toLp (fun y : ℝ ↦ ψ.1 (fun _ ↦ y))

/-- Unitary `L²(ℝ)` Fourier transform of a continuous test function. -/
noncomputable def contTestFourierLp (ψ : contTestSubmodule 1) : Lp (α := ℝ) ℂ 2 volume :=
  MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (contTestToRealLp ψ)

/-- `contTestToRealLp` preserves `L²` inner products against `testToLp 1`. -/
theorem inner_contTestToRealLp (φ ψ : contTestSubmodule 1) :
    inner ℂ (contTestToRealLp φ) (contTestToRealLp ψ) =
      inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) := by
  rw [← contQuantifierFun_mul_conj_eq_inner φ ψ, contQuantifierFun_apply, L2.inner_def]
  have h1 : ∫ x : ℝ, inner ℂ ((contTestToRealLp φ : ℝ → ℂ) x)
        ((contTestToRealLp ψ : ℝ → ℂ) x) =
      ∫ x : ℝ, ψ.1 (fun _ ↦ x) * conj (φ.1 (fun _ ↦ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [(contTestSubmodule_toReal_memLp φ).coeFn_toLp,
      (contTestSubmodule_toReal_memLp ψ).coeFn_toLp] with x hxφ hxψ
    change (contTestToRealLp ψ : ℝ → ℂ) x = ψ.1 (fun _ ↦ x) at hxψ
    change (contTestToRealLp φ : ℝ → ℂ) x = φ.1 (fun _ ↦ x) at hxφ
    rw [RCLike.inner_apply, hxφ, hxψ]
  refine h1.trans (congrArg (fun f : ℝ → ℂ ↦ ∫ x : ℝ, f x) (funext fun x ↦ ?_))
  have hcons : (Fin.cons x (0 : Fin 0 → ℝ) : Fin 1 → ℝ) = fun _ ↦ x :=
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [hcons]

/-- Plancherel inner-product identity for `contTestFourierLp`. -/
theorem inner_contTestFourierLp (φ ψ : contTestSubmodule 1) :
    inner ℂ (contTestFourierLp φ) (contTestFourierLp ψ) =
      inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) := by
  simpa [contTestFourierLp] using
    ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map
      (contTestToRealLp φ) (contTestToRealLp ψ)).trans (inner_contTestToRealLp φ ψ)

/-- Continuous reproducing pairing `\label{uu}` against any generalized predicate
`η : C(Fin 1 → ℝ, ℂ)`: `genPredToDual 1 η ψ = E_x (positionFunctional x ψ * η x)`. -/
theorem genPredToDual_eq_integral_positionFunctional (η : C(Fin 1 → ℝ, ℂ))
    (ψ : contTestSubmodule 1) :
    genPredToDual 1 η ψ =
      contQuantifierFun 0 (fun x ↦ positionFunctional x ψ * η x) 0 := by
  rw [genPredToDual_apply, contQuantifierFun_apply]
  refine (integral_funUnique_finOne (fun z : Fin 1 → ℝ ↦ ψ.1 z * η z)).trans
    (congrArg (fun f : ℝ → ℂ ↦ ∫ x : ℝ, f x) (funext fun x ↦ ?_))
  have hcons : (Fin.cons x (0 : Fin 0 → ℝ) : Fin 1 → ℝ) = fun _ ↦ x :=
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [positionFunctional_apply, hcons]

/-- Continuous `L²` inner product via `positionFunctional`. -/
theorem contQuantifier_positionFunctional_mul_conj (φ ψ : contTestSubmodule 1) :
    contQuantifierFun 0
      (fun x ↦ positionFunctional x ψ * starRingEnd ℂ (positionFunctional x φ)) 0 =
      inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) :=
  contQuantifierFun_mul_conj_eq_inner φ ψ

/-- Gaussian approximate-identity reproducing property `\label{uu}` at every point `y : ℝ`. -/
theorem tendsto_contQuantifier_positionFunctional_gaussian (ψ : contTestSubmodule 1) (y : ℝ) :
    Tendsto (fun c : ℝ ↦ ∫ x : ℝ,
      ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (c : ℂ) * ‖y - x‖ ^ 2)) *
        positionFunctional (fun _ ↦ x) ψ)
      atTop (𝓝 (positionFunctional (fun _ ↦ y) ψ)) := by
  simpa [positionFunctional_apply, smul_eq_mul] using
    Real.tendsto_integral_gaussian_smul' (contTestSubmodule_toReal_integrable ψ)
      (contTestSubmodule_toReal_continuous ψ.2).continuousAt

/-- Refutes `\label{Gpx}` (`afterDaxioms.tex`, line 342): `positionFunctional (fun _ ↦ b)` is not
any scalar multiple `c • positionFunctional 0` whenever `b ≠ 0`. -/
theorem positionFunctional_ne_smul_zero {b : ℝ} (hb : b ≠ 0) (c : ℂ) :
    positionFunctional (fun _ : Fin 1 ↦ b) ≠ c • positionFunctional (0 : Fin 1 → ℝ) := by
  intro heq
  have hδ : 0 < dist (fun _ : Fin 1 ↦ b) 0 := dist_pos.2 fun h0 ↦ hb (congrFun h0 0)
  have hval := LinearMap.congr_fun heq
    (tentContTest 1 (fun _ ↦ b) (dist (fun _ : Fin 1 ↦ b) 0) hδ)
  rw [positionFunctional_apply, LinearMap.smul_apply, positionFunctional_apply, smul_eq_mul,
    tentContTest_apply, tentContTest_apply, dist_self, zero_div, sub_zero, dist_comm 0,
    div_self hδ.ne', sub_self, max_self] at hval
  norm_num at hval

/-- Refutes `\label{Gpx}` (`afterDaxioms.tex`, line 342): `positionFunctional (fun _ ↦ b)` differs
from `(b : ℂ)⁻¹ • positionFunctional 0` for every `b ≠ 0`. -/
theorem positionFunctional_ne_inv_smul_zero {b : ℝ} (hb : b ≠ 0) :
    positionFunctional (fun _ : Fin 1 ↦ b) ≠
      (b : ℂ)⁻¹ • positionFunctional (0 : Fin 1 → ℝ) :=
  positionFunctional_ne_smul_zero hb (b : ℂ)⁻¹

end Papers.arxiv_2511_01900
