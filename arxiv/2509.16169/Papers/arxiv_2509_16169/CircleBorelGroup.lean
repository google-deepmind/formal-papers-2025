module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Virasoro.CoadjointOrbit
public import PaperLib.Algebra.Virasoro.LoopSemidirect
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Circle Diffeomorphisms, Borel Loop Group, and Semidirect Lie Algebra

This module formalizes the first half of Section 3.0
(`Paper/Sec3/3.0_Intro_The_gr_and_the_alg.tex`, lines 1–95) of Viacheslav Goncharov,
*"An easier way to compute 2-cocycles coming from a reduction for semidirect products"*
(`arXiv:2509.16169v2`) on canonical `PaperLib` and `TauCeti` carriers.

## Main declarations

* `Papers.arxiv_2509_16169.circleIntegral`, `Papers.arxiv_2509_16169.constCircleVect`, and
  `Papers.arxiv_2509_16169.toAddCircle`: circle integration on `[0, 2π]`, integration by parts,
  positivity of `∫ f^2`, and descent to `AddCircle (2 * Real.pi)` for
  `LieAlgebra.Virasoro.SmoothCircleVect`.
* `Papers.arxiv_2509_16169.diffCoverFun`: the universal covering map
  `\widetilde{\mathrm{Diff}}^+(S^1) \to \mathrm{Diff}^+(S^1)` (Eqs. (3.1)–(3.2)).
* `Papers.arxiv_2509_16169.LoopBorelGroup`, `Papers.arxiv_2509_16169.diffeoPrecompBorel`,
  `Papers.arxiv_2509_16169.DiffBorelGroup`, and
  `Papers.arxiv_2509_16169.diffBorelGroupEquivSemidirect`: the Borel loop subgroup `LB \le
  L\mathrm{GL}_2(\mathbb{R})`, the right precomposition action of
  `\widetilde{\mathrm{Diff}}^+(S^1)`, the semidirect product group
  `(\varphi, B) \cdot (\psi, D) = (\varphi \circ \psi, B(\psi) D)` (Eq. (3.7)),
  and its group isomorphism with Mathlib's `SemidirectProduct`.
* `Papers.arxiv_2509_16169.LoopSl2Alg`, `Papers.arxiv_2509_16169.LoopBorelAlg`, and
  `Papers.arxiv_2509_16169.LoopSl2Alg.toSl2`: the loop Lie algebras
  `L\mathfrak{sl}_2(\mathbb{R})` and `Lb` as Lie subalgebras of
  `LieAlgebra.Virasoro.SmoothMatrixLoop 2`, with entry extractors, constructors, and pointwise
  evaluation into `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`.
* `Papers.arxiv_2509_16169.LoopBorelAlgOp`, `Papers.arxiv_2509_16169.vectFieldDerivation`,
  `Papers.arxiv_2509_16169.DiffBorelLieAlg`,
  `Papers.arxiv_2509_16169.diffBorelLieAlg_bracket_eq`, and
  `Papers.arxiv_2509_16169.loopBorelIdeal`: the semidirect product Lie algebra
  `\mathfrak{X}(S^1) \ltimes Lb` with exact bracket
  `[(f\partial, b), (g\partial, d)] = ([f\partial, g\partial], [d, b] + f d' - g b')`
  (Eq. (3.7)).
-/

public section

open Filter Function LieAlgebra.Virasoro Matrix MeasureTheory intervalIntegral
open scoped ContDiff Real

namespace Papers.arxiv_2509_16169

/-! ### 1. Circle Integration and Smooth Function Helpers on `SmoothCircleVect` -/

/-- Circle integral `\int_0^{2\pi} f(\theta)\,d\theta` of a smooth `2\pi`-periodic function. -/
@[expose] noncomputable def circleIntegral (f : SmoothCircleVect) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ

/-- Definitional formula for `circleIntegral`. -/
theorem circleIntegral_def (f : SmoothCircleVect) :
    circleIntegral f = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ :=
  rfl

@[simp]
theorem circleIntegral_zero : circleIntegral 0 = 0 := by
  simp [circleIntegral]

@[simp]
theorem circleIntegral_add (f g : SmoothCircleVect) :
    circleIntegral (f + g) = circleIntegral f + circleIntegral g :=
  integral_add (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)

@[simp]
theorem circleIntegral_sub (f g : SmoothCircleVect) :
    circleIntegral (f - g) = circleIntegral f - circleIntegral g :=
  integral_sub (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)

@[simp]
theorem circleIntegral_neg (f : SmoothCircleVect) :
    circleIntegral (-f) = -circleIntegral f :=
  integral_neg

@[simp]
theorem circleIntegral_smul (r : ℝ) (f : SmoothCircleVect) :
    circleIntegral (r • f) = r * circleIntegral f :=
  integral_const_mul r f

/-- Constant `2\pi`-periodic smooth function. -/
@[expose] def constCircleVect (c : ℝ) : SmoothCircleVect where
  toFun := fun _ ↦ c
  contDiff := contDiff_const
  periodic := fun _ ↦ rfl

@[simp, grind =]
theorem constCircleVect_apply (c θ : ℝ) : constCircleVect c θ = c :=
  rfl

@[simp]
theorem derivVect_constCircleVect (c : ℝ) :
    SmoothCircleVect.derivVect (constCircleVect c) = 0 := by
  ext θ
  simp [constCircleVect]

@[simp]
theorem derivVect_mulVect (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect (SmoothCircleVect.mulVect f g) =
      SmoothCircleVect.mulVect (SmoothCircleVect.derivVect f) g +
        SmoothCircleVect.mulVect f (SmoothCircleVect.derivVect g) := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply, SmoothCircleVect.add_apply,
    SmoothCircleVect.mulVect_apply]
  have hcoe : (⇑(SmoothCircleVect.mulVect f g)) = fun x ↦ f x * g x :=
    funext (SmoothCircleVect.mulVect_apply f g)
  rw [hcoe]
  exact deriv_mul (f.differentiable θ) (g.differentiable θ)

theorem mulVect_comm (f g : SmoothCircleVect) :
    SmoothCircleVect.mulVect f g = SmoothCircleVect.mulVect g f := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply]
  exact mul_comm (f θ) (g θ)

theorem mulVect_assoc (f g h : SmoothCircleVect) :
    SmoothCircleVect.mulVect (SmoothCircleVect.mulVect f g) h =
      SmoothCircleVect.mulVect f (SmoothCircleVect.mulVect g h) := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply]
  exact mul_assoc (f θ) (g θ) (h θ)

@[simp]
theorem mulVect_zero (f : SmoothCircleVect) : SmoothCircleVect.mulVect f 0 = 0 := by
  ext θ
  simp

@[simp]
theorem zero_mulVect (f : SmoothCircleVect) : SmoothCircleVect.mulVect 0 f = 0 := by
  ext θ
  simp

@[simp]
theorem mulVect_add (f g h : SmoothCircleVect) :
    SmoothCircleVect.mulVect f (g + h) =
      SmoothCircleVect.mulVect f g + SmoothCircleVect.mulVect f h := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.add_apply]
  exact mul_add (f θ) (g θ) (h θ)

@[simp]
theorem add_mulVect (f g h : SmoothCircleVect) :
    SmoothCircleVect.mulVect (f + g) h =
      SmoothCircleVect.mulVect f h + SmoothCircleVect.mulVect g h := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.add_apply]
  exact add_mul (f θ) (g θ) (h θ)

@[simp]
theorem mulVect_sub (f g h : SmoothCircleVect) :
    SmoothCircleVect.mulVect f (g - h) =
      SmoothCircleVect.mulVect f g - SmoothCircleVect.mulVect f h := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.sub_apply]
  exact mul_sub (f θ) (g θ) (h θ)

@[simp]
theorem sub_mulVect (f g h : SmoothCircleVect) :
    SmoothCircleVect.mulVect (f - g) h =
      SmoothCircleVect.mulVect f h - SmoothCircleVect.mulVect g h := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.sub_apply]
  exact sub_mul (f θ) (g θ) (h θ)

@[simp]
theorem mulVect_neg (f g : SmoothCircleVect) :
    SmoothCircleVect.mulVect f (-g) = -SmoothCircleVect.mulVect f g := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.neg_apply]
  exact mul_neg (f θ) (g θ)

@[simp]
theorem neg_mulVect (f g : SmoothCircleVect) :
    SmoothCircleVect.mulVect (-f) g = -SmoothCircleVect.mulVect f g := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.neg_apply]
  exact neg_mul (f θ) (g θ)

@[simp]
theorem mulVect_smul (r : ℝ) (f g : SmoothCircleVect) :
    SmoothCircleVect.mulVect f (r • g) = r • SmoothCircleVect.mulVect f g := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.smul_apply]
  ring

@[simp]
theorem smul_mulVect (r : ℝ) (f g : SmoothCircleVect) :
    SmoothCircleVect.mulVect (r • f) g = r • SmoothCircleVect.mulVect f g := by
  ext θ
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.smul_apply]
  ring

/-- Fundamental theorem of calculus on `S^1`: `\int_0^{2\pi} f'(\theta)\,d\theta = 0`. -/
@[simp]
theorem circleIntegral_derivVect (f : SmoothCircleVect) :
    circleIntegral (SmoothCircleVect.derivVect f) = 0 := by
  simp only [circleIntegral, SmoothCircleVect.derivVect_apply]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun θ _ ↦ f.differentiable θ)
    (f.contDiff_deriv.continuous.intervalIntegrable _ _)]
  have hper : f (2 * Real.pi) = f 0 := by
    simpa using f.periodic 0
  linarith

/-- Periodic integration by parts on `S^1`:
`\int_0^{2\pi} f(\theta) g'(\theta)\,d\theta = -\int_0^{2\pi} f'(\theta) g(\theta)\,d\theta`. -/
theorem circleIntegral_mulVect_derivVect (f g : SmoothCircleVect) :
    circleIntegral (SmoothCircleVect.mulVect f (SmoothCircleVect.derivVect g)) =
      -circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect f) g) := by
  have h0 : circleIntegral (SmoothCircleVect.derivVect (SmoothCircleVect.mulVect f g)) = 0 :=
    circleIntegral_derivVect (SmoothCircleVect.mulVect f g)
  rw [derivVect_mulVect, circleIntegral_add] at h0
  linarith

/-- If `f \in C^\infty(S^1)` satisfies `\int_0^{2\pi} f(\theta)^2\,d\theta = 0`, then `f = 0`. -/
theorem eq_zero_of_circleIntegral_mulVect_self_eq_zero {f : SmoothCircleVect}
    (h : circleIntegral (SmoothCircleVect.mulVect f f) = 0) : f = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : Continuous (fun θ ↦ f θ * f θ) := f.continuous.mul f.continuous
  have hint : circleIntegral (SmoothCircleVect.mulVect f f) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * f θ := by
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact SmoothCircleVect.mulVect_apply f f θ
  rw [hint] at h
  have hae : (fun θ ↦ f θ * f θ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))] 0 :=
    (integral_eq_zero_iff_of_le_of_nonneg_ae hpi.le
      (Filter.Eventually.of_forall fun θ ↦ mul_self_nonneg _)
      (hcont.intervalIntegrable _ _)).1 h
  have heq_on : Set.EqOn (fun θ ↦ f θ * f θ) 0 (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    have hae_oo : (fun θ ↦ f θ * f θ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))] 0 :=
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hae
    exact Measure.eqOn_Ioo_of_ae_eq (μ := volume) hae_oo hcont.continuousOn continuousOn_const
  have heq_icc : Set.EqOn (fun θ ↦ f θ * f θ) 0 (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    rw [← closure_Ioo hpi.ne]
    exact heq_on.closure hcont continuous_const
  ext θ
  set m : ℤ := -⌊θ / (2 * Real.pi)⌋
  have hle : (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have hlt : θ / (2 * Real.pi) < (⌊θ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmem : θ + (m : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hm : (m : ℝ) = -(⌊θ / (2 * Real.pi)⌋ : ℝ) := Int.cast_neg _
    rw [hm]
    constructor
    · nlinarith [(le_div_iff₀ hpi).1 hle]
    · nlinarith [(div_lt_iff₀ hpi).1 hlt]
  have hsq : f (θ + (m : ℝ) * (2 * Real.pi)) * f (θ + (m : ℝ) * (2 * Real.pi)) = 0 :=
    heq_icc hmem
  have hper : f (θ + (m : ℝ) * (2 * Real.pi)) = f θ := f.periodic.int_mul m θ
  rw [hper] at hsq
  exact mul_self_eq_zero.1 hsq

/-- Descent of a `2\pi`-periodic smooth function to `AddCircle (2 * Real.pi)`. -/
@[expose] noncomputable def toAddCircle (f : SmoothCircleVect) : AddCircle (2 * Real.pi) → ℝ :=
  fun x ↦ Quotient.liftOn' x f fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hab
    have hb : b = a + n * (2 * Real.pi) := by
      have h1 : (n : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hn
      linarith
    rw [hb]
    exact (f.periodic.int_mul n a).symm

@[simp]
theorem toAddCircle_coe (f : SmoothCircleVect) (θ : ℝ) :
    toAddCircle f (θ : AddCircle (2 * Real.pi)) = f θ :=
  rfl

/-! ### 2. Universal Cover of Circle Diffeomorphisms -/

private lemma smoothCircleDiffeo_periodic_shift_int (φ : SmoothCircleDiffeo) (x : ℝ) (m : ℤ) :
    φ (x + (m : ℝ) * (2 * Real.pi)) = φ x + (m : ℝ) * (2 * Real.pi) := by
  cases m with
  | ofNat n =>
    exact φ.periodic_shift_nat x n
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -(((n + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hcast]
    have hsub := φ.periodic_shift_neg_nat x (n + 1)
    have harg : x + -(((n + 1 : ℕ) : ℝ)) * (2 * Real.pi) =
        x - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [harg, hsub]
    ring

/-- The circle diffeomorphism `Circle → Circle` covered by `φ : SmoothCircleDiffeo` via
`e^{i\theta} \mapsto e^{i\varphi(\theta)}` (`3.0_Intro_The_gr_and_the_alg.tex`,
Eqs. (3.1)–(3.2)). -/
@[expose] noncomputable def diffCoverFun (φ : SmoothCircleDiffeo) (z : Circle) : Circle :=
  Quotient.liftOn' (AddCircle.homeomorphCircle'.symm z) (fun θ ↦ Circle.exp (φ θ))
    fun a b hab ↦ by
      rw [QuotientAddGroup.leftRel_apply] at hab
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hab
      have hb : b = a + n * (2 * Real.pi) := by
        have h1 : (n : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hn
        linarith
      rw [hb, smoothCircleDiffeo_periodic_shift_int]
      symm
      exact Circle.exp_eq_exp.mpr ⟨n, rfl⟩

@[simp]
theorem diffCoverFun_exp (φ : SmoothCircleDiffeo) (θ : ℝ) :
    diffCoverFun φ (Circle.exp θ) = Circle.exp (φ θ) := by
  rw [diffCoverFun, ← AddCircle.homeomorphCircle'_apply_mk θ,
    AddCircle.homeomorphCircle'.symm_apply_apply]
  rfl

@[simp]
theorem diffCoverFun_one (z : Circle) : diffCoverFun 1 z = z := by
  obtain ⟨t, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
  induction t using QuotientAddGroup.induction_on' with
  | H θ =>
    rw [AddCircle.homeomorphCircle'_apply_mk, diffCoverFun_exp, SmoothCircleDiffeo.one_apply]

theorem diffCoverFun_mul (φ ψ : SmoothCircleDiffeo) (z : Circle) :
    diffCoverFun (φ * ψ) z = diffCoverFun φ (diffCoverFun ψ z) := by
  obtain ⟨t, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
  induction t using QuotientAddGroup.induction_on' with
  | H θ =>
    rw [AddCircle.homeomorphCircle'_apply_mk, diffCoverFun_exp, SmoothCircleDiffeo.mul_apply,
      diffCoverFun_exp, diffCoverFun_exp]

/-! ### 3. Borel Loop Group `LB` and Group Semidirect Product (Eq. (3.7)) -/

/-- The Borel loop subgroup `LB \le L\mathrm{GL}_2(\mathbb{R})` consisting of smooth `2\pi`-periodic
loops taking values in upper-triangular matrices with positive `(0, 0)` entry and determinant `1`
(`3.0_Intro_The_gr_and_the_alg.tex`, lines 31–36). -/
@[expose] def LoopBorelGroup : Subgroup (SmoothMatrixLoopGroup 2) where
  carrier := {g | ∀ θ : ℝ, 0 < g θ 0 0 ∧ g θ 1 0 = 0 ∧ (g θ).det = 1}
  one_mem' θ := by
    simp [SmoothMatrixLoopGroup.one_apply]
  mul_mem' {g h} hg hh θ := by
    rcases hg θ with ⟨hg0, hg10, hgdet⟩
    rcases hh θ with ⟨hh0, hh10, hhdet⟩
    rw [SmoothMatrixLoopGroup.mul_apply]
    refine ⟨?_, ?_, ?_⟩
    · have h00 : (g θ * h θ) 0 0 = g θ 0 0 * h θ 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hh10]
      rw [h00]
      exact mul_pos hg0 hh0
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hg10, hh10]
    · rw [Matrix.det_mul, hgdet, hhdet, mul_one]
  inv_mem' {g} hg θ := by
    rcases hg θ with ⟨hg0, hg10, hgdet⟩
    rw [SmoothMatrixLoopGroup.inv_apply]
    have hmul : g θ * (g θ)⁻¹ = 1 := g.mul_inv_self_apply θ
    have hdet_mul : (g θ).det * ((g θ)⁻¹).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    have hdet_inv : ((g θ)⁻¹).det = 1 := by
      rw [hgdet, one_mul] at hdet_mul
      exact hdet_mul
    have hg11_ne : g θ 1 1 ≠ 0 := by
      have hdet2 : g θ 0 0 * g θ 1 1 - g θ 0 1 * g θ 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hgdet
      rw [hg10, mul_zero, sub_zero] at hdet2
      intro h0
      rw [h0, mul_zero] at hdet2
      exact zero_ne_one hdet2
    have hinv10 : (g θ)⁻¹ 1 0 = 0 := by
      have h10 : (g θ * (g θ)⁻¹) 1 0 = 0 := by simp [hmul]
      have h10' : g θ 1 1 * (g θ)⁻¹ 1 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hg10] using h10
      exact (mul_eq_zero.mp h10').resolve_left hg11_ne
    have hinv00 : 0 < (g θ)⁻¹ 0 0 := by
      have h00 : (g θ * (g θ)⁻¹) 0 0 = 1 := by simp [hmul]
      have h00' : g θ 0 0 * (g θ)⁻¹ 0 0 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hinv10] using h00
      have heq : (g θ)⁻¹ 0 0 = (g θ 0 0)⁻¹ := eq_inv_of_mul_eq_one_right h00'
      rw [heq]
      exact inv_pos.mpr hg0
    exact ⟨hinv00, hinv10, hdet_inv⟩

@[simp]
theorem mem_loopBorelGroup_iff (g : SmoothMatrixLoopGroup 2) :
    g ∈ LoopBorelGroup ↔ ∀ θ : ℝ, 0 < g θ 0 0 ∧ g θ 1 0 = 0 ∧ (g θ).det = 1 :=
  Iff.rfl

theorem loopBorelGroup_entry_one_one {g : SmoothMatrixLoopGroup 2} (hg : g ∈ LoopBorelGroup)
    (θ : ℝ) : g θ 1 1 = (g θ 0 0)⁻¹ := by
  rcases hg θ with ⟨_, hg10, hgdet⟩
  have hdet2 : g θ 0 0 * g θ 1 1 - g θ 0 1 * g θ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hgdet
  rw [hg10, mul_zero, sub_zero] at hdet2
  exact eq_inv_of_mul_eq_one_right hdet2

theorem LoopBorelGroup.entry_zero_zero_pos (B : LoopBorelGroup) (θ : ℝ) : 0 < B.1 θ 0 0 :=
  (B.2 θ).1

@[simp]
theorem LoopBorelGroup.entry_one_zero (B : LoopBorelGroup) (θ : ℝ) : B.1 θ 1 0 = 0 :=
  (B.2 θ).2.1

@[simp]
theorem LoopBorelGroup.det_eq_one (B : LoopBorelGroup) (θ : ℝ) : (B.1 θ).det = 1 :=
  (B.2 θ).2.2

theorem LoopBorelGroup.entry_one_one (B : LoopBorelGroup) (θ : ℝ) :
    B.1 θ 1 1 = (B.1 θ 0 0)⁻¹ :=
  loopBorelGroup_entry_one_one B.2 θ

/-- Precomposition of a smooth matrix loop `g \in L\mathrm{GL}_2(\mathbb{R})` by
`\sigma \in \widetilde{\mathrm{Diff}}^+(S^1)`. -/
@[expose] def diffeoPrecompLoopGroup (σ : SmoothCircleDiffeo) (g : SmoothMatrixLoopGroup 2) :
    SmoothMatrixLoopGroup 2 where
  toFun θ := g (σ θ)
  contDiff_entry i j := (g.contDiff_entry i j).comp σ.contDiff
  periodic θ := by
    simp only [σ.periodic_shift]
    exact g.periodic (σ θ)
  isUnit_det θ := g.isUnit_det (σ θ)

@[simp, grind =]
theorem diffeoPrecompLoopGroup_apply (σ : SmoothCircleDiffeo) (g : SmoothMatrixLoopGroup 2)
    (θ : ℝ) : diffeoPrecompLoopGroup σ g θ = g (σ θ) :=
  rfl

/-- Right precomposition action `B \mapsto B \circ \sigma` of `\widetilde{\mathrm{Diff}}^+(S^1)` on
`LoopBorelGroup` (`3.0_Intro_The_gr_and_the_alg.tex`, lines 60–67). -/
@[expose] def diffeoPrecompBorel (σ : SmoothCircleDiffeo) (B : LoopBorelGroup) : LoopBorelGroup :=
  ⟨diffeoPrecompLoopGroup σ B.1, fun θ ↦ B.2 (σ θ)⟩

@[simp, grind =]
theorem diffeoPrecompBorel_coe_apply (σ : SmoothCircleDiffeo) (B : LoopBorelGroup) (θ : ℝ) :
    (diffeoPrecompBorel σ B).1 θ = B.1 (σ θ) :=
  rfl

theorem diffeoPrecompBorel_mul_group (σ : SmoothCircleDiffeo) (B₁ B₂ : LoopBorelGroup) :
    diffeoPrecompBorel σ (B₁ * B₂) = diffeoPrecompBorel σ B₁ * diffeoPrecompBorel σ B₂ := by
  apply Subtype.ext
  rfl

@[simp]
theorem diffeoPrecompBorel_one (σ : SmoothCircleDiffeo) :
    diffeoPrecompBorel σ 1 = 1 := by
  apply Subtype.ext
  rfl

@[simp]
theorem one_diffeoPrecompBorel (B : LoopBorelGroup) :
    diffeoPrecompBorel 1 B = B := by
  apply Subtype.ext
  rfl

theorem diffeoPrecompBorel_comp (φ ψ : SmoothCircleDiffeo) (B : LoopBorelGroup) :
    diffeoPrecompBorel (φ * ψ) B = diffeoPrecompBorel ψ (diffeoPrecompBorel φ B) := by
  apply Subtype.ext
  rfl

/-- The semidirect product group `\widetilde{\mathrm{Diff}}^+(S^1) \ltimes LB` with exact
multiplication `(\varphi, B) \cdot (\psi, D) = (\varphi \circ \psi, B(\psi) D)`
(`3.0_Intro_The_gr_and_the_alg.tex`, line 90). -/
@[ext]
structure DiffBorelGroup where
  /-- The universal-cover circle diffeomorphism `\varphi \in \widetilde{\mathrm{Diff}}^+(S^1)`. -/
  diffeo : SmoothCircleDiffeo
  /-- The Borel loop `B \in LB`. -/
  loop : LoopBorelGroup

noncomputable instance DiffBorelGroup.instGroup : Group DiffBorelGroup where
  one := ⟨1, 1⟩
  mul x y := ⟨x.diffeo * y.diffeo, diffeoPrecompBorel y.diffeo x.loop * y.loop⟩
  inv x := ⟨x.diffeo⁻¹, diffeoPrecompBorel x.diffeo⁻¹ x.loop⁻¹⟩
  one_mul x := by
    ext : 1
    · exact one_mul x.diffeo
    · change diffeoPrecompBorel x.diffeo 1 * x.loop = x.loop
      simp
  mul_one x := by
    ext : 1
    · exact mul_one x.diffeo
    · change diffeoPrecompBorel 1 x.loop * 1 = x.loop
      simp
  mul_assoc x y z := by
    ext : 1
    · exact mul_assoc x.diffeo y.diffeo z.diffeo
    · change diffeoPrecompBorel z.diffeo (diffeoPrecompBorel y.diffeo x.loop * y.loop) * z.loop =
        diffeoPrecompBorel (y.diffeo * z.diffeo) x.loop *
          (diffeoPrecompBorel z.diffeo y.loop * z.loop)
      simp only [diffeoPrecompBorel_mul_group, ← diffeoPrecompBorel_comp, mul_assoc]
  inv_mul_cancel x := by
    ext : 1
    · exact inv_mul_cancel x.diffeo
    · change diffeoPrecompBorel x.diffeo (diffeoPrecompBorel x.diffeo⁻¹ x.loop⁻¹) * x.loop = 1
      simp only [← diffeoPrecompBorel_comp, inv_mul_cancel, one_diffeoPrecompBorel]

@[simp]
theorem DiffBorelGroup.one_diffeo : (1 : DiffBorelGroup).diffeo = 1 :=
  rfl

@[simp]
theorem DiffBorelGroup.one_loop : (1 : DiffBorelGroup).loop = 1 :=
  rfl

@[simp]
theorem DiffBorelGroup.mul_diffeo (x y : DiffBorelGroup) :
    (x * y).diffeo = x.diffeo * y.diffeo :=
  rfl

@[simp]
theorem DiffBorelGroup.mul_loop (x y : DiffBorelGroup) :
    (x * y).loop = diffeoPrecompBorel y.diffeo x.loop * y.loop :=
  rfl

@[simp]
theorem DiffBorelGroup.inv_diffeo (x : DiffBorelGroup) :
    x⁻¹.diffeo = x.diffeo⁻¹ :=
  rfl

@[simp]
theorem DiffBorelGroup.inv_loop (x : DiffBorelGroup) :
    x⁻¹.loop = diffeoPrecompBorel x.diffeo⁻¹ x.loop⁻¹ :=
  rfl

/-- Left `MulAut` action of `\widetilde{\mathrm{Diff}}^+(S^1)` on `LoopBorelGroup` given by
`\varphi \cdot B = B \circ \varphi^{-1}`. -/
@[expose] noncomputable def borelMulAut : SmoothCircleDiffeo →* MulAut LoopBorelGroup where
  toFun φ :=
    { toFun := diffeoPrecompBorel φ⁻¹
      invFun := diffeoPrecompBorel φ
      left_inv := fun B ↦ by
        rw [← diffeoPrecompBorel_comp, inv_mul_cancel, one_diffeoPrecompBorel]
      right_inv := fun B ↦ by
        rw [← diffeoPrecompBorel_comp, mul_inv_cancel, one_diffeoPrecompBorel]
      map_mul' := diffeoPrecompBorel_mul_group φ⁻¹ }
  map_one' := by
    ext B θ i j
    simp
  map_mul' φ ψ := by
    ext B θ i j
    simp [_root_.mul_inv_rev]

/-- Explicit group isomorphism between `DiffBorelGroup` and Mathlib's `SemidirectProduct`. -/
@[expose] noncomputable def diffBorelGroupEquivSemidirect :
    DiffBorelGroup ≃* SemidirectProduct LoopBorelGroup SmoothCircleDiffeo borelMulAut where
  toFun x := ⟨diffeoPrecompBorel x.diffeo⁻¹ x.loop, x.diffeo⟩
  invFun y := ⟨y.right, diffeoPrecompBorel y.right y.left⟩
  left_inv x := by
    ext : 1
    · rfl
    · simp [← diffeoPrecompBorel_comp]
  right_inv y := by
    ext : 1
    · simp [← diffeoPrecompBorel_comp]
    · rfl
  map_mul' x y := by
    ext : 1
    · simp only [DiffBorelGroup.mul_diffeo, DiffBorelGroup.mul_loop, _root_.mul_inv_rev,
        diffeoPrecompBorel_mul_group, SemidirectProduct.mul_left]
      rw [← diffeoPrecompBorel_comp y.diffeo (y.diffeo⁻¹ * x.diffeo⁻¹) x.loop, ← mul_assoc,
        mul_inv_cancel, one_mul]
      rfl
    · rfl

/-- Canonical normal subgroup inclusion
`LB \hookrightarrow \widetilde{\mathrm{Diff}}^+(S^1) \ltimes LB`. -/
@[expose] noncomputable def DiffBorelGroup.inl : LoopBorelGroup →* DiffBorelGroup where
  toFun B := ⟨1, B⟩
  map_one' := rfl
  map_mul' B₁ B₂ := by
    ext : 1
    · simp
    · simp

/-- Canonical quotient homomorphism `\widetilde{\mathrm{Diff}}^+(S^1) \ltimes LB \twoheadrightarrow
\widetilde{\mathrm{Diff}}^+(S^1)`. -/
@[expose] def DiffBorelGroup.proj : DiffBorelGroup →* SmoothCircleDiffeo where
  toFun x := x.diffeo
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem DiffBorelGroup.proj_inl (B : LoopBorelGroup) :
    DiffBorelGroup.proj (DiffBorelGroup.inl B) = 1 :=
  rfl

theorem DiffBorelGroup.mem_ker_proj (x : DiffBorelGroup) :
    x ∈ DiffBorelGroup.proj.ker ↔ x.diffeo = 1 := by
  change x.diffeo = 1 ↔ x.diffeo = 1
  exact Iff.rfl

/-- Canonical section homomorphism
`\widetilde{\mathrm{Diff}}^+(S^1) \hookrightarrow \widetilde{\mathrm{Diff}}^+(S^1) \ltimes LB`
sending `\varphi \mapsto (\varphi, 1)`. -/
@[expose] noncomputable def DiffBorelGroup.inr : SmoothCircleDiffeo →* DiffBorelGroup where
  toFun φ := ⟨φ, 1⟩
  map_one' := rfl
  map_mul' _ ψ := by
    ext : 1
    · rfl
    · simp [diffeoPrecompBorel_one]

theorem DiffBorelGroup.proj_inr (φ : SmoothCircleDiffeo) :
    DiffBorelGroup.proj (DiffBorelGroup.inr φ) = φ :=
  rfl

@[simp]
theorem DiffBorelGroup.inr_apply (φ : SmoothCircleDiffeo) :
    DiffBorelGroup.inr φ = ⟨φ, 1⟩ :=
  rfl

/-! ### 4. Canonical Matrix Loop Lie Algebras `L\mathfrak{sl}_2(\mathbb{R})` and `Lb` -/

/-- The loop Lie algebra `L\mathfrak{sl}_2(\mathbb{R}) \le L\mathfrak{gl}_2(\mathbb{R})` of smooth
`2\pi`-periodic traceless `2 \times 2` real matrix loops. -/
@[expose] def LoopSl2Alg : LieSubalgebra ℝ (SmoothMatrixLoop 2) where
  carrier := {A | ∀ θ : ℝ, Matrix.trace (A θ) = 0}
  zero_mem' θ := by simp [SmoothMatrixLoop.zero_apply]
  add_mem' {A B} hA hB θ := by
    simp [SmoothMatrixLoop.add_apply, Matrix.trace_add, hA θ, hB θ]
  smul_mem' r {A} hA θ := by
    simp [SmoothMatrixLoop.smul_apply, Matrix.trace_smul, hA θ]
  lie_mem' {A B} _ _ θ := by
    simp [SmoothMatrixLoop.lie_apply, Matrix.trace_sub, Matrix.trace_mul_comm (A θ) (B θ)]

@[simp]
theorem mem_loopSl2Alg_iff (A : SmoothMatrixLoop 2) :
    A ∈ LoopSl2Alg ↔ ∀ θ : ℝ, Matrix.trace (A θ) = 0 :=
  Iff.rfl

/-- The Borel loop Lie algebra `Lb \le L\mathfrak{gl}_2(\mathbb{R})` of smooth `2\pi`-periodic
upper-triangular traceless `2 \times 2` real matrix loops (`3.0_Intro_The_gr_and_the_alg.tex`,
lines 37–43). -/
@[expose] def LoopBorelAlg : LieSubalgebra ℝ (SmoothMatrixLoop 2) where
  carrier := {b | ∀ θ : ℝ, Matrix.trace (b θ) = 0 ∧ b θ 1 0 = 0}
  zero_mem' θ := by simp [SmoothMatrixLoop.zero_apply]
  add_mem' {a b} ha hb θ := by
    refine ⟨?_, ?_⟩
    · simp [SmoothMatrixLoop.add_apply, Matrix.trace_add, (ha θ).1, (hb θ).1]
    · simp [SmoothMatrixLoop.add_apply, (ha θ).2, (hb θ).2]
  smul_mem' r {a} ha θ := by
    refine ⟨?_, ?_⟩
    · simp [SmoothMatrixLoop.smul_apply, Matrix.trace_smul, (ha θ).1]
    · simp [SmoothMatrixLoop.smul_apply, (ha θ).2]
  lie_mem' {a b} ha hb θ := by
    refine ⟨?_, ?_⟩
    · simp [SmoothMatrixLoop.lie_apply, Matrix.trace_sub, Matrix.trace_mul_comm (a θ) (b θ)]
    · simp [SmoothMatrixLoop.lie_apply, Matrix.mul_apply, Fin.sum_univ_two, (ha θ).2, (hb θ).2]

@[simp]
theorem mem_loopBorelAlg_iff (b : SmoothMatrixLoop 2) :
    b ∈ LoopBorelAlg ↔ ∀ θ : ℝ, Matrix.trace (b θ) = 0 ∧ b θ 1 0 = 0 :=
  Iff.rfl

theorem loopBorelAlg_le_loopSl2Alg : LoopBorelAlg ≤ LoopSl2Alg :=
  fun _ hb θ ↦ (hb θ).1

/-- Canonical Lie subalgebra inclusion `Lb \hookrightarrow L\mathfrak{sl}_2(\mathbb{R})`. -/
@[expose] def ofLoopBorel : LoopBorelAlg →ₗ⁅ℝ⁆ LoopSl2Alg :=
  LieSubalgebra.inclusion loopBorelAlg_le_loopSl2Alg

/-- Diagonal entry `x(\theta) = b(\theta)_{0,0}` of `b \in Lb` as a `SmoothCircleVect`. -/
@[expose] def LoopBorelAlg.diag (b : LoopBorelAlg) : SmoothCircleVect where
  toFun θ := b.1 θ 0 0
  contDiff := b.1.contDiff_entry 0 0
  periodic θ := b.1.periodic_entry 0 0 θ

/-- Upper-triangular entry `y(\theta) = b(\theta)_{0,1}` of `b \in Lb` as a `SmoothCircleVect`. -/
@[expose] def LoopBorelAlg.upper (b : LoopBorelAlg) : SmoothCircleVect where
  toFun θ := b.1 θ 0 1
  contDiff := b.1.contDiff_entry 0 1
  periodic θ := b.1.periodic_entry 0 1 θ

@[simp, grind =]
theorem LoopBorelAlg.diag_apply (b : LoopBorelAlg) (θ : ℝ) : LoopBorelAlg.diag b θ = b.1 θ 0 0 :=
  rfl

@[simp, grind =]
theorem LoopBorelAlg.upper_apply (b : LoopBorelAlg) (θ : ℝ) :
    LoopBorelAlg.upper b θ = b.1 θ 0 1 :=
  rfl

@[simp]
theorem LoopBorelAlg.lower_eq_zero (b : LoopBorelAlg) (θ : ℝ) : b.1 θ 1 0 = 0 :=
  (b.2 θ).2

theorem LoopBorelAlg.entry_one_one (b : LoopBorelAlg) (θ : ℝ) :
    b.1 θ 1 1 = -LoopBorelAlg.diag b θ := by
  have htr : b.1 θ 0 0 + b.1 θ 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using (b.2 θ).1
  linarith [LoopBorelAlg.diag_apply b θ]

/-- Constructor `mkBorel x y` for `b \in Lb` with matrix `![![x, y], ![0, -x]]`. -/
@[expose] def LoopBorelAlg.mkBorel (x y : SmoothCircleVect) : LoopBorelAlg :=
  ⟨{ toFun := fun θ ↦ !![x θ, y θ; 0, -x θ]
     contDiff_entry := fun i j ↦ by
       fin_cases i <;> fin_cases j
       · exact x.contDiff
       · exact y.contDiff
       · exact contDiff_const
       · exact x.contDiff.neg
     periodic := fun θ ↦ by
       ext i j
       fin_cases i <;> fin_cases j <;> simp [x.periodic θ, y.periodic θ] },
   fun θ ↦ by simp [Matrix.trace_fin_two]⟩

@[simp]
theorem LoopBorelAlg.mkBorel_diag (x y : SmoothCircleVect) :
    LoopBorelAlg.diag (LoopBorelAlg.mkBorel x y) = x := by
  ext θ
  rfl

@[simp]
theorem LoopBorelAlg.mkBorel_upper (x y : SmoothCircleVect) :
    LoopBorelAlg.upper (LoopBorelAlg.mkBorel x y) = y := by
  ext θ
  rfl

@[simp]
theorem LoopBorelAlg.mkBorel_diag_upper (b : LoopBorelAlg) :
    LoopBorelAlg.mkBorel (LoopBorelAlg.diag b) (LoopBorelAlg.upper b) = b := by
  apply Subtype.ext
  ext θ i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact (LoopBorelAlg.lower_eq_zero b θ).symm
  · exact (LoopBorelAlg.entry_one_one b θ).symm

theorem LoopBorelAlg.ext_entries {b₁ b₂ : LoopBorelAlg}
    (hd : LoopBorelAlg.diag b₁ = LoopBorelAlg.diag b₂)
    (hu : LoopBorelAlg.upper b₁ = LoopBorelAlg.upper b₂) : b₁ = b₂ := by
  rw [← LoopBorelAlg.mkBorel_diag_upper b₁, ← LoopBorelAlg.mkBorel_diag_upper b₂, hd, hu]

@[simp]
theorem LoopBorelAlg.diag_zero : LoopBorelAlg.diag (0 : LoopBorelAlg) = 0 :=
  rfl

@[simp]
theorem LoopBorelAlg.diag_add (b₁ b₂ : LoopBorelAlg) :
    LoopBorelAlg.diag (b₁ + b₂) = LoopBorelAlg.diag b₁ + LoopBorelAlg.diag b₂ :=
  rfl

@[simp]
theorem LoopBorelAlg.diag_sub (b₁ b₂ : LoopBorelAlg) :
    LoopBorelAlg.diag (b₁ - b₂) = LoopBorelAlg.diag b₁ - LoopBorelAlg.diag b₂ :=
  rfl

@[simp]
theorem LoopBorelAlg.diag_neg (b : LoopBorelAlg) :
    LoopBorelAlg.diag (-b) = -LoopBorelAlg.diag b :=
  rfl

@[simp]
theorem LoopBorelAlg.diag_smul (r : ℝ) (b : LoopBorelAlg) :
    LoopBorelAlg.diag (r • b) = r • LoopBorelAlg.diag b :=
  rfl

@[simp]
theorem LoopBorelAlg.upper_zero : LoopBorelAlg.upper (0 : LoopBorelAlg) = 0 :=
  rfl

@[simp]
theorem LoopBorelAlg.upper_add (b₁ b₂ : LoopBorelAlg) :
    LoopBorelAlg.upper (b₁ + b₂) = LoopBorelAlg.upper b₁ + LoopBorelAlg.upper b₂ :=
  rfl

@[simp]
theorem LoopBorelAlg.upper_sub (b₁ b₂ : LoopBorelAlg) :
    LoopBorelAlg.upper (b₁ - b₂) = LoopBorelAlg.upper b₁ - LoopBorelAlg.upper b₂ :=
  rfl

@[simp]
theorem LoopBorelAlg.upper_neg (b : LoopBorelAlg) :
    LoopBorelAlg.upper (-b) = -LoopBorelAlg.upper b :=
  rfl

@[simp]
theorem LoopBorelAlg.upper_smul (r : ℝ) (b : LoopBorelAlg) :
    LoopBorelAlg.upper (r • b) = r • LoopBorelAlg.upper b :=
  rfl

@[simp]
theorem LoopBorelAlg.lie_diag (b₁ b₂ : LoopBorelAlg) :
    LoopBorelAlg.diag ⁅b₁, b₂⁆ = 0 := by
  ext θ
  rw [LoopBorelAlg.diag_apply]
  change (⁅b₁.1, b₂.1⁆ θ) 0 0 = 0
  rw [SmoothMatrixLoop.lie_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two, LoopBorelAlg.lower_eq_zero b₁ θ,
    LoopBorelAlg.lower_eq_zero b₂ θ]
  ring

@[simp]
theorem LoopBorelAlg.lie_upper (b₁ b₂ : LoopBorelAlg) :
    LoopBorelAlg.upper ⁅b₁, b₂⁆ =
      (2 : ℝ) • (SmoothCircleVect.mulVect (LoopBorelAlg.diag b₁) (LoopBorelAlg.upper b₂) -
        SmoothCircleVect.mulVect (LoopBorelAlg.diag b₂) (LoopBorelAlg.upper b₁)) := by
  ext θ
  rw [LoopBorelAlg.upper_apply]
  change (⁅b₁.1, b₂.1⁆ θ) 0 1 =
    (2 : ℝ) • (SmoothCircleVect.mulVect (LoopBorelAlg.diag b₁) (LoopBorelAlg.upper b₂) -
      SmoothCircleVect.mulVect (LoopBorelAlg.diag b₂) (LoopBorelAlg.upper b₁)) θ
  rw [SmoothMatrixLoop.lie_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two, LoopBorelAlg.entry_one_one b₁ θ,
    LoopBorelAlg.entry_one_one b₂ θ]
  ring

@[simp]
theorem LoopBorelAlg.lie_mkBorel (x₁ y₁ x₂ y₂ : SmoothCircleVect) :
    ⁅LoopBorelAlg.mkBorel x₁ y₁, LoopBorelAlg.mkBorel x₂ y₂⁆ =
      LoopBorelAlg.mkBorel 0
        ((2 : ℝ) • (SmoothCircleVect.mulVect x₁ y₂ - SmoothCircleVect.mulVect x₂ y₁)) := by
  apply LoopBorelAlg.ext_entries <;> simp

/-- Diagonal `(0, 0)` entry of `A \in L\mathfrak{sl}_2(\mathbb{R})` as a `SmoothCircleVect`. -/
@[expose] def LoopSl2Alg.diag (A : LoopSl2Alg) : SmoothCircleVect where
  toFun θ := A.1 θ 0 0
  contDiff := A.1.contDiff_entry 0 0
  periodic θ := A.1.periodic_entry 0 0 θ

/-- Upper-right `(0, 1)` entry of `A \in L\mathfrak{sl}_2(\mathbb{R})` as a `SmoothCircleVect`. -/
@[expose] def LoopSl2Alg.upper (A : LoopSl2Alg) : SmoothCircleVect where
  toFun θ := A.1 θ 0 1
  contDiff := A.1.contDiff_entry 0 1
  periodic θ := A.1.periodic_entry 0 1 θ

/-- Lower-left `(1, 0)` entry of `A \in L\mathfrak{sl}_2(\mathbb{R})` as a `SmoothCircleVect`. -/
@[expose] def LoopSl2Alg.lower (A : LoopSl2Alg) : SmoothCircleVect where
  toFun θ := A.1 θ 1 0
  contDiff := A.1.contDiff_entry 1 0
  periodic θ := A.1.periodic_entry 1 0 θ

@[simp, grind =]
theorem LoopSl2Alg.diag_apply (A : LoopSl2Alg) (θ : ℝ) : LoopSl2Alg.diag A θ = A.1 θ 0 0 :=
  rfl

@[simp, grind =]
theorem LoopSl2Alg.upper_apply (A : LoopSl2Alg) (θ : ℝ) : LoopSl2Alg.upper A θ = A.1 θ 0 1 :=
  rfl

@[simp, grind =]
theorem LoopSl2Alg.lower_apply (A : LoopSl2Alg) (θ : ℝ) : LoopSl2Alg.lower A θ = A.1 θ 1 0 :=
  rfl

theorem LoopSl2Alg.entry_one_one (A : LoopSl2Alg) (θ : ℝ) :
    A.1 θ 1 1 = -LoopSl2Alg.diag A θ := by
  have htr : A.1 θ 0 0 + A.1 θ 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using A.2 θ
  linarith [LoopSl2Alg.diag_apply A θ]

/-- Constructor `mkSl2 a b c` for `A \in L\mathfrak{sl}_2(\mathbb{R})` with matrix
`![![a, b], ![c, -a]]`. -/
@[expose] def LoopSl2Alg.mkSl2 (a b c : SmoothCircleVect) : LoopSl2Alg :=
  ⟨{ toFun := fun θ ↦ !![a θ, b θ; c θ, -a θ]
     contDiff_entry := fun i j ↦ by
       fin_cases i <;> fin_cases j
       · exact a.contDiff
       · exact b.contDiff
       · exact c.contDiff
       · exact a.contDiff.neg
     periodic := fun θ ↦ by
       ext i j
       fin_cases i <;> fin_cases j <;> simp [a.periodic θ, b.periodic θ, c.periodic θ] },
   fun θ ↦ by simp [Matrix.trace_fin_two]⟩

@[simp]
theorem LoopSl2Alg.mkSl2_diag (a b c : SmoothCircleVect) :
    LoopSl2Alg.diag (LoopSl2Alg.mkSl2 a b c) = a := by
  ext θ
  rfl

@[simp]
theorem LoopSl2Alg.mkSl2_upper (a b c : SmoothCircleVect) :
    LoopSl2Alg.upper (LoopSl2Alg.mkSl2 a b c) = b := by
  ext θ
  rfl

@[simp]
theorem LoopSl2Alg.mkSl2_lower (a b c : SmoothCircleVect) :
    LoopSl2Alg.lower (LoopSl2Alg.mkSl2 a b c) = c := by
  ext θ
  rfl

@[simp]
theorem LoopSl2Alg.mkSl2_diag_upper_lower (A : LoopSl2Alg) :
    LoopSl2Alg.mkSl2 (LoopSl2Alg.diag A) (LoopSl2Alg.upper A) (LoopSl2Alg.lower A) = A := by
  apply Subtype.ext
  ext θ i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact (LoopSl2Alg.entry_one_one A θ).symm

theorem LoopSl2Alg.ext_entries {A₁ A₂ : LoopSl2Alg}
    (hd : LoopSl2Alg.diag A₁ = LoopSl2Alg.diag A₂)
    (hu : LoopSl2Alg.upper A₁ = LoopSl2Alg.upper A₂)
    (hl : LoopSl2Alg.lower A₁ = LoopSl2Alg.lower A₂) :
    A₁ = A₂ := by
  rw [← LoopSl2Alg.mkSl2_diag_upper_lower A₁, ← LoopSl2Alg.mkSl2_diag_upper_lower A₂, hd, hu, hl]

/-- Pointwise evaluation of `A \in L\mathfrak{sl}_2(\mathbb{R})` in
`LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
@[expose] def LoopSl2Alg.toSl2 (A : LoopSl2Alg) (θ : ℝ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨A.1 θ, A.2 θ⟩

@[simp]
theorem LoopSl2Alg.toSl2_val (A : LoopSl2Alg) (θ : ℝ) :
    (LoopSl2Alg.toSl2 A θ).val = A.1 θ :=
  rfl

@[simp]
theorem LoopSl2Alg.toSl2_bracket (A B : LoopSl2Alg) (θ : ℝ) :
    LoopSl2Alg.toSl2 ⁅A, B⁆ θ = ⁅LoopSl2Alg.toSl2 A θ, LoopSl2Alg.toSl2 B θ⁆ := by
  apply Subtype.ext
  change ⁅A.1, B.1⁆ θ = A.1 θ * B.1 θ - B.1 θ * A.1 θ
  exact SmoothMatrixLoop.lie_apply A.1 B.1 θ

/-! ### 5. Semidirect Product Lie Algebra `\mathfrak{X}(S^1) \ltimes Lb` (Eq. (3.7)) -/

/-- Directional derivative `b \mapsto \xi b'` of `b \in Lb` along `\xi \in \mathfrak{X}(S^1)`
(`3.0_Intro_The_gr_and_the_alg.tex`, lines 70–75). -/
@[expose] noncomputable def vectFieldDerivLoop (ξ : SmoothCircleVect) (b : LoopBorelAlg) :
    LoopBorelAlg :=
  LoopBorelAlg.mkBorel
    (SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect (LoopBorelAlg.diag b)))
    (SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect (LoopBorelAlg.upper b)))

@[simp]
theorem vectFieldDerivLoop_coe (ξ : SmoothCircleVect) (b : LoopBorelAlg) :
    (vectFieldDerivLoop ξ b).1 = vectDerivLoop ξ b.1 := by
  ext θ i j
  rw [vectDerivLoop_apply, Matrix.smul_apply, smul_eq_mul, SmoothMatrixLoop.derivLoop_apply]
  fin_cases i <;> fin_cases j <;> dsimp [vectFieldDerivLoop, LoopBorelAlg.mkBorel]
  · rw [SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply]
    rfl
  · rw [SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply]
    rfl
  · rw [show (fun s ↦ b.1 s 1 0) = 0 from funext (LoopBorelAlg.lower_eq_zero b)]
    simp
  · rw [show (fun s ↦ b.1 s 1 1) = fun s ↦ -LoopBorelAlg.diag b s from
      funext (LoopBorelAlg.entry_one_one b)]
    have hderiv : deriv (fun s ↦ -LoopBorelAlg.diag b s) θ = -deriv (LoopBorelAlg.diag b) θ :=
      (((LoopBorelAlg.diag b).differentiable θ).hasDerivAt.neg).deriv
    rw [SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply, hderiv, mul_neg]

@[simp]
theorem vectFieldDerivLoop_diag (ξ : SmoothCircleVect) (b : LoopBorelAlg) :
    LoopBorelAlg.diag (vectFieldDerivLoop ξ b) =
      SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect (LoopBorelAlg.diag b)) :=
  rfl

@[simp]
theorem vectFieldDerivLoop_upper (ξ : SmoothCircleVect) (b : LoopBorelAlg) :
    LoopBorelAlg.upper (vectFieldDerivLoop ξ b) =
      SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect (LoopBorelAlg.upper b)) :=
  rfl

@[simp]
theorem vectFieldDerivLoop_add (ξ : SmoothCircleVect) (b₁ b₂ : LoopBorelAlg) :
    vectFieldDerivLoop ξ (b₁ + b₂) = vectFieldDerivLoop ξ b₁ + vectFieldDerivLoop ξ b₂ := by
  apply LoopBorelAlg.ext_entries <;> simp

@[simp]
theorem vectFieldDerivLoop_smul (ξ : SmoothCircleVect) (r : ℝ) (b : LoopBorelAlg) :
    vectFieldDerivLoop ξ (r • b) = r • vectFieldDerivLoop ξ b := by
  apply LoopBorelAlg.ext_entries <;> simp

@[simp]
theorem add_vectFieldDerivLoop (ξ η : SmoothCircleVect) (b : LoopBorelAlg) :
    vectFieldDerivLoop (ξ + η) b = vectFieldDerivLoop ξ b + vectFieldDerivLoop η b := by
  apply LoopBorelAlg.ext_entries <;> simp

@[simp]
theorem smul_vectFieldDerivLoop (r : ℝ) (ξ : SmoothCircleVect) (b : LoopBorelAlg) :
    vectFieldDerivLoop (r • ξ) b = r • vectFieldDerivLoop ξ b := by
  apply LoopBorelAlg.ext_entries <;> simp

/-- Opposite Lie algebra `Lb^{\mathrm{op}}` of `LoopBorelAlg`, with Lie bracket
`⁅b, d⁆ = [d, b]` matching the right precomposition convention in `DiffBorelGroup`. -/
@[ext]
structure LoopBorelAlgOp where
  /-- Underlying Borel loop algebra element. -/
  unop : LoopBorelAlg

instance LoopBorelAlgOp.instZero : Zero LoopBorelAlgOp :=
  ⟨⟨0⟩⟩

instance LoopBorelAlgOp.instAdd : Add LoopBorelAlgOp :=
  ⟨fun x y ↦ ⟨x.unop + y.unop⟩⟩

instance LoopBorelAlgOp.instNeg : Neg LoopBorelAlgOp :=
  ⟨fun x ↦ ⟨-x.unop⟩⟩

instance LoopBorelAlgOp.instSub : Sub LoopBorelAlgOp :=
  ⟨fun x y ↦ ⟨x.unop - y.unop⟩⟩

instance LoopBorelAlgOp.instAddCommGroup : AddCommGroup LoopBorelAlgOp where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext : 1; exact add_assoc _ _ _
  zero_add _ := by ext : 1; exact zero_add _
  add_zero _ := by ext : 1; exact add_zero _
  neg_add_cancel _ := by ext : 1; exact neg_add_cancel _
  add_comm _ _ := by ext : 1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext : 1; exact sub_eq_add_neg _ _

instance LoopBorelAlgOp.instSMulReal : SMul ℝ LoopBorelAlgOp :=
  ⟨fun r x ↦ ⟨r • x.unop⟩⟩

instance LoopBorelAlgOp.instModule : Module ℝ LoopBorelAlgOp where
  one_smul _ := by ext : 1; exact one_smul _ _
  mul_smul _ _ _ := by ext : 1; exact mul_smul _ _ _
  smul_zero _ := by ext : 1; exact smul_zero _
  smul_add _ _ _ := by ext : 1; exact smul_add _ _ _
  add_smul _ _ _ := by ext : 1; exact add_smul _ _ _
  zero_smul _ := by ext : 1; exact zero_smul _ _

@[simp]
theorem LoopBorelAlgOp.unop_zero : (0 : LoopBorelAlgOp).unop = 0 :=
  rfl

@[simp]
theorem LoopBorelAlgOp.unop_add (x y : LoopBorelAlgOp) :
    (x + y).unop = x.unop + y.unop :=
  rfl

@[simp]
theorem LoopBorelAlgOp.unop_neg (x : LoopBorelAlgOp) : (-x).unop = -x.unop :=
  rfl

@[simp]
theorem LoopBorelAlgOp.unop_sub (x y : LoopBorelAlgOp) :
    (x - y).unop = x.unop - y.unop :=
  rfl

@[simp]
theorem LoopBorelAlgOp.unop_smul (r : ℝ) (x : LoopBorelAlgOp) :
    (r • x).unop = r • x.unop :=
  rfl

instance LoopBorelAlgOp.instBracket : Bracket LoopBorelAlgOp LoopBorelAlgOp :=
  ⟨fun x y ↦ ⟨⁅y.unop, x.unop⁆⟩⟩

@[simp]
theorem LoopBorelAlgOp.unop_lie (x y : LoopBorelAlgOp) :
    ⁅x, y⁆.unop = ⁅y.unop, x.unop⁆ :=
  rfl

instance LoopBorelAlgOp.instLieRing : LieRing LoopBorelAlgOp where
  add_lie x₁ x₂ y := by
    ext : 1
    simp [lie_add]
  lie_add x y₁ y₂ := by
    ext : 1
    simp [add_lie]
  lie_self x := by
    ext : 1
    simp
  leibniz_lie x y z := by
    ext : 1
    simp only [LoopBorelAlgOp.unop_lie, LoopBorelAlgOp.unop_add]
    have hjac := leibniz_lie z.unop y.unop x.unop
    rw [hjac, ← lie_skew y.unop ⁅z.unop, x.unop⁆]
    abel

instance LoopBorelAlgOp.instLieAlgebra : LieAlgebra ℝ LoopBorelAlgOp where
  lie_smul r x y := by
    ext : 1
    simp [smul_lie]

private lemma mulVect_derivVect_lie (ξ η f : SmoothCircleVect) :
    SmoothCircleVect.mulVect ⁅ξ, η⁆ (SmoothCircleVect.derivVect f) =
      SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect
        (SmoothCircleVect.mulVect η (SmoothCircleVect.derivVect f))) -
      SmoothCircleVect.mulVect η (SmoothCircleVect.derivVect
        (SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect f))) := by
  ext θ
  have h1 : HasDerivAt (fun s ↦ η s * deriv f s)
      (deriv η θ * deriv f θ + η θ * deriv (deriv f) θ) θ :=
    (η.differentiable θ).hasDerivAt.mul (f.contDiff_deriv.differentiable (by simp) θ).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ ξ s * deriv f s)
      (deriv ξ θ * deriv f θ + ξ θ * deriv (deriv f) θ) θ :=
    (ξ.differentiable θ).hasDerivAt.mul (f.contDiff_deriv.differentiable (by simp) θ).hasDerivAt
  simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply,
    SmoothCircleVect.sub_apply, SmoothCircleVect.lie_apply]
  have heq1 : (⇑(SmoothCircleVect.mulVect η (SmoothCircleVect.derivVect f))) =
      fun s ↦ η s * deriv f s := funext fun s ↦ by simp
  have heq2 : (⇑(SmoothCircleVect.mulVect ξ (SmoothCircleVect.derivVect f))) =
      fun s ↦ ξ s * deriv f s := funext fun s ↦ by simp
  rw [heq1, heq2, h1.deriv, h2.deriv]
  ring

/-- Lie algebra homomorphism `\mathfrak{X}(S^1) \to \mathrm{Der}(Lb^{\mathrm{op}})` sending
`f\partial_\theta \mapsto (b \mapsto f b')` (`3.0_Intro_The_gr_and_the_alg.tex`, lines 70–75). -/
@[expose] noncomputable def vectFieldDerivation :
    SmoothCircleVect →ₗ⁅ℝ⁆ LieDerivation ℝ LoopBorelAlgOp LoopBorelAlgOp where
  toFun ξ :=
    { toFun := fun b ↦ ⟨vectFieldDerivLoop ξ b.unop⟩
      map_add' := fun b₁ b₂ ↦ by
        ext : 1
        simp
      map_smul' := fun r b ↦ by
        ext : 1
        simp
      leibniz' := fun b₁ b₂ ↦ by
        ext : 1
        dsimp
        apply LoopBorelAlg.ext_entries
        · simp
        · ext θ
          set x₁ := LoopBorelAlg.diag b₁.unop
          set y₁ := LoopBorelAlg.upper b₁.unop
          set x₂ := LoopBorelAlg.diag b₂.unop
          set y₂ := LoopBorelAlg.upper b₂.unop
          have h1 : HasDerivAt (fun s ↦ x₂ s * y₁ s)
              (deriv x₂ θ * y₁ θ + x₂ θ * deriv y₁ θ) θ :=
            (x₂.differentiable θ).hasDerivAt.mul (y₁.differentiable θ).hasDerivAt
          have h2 : HasDerivAt (fun s ↦ x₁ s * y₂ s)
              (deriv x₁ θ * y₂ θ + x₁ θ * deriv y₂ θ) θ :=
            (x₁.differentiable θ).hasDerivAt.mul (y₂.differentiable θ).hasDerivAt
          have h3 : HasDerivAt (fun s ↦ (2 : ℝ) * (x₂ s * y₁ s - x₁ s * y₂ s))
              ((2 : ℝ) * ((deriv x₂ θ * y₁ θ + x₂ θ * deriv y₁ θ) -
                (deriv x₁ θ * y₂ θ + x₁ θ * deriv y₂ θ))) θ :=
            (h1.sub h2).const_mul (2 : ℝ)
          have heq : (⇑((2 : ℝ) • (SmoothCircleVect.mulVect x₂ y₁ -
              SmoothCircleVect.mulVect x₁ y₂))) =
              fun s ↦ (2 : ℝ) * (x₂ s * y₁ s - x₁ s * y₂ s) :=
            funext fun s ↦ by simp
          simp only [vectFieldDerivLoop_diag, vectFieldDerivLoop_upper, LoopBorelAlg.lie_upper,
            LoopBorelAlg.upper_sub, SmoothCircleVect.mulVect_apply,
            SmoothCircleVect.derivVect_apply, SmoothCircleVect.sub_apply,
            SmoothCircleVect.smul_apply]
          rw [heq, h3.deriv]
          ring }
  map_add' ξ η := by
    ext b : 2
    simp
  map_smul' r ξ := by
    ext b : 2
    simp
  map_lie' {ξ η} := by
    ext b : 2
    apply LoopBorelAlg.ext_entries
    · simp [LieDerivation.lie_apply, mulVect_derivVect_lie]
    · simp [LieDerivation.lie_apply, mulVect_derivVect_lie]

@[simp]
theorem vectFieldDerivation_apply (ξ : SmoothCircleVect) (b : LoopBorelAlgOp) :
    vectFieldDerivation ξ b = ⟨vectFieldDerivLoop ξ b.unop⟩ :=
  rfl

/-- The semidirect product Lie algebra `\mathfrak{g} = \mathfrak{X}(S^1) \ltimes Lb`
(`3.0_Intro_The_gr_and_the_alg.tex`, Eqs. (3.6)–(3.7), line 91). -/
abbrev DiffBorelLieAlg : Type :=
  LoopBorelAlgOp ⋊⁅vectFieldDerivation⁆ SmoothCircleVect

@[simp]
theorem diffBorelLieAlg_bracket_right (u v : DiffBorelLieAlg) :
    (⁅u, v⁆).right = ⁅u.right, v.right⁆ := by
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk]

@[simp]
theorem diffBorelLieAlg_bracket_left_unop (u v : DiffBorelLieAlg) :
    (⁅u, v⁆).left.unop =
      ⁅v.left.unop, u.left.unop⁆ + vectFieldDerivLoop u.right v.left.unop -
        vectFieldDerivLoop v.right u.left.unop := by
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
  simp

/-- Verification that the Lie bracket on `DiffBorelLieAlg` matches Eq. (3.7)
(`3.0_Intro_The_gr_and_the_alg.tex`, line 91) verbatim: `[(f\partial, b), (g\partial, d)] =
  ([f\partial, g\partial], [d, b] + f d' - g b')`. -/
theorem diffBorelLieAlg_bracket_eq (u v : DiffBorelLieAlg) :
    (⁅u, v⁆).right = ⁅u.right, v.right⁆ ∧
      (⁅u, v⁆).left.unop =
        ⁅v.left.unop, u.left.unop⁆ + vectFieldDerivLoop u.right v.left.unop -
          vectFieldDerivLoop v.right u.left.unop :=
  ⟨diffBorelLieAlg_bracket_right u v, diffBorelLieAlg_bracket_left_unop u v⟩

/-- The canonical ideal `Lb \trianglelefteq \mathfrak{X}(S^1) \ltimes Lb`. -/
@[expose] noncomputable def loopBorelIdeal : LieIdeal ℝ DiffBorelLieAlg :=
  (LieAlgebra.SemiDirectSum.projr vectFieldDerivation).ker

@[simp]
theorem mem_loopBorelIdeal_iff (u : DiffBorelLieAlg) :
    u ∈ loopBorelIdeal ↔ u.right = 0 :=
  Iff.rfl

end Papers.arxiv_2509_16169
