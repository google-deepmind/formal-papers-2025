module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Butler, Guanchao Feng, Petar Djuric,
   "Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological
   Signal Processing", arXiv:2510.06165 (v2), https://arxiv.org/abs/2510.06165, DOI:
   https://doi.org/10.1109/ICASSP55912.2026.11461829. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated Gradients and Higher-Order Feature Attribution Operators

Core definitions and first-order properties for the operator-theoretic Integrated Gradients (IG)
framework on `EuclideanSpace ℝ (Fin D)`.

## Main declarations

- `Papers.arxiv_2510_06165.linePath`: Straight-line interpolation path
  `γ(x, t) = t • x + (1 - t) • xBase` from a baseline `xBase` to an input `x`.
- `Papers.arxiv_2510_06165.igAttribution`: First-order Integrated Gradients attribution
  operator `A_i f x = (x i - xBase i) * ∫ t in 0..1, ∂_i f (linePath x xBase t)`.
- `Papers.arxiv_2510_06165.secondOrderAttribution`: Second-order attribution `A_i (A_j f) x`.
- `Papers.arxiv_2510_06165.thirdOrderAttribution`: Third-order attribution
  `A_i (A_j (A_k f)) x`.
- `Papers.arxiv_2510_06165.iteratedAttribution`: General `L`-th order composition of
  attribution operators along a tuple of feature indices.
- `Papers.arxiv_2510_06165.igAttribution_completeness`: First-order completeness
  `f x - f xBase = ∑ i, igAttribution i xBase f x` for `C^1` functions.
- `Papers.arxiv_2510_06165.igAttribution_linear_model` and
  `Papers.arxiv_2510_06165.igAttribution_additive_model`: Exact closed-form first-order
  attributions on linear and additive models.

## Source correspondence

Formalizes Section 2 (`sec:background`, equations `(2)`–`(4)`), the operator composition
definitions in Section 3 (`sec:theory`, equation `(5)` and higher orders), and equation `(10)`
(first-order part) of Kurt Butler, Guanchao Feng, and Petar M. Djurić, *Higher-Order Feature
Attribution: Bridging Statistics, Explainable AI, and Topological Signal Processing*
(`arXiv:2510.06165v2`).
-/

public section

namespace Papers.arxiv_2510_06165

open PaperLib.Curvilinear MeasureTheory intervalIntegral

/-- Straight-line interpolation path `γ(x, t) = t • x + (1 - t) • xBase` from the baseline
`xBase` (at `t = 0`) to the input vector `x` (at `t = 1`). -/
@[expose] noncomputable def linePath {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  t • x + (1 - t) • xBase

/-- Definitional unfolding of `linePath`. -/
theorem linePath_def {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    linePath x xBase t = t • x + (1 - t) • xBase :=
  rfl

@[simp]
theorem linePath_apply {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) (i : Fin D) :
    linePath x xBase t i = t * x i + (1 - t) * xBase i := by
  simp [linePath]

@[simp]
theorem linePath_zero {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) :
    linePath x xBase 0 = xBase := by
  ext i
  simp

@[simp]
theorem linePath_one {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) :
    linePath x xBase 1 = x := by
  ext i
  simp

@[simp]
theorem linePath_self {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    linePath xBase xBase t = xBase := by
  ext i
  simp only [linePath_apply]
  ring

@[simp]
theorem linePath_comp {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (s t : ℝ) :
    linePath (linePath x xBase s) xBase t = linePath x xBase (s * t) := by
  ext i
  simp only [linePath_apply]
  ring

/-- Displacement from `xBase` along `linePath x xBase t` equals `t • (x - xBase)`. -/
theorem linePath_sub_base {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    linePath x xBase t - xBase = t • (x - xBase) := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, linePath_apply]
  ring

/-- Affine form `linePath x xBase t = xBase + t • (x - xBase)`. -/
theorem linePath_eq_base_add_smul {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    linePath x xBase t = xBase + t • (x - xBase) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, linePath_apply]
  ring

/-- Continuity of `t ↦ linePath x xBase t`. -/
theorem continuous_linePath_right {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) :
    Continuous (linePath x xBase) := by
  unfold linePath
  fun_prop

/-- Smoothness (`C^∞`) of `x ↦ linePath x xBase t` for fixed `t`. -/
theorem contDiff_linePath_left {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin D) ↦ linePath x xBase t) := by
  unfold linePath
  exact (contDiff_id.const_smul t).add contDiff_const

/-- Joint smoothness (`C^∞`) of `(x, t) ↦ linePath x xBase t`. -/
theorem contDiff_linePath_uncurry {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦ linePath p.1 xBase p.2) := by
  unfold linePath
  exact (contDiff_snd.smul contDiff_fst).add
    ((contDiff_const.sub contDiff_snd).smul contDiff_const)

/-- Time derivative of `t ↦ linePath x xBase t` equals `x - xBase`. -/
theorem hasDerivAt_linePath {D : ℕ} (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    HasDerivAt (linePath x xBase) (x - xBase) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ xBase + s • (x - xBase)) ((1 : ℝ) • (x - xBase)) t :=
    ((hasDerivAt_id t).smul_const (x - xBase)).const_add xBase
  rw [one_smul] at h1
  have hfun : linePath x xBase = fun s : ℝ ↦ xBase + s • (x - xBase) :=
    funext (linePath_eq_base_add_smul x xBase)
  rw [hfun]
  exact h1

/-- First-order Integrated Gradients (IG) attribution operator `A_i`: maps a scalar function
`f : EuclideanSpace ℝ (Fin D) → ℝ` and baseline `xBase` to the `i`-th feature attribution
function `x ↦ (x i - xBase i) * ∫ t in 0..1, partialDeriv i f (linePath x xBase t)`. -/
@[expose] noncomputable def igAttribution {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (x i - xBase i) * ∫ t in (0 : ℝ)..1, partialDeriv i f (linePath x xBase t)

/-- Definitional unfolding of `igAttribution`. -/
theorem igAttribution_def {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase f x =
      (x i - xBase i) * ∫ t in (0 : ℝ)..1, partialDeriv i f (linePath x xBase t) :=
  rfl

/-- Second-order attribution operator `A_i A_j`, defined by composing the first-order attribution
operators `A_i` and `A_j`. -/
@[expose] noncomputable def secondOrderAttribution {D : ℕ} (i j : Fin D)
    (xBase : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  igAttribution i xBase (igAttribution j xBase f) x

/-- Definitional unfolding of `secondOrderAttribution`. -/
theorem secondOrderAttribution_def {D : ℕ} (i j : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase f x = igAttribution i xBase (igAttribution j xBase f) x :=
  rfl

/-- Third-order attribution operator `A_i A_j A_k`, defined by three-fold composition of the
first-order attribution operators. -/
@[expose] noncomputable def thirdOrderAttribution {D : ℕ} (i j k : Fin D)
    (xBase : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  igAttribution i xBase (igAttribution j xBase (igAttribution k xBase f)) x

/-- Definitional unfolding of `thirdOrderAttribution`. -/
theorem thirdOrderAttribution_def {D : ℕ} (i j k : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    thirdOrderAttribution i j k xBase f x =
      igAttribution i xBase (igAttribution j xBase (igAttribution k xBase f)) x :=
  rfl

/-- General `L`-th order attribution operator `A_{i_1} ∘ ⋯ ∘ A_{i_L}` indexed by a list of
feature indices `α : List (Fin D)`. -/
@[expose] noncomputable def iteratedAttribution {D : ℕ} :
    List (Fin D) → EuclideanSpace ℝ (Fin D) → (EuclideanSpace ℝ (Fin D) → ℝ) →
      EuclideanSpace ℝ (Fin D) → ℝ
  | [], _, f, x => f x
  | i :: is, xBase, f, x => igAttribution i xBase (iteratedAttribution is xBase f) x

@[simp]
theorem iteratedAttribution_nil {D : ℕ} (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution [] xBase f x = f x :=
  rfl

@[simp]
theorem iteratedAttribution_cons {D : ℕ} (i : Fin D) (is : List (Fin D))
    (xBase : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution (i :: is) xBase f x =
      igAttribution i xBase (iteratedAttribution is xBase f) x :=
  rfl

/-- A length-1 `iteratedAttribution` coincides with `igAttribution`. -/
theorem iteratedAttribution_singleton {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution [i] xBase f x = igAttribution i xBase f x :=
  rfl

/-- A length-2 `iteratedAttribution` coincides with `secondOrderAttribution`. -/
theorem iteratedAttribution_pair {D : ℕ} (i j : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution [i, j] xBase f x = secondOrderAttribution i j xBase f x :=
  rfl

/-- A length-3 `iteratedAttribution` coincides with `thirdOrderAttribution`. -/
theorem iteratedAttribution_triple {D : ℕ} (i j k : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedAttribution [i, j, k] xBase f x = thirdOrderAttribution i j k xBase f x :=
  rfl

/-- Composition of `iteratedAttribution` along list concatenation `α ++ β`. -/
theorem iteratedAttribution_append {D : ℕ} (α β : List (Fin D))
    (xBase : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    iteratedAttribution (α ++ β) xBase f =
      iteratedAttribution α xBase (iteratedAttribution β xBase f) := by
  induction α with
  | nil => rfl
  | cons i is ih =>
    ext x
    simp [ih]

@[simp]
theorem igAttribution_at_base {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    igAttribution i xBase f xBase = 0 := by
  simp [igAttribution]

@[simp]
theorem igAttribution_zero {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase 0 x = 0 := by
  simp [igAttribution]

@[simp]
theorem igAttribution_const {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun _ ↦ c) x = 0 := by
  simp [igAttribution]

/-- Homogeneity of the first-order attribution operator `A_i` under scalar multiplication. -/
theorem igAttribution_const_mul {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D)) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ c * f y) x = c * igAttribution i xBase f x := by
  simp only [igAttribution_def, partialDeriv_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Negation under the first-order attribution operator `A_i`. -/
theorem igAttribution_neg {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ -f y) x = -igAttribution i xBase f x := by
  simp only [igAttribution_def, partialDeriv_neg, intervalIntegral.integral_neg]
  ring

private lemma continuous_partialDeriv_of_contDiff_one {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin D) :
    Continuous (partialDeriv i f) := by
  have hpd : partialDeriv i f = TauCeti.coordinateDeriv [i] f := funext (partialDeriv_def i f)
  rw [hpd]
  exact (hf.coordinateDeriv_of_le (m := 0) [i] (by norm_num)).continuous

/-- Additivity of the first-order attribution operator `A_i` on `C^1` functions. -/
theorem igAttribution_add {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    {f g : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ f y + g y) x =
      igAttribution i xBase f x + igAttribution i xBase g x := by
  have hfi : IntervalIntegrable (fun t ↦ partialDeriv i f (linePath x xBase t)) volume 0 1 :=
    ((continuous_partialDeriv_of_contDiff_one hf i).comp
      (continuous_linePath_right x xBase)).intervalIntegrable 0 1
  have hgi : IntervalIntegrable (fun t ↦ partialDeriv i g (linePath x xBase t)) volume 0 1 :=
    ((continuous_partialDeriv_of_contDiff_one hg i).comp
      (continuous_linePath_right x xBase)).intervalIntegrable 0 1
  have hpt : ∀ t : ℝ,
      partialDeriv i (fun y ↦ f y + g y) (linePath x xBase t) =
        partialDeriv i f (linePath x xBase t) + partialDeriv i g (linePath x xBase t) :=
    fun t ↦ partialDeriv_add (hf.differentiable one_ne_zero _)
      (hg.differentiable one_ne_zero _) i
  simp only [igAttribution_def, hpt, intervalIntegral.integral_add hfi hgi]
  ring

/-- Subtraction under the first-order attribution operator `A_i` on `C^1` functions. -/
theorem igAttribution_sub {D : ℕ} (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    {f g : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ f y - g y) x =
      igAttribution i xBase f x - igAttribution i xBase g x := by
  have hsub : (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) := by
    ext y
    ring
  rw [hsub, igAttribution_add i xBase hf hg.neg x, igAttribution_neg]
  ring

/-- Finite-sum linearity of the first-order attribution operator `A_i`. -/
theorem igAttribution_finset_sum {D : ℕ} {ι : Type*} (s : Finset ι) (i : Fin D)
    (xBase : EuclideanSpace ℝ (Fin D)) {f : ι → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ 1 (f a)) (x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, igAttribution i xBase (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiff ℝ 1 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ 1 (fun y ↦ ∑ b ∈ s, f b y) :=
      ContDiff.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hstep : (fun y ↦ ∑ b ∈ insert a s, f b y) = fun y ↦ f a y + ∑ b ∈ s, f b y := by
      ext y
      exact Finset.sum_insert ha
    rw [hstep, igAttribution_add i xBase hfa hfs x, Finset.sum_insert ha, ih]
    intro b hb
    exact hf b (Finset.mem_insert_of_mem hb)

/-- Chain rule along the interpolation path `t ↦ f (linePath x xBase t)`: its derivative is
`∑ i, (x i - xBase i) * partialDeriv i f (linePath x xBase t)`. -/
theorem hasDerivAt_comp_linePath {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 1 f) (x xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    HasDerivAt (fun s ↦ f (linePath x xBase s))
      (∑ i : Fin D, (x i - xBase i) * partialDeriv i f (linePath x xBase t)) t := by
  have h1 : HasDerivAt (fun s ↦ f (linePath x xBase s))
      ((fderiv ℝ f (linePath x xBase t)) (x - xBase)) t :=
    HasFDerivAt.comp_hasDerivAt t ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
      (hasDerivAt_linePath x xBase t)
  convert h1 using 1
  rw [ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ f (linePath x xBase t)) (x - xBase)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, smul_eq_mul, partialDeriv_eq_fderiv]

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hint : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have heq : (∑ j ∈ s, f j) = fun t ↦ ∑ j ∈ s, f j t :=
      funext fun t ↦ Finset.sum_apply t s f
    have hs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      rw [← heq]
      exact IntervalIntegrable.sum s fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hint i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)]

/-- **First-order Completeness** (`eq:completeness`): for any `C^1` function `f`, the sum of all
first-order Integrated Gradients attributions equals `f x - f xBase`. -/
theorem igAttribution_completeness {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 1 f) (x xBase : EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin D, igAttribution i xBase f x = f x - f xBase := by
  let g : Fin D → ℝ → ℝ := fun i t ↦ (x i - xBase i) * partialDeriv i f (linePath x xBase t)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin D)), IntervalIntegrable (g i) volume 0 1 := by
    intro i _
    exact (continuous_const.mul ((continuous_partialDeriv_of_contDiff_one hf i).comp
      (continuous_linePath_right x xBase))).intervalIntegrable 0 1
  have heq : (∑ i : Fin D, g i) = fun t ↦ ∑ i : Fin D, g i t :=
    funext fun t ↦ Finset.sum_apply t Finset.univ g
  have hsum_int : IntervalIntegrable (fun t ↦ ∑ i : Fin D, g i t) volume 0 1 := by
    rw [← heq]
    exact IntervalIntegrable.sum Finset.univ hint
  calc
    ∑ i : Fin D, igAttribution i xBase f x
      = ∑ i : Fin D, ∫ t in (0 : ℝ)..1, g i t := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [igAttribution_def, ← intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..1, ∑ i : Fin D, g i t := by
        symm
        exact intervalIntegral_finset_sum_aux Finset.univ hint
    _ = f (linePath x xBase 1) - f (linePath x xBase 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_comp_linePath hf x xBase t) hsum_int
    _ = f x - f xBase := by
        simp

/-- **Linear model attribution** (`eq:linear_feature_attr`): for a linear model
`f x = ∑ k, β k * x k`, the `i`-th attribution equals `β i * (x i - xBase i)`. -/
theorem igAttribution_linear_model {D : ℕ} (β : Fin D → ℝ) (i : Fin D)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ ∑ k : Fin D, β k * y k) x = β i * (x i - xBase i) := by
  have hpd : ∀ y : EuclideanSpace ℝ (Fin D),
      partialDeriv i (fun z ↦ ∑ k : Fin D, β k * z k) y = β i := by
    intro y
    rw [partialDeriv_finset_sum (f := fun k (z : EuclideanSpace ℝ (Fin D)) ↦ β k * z k) Finset.univ
      (fun k _ ↦ (differentiableAt_const (β k)).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).differentiableAt)]
    simp only [partialDeriv_const_mul, partialDeriv_coord, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [igAttribution_def, hpd, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- **First-order additive model attribution** (`eq:mixed_attr_zero_lin_model`, first equality):
for an additive model `f x = ∑ k, g k (x k)` with `C^1` components `g k`, the `i`-th attribution
equals `g i (x i) - g i (xBase i)`. -/
theorem igAttribution_additive_model {D : ℕ} {g : Fin D → ℝ → ℝ}
    (hg : ∀ k : Fin D, ContDiff ℝ 1 (g k)) (i : Fin D)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ ∑ k : Fin D, g k (y k)) x = g i (x i) - g i (xBase i) := by
  have hcomp : ∀ k : Fin D, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin D) ↦ g k (y k)) :=
    fun k ↦ (hg k).comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).contDiff)
  rw [igAttribution_finset_sum Finset.univ i xBase (fun k _ ↦ hcomp k) x]
  have hoff : ∀ k ∈ (Finset.univ : Finset (Fin D)), k ≠ i →
      igAttribution i xBase (fun y ↦ g k (y k)) x = 0 := by
    intro k _ hki
    have hpd : ∀ y : EuclideanSpace ℝ (Fin D),
        partialDeriv i (fun z ↦ g k (z k)) y = 0 := by
      intro y
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ g k (z k))
          ((deriv (g k) (y k)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).toContinuousLinearMap) y :=
        ((hg k).differentiable one_ne_zero (y k)).hasDerivAt.comp_hasFDerivAt y
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).hasFDerivAt
      rw [partialDeriv_eq_fderiv, h1.fderiv]
      simp [hki]
    simp only [igAttribution_def, hpd, intervalIntegral.integral_zero, mul_zero]
  rw [Finset.sum_eq_single i hoff (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have h1d : igAttribution i xBase (fun y ↦ g i (y i)) x =
      ∑ j : Fin D, igAttribution j xBase (fun y ↦ g i (y i)) x := by
    symm
    refine Finset.sum_eq_single i ?_ (fun hi ↦ absurd (Finset.mem_univ i) hi)
    intro j _ hji
    have hpd : ∀ y : EuclideanSpace ℝ (Fin D),
        partialDeriv j (fun z ↦ g i (z i)) y = 0 := by
      intro y
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ g i (z i))
          ((deriv (g i) (y i)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) i).toContinuousLinearMap) y :=
        ((hg i).differentiable one_ne_zero (y i)).hasDerivAt.comp_hasFDerivAt y
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) i).hasFDerivAt
      rw [partialDeriv_eq_fderiv, h1.fderiv]
      simp [hji.symm]
    simp only [igAttribution_def, hpd, intervalIntegral.integral_zero, mul_zero]
  rw [h1d, igAttribution_completeness (hcomp i) x xBase]

end Papers.arxiv_2510_06165
