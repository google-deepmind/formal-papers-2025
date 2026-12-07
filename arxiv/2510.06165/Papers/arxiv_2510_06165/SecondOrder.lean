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

public import Papers.arxiv_2510_06165.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second-Order Feature Attribution Theory

Analytical formulas, regularity preservation, linearity, symmetry, marginalization, second-order
completeness, and additive/linear model decompositions for second-order Integrated Gradients
operators `A_i A_j`.

## Main declarations

- `Papers.arxiv_2510_06165.contDiff_igAttribution`: Smoothness preservation: if `f` is `C^{n+1}`,
  then `igAttribution i xBase f` is `C^n`.
- `Papers.arxiv_2510_06165.secondOrderAttribution_mixed`: Analytical mixed second-order
  Integrated Gradients formula (`i ≠ j`, equation `(6)`).
- `Papers.arxiv_2510_06165.secondOrderAttribution_diag`: Analytical repeated/diagonal
  second-order Integrated Gradients formula (`i = j`, equation `(7)`).
- `Papers.arxiv_2510_06165.secondOrderAttribution_comm`: Symmetry `A_i A_j f x = A_j A_i f x`
  for `C^2` functions.
- `Papers.arxiv_2510_06165.secondOrderAttribution_marginalize_right` and
  `Papers.arxiv_2510_06165.secondOrderAttribution_marginalize_left`: Marginalization
  `∑ j, A_i A_j f x = A_i f x` (equation `(8)`).
- `Papers.arxiv_2510_06165.secondOrderAttribution_completeness`: Second-order completeness
  `∑ i, ∑ j, A_i A_j f x = f x - f xBase` (equation `(9)`).
- `Papers.arxiv_2510_06165.secondOrderAttribution_additive_diag` and
  `Papers.arxiv_2510_06165.secondOrderAttribution_additive_mixed`: Closed-form diagonal and
  vanishing off-diagonal second-order attributions on additive models (equations `(10)`–`(11)`).

## Source correspondence

Formalizes Section 3 (`sec:theory`, equations `(6)`–`(11)` and surrounding properties) of Kurt
Butler, Guanchao Feng, and Petar M. Djurić, *Higher-Order Feature Attribution: Bridging
Statistics, Explainable AI, and Topological Signal Processing* (`arXiv:2510.06165v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06165

open PaperLib.Curvilinear MeasureTheory intervalIntegral

/-- Coordinate partial derivatives lower `ContDiff` order by one: if `f` is `C^{n+1}`, then
`partialDeriv i f` is `C^n`. -/
theorem contDiff_partialDeriv {D : ℕ} {n : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin D) :
    ContDiff ℝ (n : ℕ) (partialDeriv i f) := by
  have hpd : partialDeriv i f = TauCeti.coordinateDeriv [i] f := funext (partialDeriv_def i f)
  rw [hpd]
  exact hf.coordinateDeriv_of_le [i] (by simp)

/-- Differentiation under the `0..1` interval integral for `C^1` parametric integrands. -/
theorem partialDeriv_intervalIntegral {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (j : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv j (fun y ↦ ∫ t in (0 : ℝ)..1, g y t) x =
      ∫ t in (0 : ℝ)..1, partialDeriv j (fun y ↦ g y t) x := by
  have heq : (fun y ↦ ∫ t in (0 : ℝ)..1, g y t) =
      fun y ↦ ∫ t in Set.Ioc (0 : ℝ) 1, g y t :=
    funext fun y ↦ intervalIntegral.integral_of_le zero_le_one
  rw [heq, intervalIntegral.integral_of_le zero_le_one, partialDeriv_eq_fderiv]
  have hfderiv : HasFDerivAt (fun y ↦ ∫ t in Set.Ioc (0 : ℝ) 1, g y t)
      (∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y ↦ g y t) x) x :=
    hasFDerivAt_integral_of_contDiffOn Filter.univ_mem isCompact_Icc measure_Ioc_lt_top.ne
      Set.Ioc_subset_Icc_self hg.contDiffOn
  rw [hfderiv.fderiv]
  have hint : IntegrableOn (fun t ↦ fderiv ℝ (fun y ↦ g y t) x) (Set.Ioc (0 : ℝ) 1) volume := by
    have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (fun y ↦ g y t) x) := by
      have hfd_eq : ∀ t : ℝ, fderiv ℝ (fun y ↦ g y t) x =
          (fderiv ℝ (Function.uncurry g) (x, t)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin D)) ℝ) := by
        intro t
        have hcomp : HasFDerivAt (fun y ↦ Function.uncurry g (y, t))
            ((fderiv ℝ (Function.uncurry g) (x, t)).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin D)) ℝ)) x :=
          ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp x
            (hasFDerivAt_id x |>.prodMk (hasFDerivAt_const t x))
        exact hcomp.fderiv
      simp_rw [hfd_eq]
      exact ((hg.fderiv_right (m := 0) le_rfl).continuous.comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hcont.intervalIntegrable 0 1)
  rw [ContinuousLinearMap.integral_apply hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [partialDeriv_eq_fderiv]

/-- Fubini swap for iterated `0..1` interval integrals of a jointly continuous integrand. -/
theorem intervalIntegral_swap_of_continuous {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, h s t =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, h s t := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (Function.uncurry h)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- Smoothness preservation for the first-order Integrated Gradients operator `A_i`: if `f` is
`C^{n+1}`, then `igAttribution i xBase f` is `C^n`. -/
theorem contDiff_igAttribution {D : ℕ} {n : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin D) (xBase : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ (n : ℕ) (igAttribution i xBase f) := by
  have hcomp : ContDiff ℝ (n : ℕ)
      (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦ partialDeriv i f (linePath p.1 xBase p.2)) :=
    (contDiff_partialDeriv hf i).comp
      ((contDiff_linePath_uncurry xBase).of_le (by exact_mod_cast le_top))
  have hint : ContDiff ℝ (n : ℕ)
      (fun y : EuclideanSpace ℝ (Fin D) ↦
        ∫ t in Set.Ioc (0 : ℝ) 1, partialDeriv i f (linePath y xBase t)) :=
    ContDiff.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self measure_Ioc_lt_top.ne hcomp
  have heq : igAttribution i xBase f = fun y ↦
      (y i - xBase i) * ∫ t in Set.Ioc (0 : ℝ) 1, partialDeriv i f (linePath y xBase t) := by
    ext y
    rw [igAttribution_def, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  have hcoord : ContDiff ℝ (n : ℕ) (fun y : EuclideanSpace ℝ (Fin D) ↦ y i - xBase i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) i).contDiff.of_le
      (by exact_mod_cast le_top)).sub contDiff_const
  exact hcoord.mul hint

/-- Smoothness preservation for arbitrary `L`-th order iterated attribution operators: if `f` is
`C^{n + α.length}`, then `iteratedAttribution α xBase f` is `C^n`. -/
theorem contDiff_iteratedAttribution {D : ℕ} {n : ℕ} (α : List (Fin D))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (n + α.length : ℕ) f)
    (xBase : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ (n : ℕ) (iteratedAttribution α xBase f) := by
  induction α generalizing n with
  | nil =>
    have heq : iteratedAttribution [] xBase f = f := funext (iteratedAttribution_nil xBase f)
    rw [heq]
    simpa using hf
  | cons i is ih =>
    have hf' : ContDiff ℝ ((n + 1) + is.length : ℕ) f := by
      have hlen : (n + 1) + is.length = n + (i :: is).length := by
        simp
        omega
      rwa [hlen]
    exact contDiff_igAttribution (ih hf') i xBase

private lemma partialDeriv_partialDeriv_comp_linePath {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin D)
    (xBase : EuclideanSpace ℝ (Fin D)) (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun y ↦ partialDeriv j f (linePath y xBase t)) x =
      t * partialDeriv j (partialDeriv i f) (linePath x xBase t) := by
  have hpdj : ContDiff ℝ 1 (partialDeriv j f) := contDiff_partialDeriv (n := 1) hf j
  have hline : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ linePath y xBase t)
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ t • y + (1 - t) • xBase)
        (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) x :=
      ((hasFDerivAt_id x).const_smul t).add_const ((1 - t) • xBase)
    have hfun : (fun y : EuclideanSpace ℝ (Fin D) ↦ linePath y xBase t) =
        fun y ↦ t • y + (1 - t) • xBase := rfl
    rwa [hfun]
  have hcomp : HasFDerivAt (fun y ↦ partialDeriv j f (linePath y xBase t))
      ((fderiv ℝ (partialDeriv j f) (linePath x xBase t)).comp
        (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))) x :=
    ((hpdj.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp x hline
  rw [partialDeriv_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul]
  rw [← partialDeriv_eq_fderiv, partialDeriv_comm hf.contDiffAt i j]

private lemma partialDeriv_igAttribution {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (igAttribution j xBase f) x =
      (if j = i then 1 else 0) * (∫ t in (0 : ℝ)..1, partialDeriv j f (linePath x xBase t)) +
        (x j - xBase j) *
          ∫ t in (0 : ℝ)..1, t * partialDeriv j (partialDeriv i f) (linePath x xBase t) := by
  have hpdj : ContDiff ℝ 1 (partialDeriv j f) := contDiff_partialDeriv (n := 1) hf j
  have hcomp_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦ partialDeriv j f (linePath p.1 xBase p.2)) :=
    hpdj.comp ((contDiff_linePath_uncurry xBase).of_le (by exact_mod_cast le_top))
  have hint_cd : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin D) ↦
        ∫ t in (0 : ℝ)..1, partialDeriv j f (linePath y xBase t)) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin D) ↦
        ∫ t in (0 : ℝ)..1, partialDeriv j f (linePath y xBase t)) =
        fun y ↦ ∫ t in Set.Ioc (0 : ℝ) 1, partialDeriv j f (linePath y xBase t) :=
      funext fun y ↦ intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact ContDiff.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self measure_Ioc_lt_top.ne
      hcomp_cd
  have hcoord_proj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) j).differentiableAt
  have hcoord_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y j - xBase j) x :=
    hcoord_proj.sub (differentiableAt_const _)
  have hcoord_pd : partialDeriv i (fun y : EuclideanSpace ℝ (Fin D) ↦ y j - xBase j) x =
      if j = i then 1 else 0 := by
    rw [partialDeriv_sub hcoord_proj (differentiableAt_const _) i, partialDeriv_coord,
      partialDeriv_const, sub_zero]
  have hfun : igAttribution j xBase f = fun y ↦
      (y j - xBase j) * ∫ t in (0 : ℝ)..1, partialDeriv j f (linePath y xBase t) := rfl
  rw [hfun, partialDeriv_mul hcoord_diff (hint_cd.differentiable one_ne_zero _) i, hcoord_pd,
    partialDeriv_intervalIntegral hcomp_cd i x]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact partialDeriv_partialDeriv_comp_linePath hf i j xBase t x

/-- **Mixed second-order attribution formula** (`eq:mixedattr`): for `i ≠ j` and any `C^2`
function `f`, the second-order attribution `A_i A_j f x` equals
`(x i - xBase i) * (x j - xBase j) * ∫ s in 0..1, ∫ t in 0..1, ∂_j ∂_i f(γ(x, s*t)) * (s*t)`. -/
theorem secondOrderAttribution_mixed {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) {i j : Fin D} (hij : i ≠ j)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase f x =
      (x i - xBase i) * (x j - xBase j) *
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          partialDeriv j (partialDeriv i f) (linePath x xBase (s * t)) * (s * t) := by
  have hji : j ≠ i := hij.symm
  rw [secondOrderAttribution_def, igAttribution_def]
  have hstep : ∀ s : ℝ,
      partialDeriv i (igAttribution j xBase f) (linePath x xBase s) =
        (x j - xBase j) * ∫ t in (0 : ℝ)..1,
          partialDeriv j (partialDeriv i f) (linePath x xBase (s * t)) * (s * t) := by
    intro s
    rw [partialDeriv_igAttribution hf i j xBase (linePath x xBase s)]
    simp only [hji, ↓reduceIte, zero_mul, zero_add, linePath_apply]
    have hdiff : s * x j + (1 - s) * xBase j - xBase j = s * (x j - xBase j) := by ring
    rw [hdiff, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [linePath_comp]
    ring
  simp only [hstep, intervalIntegral.integral_const_mul]
  ring

/-- **Repeated (diagonal) second-order attribution formula** (`eq:squaredattr`): for `i = j` and
any `C^2` function `f`, `A_i A_i f x` decomposes into a first-derivative term plus a weighted
second-derivative term along `γ(x, s*t)`. -/
theorem secondOrderAttribution_diag {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i i xBase f x =
      (x i - xBase i) *
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          partialDeriv i f (linePath x xBase (s * t))) +
      (x i - xBase i) ^ 2 *
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) * (s * t)) := by
  have hpd1 : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv (n := 1) hf i
  have hpd2 : ContDiff ℝ 0 (partialDeriv i (partialDeriv i f)) :=
    contDiff_partialDeriv (n := 0) hpd1 i
  have hcont1 : Continuous (fun p : ℝ × ℝ ↦ partialDeriv i f (linePath x xBase (p.1 * p.2))) :=
    hpd1.continuous.comp
      ((continuous_linePath_right x xBase).comp (continuous_fst.mul continuous_snd))
  have hcont2 : Continuous (fun p : ℝ × ℝ ↦
      partialDeriv i (partialDeriv i f) (linePath x xBase (p.1 * p.2)) * (p.1 * p.2)) :=
    (hpd2.continuous.comp ((continuous_linePath_right x xBase).comp
      (continuous_fst.mul continuous_snd))).mul (continuous_fst.mul continuous_snd)
  have hint1 : IntervalIntegrable
      (fun s ↦ ∫ t in (0 : ℝ)..1, partialDeriv i f (linePath x xBase (s * t))) volume 0 1 := by
    have hcomp1 : ContDiff ℝ 0
        (Function.uncurry fun s t : ℝ ↦ partialDeriv i f (linePath x xBase (s * t))) :=
      contDiff_zero.2 hcont1
    have hparam := ContDiff.parametric_integral (μ := volume) (s₀ := Set.Ioc (0 : ℝ) 1)
      isCompact_Icc Set.Ioc_subset_Icc_self measure_Ioc_lt_top.ne hcomp1
    have heq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, partialDeriv i f (linePath x xBase (s * t))) =
        fun s : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, partialDeriv i f (linePath x xBase (s * t)) :=
      funext fun s ↦ intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact hparam.continuous.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s ↦ (x i - xBase i) * ∫ t in (0 : ℝ)..1,
        partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) * (s * t)) volume 0 1 := by
    have hcomp2 : ContDiff ℝ 0
        (Function.uncurry fun s t : ℝ ↦
          partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) * (s * t)) :=
      contDiff_zero.2 hcont2
    have hparam := ContDiff.parametric_integral (μ := volume) (s₀ := Set.Ioc (0 : ℝ) 1)
      isCompact_Icc Set.Ioc_subset_Icc_self measure_Ioc_lt_top.ne hcomp2
    have heq : (fun s : ℝ ↦ (x i - xBase i) * ∫ t in (0 : ℝ)..1,
        partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) * (s * t)) =
        fun s : ℝ ↦ (x i - xBase i) * ∫ t in Set.Ioc (0 : ℝ) 1,
          partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) * (s * t) :=
      funext fun s ↦ by rw [intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    exact (continuous_const.mul hparam.continuous).intervalIntegrable 0 1
  rw [secondOrderAttribution_def, igAttribution_def]
  have hstep : ∀ s : ℝ,
      partialDeriv i (igAttribution i xBase f) (linePath x xBase s) =
        (∫ t in (0 : ℝ)..1, partialDeriv i f (linePath x xBase (s * t))) +
        (x i - xBase i) * ∫ t in (0 : ℝ)..1,
          partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) * (s * t) := by
    intro s
    rw [partialDeriv_igAttribution hf i i xBase (linePath x xBase s)]
    simp only [↓reduceIte, one_mul, linePath_apply, linePath_comp]
    have hdiff : s * x i + (1 - s) * xBase i - xBase i = s * (x i - xBase i) := by ring
    rw [hdiff]
    congr 1
    have hmul : s * (x i - xBase i) *
        ∫ t in (0 : ℝ)..1,
          t * partialDeriv i (partialDeriv i f) (linePath x xBase (s * t)) =
        (x i - xBase i) *
          ∫ t in (0 : ℝ)..1,
            s * (t * partialDeriv i (partialDeriv i f) (linePath x xBase (s * t))) := by
      rw [mul_comm s (x i - xBase i), mul_assoc, ← intervalIntegral.integral_const_mul]
    rw [hmul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  simp only [hstep, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul]
  ring

/-- Homogeneity of `secondOrderAttribution i j` under scalar multiplication. -/
theorem secondOrderAttribution_const_mul {D : ℕ} (i j : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase (fun y ↦ c * f y) x =
      c * secondOrderAttribution i j xBase f x := by
  have hinner : igAttribution j xBase (fun y ↦ c * f y) =
      fun y ↦ c * igAttribution j xBase f y :=
    funext fun y ↦ igAttribution_const_mul j xBase c f y
  rw [secondOrderAttribution_def, hinner, igAttribution_const_mul, secondOrderAttribution_def]

/-- Negation under `secondOrderAttribution i j`. -/
theorem secondOrderAttribution_neg {D : ℕ} (i j : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase (fun y ↦ -f y) x =
      -secondOrderAttribution i j xBase f x := by
  have hinner : igAttribution j xBase (fun y ↦ -f y) =
      fun y ↦ -igAttribution j xBase f y :=
    funext fun y ↦ igAttribution_neg j xBase f y
  rw [secondOrderAttribution_def, hinner, igAttribution_neg, secondOrderAttribution_def]

/-- Additivity of `secondOrderAttribution i j` on `C^2` functions. -/
theorem secondOrderAttribution_add {D : ℕ} (i j : Fin D) (xBase : EuclideanSpace ℝ (Fin D))
    {f g : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase (fun y ↦ f y + g y) x =
      secondOrderAttribution i j xBase f x + secondOrderAttribution i j xBase g x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hinner : igAttribution j xBase (fun y ↦ f y + g y) =
      fun y ↦ igAttribution j xBase f y + igAttribution j xBase g y :=
    funext fun y ↦ igAttribution_add j xBase hf1 hg1 y
  rw [secondOrderAttribution_def, hinner,
    igAttribution_add i xBase (contDiff_igAttribution hf j xBase)
      (contDiff_igAttribution hg j xBase) x,
    secondOrderAttribution_def, secondOrderAttribution_def]

/-- Finite-sum linearity of `secondOrderAttribution i j` on `C^2` functions. -/
theorem secondOrderAttribution_finset_sum {D : ℕ} {ι : Type*} (s : Finset ι) (i j : Fin D)
    (xBase : EuclideanSpace ℝ (Fin D)) {f : ι → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ 2 (f a)) (x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, secondOrderAttribution i j xBase (f a) x := by
  have hf1 : ∀ a ∈ s, ContDiff ℝ 1 (f a) := fun a ha ↦ (hf a ha).of_le (by norm_num)
  have hinner : igAttribution j xBase (fun y ↦ ∑ a ∈ s, f a y) =
      fun y ↦ ∑ a ∈ s, igAttribution j xBase (f a) y :=
    funext fun y ↦ igAttribution_finset_sum s j xBase hf1 y
  rw [secondOrderAttribution_def, hinner,
    igAttribution_finset_sum (f := fun a y ↦ igAttribution j xBase (f a) y) s i xBase
      (fun a ha ↦ contDiff_igAttribution (hf a ha) j xBase) x]
  rfl

/-- **Symmetry of second-order attributions**: for any `C^2` function `f`, the attribution
operators commute: `A_i A_j f x = A_j A_i f x`. -/
theorem secondOrderAttribution_comm {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase f x = secondOrderAttribution j i xBase f x := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [secondOrderAttribution_mixed hf hij xBase x,
      secondOrderAttribution_mixed hf hij.symm xBase x,
      mul_comm (x i - xBase i) (x j - xBase j)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    exact partialDeriv_comm hf.contDiffAt j i

/-- **Right marginalization**: summing second-order attributions `A_i A_j f x` over `j`
recovers the first-order attribution `A_i f x`. -/
theorem secondOrderAttribution_marginalize_right {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ j : Fin D, secondOrderAttribution i j xBase f x = igAttribution i xBase f x := by
  have hcomm : ∀ j : Fin D,
      secondOrderAttribution i j xBase f x = igAttribution j xBase (igAttribution i xBase f) x :=
    fun j ↦ secondOrderAttribution_comm hf i j xBase x
  simp_rw [hcomm]
  rw [igAttribution_completeness (contDiff_igAttribution hf i xBase) x xBase,
    igAttribution_at_base, sub_zero]

/-- **Left marginalization**: summing second-order attributions `A_i A_j f x` over `i`
recovers the first-order attribution `A_j f x`. -/
theorem secondOrderAttribution_marginalize_left {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (j : Fin D) (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin D, secondOrderAttribution i j xBase f x = igAttribution j xBase f x := by
  simp_rw [secondOrderAttribution_def]
  rw [igAttribution_completeness (contDiff_igAttribution hf j xBase) x xBase,
    igAttribution_at_base, sub_zero]

/-- **Second-order completeness**: summing `A_i A_j f x` over all pairs `(i, j)` equals
`f x - f xBase`. -/
theorem secondOrderAttribution_completeness {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (xBase x : EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin D, ∑ j : Fin D, secondOrderAttribution i j xBase f x = f x - f xBase := by
  simp_rw [secondOrderAttribution_marginalize_right hf _ xBase x]
  exact igAttribution_completeness (hf.of_le (by norm_num)) x xBase

private lemma igAttribution_coord_fn_of_ne {D : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {i k : Fin D} (hik : i ≠ k) (xBase x : EuclideanSpace ℝ (Fin D)) :
    igAttribution i xBase (fun y ↦ g (y k)) x = 0 := by
  have hpd : ∀ y : EuclideanSpace ℝ (Fin D), partialDeriv i (fun z ↦ g (z k)) y = 0 := by
    intro y
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ g (z k))
        ((deriv g (y k)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).toContinuousLinearMap) y :=
      ((hg.differentiable one_ne_zero (y k)).hasDerivAt).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).hasFDerivAt
    rw [partialDeriv_eq_fderiv, h1.fderiv]
    simp [hik.symm]
  simp only [igAttribution_def, hpd, intervalIntegral.integral_zero, mul_zero]

/-- **Additive model second-order mixed vanishing** (`eq:mixed_attr_zero_lin_model`): for an
additive model `f x = ∑ k, g k (x k)` with `C^2` components `g k`, all off-diagonal
second-order attributions `A_i A_j f x` (`i ≠ j`) vanish identically. -/
theorem secondOrderAttribution_additive_mixed {D : ℕ} {g : Fin D → ℝ → ℝ}
    (hg : ∀ k : Fin D, ContDiff ℝ 2 (g k)) {i j : Fin D} (hij : i ≠ j)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase (fun y ↦ ∑ k : Fin D, g k (y k)) x = 0 := by
  have hcomp : ∀ k : Fin D, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin D) ↦ g k (y k)) :=
    fun k ↦ (hg k).comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).contDiff.of_le
      (by exact_mod_cast le_top))
  rw [secondOrderAttribution_finset_sum Finset.univ i j xBase (fun k _ ↦ hcomp k) x]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have hinner : igAttribution j xBase (fun y ↦ g j (y j)) =
        fun y ↦ g j (y j) - g j (xBase j) := by
      ext y
      have hsum : igAttribution j xBase (fun z ↦ g j (z j)) y =
          ∑ m : Fin D, igAttribution m xBase (fun z ↦ g j (z j)) y := by
        symm
        refine Finset.sum_eq_single j ?_ (fun hm ↦ absurd (Finset.mem_univ j) hm)
        intro m _ hmj
        exact igAttribution_coord_fn_of_ne ((hg j).of_le (by norm_num)) hmj xBase y
      rw [hsum, igAttribution_completeness ((hcomp j).of_le (by norm_num)) y xBase]
    rw [secondOrderAttribution_def, hinner]
    have hsub : (fun y : EuclideanSpace ℝ (Fin D) ↦ g j (y j) - g j (xBase j)) =
        fun y ↦ g j (y j) + (-g j (xBase j)) := by
      ext y
      ring
    rw [hsub, igAttribution_add i xBase ((hcomp j).of_le (by norm_num)) contDiff_const x,
      igAttribution_coord_fn_of_ne ((hg j).of_le (by norm_num)) hij xBase x,
      igAttribution_const, add_zero]
  · have hinner : igAttribution j xBase (fun y ↦ g k (y k)) = 0 :=
      funext fun y ↦ igAttribution_coord_fn_of_ne ((hg k).of_le (by norm_num)) hjk xBase y
    rw [secondOrderAttribution_def, hinner, igAttribution_zero]

/-- **Additive model second-order diagonal attribution** (`eq:mixed_attr_zero_lin_model`): for
an additive model `f x = ∑ k, g k (x k)` with `C^2` components `g k`, the diagonal second-order
attribution `A_i A_i f x` equals `A_i f x = g i (x i) - g i (xBase i)`. -/
theorem secondOrderAttribution_additive_diag {D : ℕ} {g : Fin D → ℝ → ℝ}
    (hg : ∀ k : Fin D, ContDiff ℝ 2 (g k)) (i : Fin D)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i i xBase (fun y ↦ ∑ k : Fin D, g k (y k)) x =
      g i (x i) - g i (xBase i) := by
  have hcomp : ∀ k : Fin D, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin D) ↦ g k (y k)) :=
    fun k ↦ (hg k).comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) k).contDiff.of_le
      (by exact_mod_cast le_top))
  have hsum_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin D) ↦ ∑ k : Fin D, g k (y k)) :=
    ContDiff.sum fun k _ ↦ hcomp k
  have hmarg := secondOrderAttribution_marginalize_right hsum_cd i xBase x
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ secondOrderAttribution_additive_mixed hg hji.symm xBase x)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hmarg
  rw [hmarg, igAttribution_additive_model (fun k ↦ (hg k).of_le (by norm_num)) i xBase x]

/-- **Linear model second-order diagonal attribution**: for `f x = ∑ k, β k * x k`,
`A_i A_i f x = β i * (x i - xBase i)`. -/
theorem secondOrderAttribution_linear_diag {D : ℕ} (β : Fin D → ℝ) (i : Fin D)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i i xBase (fun y ↦ ∑ k : Fin D, β k * y k) x =
      β i * (x i - xBase i) := by
  rw [secondOrderAttribution_additive_diag (g := fun k t ↦ β k * t)
    (fun _ ↦ contDiff_const.mul contDiff_id) i xBase x]
  ring

/-- **Linear model second-order off-diagonal attribution**: for `f x = ∑ k, β k * x k`,
`A_i A_j f x = 0` whenever `i ≠ j`. -/
theorem secondOrderAttribution_linear_mixed {D : ℕ} (β : Fin D → ℝ) {i j : Fin D} (hij : i ≠ j)
    (xBase x : EuclideanSpace ℝ (Fin D)) :
    secondOrderAttribution i j xBase (fun y ↦ ∑ k : Fin D, β k * y k) x = 0 :=
  secondOrderAttribution_additive_mixed (g := fun k t ↦ β k * t)
    (fun _ ↦ contDiff_const.mul contDiff_id) hij xBase x

end Papers.arxiv_2510_06165
