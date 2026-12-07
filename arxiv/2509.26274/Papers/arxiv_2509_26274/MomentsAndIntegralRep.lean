module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Shape Moment Integrals, Reflection Symmetry, Cuboids, and Centered Balls

Formalization under standard Lean axioms of the domain and shape moment integrals, sup-norm
diameter bounds, reflection parity properties, explicit axis-aligned cuboid and centered Euclidean
ball moment formulas, and the centrally symmetric parallelogram counterexample from
Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and Filipp N. Rybakov,
*Zeta expansion for long-range interactions under periodic boundary conditions with applications to
micromagnetics* (`arXiv:2509.26274v3`).

## Main declarations

- **Domain and shape moment integrals**:
  - `Papers.«arxiv-2509.26274».domainMoment`, `Papers.«arxiv-2509.26274».shapeMomentIntegral`,
    `Papers.«arxiv-2509.26274».diamInf`: single-domain monomial moments $M_{\bm \beta}(\Omega)$,
    double difference moments $\mathcal{I}_{\bm \alpha}(\Omega)$, and $\ell^\infty$ diameter
    $\mathrm{diam}_\infty(\Omega)$.
  - `Papers.«arxiv-2509.26274».shapeMomentIntegral_eq_iterated`,
    `Papers.«arxiv-2509.26274».abs_shapeMomentIntegral_le`: Fubini iterated-integral form and
    compact-domain bound
    $|\mathcal{I}_{\bm \alpha}(\Omega)| \le \mathrm{diam}_\infty(\Omega)^{|\bm \alpha|}
    \mathrm{Vol}(\Omega)^2$.
- **Parity, coordinatewise reflection symmetry, and central-symmetry counterexample**:
  - `Papers.«arxiv-2509.26274».shapeMomentIntegral_eq_zero_of_odd_sum`:
    $\mathcal{I}_{\bm \alpha}(\Omega) = 0$ for arbitrary $\Omega$ whenever $|\bm \alpha|$ is odd.
  - `Papers.«arxiv-2509.26274».IsCoordReflectSymm`,
    `Papers.«arxiv-2509.26274».domainMoment_eq_zero_of_odd_coord`,
    `Papers.«arxiv-2509.26274».shapeMomentIntegral_eq_zero_of_odd_coord`: coordinatewise reflection
    symmetry and vanishing of moments with any odd exponent component.
  - `Papers.«arxiv-2509.26274».tiltedParallelogram`,
    `Papers.«arxiv-2509.26274».shapeMomentIntegral_tiltedParallelogram`: compact, convex,
    interior-nonempty, centrally symmetric parallelogram ($\Omega = -\Omega$) in $\mathbb{R}^2$
    with $\mathcal{I}_{(1,1)}(\Omega) = 32 / 3000000 \ne 0$.
- **Axis-aligned cuboid and centered ball moment formulas**:
  - `Papers.«arxiv-2509.26274».openCuboid`, `Papers.«arxiv-2509.26274».closedCuboid`,
    `Papers.«arxiv-2509.26274».shapeMomentIntegral_openCuboid_eq_closedCuboid`,
    `Papers.«arxiv-2509.26274».shapeMomentIntegral_two_smul_closedCuboid`,
    `Papers.«arxiv-2509.26274».shapeMomentIntegral_two_smul_closedCuboid_div_factorial`.
  - `Papers.«arxiv-2509.26274».shapeMomentIntegral_eq_sum_domainMoment`,
    `Papers.«arxiv-2509.26274».domainMoment_two_smul_closedBall`: multinomial expansion of
    $\mathcal{I}_{\bm \alpha}(\Omega)$ into single-domain moments and Gamma-function evaluation on
    centered $d$-dimensional Euclidean balls.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`):
- `thm:sem` (lines 254–300): `Papers.«arxiv-2509.26274».shapeMomentIntegral`,
  `Papers.«arxiv-2509.26274».shapeMomentIntegral_eq_zero_of_odd_coord`,
  `Papers.«arxiv-2509.26274».shapeMomentIntegral_two_smul_closedCuboid`,
  `Papers.«arxiv-2509.26274».shapeMomentIntegral_two_smul_closedCuboid_div_factorial`.
- Example 2.4 (lines 304–316): `Papers.«arxiv-2509.26274».domainMoment`,
  `Papers.«arxiv-2509.26274».shapeMomentIntegral_eq_sum_domainMoment`,
  `Papers.«arxiv-2509.26274».domainMoment_closedBall_eq_zero_of_odd_coord`,
  `Papers.«arxiv-2509.26274».domainMoment_two_smul_closedBall`.
- `cor:error` (Eq. 370): `Papers.«arxiv-2509.26274».abs_shapeMomentIntegral_le`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2509_26274

/-! ### 1. Domain Moments, Shape Moment Integrals, and Diameter Bound -/

/-- The single-domain monomial moment $M_{\bm \beta}(\Omega) = \int_\Omega \bm r^{\bm \beta}\,
\mathrm{d}\bm r$ of a subset $\Omega \subseteq \mathbb{R}^d$. -/
def domainMoment {d : ℕ} (β : Fin d → ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ r in Ω, ∏ i, (r.ofLp i) ^ (β i)

/-- Defining formula for `Papers.«arxiv-2509.26274».domainMoment`. -/
theorem domainMoment_def {d : ℕ} (β : Fin d → ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    domainMoment β Ω = ∫ r in Ω, ∏ i, (r.ofLp i) ^ (β i) := (rfl)

@[simp, grind =]
theorem domainMoment_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    domainMoment 0 Ω = volume.real Ω := by simp [domainMoment_def]

/-- The double difference moment integral
$\mathcal{I}_{\bm \alpha}(\Omega) = \iint_{\Omega \times \Omega} (\bm r - \bm r')^{\bm \alpha}\,
\mathrm{d}\bm r\,\mathrm{d}\bm r'$ of a subset $\Omega \subseteq \mathbb{R}^d$. -/
def shapeMomentIntegral {d : ℕ} (α : Fin d → ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ p in Ω ×ˢ Ω, ∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i)

/-- Defining formula for `Papers.«arxiv-2509.26274».shapeMomentIntegral`. -/
theorem shapeMomentIntegral_def {d : ℕ} (α : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    shapeMomentIntegral α Ω = ∫ p in Ω ×ˢ Ω, ∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i) := (rfl)

private lemma volume_real_prod_self {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    (s : Set α) : volume.real (s ×ˢ s) = (volume.real s) ^ 2 := by
  rw [Measure.real, Measure.real, Measure.volume_eq_prod α α, Measure.prod_prod,
    ENNReal.toReal_mul, sq]

@[simp, grind =]
theorem shapeMomentIntegral_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    shapeMomentIntegral 0 Ω = (volume.real Ω) ^ 2 := by
  simp [shapeMomentIntegral_def, volume_real_prod_self]

/-- Fubini iterated-integral representation of `Papers.«arxiv-2509.26274».shapeMomentIntegral` under
integrability on $\Omega \times \Omega$. -/
theorem shapeMomentIntegral_eq_iterated_of_integrableOn {d : ℕ} (α : Fin d → ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hInt : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i)) (Ω ×ˢ Ω)) :
    shapeMomentIntegral α Ω =
      ∫ r in Ω, ∫ r' in Ω, ∏ i, (r.ofLp i - r'.ofLp i) ^ (α i) := by
  rw [shapeMomentIntegral_def, Measure.volume_eq_prod]
  rw [IntegrableOn, Measure.volume_eq_prod] at hInt
  exact setIntegral_prod _ hInt

/-- Fubini iterated-integral representation of `Papers.«arxiv-2509.26274».shapeMomentIntegral` on
any compact domain $\Omega \subseteq \mathbb{R}^d$. -/
theorem shapeMomentIntegral_eq_iterated {d : ℕ} (α : Fin d → ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) :
    shapeMomentIntegral α Ω =
      ∫ r in Ω, ∫ r' in Ω, ∏ i, (r.ofLp i - r'.ofLp i) ^ (α i) :=
  shapeMomentIntegral_eq_iterated_of_integrableOn α
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i)).continuousOn.integrableOn_compact (hΩ.prod hΩ))

/-- The $\ell^\infty$ (supremum-norm) diameter $\mathrm{diam}_\infty(\Omega)$ of a subset
$\Omega \subseteq \mathbb{R}^d$, computed via `WithLp.ofLp` into `Fin d → ℝ`. -/
def diamInf {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam (WithLp.ofLp '' Ω)

/-- Defining formula for `Papers.«arxiv-2509.26274».diamInf`. -/
theorem diamInf_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    diamInf Ω = Metric.diam (WithLp.ofLp '' Ω) := (rfl)

/-- On any compact domain $\Omega \subseteq \mathbb{R}^d$, the double difference moment satisfies
$|\mathcal{I}_{\bm \alpha}(\Omega)| \le \mathrm{diam}_\infty(\Omega)^{|\bm \alpha|}
\mathrm{Vol}(\Omega)^2$. -/
theorem abs_shapeMomentIntegral_le {d : ℕ} (α : Fin d → ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) :
    |shapeMomentIntegral α Ω| ≤ (diamInf Ω) ^ (∑ i, α i) * (volume.real Ω) ^ 2 := by
  have hBdd := (hΩ.image (PiLp.continuous_ofLp 2 _)).isBounded
  have hBound : ∀ p ∈ Ω ×ˢ Ω,
      ‖∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i)‖ ≤ (diamInf Ω) ^ (∑ i, α i) := by
    rintro ⟨r, r'⟩ ⟨hr, hr'⟩
    rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    have hcoord : |r.ofLp i - r'.ofLp i| ≤ dist r.ofLp r'.ofLp := by
      simpa [Real.dist_eq] using dist_le_pi_dist r.ofLp r'.ofLp i
    exact hcoord.trans (Metric.dist_le_diam_of_mem hBdd (mem_image_of_mem _ hr)
      (mem_image_of_mem _ hr'))
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Ω ×ˢ Ω) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hΩ.measure_lt_top hΩ.measure_lt_top
  simpa [shapeMomentIntegral_def, Real.norm_eq_abs, volume_real_prod_self] using
    norm_setIntegral_le_of_norm_le_const hfin hBound

/-! ### 2. Parity, Coordinatewise Reflection Symmetry, and Tilted Parallelogram Counterexample -/

/-- For every subset $\Omega \subseteq \mathbb{R}^d$, if $|\bm \alpha| = \sum_i \alpha_i$ is odd,
then $\mathcal{I}_{\bm \alpha}(\Omega) = 0$ by antisymmetry under swapping $(\bm r, \bm r')$. -/
theorem shapeMomentIntegral_eq_zero_of_odd_sum {d : ℕ} {α : Fin d → ℕ}
    (hα : Odd (∑ i, α i)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    shapeMomentIntegral α Ω = 0 := by
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i)
  have hswap_pt : ∀ p, f p.swap = -f p := fun p ↦ by
    have hfactor : ∀ i : Fin d,
        (p.2.ofLp i - p.1.ofLp i) ^ (α i) =
          (-1 : ℝ) ^ (α i) * (p.1.ofLp i - p.2.ofLp i) ^ (α i) := fun i ↦ by
      rw [← mul_pow]; congr 1; ring
    simp_rw [f, Prod.fst_swap, Prod.snd_swap, hfactor, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hα.neg_one_pow, neg_one_mul]
  have hswap := setIntegral_prod_swap Ω Ω f (μ := volume) (ν := volume)
  rw [← Measure.volume_eq_prod] at hswap
  simp_rw [hswap_pt, integral_neg] at hswap
  change -shapeMomentIntegral α Ω = shapeMomentIntegral α Ω at hswap
  linarith

/-- Coordinatewise reflection symmetry of $\Omega \subseteq \mathbb{R}^d$: reflecting any single
coordinate $r_i \mapsto -r_i$ maps $\Omega$ into itself. -/
def IsCoordReflectSymm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (i : Fin d) (r : EuclideanSpace ℝ (Fin d)),
    r ∈ Ω → WithLp.toLp 2 (Function.update r.ofLp i (-r.ofLp i)) ∈ Ω

@[grind =]
theorem isCoordReflectSymm_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsCoordReflectSymm Ω ↔
      ∀ (i : Fin d) (r : EuclideanSpace ℝ (Fin d)),
        r ∈ Ω → WithLp.toLp 2 (Function.update r.ofLp i (-r.ofLp i)) ∈ Ω := Iff.rfl

private def coordReflectLIE {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun r := WithLp.toLp 2 (Function.update r.ofLp i (-r.ofLp i))
  invFun r := WithLp.toLp 2 (Function.update r.ofLp i (-r.ofLp i))
  map_add' x y := by
    ext j; by_cases hj : j = i
    · subst hj; simp [add_comm]
    · simp [hj]
  map_smul' c x := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  left_inv r := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  right_inv r := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  norm_map' r := by
    simp only [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private lemma preimage_coordReflectLIE {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCoordReflectSymm Ω) (i : Fin d) : coordReflectLIE i ⁻¹' Ω = Ω := by
  ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ hΩ i r hr⟩
  have h1 := hΩ i (coordReflectLIE i r) hr
  have hinv : coordReflectLIE i (coordReflectLIE i r) = r := (coordReflectLIE i).left_inv r
  change coordReflectLIE i (coordReflectLIE i r) ∈ Ω at h1
  rwa [hinv] at h1

/-- If $\Omega \subseteq \mathbb{R}^d$ is symmetric under coordinatewise reflections and some
exponent $\beta_i$ is odd, then $M_{\bm \beta}(\Omega) = 0$. -/
theorem domainMoment_eq_zero_of_odd_coord {d : ℕ} {β : Fin d → ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCoordReflectSymm Ω)
    (hβ : ∃ i, Odd (β i)) : domainMoment β Ω = 0 := by
  rcases hβ with ⟨i, hi⟩
  let e := coordReflectLIE i
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ ∏ j, (r.ofLp j) ^ (β j)
  have heq := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding g Ω
  rw [preimage_coordReflectLIE hΩ i] at heq
  have hpt : ∀ r, g (e r) = -g r := fun r ↦ by
    classical
    change (∏ j, (Function.update r.ofLp i (-r.ofLp i) j) ^ (β j)) = -∏ j, (r.ofLp j) ^ (β j)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      hi.neg_pow, neg_mul]
  simp_rw [hpt, integral_neg] at heq
  change -domainMoment β Ω = domainMoment β Ω at heq
  linarith

/-- If $\Omega \subseteq \mathbb{R}^d$ is symmetric under coordinatewise reflections and some
exponent $\alpha_i$ is odd, then $\mathcal{I}_{\bm \alpha}(\Omega) = 0$. -/
theorem shapeMomentIntegral_eq_zero_of_odd_coord {d : ℕ} {α : Fin d → ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCoordReflectSymm Ω)
    (hα : ∃ i, Odd (α i)) : shapeMomentIntegral α Ω = 0 := by
  rcases hα with ⟨i, hi⟩
  let e := (coordReflectLIE i).toHomeomorph.toMeasurableEquiv
  let E := e.prodCongr e
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ∏ j, (p.1.ofLp j - p.2.ofLp j) ^ (α j)
  have hmp : MeasurePreserving E volume volume :=
    (coordReflectLIE i).measurePreserving.prod (coordReflectLIE i).measurePreserving
  have hpre : E ⁻¹' (Ω ×ˢ Ω) = Ω ×ˢ Ω := by
    ext ⟨r, r'⟩
    change coordReflectLIE i r ∈ Ω ∧ coordReflectLIE i r' ∈ Ω ↔ r ∈ Ω ∧ r' ∈ Ω
    rw [← mem_preimage, ← mem_preimage, preimage_coordReflectLIE hΩ i]
  have heq := hmp.setIntegral_preimage_emb E.measurableEmbedding g (Ω ×ˢ Ω)
  rw [hpre] at heq
  have hpt : ∀ p, g (E p) = -g p := by
    rintro ⟨r, r'⟩; classical
    change (∏ j, (Function.update r.ofLp i (-r.ofLp i) j -
        Function.update r'.ofLp i (-r'.ofLp i) j) ^ (α j)) = -∏ j, (r.ofLp j - r'.ofLp j) ^ (α j)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self,
      Finset.prod_congr rfl fun j hj ↦ by
        have hne := Finset.ne_of_mem_erase hj
        rw [Function.update_of_ne hne, Function.update_of_ne hne],
      show (-r.ofLp i - -r'.ofLp i) ^ (α i) = -(r.ofLp i - r'.ofLp i) ^ (α i) by
        rw [show -r.ofLp i - -r'.ofLp i = -(r.ofLp i - r'.ofLp i) by ring, hi.neg_pow],
      neg_mul]
  simp_rw [hpt, integral_neg] at heq
  change -shapeMomentIntegral α Ω = shapeMomentIntegral α Ω at heq
  linarith

/-- The sheared compact, convex, centrally symmetric parallelogram in $\mathbb{R}^2$,
$\{(u_0, u_0 + u_1) : u_0, u_1 \in [-1/10, 1/10]\}$. -/
def tiltedParallelogram : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun u : Fin 2 → ℝ ↦ WithLp.toLp 2 ![u 0, u 0 + u 1]) ''
    Set.pi Set.univ (fun _ ↦ Set.Icc (-1 / 10 : ℝ) (1 / 10))

/-- Defining formula for `Papers.«arxiv-2509.26274».tiltedParallelogram`. -/
theorem tiltedParallelogram_def :
    tiltedParallelogram =
      (fun u : Fin 2 → ℝ ↦ WithLp.toLp 2 ![u 0, u 0 + u 1]) ''
        Set.pi Set.univ (fun _ ↦ Set.Icc (-1 / 10 : ℝ) (1 / 10)) := (rfl)

private def shearCLE : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, u 0 + u 1]
      invFun := fun r ↦ ![r.ofLp 0, r.ofLp 1 - r.ofLp 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_add]
      left_inv := fun u ↦ by ext i; fin_cases i <;> simp
      right_inv := fun r ↦ by ext i; fin_cases i <;> simp }

private lemma coe_shearCLE :
    (shearCLE : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) =
      fun u ↦ WithLp.toLp 2 ![u 0, u 0 + u 1] := rfl

/-- `Papers.«arxiv-2509.26274».tiltedParallelogram` is compact. -/
theorem isCompact_tiltedParallelogram : IsCompact tiltedParallelogram := by
  rw [tiltedParallelogram_def, ← coe_shearCLE]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image shearCLE.continuous

/-- `Papers.«arxiv-2509.26274».tiltedParallelogram` is convex. -/
theorem convex_tiltedParallelogram : Convex ℝ tiltedParallelogram := by
  rw [tiltedParallelogram_def, ← coe_shearCLE]
  exact (convex_pi fun _ _ ↦ convex_Icc _ _).linear_image shearCLE.toLinearMap

/-- `Papers.«arxiv-2509.26274».tiltedParallelogram` has nonempty interior. -/
theorem interior_tiltedParallelogram_nonempty : (interior tiltedParallelogram).Nonempty := by
  have hEq : (shearCLE : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) = shearCLE.toHomeomorph := rfl
  rw [tiltedParallelogram_def, ← coe_shearCLE, hEq, ← Homeomorph.image_interior]
  refine Nonempty.image _ ⟨0, ?_⟩
  rw [interior_pi_set finite_univ]; intro i _; rw [interior_Icc]; norm_num

/-- `Papers.«arxiv-2509.26274».tiltedParallelogram` is nonempty. -/
theorem tiltedParallelogram_nonempty : tiltedParallelogram.Nonempty :=
  interior_tiltedParallelogram_nonempty.mono interior_subset

/-- `Papers.«arxiv-2509.26274».tiltedParallelogram` is centrally symmetric: $-\Omega = \Omega$. -/
theorem neg_tiltedParallelogram : -tiltedParallelogram = tiltedParallelogram := by
  ext r; simp only [Set.mem_neg, tiltedParallelogram_def, ← coe_shearCLE, mem_image]
  constructor
  · rintro ⟨u, hu, hur⟩; refine ⟨-u, fun i _ ↦ ?_, by rw [map_neg, hur, neg_neg]⟩
    have hi := hu i (mem_univ i); simp only [Pi.neg_apply, mem_Icc] at hi ⊢
    constructor <;> linarith
  · rintro ⟨u, hu, rfl⟩; refine ⟨-u, fun i _ ↦ ?_, by rw [map_neg]⟩
    have hi := hu i (mem_univ i); simp only [Pi.neg_apply, mem_Icc] at hi ⊢
    constructor <;> linarith

/-- Both components of the multi-index $(1, 1) \in \mathbb{N}^2$ are odd. -/
theorem odd_fin_two_ones :
    Odd ((![1, 1] : Fin 2 → ℕ) 0) ∧ Odd ((![1, 1] : Fin 2 → ℕ) 1) := ⟨odd_one, odd_one⟩

private lemma measurePreserving_shearCLE : MeasurePreserving shearCLE volume volume := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u ↦ ![u 0, u 0 + u 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_add] }
  have hdet : LinearMap.det f = 1 := by
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]; simp [f, LinearMap.toMatrix'_apply]
  have hmap : Measure.map f volume = volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by simp [hdet])]; simp [hdet]
  have hcomp : (shearCLE : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) =
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘ f := rfl
  rw [hcomp]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp ⟨f.continuous_on_pi.measurable, hmap⟩

private lemma setIntegral_univ_pi_prod {d : ℕ} (s : Fin d → Set ℝ) (f : Fin d → ℝ → ℝ) :
    ∫ u in Set.univ.pi s, (∏ i, f i (u i)) = ∏ i, ∫ x in s i, f i x := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma intervalIntegral_poly_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hderiv : ∀ x, HasDerivAt F (f x) x) :
    ∫ x in Icc a b, f x = F b - F a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hf.intervalIntegrable _ _)

/-- Although `Papers.«arxiv-2509.26274».tiltedParallelogram` is compact, convex, nonempty, and
centrally symmetric ($-\Omega = \Omega$), its $(1, 1)$ shape moment integral is $32 / 3000000$. -/
theorem shapeMomentIntegral_tiltedParallelogram :
    shapeMomentIntegral ![1, 1] tiltedParallelogram = 32 / 3000000 := by
  let Q : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-1 / 10 : ℝ) (1 / 10))
  let E := shearCLE.toHomeomorph.toMeasurableEquiv.prodCongr
    shearCLE.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving E volume volume :=
    measurePreserving_shearCLE.prod measurePreserving_shearCLE
  have himg : tiltedParallelogram ×ˢ tiltedParallelogram = E '' (Q ×ˢ Q) := by
    ext ⟨r, r'⟩
    simp only [tiltedParallelogram_def, ← coe_shearCLE, mem_prod, mem_image, E,
      MeasurableEquiv.prodCongr]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  rw [shapeMomentIntegral_def, himg, hmp.setIntegral_image_emb E.measurableEmbedding]
  have hQcomp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hInt : IntegrableOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      ∏ i : Fin 2, ((E p).1.ofLp i - (E p).2.ofLp i) ^ ((![1, 1] : Fin 2 → ℕ) i)) (Q ×ˢ Q) :=
    (by fun_prop : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      ∏ i : Fin 2, ((shearCLE p.1).ofLp i - (shearCLE p.2).ofLp i) ^ ((![1, 1] : Fin 2 → ℕ)
        i)).continuousOn.integrableOn_compact (hQcomp.prod hQcomp)
  rw [Measure.volume_eq_prod (Fin 2 → ℝ) (Fin 2 → ℝ)]
  rw [IntegrableOn, Measure.volume_eq_prod (Fin 2 → ℝ) (Fin 2 → ℝ)] at hInt
  rw [setIntegral_prod _ hInt]
  have hFub : (∫ u in Q, ∫ v in Q,
        ∏ i : Fin 2, ((E (u, v)).1.ofLp i - (E (u, v)).2.ofLp i) ^ ((![1, 1] : Fin 2 → ℕ) i)) =
      ∫ u in Q, ∫ v in Q, ((u 0 - v 0) * ((u 0 - v 0) + (u 1 - v 1))) := by
    refine setIntegral_congr_fun hQcomp.isClosed.measurableSet fun u _ ↦
      setIntegral_congr_fun hQcomp.isClosed.measurableSet fun v _ ↦ ?_
    have hE1 : (E (u, v)).1 = shearCLE u := rfl
    have hE2 : (E (u, v)).2 = shearCLE v := rfl
    rw [hE1, hE2, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coe_shearCLE, WithLp.ofLp_toLp,
      pow_one]
    ring
  rw [hFub]
  have hle : (-1 / 10 : ℝ) ≤ 1 / 10 := by norm_num
  have hint_one : ∫ _ in Icc (-1 / 10 : ℝ) (1 / 10), (1 : ℝ) = 1 / 5 := by
    rw [intervalIntegral_poly_Icc hle continuous_const hasDerivAt_id]; norm_num
  have hint_lin : ∀ c : ℝ, ∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (c - x) = c / 5 := fun c ↦ by
    rw [intervalIntegral_poly_Icc hle (by fun_prop) (F := fun x ↦ c * x - x ^ 2 / 2)
      (fun x ↦ by
        have h := ((hasDerivAt_id x).const_mul c).sub ((hasDerivAt_pow 2 x).div_const 2)
        change HasDerivAt (fun x ↦ c * x - x ^ 2 / 2) _ x at h
        convert h using 1; ring)]
    ring
  have hint_sq : ∀ c : ℝ,
      ∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (c - x) ^ 2 = c ^ 2 / 5 + 1 / 1500 := fun c ↦ by
    rw [intervalIntegral_poly_Icc hle (by fun_prop) (F := fun x ↦ -(c - x) ^ 3 / 3)
      (fun x ↦ by
        have h := (((hasDerivAt_id x).const_sub c).pow 3).neg.div_const 3
        change HasDerivAt (fun x ↦ -(c - x) ^ 3 / 3) _ x at h
        convert h using 1; simp only [id_eq, Nat.add_one_sub_one]; ring)]
    ring
  have hInner : ∀ u : Fin 2 → ℝ,
      ∫ v in Q, ((u 0 - v 0) * ((u 0 - v 0) + (u 1 - v 1))) =
        (1 / 25 : ℝ) * (u 0) ^ 2 + (1 / 25 : ℝ) * u 0 * u 1 + 1 / 7500 := fun u ↦ by
    have hsplit : (fun v : Fin 2 → ℝ ↦ (u 0 - v 0) * ((u 0 - v 0) + (u 1 - v 1))) =
        fun v ↦ ((u 0 - v 0) ^ 2 * 1) + ((u 0 - v 0) * (u 1 - v 1)) := by ext v; ring
    rw [hsplit, integral_add
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hQcomp)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hQcomp)]
    have h1 : ∫ v in Q, (u 0 - v 0) ^ 2 * 1 =
        (∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (u 0 - x) ^ 2) *
          (∫ _ in Icc (-1 / 10 : ℝ) (1 / 10), (1 : ℝ)) := by
      simpa [Q, Fin.prod_univ_two] using setIntegral_univ_pi_prod
        (fun _ : Fin 2 ↦ Icc (-1 / 10 : ℝ) (1 / 10))
        ![fun x ↦ (u 0 - x) ^ 2, fun _ ↦ (1 : ℝ)]
    have h2 : ∫ v in Q, (u 0 - v 0) * (u 1 - v 1) =
        (∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (u 0 - x)) *
          (∫ y in Icc (-1 / 10 : ℝ) (1 / 10), (u 1 - y)) := by
      simpa [Q, Fin.prod_univ_two] using setIntegral_univ_pi_prod
        (fun _ : Fin 2 ↦ Icc (-1 / 10 : ℝ) (1 / 10))
        ![fun x ↦ u 0 - x, fun y ↦ u 1 - y]
    rw [h1, h2, hint_sq, hint_one, hint_lin, hint_lin]; ring
  simp_rw [hInner]
  have hsplit2 :
      (fun u : Fin 2 → ℝ ↦ (1 / 25 : ℝ) * (u 0) ^ 2 + (1 / 25 : ℝ) * u 0 * u 1 + 1 / 7500) =
      fun u ↦ (((1 / 25 : ℝ) * (u 0) ^ 2) * 1 + ((1 / 25 : ℝ) * u 0) * u 1) +
        (1 / 7500 : ℝ) * 1 := by ext u; ring
  rw [hsplit2,
    integral_add ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hQcomp)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hQcomp),
    integral_add ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hQcomp)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hQcomp)]
  have hA : ∫ u in Q, ((1 / 25 : ℝ) * (u 0) ^ 2) * 1 =
      (∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (1 / 25 : ℝ) * x ^ 2) *
        (∫ _ in Icc (-1 / 10 : ℝ) (1 / 10), (1 : ℝ)) := by
    simpa [Q, Fin.prod_univ_two] using setIntegral_univ_pi_prod
      (fun _ : Fin 2 ↦ Icc (-1 / 10 : ℝ) (1 / 10)) ![fun x ↦ (1 / 25 : ℝ) * x ^ 2, fun _ ↦ 1]
  have hB : ∫ u in Q, ((1 / 25 : ℝ) * u 0) * u 1 =
      (∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (1 / 25 : ℝ) * x) *
        (∫ y in Icc (-1 / 10 : ℝ) (1 / 10), y) := by
    simpa [Q, Fin.prod_univ_two] using setIntegral_univ_pi_prod
      (fun _ : Fin 2 ↦ Icc (-1 / 10 : ℝ) (1 / 10)) ![fun x ↦ (1 / 25 : ℝ) * x, fun y ↦ y]
  have hC : ∫ u in Q, (1 / 7500 : ℝ) * 1 =
      (∫ _ in Icc (-1 / 10 : ℝ) (1 / 10), (1 / 7500 : ℝ)) *
        (∫ _ in Icc (-1 / 10 : ℝ) (1 / 10), (1 : ℝ)) := by
    simpa [Q, Fin.prod_univ_two] using setIntegral_univ_pi_prod
      (fun _ : Fin 2 ↦ Icc (-1 / 10 : ℝ) (1 / 10)) ![fun _ ↦ (1 / 7500 : ℝ), fun _ ↦ 1]
  have hint_c : ∫ _ in Icc (-1 / 10 : ℝ) (1 / 10), (1 / 7500 : ℝ) = 1 / 37500 := by
    rw [intervalIntegral_poly_Icc hle continuous_const
      (F := fun x ↦ (1 / 7500 : ℝ) * x) (fun x ↦ by simpa using (hasDerivAt_id x).const_mul _)]
    norm_num
  have hint_id : ∫ y in Icc (-1 / 10 : ℝ) (1 / 10), y = 0 := by
    rw [intervalIntegral_poly_Icc hle continuous_id (F := fun y ↦ y ^ 2 / 2)
      (f := fun y ↦ y)
      (fun y ↦ by
        have h := (hasDerivAt_pow 2 y).div_const 2
        change HasDerivAt (fun y ↦ y ^ 2 / 2) _ y at h
        convert h using 1; simp)]
    norm_num
  have hint_x2 : ∫ x in Icc (-1 / 10 : ℝ) (1 / 10), (1 / 25 : ℝ) * x ^ 2 = 1 / 37500 := by
    rw [intervalIntegral_poly_Icc hle (by fun_prop) (F := fun x ↦ (1 / 75 : ℝ) * x ^ 3)
      (fun x ↦ by
        have h := (hasDerivAt_pow 3 x).const_mul (1 / 75 : ℝ)
        change HasDerivAt (fun x ↦ (1 / 75 : ℝ) * x ^ 3) _ x at h
        convert h using 1; ring)]
    norm_num
  rw [hA, hB, hC, hint_x2, hint_one, hint_id, mul_zero, hint_c]
  norm_num

/-- `Papers.«arxiv-2509.26274».tiltedParallelogram` has nonzero $(1, 1)$ shape moment integral
despite satisfying $-\Omega = \Omega$. -/
theorem shapeMomentIntegral_tiltedParallelogram_ne_zero :
    shapeMomentIntegral ![1, 1] tiltedParallelogram ≠ 0 := by
  rw [shapeMomentIntegral_tiltedParallelogram]; norm_num

/-! ### 3. Axis-Aligned Cuboid Moment Formulas -/

/-- The open axis-aligned cuboid $\prod_{i=1}^d (-c_i/2, c_i/2) \subseteq \mathbb{R}^d$. -/
def openCuboid {d : ℕ} (c : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {r | ∀ i, r.ofLp i ∈ Set.Ioo (-c i / 2) (c i / 2)}

/-- Defining formula for `Papers.«arxiv-2509.26274».openCuboid`. -/
theorem openCuboid_def {d : ℕ} (c : Fin d → ℝ) :
    openCuboid c = {r | ∀ i, r.ofLp i ∈ Set.Ioo (-c i / 2) (c i / 2)} := (rfl)

@[simp, grind =]
theorem mem_openCuboid {d : ℕ} {c : Fin d → ℝ} {r : EuclideanSpace ℝ (Fin d)} :
    r ∈ openCuboid c ↔ ∀ i, r.ofLp i ∈ Set.Ioo (-c i / 2) (c i / 2) := Iff.rfl

/-- The closed axis-aligned cuboid $\prod_{i=1}^d [-c_i/2, c_i/2] \subseteq \mathbb{R}^d$. -/
def closedCuboid {d : ℕ} (c : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {r | ∀ i, r.ofLp i ∈ Set.Icc (-c i / 2) (c i / 2)}

/-- Defining formula for `Papers.«arxiv-2509.26274».closedCuboid`. -/
theorem closedCuboid_def {d : ℕ} (c : Fin d → ℝ) :
    closedCuboid c = {r | ∀ i, r.ofLp i ∈ Set.Icc (-c i / 2) (c i / 2)} := (rfl)

@[simp, grind =]
theorem mem_closedCuboid {d : ℕ} {c : Fin d → ℝ} {r : EuclideanSpace ℝ (Fin d)} :
    r ∈ closedCuboid c ↔ ∀ i, r.ofLp i ∈ Set.Icc (-c i / 2) (c i / 2) := Iff.rfl

private lemma openCuboid_eq_preimage {d : ℕ} (c : Fin d → ℝ) :
    openCuboid c =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Set.Ioo (-c i / 2) (c i / 2)) := by
  ext r; simp [openCuboid_def]

private lemma closedCuboid_eq_preimage {d : ℕ} (c : Fin d → ℝ) :
    closedCuboid c =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Set.Icc (-c i / 2) (c i / 2)) := by
  ext r
  simp only [closedCuboid_def, mem_ofPred_eq, mem_preimage, MeasurableEquiv.coe_toLp_symm,
    mem_univ_pi]

private lemma closedCuboid_eq_image {d : ℕ} (c : Fin d → ℝ) :
    closedCuboid c =
      WithLp.toLp 2 '' Set.univ.pi (fun i ↦ Set.Icc (-c i / 2) (c i / 2)) := by
  ext r
  simp only [closedCuboid_def, mem_ofPred_eq, mem_image, mem_univ_pi]
  exact ⟨fun hr ↦ ⟨r.ofLp, hr, rfl⟩, by rintro ⟨u, hu, rfl⟩; exact hu⟩

/-- Every closed axis-aligned cuboid is compact. -/
theorem isCompact_closedCuboid {d : ℕ} (c : Fin d → ℝ) : IsCompact (closedCuboid c) := by
  rw [closedCuboid_eq_image]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Every open axis-aligned cuboid is symmetric under coordinatewise reflections. -/
@[simp]
theorem isCoordReflectSymm_openCuboid {d : ℕ} (c : Fin d → ℝ) :
    IsCoordReflectSymm (openCuboid c) := by
  intro i r hr j
  by_cases hj : j = i
  · subst hj; have hi := hr j; simp only [Function.update_self, mem_Ioo] at hi ⊢
    constructor <;> linarith
  · simpa [hj] using hr j

/-- Every closed axis-aligned cuboid is symmetric under coordinatewise reflections. -/
@[simp]
theorem isCoordReflectSymm_closedCuboid {d : ℕ} (c : Fin d → ℝ) :
    IsCoordReflectSymm (closedCuboid c) := by
  intro i r hr j
  by_cases hj : j = i
  · subst hj; have hi := hr j; simp only [Function.update_self, mem_Icc] at hi ⊢
    constructor <;> linarith
  · simpa [hj] using hr j

private lemma openCuboid_ae_eq_closedCuboid {d : ℕ} (c : Fin d → ℝ) :
    (openCuboid c : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closedCuboid c := by
  have hpi : (Set.univ.pi fun i : Fin d ↦ Set.Ioo (-c i / 2) (c i / 2)) =ᵐ[volume]
      Set.univ.pi fun i : Fin d ↦ Set.Icc (-c i / 2) (c i / 2) := by
    rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc
  rw [openCuboid_eq_preimage, closedCuboid_eq_preimage]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).quasiMeasurePreserving.preimage_ae_eq hpi

/-- Open and closed axis-aligned cuboids have identical double difference moments. -/
theorem shapeMomentIntegral_openCuboid_eq_closedCuboid {d : ℕ} (α : Fin d → ℕ) (c : Fin d → ℝ) :
    shapeMomentIntegral α (openCuboid c) = shapeMomentIntegral α (closedCuboid c) := by
  rw [shapeMomentIntegral_def, shapeMomentIntegral_def, Measure.volume_eq_prod]
  exact setIntegral_congr_set
    (Measure.set_prod_ae_eq (openCuboid_ae_eq_closedCuboid c) (openCuboid_ae_eq_closedCuboid c))

/-- For any closed axis-aligned cuboid, $\mathcal{I}_{\bm \alpha}(\Omega) = 0$ whenever some
component $\alpha_i$ is odd. -/
theorem shapeMomentIntegral_closedCuboid_eq_zero_of_odd_coord {d : ℕ} {α : Fin d → ℕ}
    (c : Fin d → ℝ) (hα : ∃ i, Odd (α i)) : shapeMomentIntegral α (closedCuboid c) = 0 :=
  shapeMomentIntegral_eq_zero_of_odd_coord (isCoordReflectSymm_closedCuboid c) hα

/-- For any open axis-aligned cuboid, $\mathcal{I}_{\bm \alpha}(\Omega) = 0$ whenever some
component $\alpha_i$ is odd. -/
theorem shapeMomentIntegral_openCuboid_eq_zero_of_odd_coord {d : ℕ} {α : Fin d → ℕ}
    (c : Fin d → ℝ) (hα : ∃ i, Odd (α i)) : shapeMomentIntegral α (openCuboid c) = 0 :=
  shapeMomentIntegral_eq_zero_of_odd_coord (isCoordReflectSymm_openCuboid c) hα

private lemma double_interval_integral_sub_even_pow (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x in Icc (-c / 2) (c / 2), ∫ y in Icc (-c / 2) (c / 2), (x - y) ^ (2 * k)) =
      2 * c ^ (2 * k + 2) / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) := by
  have hle : -c / 2 ≤ c / 2 := by linarith
  have hpos1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  have hpos2 : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  have hInner : ∀ x : ℝ,
      (∫ y in Icc (-c / 2) (c / 2), (x - y) ^ (2 * k)) =
        ((x + c / 2) ^ (2 * k + 1) - (x - c / 2) ^ (2 * k + 1)) / (2 * k + 1 : ℝ) := fun x ↦ by
    rw [intervalIntegral_poly_Icc hle (by fun_prop)
      (F := fun y ↦ -(x - y) ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (fun y ↦ by
        have h := (((hasDerivAt_id y).const_sub x).pow (2 * k + 1)).neg.div_const (2 * k + 1 : ℝ)
        change HasDerivAt (fun y ↦ -(x - y) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) _ y at h
        convert h using 1; push_cast; simp only [id_eq]; field_simp)]
    rw [show x - -c / 2 = x + c / 2 by ring]; ring
  simp_rw [hInner]
  rw [intervalIntegral_poly_Icc hle (by fun_prop)
    (F := fun x ↦ ((x + c / 2) ^ (2 * k + 2) - (x - c / 2) ^ (2 * k + 2)) /
      ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)))
    (fun x ↦ by
      have hd1 := ((hasDerivAt_id x).add_const (c / 2)).pow (2 * k + 2)
      have hd2 := ((hasDerivAt_id x).sub_const (c / 2)).pow (2 * k + 2)
      have h := (hd1.sub hd2).div_const ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))
      change HasDerivAt (fun x ↦ ((x + c / 2) ^ (2 * k + 2) - (x - c / 2) ^ (2 * k + 2)) /
        ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) _ x at h
      convert h using 1; push_cast; simp only [id_eq]; field_simp)]
  have heven : (-c) ^ (2 * k + 2) = c ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_sq, ← pow_mul]
  rw [show c / 2 + c / 2 = c by ring, show c / 2 - c / 2 = 0 by ring,
    show -c / 2 + c / 2 = 0 by ring, show -c / 2 - c / 2 = -c by ring,
    zero_pow (by omega), heven]
  ring

/-- Change of variables from `Papers.«arxiv-2509.26274».closedCuboid c` to the product box in
`Fin d → ℝ`. -/
lemma setIntegral_closedCuboid_eq_pi {d : ℕ} (c : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :
    (∫ r in closedCuboid c, g r.ofLp) =
      ∫ u in Set.univ.pi (fun i ↦ Set.Icc (-c i / 2) (c i / 2)), g u := by
  rw [closedCuboid_eq_preimage]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g _

/-- Product factorization of separable integrals over `Papers.«arxiv-2509.26274».closedCuboid c`. -/
lemma setIntegral_closedCuboid_prod {d : ℕ} (c : Fin d → ℝ) (f : Fin d → ℝ → ℝ) :
    (∫ r in closedCuboid c, ∏ i, f i (r.ofLp i)) =
      ∏ i, ∫ x in Set.Icc (-c i / 2) (c i / 2), f i x := by
  rw [setIntegral_closedCuboid_eq_pi c (fun u ↦ ∏ i, f i (u i)), setIntegral_univ_pi_prod]

/-- Explicit product formula for even-order double difference moments $\mathcal{I}_{2\bm \alpha}$
of the closed axis-aligned cuboid $\prod_{i=1}^d [-c_i/2, c_i/2]$ with $c_i > 0$. -/
theorem shapeMomentIntegral_two_smul_closedCuboid {d : ℕ} (α : Fin d → ℕ)
    {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) :
    shapeMomentIntegral (2 • α) (closedCuboid c) =
      ∏ i, (2 * c i ^ (2 * α i + 2) / ((2 * α i + 1 : ℝ) * (2 * α i + 2 : ℝ))) := by
  rw [shapeMomentIntegral_eq_iterated (2 • α) (isCompact_closedCuboid c)]
  have hInner : ∀ r : EuclideanSpace ℝ (Fin d),
      (∫ r' in closedCuboid c, ∏ i, (r.ofLp i - r'.ofLp i) ^ ((2 • α) i)) =
        ∏ i, ∫ y in Icc (-c i / 2) (c i / 2), (r.ofLp i - y) ^ (2 * α i) := fun r ↦ by
    have hsmul : (fun u : Fin d → ℝ ↦ ∏ i, (r.ofLp i - u i) ^ ((2 • α) i)) =
        fun u ↦ ∏ i, (r.ofLp i - u i) ^ (2 * α i) := rfl
    rw [setIntegral_closedCuboid_eq_pi c (fun u ↦ ∏ i, (r.ofLp i - u i) ^ ((2 • α) i)), hsmul]
    exact setIntegral_univ_pi_prod (fun i ↦ Icc (-c i / 2) (c i / 2))
      (fun i y ↦ (r.ofLp i - y) ^ (2 * α i))
  simp_rw [hInner]
  rw [setIntegral_closedCuboid_eq_pi c
      (fun u ↦ ∏ i, ∫ y in Icc (-c i / 2) (c i / 2), (u i - y) ^ (2 * α i)),
    setIntegral_univ_pi_prod (fun i ↦ Icc (-c i / 2) (c i / 2))
      (fun i x ↦ ∫ y in Icc (-c i / 2) (c i / 2), (x - y) ^ (2 * α i))]
  exact Finset.prod_congr rfl fun i _ ↦ double_interval_integral_sub_even_pow (α i) (hc i).le

/-- Factorial-normalized cuboid Taylor coefficient identity
$\mathcal{I}_{2\bm \alpha}(\Omega) / (2\bm \alpha)! =
\frac{2^d}{(2(\bm \alpha + \bm 1))!} \bm c^{2(\bm \alpha + \bm 1)}$ for $c_i > 0$. -/
theorem shapeMomentIntegral_two_smul_closedCuboid_div_factorial {d : ℕ} (α : Fin d → ℕ)
    {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) :
    shapeMomentIntegral (2 • α) (closedCuboid c) / (∏ i, ((2 * α i).factorial : ℝ)) =
      (2 : ℝ) ^ d / (∏ i, ((2 * (α i + 1)).factorial : ℝ)) *
        ∏ i, c i ^ (2 * (α i + 1)) := by
  rw [shapeMomentIntegral_two_smul_closedCuboid α hc, ← Finset.prod_div_distrib]
  have hterm : ∀ i : Fin d,
      2 * c i ^ (2 * α i + 2) / ((2 * α i + 1 : ℝ) * (2 * α i + 2 : ℝ)) /
          ((2 * α i).factorial : ℝ) =
        (2 : ℝ) / ((2 * (α i + 1)).factorial : ℝ) * c i ^ (2 * (α i + 1)) := fun i ↦ by
    have hfac : ((2 * (α i + 1)).factorial : ℝ) =
        (2 * α i + 2 : ℝ) * (2 * α i + 1 : ℝ) * ((2 * α i).factorial : ℝ) := by
      rw [show 2 * (α i + 1) = (2 * α i + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf0 : ((2 * α i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : (2 * α i + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * α i + 2 : ℝ) ≠ 0 := by positivity
    rw [hfac, show 2 * (α i + 1) = 2 * α i + 2 by omega]; field_simp
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-! ### 4. Multinomial Moment Expansion and Centered Euclidean Ball Moments -/

/-- Multinomial (multi-index binomial) expansion of the double difference moment
$\mathcal{I}_{\bm \alpha}(\Omega)$ into products of single-domain moments $M_{\bm \beta}(\Omega)$
and $M_{\bm \alpha - \bm \beta}(\Omega)$ on any compact $\Omega \subseteq \mathbb{R}^d$. -/
theorem shapeMomentIntegral_eq_sum_domainMoment {d : ℕ} (α : Fin d → ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) :
    shapeMomentIntegral α Ω =
      ∑ β ∈ Finset.Iic α,
        (∏ i, (α i).choose (β i) : ℝ) * (-1 : ℝ) ^ (-(∑ i, β i : ℤ)) *
          domainMoment β Ω * domainMoment (α - β) Ω := by
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (∏ i, (p.1.ofLp i - p.2.ofLp i) ^ (α i)) =
        ∑ β ∈ Finset.Iic α,
          (∏ i, ((α i).choose (β i) : ℝ)) * (-1 : ℝ) ^ (-(∑ i, β i : ℤ)) *
            (∏ i, p.2.ofLp i ^ (β i)) * (∏ i, p.1.ofLp i ^ ((α - β) i)) := fun p ↦ by
    have h1d : ∀ i : Fin d,
        (p.1.ofLp i - p.2.ofLp i) ^ (α i) =
          ∑ b ∈ Finset.Iic (α i),
            ((α i).choose b : ℝ) * (-1 : ℝ) ^ b * p.2.ofLp i ^ b *
              p.1.ofLp i ^ (α i - b) := fun i ↦ by
      rw [show p.1.ofLp i - p.2.ofLp i = -p.2.ofLp i + p.1.ofLp i by ring, add_pow,
        Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [neg_pow]; ring
    simp_rw [h1d]
    rw [Finset.prod_univ_sum, show (Fintype.piFinset fun i ↦ Finset.Iic (α i)) = Finset.Iic α by
      ext β; simp [Finset.mem_Iic, Pi.le_def]]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Pi.sub_apply]
    have hzpow : (-1 : ℝ) ^ (-(∑ i, β i : ℤ)) = (-1 : ℝ) ^ (∑ i, β i) := by
      rw [zpow_neg, ← Nat.cast_sum, zpow_natCast, inv_eq_iff_eq_inv]
      rcases Nat.even_or_odd (∑ i, β i) with he | ho
      · rw [he.neg_one_pow, inv_one]
      · rw [ho.neg_one_pow]; norm_num
    rw [hzpow]
  rw [shapeMomentIntegral_def]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun β _ ↦
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (∏ i, ((α i).choose (β i) : ℝ)) * (-1 : ℝ) ^ (-(∑ i, β i : ℤ)) *
        (∏ i, p.2.ofLp i ^ (β i)) *
        (∏ i, p.1.ofLp i ^ ((α - β) i))).continuousOn.integrableOn_compact (hΩ.prod hΩ))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hfact :
      (∫ p in Ω ×ˢ Ω,
          (∏ i, ((α i).choose (β i) : ℝ)) * (-1 : ℝ) ^ (-(∑ i, β i : ℤ)) *
            (∏ i, p.2.ofLp i ^ (β i)) * (∏ i, p.1.ofLp i ^ ((α - β) i))) =
        (∏ i, ((α i).choose (β i) : ℝ)) * (-1 : ℝ) ^ (-(∑ i, β i : ℤ)) *
          ∫ p in Ω ×ˢ Ω, (∏ i, p.1.ofLp i ^ ((α - β) i)) * (∏ i, p.2.ofLp i ^ (β i)) := by
    rw [← integral_const_mul]; congr 1 with p; ring
  have hprod_eq : (∫ p in Ω ×ˢ Ω,
        (∏ i, p.1.ofLp i ^ ((α - β) i)) * (∏ i, p.2.ofLp i ^ (β i))) =
      domainMoment (α - β) Ω * domainMoment β Ω := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun r ↦ ∏ i, r.ofLp i ^ ((α - β) i)) (fun r ↦ ∏ i, r.ofLp i ^ (β i)) Ω Ω
  rw [hfact, hprod_eq]
  ring

/-- Every centered closed Euclidean ball is symmetric under coordinatewise reflections. -/
@[simp]
theorem isCoordReflectSymm_closedBall {d : ℕ} (R : ℝ) :
    IsCoordReflectSymm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  intro i r hr
  simp only [Metric.mem_closedBall, dist_zero_right] at hr ⊢
  change ‖coordReflectLIE i r‖ ≤ R
  rwa [LinearIsometryEquiv.norm_map]

/-- Every centered open Euclidean ball is symmetric under coordinatewise reflections. -/
@[simp]
theorem isCoordReflectSymm_ball {d : ℕ} (R : ℝ) :
    IsCoordReflectSymm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  intro i r hr
  simp only [Metric.mem_ball, dist_zero_right] at hr ⊢
  change ‖coordReflectLIE i r‖ < R
  rwa [LinearIsometryEquiv.norm_map]

private lemma ball_ae_eq_closedBall_zero {d : ℕ} {R : ℝ} (hR : 0 < R) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  refine MeasureTheory.ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall ?_
    measurableSet_ball.nullMeasurableSet (isCompact_closedBall _ _).measure_lt_top.ne
  have hsph : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume 0 hR.ne'
  calc
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) +
          volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) := by
        rw [← Metric.ball_union_sphere]; exact measure_union_le _ _
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by rw [hsph, add_zero]

/-- For $R > 0$, open and closed centered $d$-balls have identical single-domain moments. -/
theorem domainMoment_ball_eq_closedBall {d : ℕ} (β : Fin d → ℕ) {R : ℝ} (hR : 0 < R) :
    domainMoment β (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
      domainMoment β (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
  setIntegral_congr_set (ball_ae_eq_closedBall_zero hR)

/-- For $R > 0$, open and closed centered $d$-balls have identical double difference moments. -/
theorem shapeMomentIntegral_ball_eq_closedBall {d : ℕ} (α : Fin d → ℕ) {R : ℝ} (hR : 0 < R) :
    shapeMomentIntegral α (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
      shapeMomentIntegral α (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  rw [shapeMomentIntegral_def, shapeMomentIntegral_def, Measure.volume_eq_prod]
  exact setIntegral_congr_set
    (Measure.set_prod_ae_eq (ball_ae_eq_closedBall_zero hR) (ball_ae_eq_closedBall_zero hR))

/-- On a centered closed Euclidean ball, $M_{\bm \beta}(B_R) = 0$ whenever some $\beta_i$ is odd. -/
theorem domainMoment_closedBall_eq_zero_of_odd_coord {d : ℕ} {β : Fin d → ℕ}
    (R : ℝ) (hβ : ∃ i, Odd (β i)) :
    domainMoment β (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = 0 :=
  domainMoment_eq_zero_of_odd_coord (isCoordReflectSymm_closedBall R) hβ

/-- On a centered open Euclidean ball, $M_{\bm \beta}(B_R) = 0$ whenever some $\beta_i$ is odd. -/
theorem domainMoment_ball_eq_zero_of_odd_coord {d : ℕ} {β : Fin d → ℕ}
    (R : ℝ) (hβ : ∃ i, Odd (β i)) :
    domainMoment β (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) = 0 :=
  domainMoment_eq_zero_of_odd_coord (isCoordReflectSymm_ball R) hβ

private def euclideanConsEquiv (d : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)))

private lemma measurePreserving_euclideanConsEquiv (d : ℕ) :
    MeasurePreserving (euclideanConsEquiv d) volume volume := by
  refine ((MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))).trans ?_
  rw [MeasureTheory.volume_pi]
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm).trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm

private lemma euclideanConsEquiv_ofLp_zero {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (euclideanConsEquiv d (x, y)).ofLp 0 = x := rfl

private lemma euclideanConsEquiv_ofLp_succ {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : (euclideanConsEquiv d (x, y)).ofLp j.succ = y.ofLp j := by
  simp only [euclideanConsEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
    WithLp.ofLp_toLp, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) 0 x y.ofLp j

private lemma norm_sq_euclideanConsEquiv {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanConsEquiv d (x, y)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    euclideanConsEquiv_ofLp_zero, Real.norm_eq_abs, sq_abs]
  simp_rw [euclideanConsEquiv_ofLp_succ]

private lemma integral_even_pow_mul_one_sub_sq_rpow (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ t in (-1 : ℝ)..1, t ^ (2 * k) * (1 - t ^ 2) ^ (b - 1)) =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma b / Real.Gamma ((k : ℝ) + 1 / 2 + b) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * k) * (1 - t ^ 2) ^ (b - 1)
  have hb_int := TauCeti.integrableOn_Ioo_one_sub_sq_rpow hb
  have hg_int_Ioo : IntegrableOn g (Ioo (-1) 1) :=
    (hb_int.continuousOn_mul_of_subset (by fun_prop : ContinuousOn (fun t : ℝ ↦ t ^ (2 * k))
      (Icc (-1) 1)) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Ioo
  have hIall : IntervalIntegrable g volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hg_int_Ioo
  have hI01 : IntervalIntegrable g volume 0 1 := hIall.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have hIm10 : IntervalIntegrable g volume (-1) 0 := hIall.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have heven : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) g
    simp only [neg_neg, neg_zero] at hc
    have hge : (fun x : ℝ ↦ g (-x)) = g := funext fun t ↦ by simp only [g, pow_mul, neg_sq]
    rw [hge] at hc
    exact hc
  have hsplit : ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hIm10 hI01, heven, two_mul]
  rw [show (∫ t in (-1 : ℝ)..1, t ^ (2 * k) * (1 - t ^ 2) ^ (b - 1)) = ∫ t in (-1 : ℝ)..1, g t
    from rfl, hsplit]
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun x hx y hy hxy ↦ by
      have hx0 : (0 : ℝ) ≤ x := hx.1.le
      have hy0 : (0 : ℝ) ≤ y := hy.1.le
      nlinarith)
    (fun u : ℝ ↦ u ^ (((k : ℝ) + 1 / 2) - 1) * (1 - u) ^ (b - 1))
  have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext y
    refine ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩,
      fun hy ↦ ⟨Real.sqrt y,
        ⟨Real.sqrt_pos.mpr hy.1, (Real.sqrt_lt' zero_lt_one).mpr (by linarith [hy.2])⟩,
        Real.sq_sqrt hy.1.le⟩⟩
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
      |2 * t| • ((t ^ 2) ^ (((k : ℝ) + 1 / 2) - 1) * (1 - t ^ 2) ^ (b - 1)) = 2 * g t := by
    intro t ht; have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, abs_of_pos (by positivity), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht0.le, show ((2 : ℕ) : ℝ) * (((k : ℝ) + 1 / 2) - 1) = (2 * k : ℝ) - 1 by
        push_cast; ring,
      show (2 : ℝ) * t * (t ^ ((2 * k : ℝ) - 1) * (1 - t ^ ((2 : ℕ) : ℝ)) ^ (b - 1)) =
        2 * (t * t ^ ((2 * k : ℝ) - 1)) * (1 - t ^ 2) ^ (b - 1) by
        rw [Real.rpow_natCast]; ring]
    have htk : t * t ^ ((2 * k : ℝ) - 1) = t ^ (2 * k) := by
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0, show (1 : ℝ) + ((2 * k : ℝ) - 1) = ((2 * k : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    rw [htk]; simp [g, mul_assoc]
  rw [himg, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hb] at hsub
  rw [← hsub, ProbabilityTheory.beta]

/-- Closed-form evaluation of even-exponent single-domain moments $M_{2\bm \beta}(B_R)$ on the
centered $d$-dimensional closed Euclidean ball of radius $R > 0$. -/
theorem domainMoment_two_smul_closedBall {d : ℕ} :
    ∀ (β : Fin d → ℕ) {R : ℝ}, 0 < R →
      domainMoment (2 • β) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
        R ^ (d + 2 * ∑ i, β i) * (∏ i, Real.Gamma ((β i : ℝ) + 1 / 2)) /
          Real.Gamma ((∑ i, β i : ℝ) + (d : ℝ) / 2 + 1) := by
  induction d with
  | zero =>
    intro β R hR
    have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) R = {0} := by
      ext x; simp [Subsingleton.elim x 0, hR.le]
    rw [domainMoment_def, hball, volume_euclideanSpace_eq_dirac]; simp
  | succ d ih =>
    intro β R hR
    let e := euclideanConsEquiv d
    rw [domainMoment_def,
      ← (measurePreserving_euclideanConsEquiv d).setIntegral_preimage_emb e.measurableEmbedding]
    let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := e ⁻¹' Metric.closedBall 0 R
    have hS_meas : MeasurableSet S := e.measurable measurableSet_closedBall
    have hS_sub : S ⊆ Icc (-R) R ×ˢ Metric.closedBall 0 R := by
      rintro ⟨x, y⟩ hxy
      simp only [S, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hxy
      have hsq : x ^ 2 + ‖y‖ ^ 2 ≤ R ^ 2 := by
        rw [← norm_sq_euclideanConsEquiv]; exact pow_le_pow_left₀ (norm_nonneg _) hxy 2
      have hxabs : |x| ≤ R := by
        have habs : |x| ≤ |R| := sq_le_sq.mp (by linarith [sq_nonneg ‖y‖])
        rwa [abs_of_pos hR] at habs
      have hynorm : ‖y‖ ≤ R := by
        have habs : |‖y‖| ≤ |R| := sq_le_sq.mp (by linarith [sq_nonneg x])
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR] at habs
      exact ⟨abs_le.mp hxabs, by simpa [Metric.mem_closedBall, dist_zero_right] using hynorm⟩
    let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ ∏ i : Fin (d + 1), (e p).ofLp i ^ ((2 • β) i)
    have hF_cont : Continuous F := by
      have hval : F = fun p ↦ p.1 ^ (2 * β 0) * ∏ j : Fin d, p.2.ofLp j ^ (2 * β j.succ) := by
        ext ⟨x, y⟩; simp only [F, Fin.prod_univ_succ, Pi.smul_apply, smul_eq_mul]
        rw [euclideanConsEquiv_ofLp_zero]
        exact congrArg (x ^ (2 * β 0) * ·)
          (Finset.prod_congr rfl fun j _ ↦
            congrArg (· ^ (2 * β j.succ)) (euclideanConsEquiv_ofLp_succ x y j))
      rw [hval]; fun_prop
    have hIndInt : Integrable (S.indicator F) volume := by
      have hOnBox : IntegrableOn F (Icc (-R) R ×ˢ Metric.closedBall 0 R) volume :=
        hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 R))
      have hIndBox : Integrable ((Icc (-R) R ×ˢ Metric.closedBall 0 R).indicator F) volume :=
        (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_closedBall)).mpr hOnBox
      refine hIndBox.mono (hF_cont.aestronglyMeasurable.indicator hS_meas)
        (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp, indicator_of_mem (hS_sub hp)]
      · simp [indicator_of_notMem hp]
    rw [← integral_indicator hS_meas, Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hIndInt
    rw [integral_prod _ hIndInt]
    have hRestrictIcc :
        (∫ x : ℝ, ∫ y : EuclideanSpace ℝ (Fin d), S.indicator F (x, y)) =
          ∫ x in Icc (-R) R, ∫ y : EuclideanSpace ℝ (Fin d), S.indicator F (x, y) := by
      rw [← integral_indicator measurableSet_Icc]; congr 1 with x
      by_cases hx : x ∈ Icc (-R) R
      · simp [hx]
      · have hzero : ∫ y : EuclideanSpace ℝ (Fin d), S.indicator F (x, y) = 0 := by
          have hind : ∀ y : EuclideanSpace ℝ (Fin d), S.indicator F (x, y) = 0 := fun y ↦
            indicator_of_notMem (f := F) (fun hxy ↦ hx (hS_sub hxy).1)
          simp_rw [hind, integral_zero]
        simp [hx, hzero]
    rw [hRestrictIcc, ← setIntegral_congr_set Ioo_ae_eq_Icc]
    let β' : Fin d → ℕ := fun j ↦ β j.succ
    have hSlice : ∀ x ∈ Ioo (-R) R,
        (∫ y : EuclideanSpace ℝ (Fin d), S.indicator F (x, y)) =
          x ^ (2 * β 0) *
            ((Real.sqrt (R ^ 2 - x ^ 2)) ^ (d + 2 * ∑ j, β' j) *
              (∏ j, Real.Gamma ((β' j : ℝ) + 1 / 2)) /
              Real.Gamma ((∑ j, β' j : ℝ) + (d : ℝ) / 2 + 1)) := fun x hx ↦ by
      have hx2 : x ^ 2 < R ^ 2 := by nlinarith [hx.1, hx.2]
      have hsub_pos : 0 < R ^ 2 - x ^ 2 := sub_pos.mpr hx2
      have hrad_pos : 0 < Real.sqrt (R ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hsub_pos
      have hmem : ∀ y : EuclideanSpace ℝ (Fin d),
          (x, y) ∈ S ↔ y ∈ Metric.closedBall 0 (Real.sqrt (R ^ 2 - x ^ 2)) := fun y ↦ by
        simp only [S, mem_preimage, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hxy
          have hsq : x ^ 2 + ‖y‖ ^ 2 ≤ R ^ 2 := by
            rw [← norm_sq_euclideanConsEquiv]; exact pow_le_pow_left₀ (norm_nonneg _) hxy 2
          exact (Real.le_sqrt (norm_nonneg _) hsub_pos.le).mpr (by linarith)
        · intro hy
          have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 - x ^ 2 := (Real.le_sqrt (norm_nonneg _) hsub_pos.le).mp hy
          have hsq : ‖e (x, y)‖ ^ 2 ≤ R ^ 2 := by rw [norm_sq_euclideanConsEquiv]; linarith
          have habs : |‖e (x, y)‖| ≤ |R| := sq_le_sq.mp hsq
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR] at habs
      have hind_eq : (fun y ↦ S.indicator F (x, y)) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (Real.sqrt (R ^ 2 - x ^ 2))).indicator
            (fun y ↦ x ^ (2 * β 0) * ∏ j : Fin d, y.ofLp j ^ ((2 • β') j)) := by
        ext y; by_cases hy : (x, y) ∈ S
        · rw [indicator_of_mem hy, indicator_of_mem ((hmem y).mp hy)]
          simp only [F, β', Fin.prod_univ_succ, Pi.smul_apply, smul_eq_mul]
          rw [euclideanConsEquiv_ofLp_zero]
          exact congrArg (x ^ (2 * β 0) * ·)
            (Finset.prod_congr rfl fun j _ ↦
              congrArg (· ^ (2 * β j.succ)) (euclideanConsEquiv_ofLp_succ x y j))
        · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hmem y).mpr hy)]
      rw [hind_eq, integral_indicator measurableSet_closedBall, integral_const_mul,
        ← domainMoment_def, ih β' hrad_pos]
    rw [setIntegral_congr_fun measurableSet_Ioo hSlice]
    let C : ℝ := (∏ j, Real.Gamma ((β' j : ℝ) + 1 / 2)) /
      Real.Gamma ((∑ j, β' j : ℝ) + (d : ℝ) / 2 + 1)
    let B : ℝ := (∑ j, β' j : ℝ) + (d : ℝ) / 2 + 1
    have hB_pos : 0 < B := by positivity
    have hRew : ∀ x ∈ Ioo (-R) R,
        x ^ (2 * β 0) *
          ((Real.sqrt (R ^ 2 - x ^ 2)) ^ (d + 2 * ∑ j, β' j) *
            (∏ j, Real.Gamma ((β' j : ℝ) + 1 / 2)) /
            Real.Gamma ((∑ j, β' j : ℝ) + (d : ℝ) / 2 + 1)) =
          C * R ^ (d + 2 * ∑ i, β i) *
            ((x / R) ^ (2 * β 0) * (1 - (x / R) ^ 2) ^ (B - 1)) := fun x hx ↦ by
      have hx2 : x ^ 2 < R ^ 2 := by nlinarith [hx.1, hx.2]
      have hsub_pos : 0 < R ^ 2 - x ^ 2 := sub_pos.mpr hx2
      have h1sub_pos : 0 < 1 - (x / R) ^ 2 := by
        have hdiv : (x / R) ^ 2 < 1 := by rw [div_pow, div_lt_one (by positivity)]; exact hx2
        linarith
      have hsqrt_pow :
          (Real.sqrt (R ^ 2 - x ^ 2)) ^ (d + 2 * ∑ j, β' j) =
            R ^ (d + 2 * ∑ j, β' j) * (1 - (x / R) ^ 2) ^ (B - 1) := by
        have hfact : R ^ 2 - x ^ 2 = R ^ 2 * (1 - (x / R) ^ 2) := by field_simp
        rw [← Real.rpow_natCast (Real.sqrt _), Real.sqrt_eq_rpow, ← Real.rpow_mul hsub_pos.le,
          hfact, Real.mul_rpow (by positivity) h1sub_pos.le, ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR.le]
        congr 1
        · rw [← Real.rpow_natCast R]; congr 1; push_cast; ring
        · congr 1; simp only [B]; push_cast; ring
      have hx_pow : x ^ (2 * β 0) = R ^ (2 * β 0) * (x / R) ^ (2 * β 0) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hR.ne')]
      have hsum_β : d + 2 * ∑ i, β i = 2 * β 0 + (d + 2 * ∑ j, β' j) := by
        rw [Fin.sum_univ_succ]; change d + 2 * (β 0 + ∑ j, β' j) = _; ring
      rw [hsqrt_pow, hx_pow, hsum_β, pow_add]; simp only [C]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hRew, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hScale :
        (∫ x in (-R)..R, (x / R) ^ (2 * β 0) * (1 - (x / R) ^ 2) ^ (B - 1)) =
          R * ∫ t in (-1 : ℝ)..1, t ^ (2 * β 0) * (1 - t ^ 2) ^ (B - 1) := by
      have hc := intervalIntegral.integral_comp_div
        (fun t : ℝ ↦ t ^ (2 * β 0) * (1 - t ^ 2) ^ (B - 1)) hR.ne' (a := -R) (b := R)
      rw [neg_div, div_self hR.ne', smul_eq_mul] at hc; exact hc
    rw [hScale, integral_even_pow_mul_one_sub_sq_rpow (β 0) hB_pos]
    have hGamNe : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos hB_pos).ne'
    have hSumCast : (β 0 : ℝ) + 1 / 2 + B =
        (∑ i, β i : ℝ) + ((d + 1 : ℕ) : ℝ) / 2 + 1 := by
      simp only [B, β', Fin.sum_univ_succ]; push_cast; ring
    have hProdGamma : (∏ i, Real.Gamma ((β i : ℝ) + 1 / 2)) =
        Real.Gamma ((β 0 : ℝ) + 1 / 2) * ∏ j, Real.Gamma ((β' j : ℝ) + 1 / 2) :=
      Fin.prod_univ_succ _
    have hRpow : R ^ (d + 2 * ∑ i, β i) * R = R ^ (d + 1 + 2 * ∑ i, β i) := by
      rw [← pow_succ]; congr 1; omega
    simp only [C]; rw [hSumCast]
    calc
      (∏ j, Real.Gamma ((β' j : ℝ) + 1 / 2)) / Real.Gamma B * R ^ (d + 2 * ∑ i, β i) *
          (R * (Real.Gamma ((β 0 : ℝ) + 1 / 2) * Real.Gamma B /
            Real.Gamma ((∑ i, β i : ℝ) + ((d + 1 : ℕ) : ℝ) / 2 + 1)))
        = (R ^ (d + 2 * ∑ i, β i) * R) *
            (Real.Gamma ((β 0 : ℝ) + 1 / 2) * ∏ j, Real.Gamma ((β' j : ℝ) + 1 / 2)) *
            (Real.Gamma B / Real.Gamma B) /
            Real.Gamma ((∑ i, β i : ℝ) + ((d + 1 : ℕ) : ℝ) / 2 + 1) := by ring
      _ = R ^ (d + 1 + 2 * ∑ i, β i) * (∏ i, Real.Gamma ((β i : ℝ) + 1 / 2)) /
            Real.Gamma ((∑ i, β i : ℝ) + ((d + 1 : ℕ) : ℝ) / 2 + 1) := by
          rw [hRpow, ← hProdGamma, div_self hGamNe, mul_one]

/-- Closed-form evaluation of even-exponent single-domain moments $M_{2\bm \beta}(B_R)$ on the
centered $d$-dimensional open Euclidean ball of radius $R > 0$. -/
theorem domainMoment_two_smul_ball {d : ℕ} (β : Fin d → ℕ) {R : ℝ} (hR : 0 < R) :
    domainMoment (2 • β) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
      R ^ (d + 2 * ∑ i, β i) * (∏ i, Real.Gamma ((β i : ℝ) + 1 / 2)) /
        Real.Gamma ((∑ i, β i : ℝ) + (d : ℝ) / 2 + 1) := by
  rw [domainMoment_ball_eq_closedBall (2 • β) hR, domainMoment_two_smul_closedBall β hR]

end Papers.arxiv_2509_26274
