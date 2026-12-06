module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chidi Elijah Nwakpa, Chinedu Izuchukwu,
   Chibueze Christian Okeke, "Forward-Backward-Forward Dynamical System for Solving Mixed
   Variational Inequality Problems", arXiv:2511.18638, https://arxiv.org/abs/2511.18638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18638.Convergence

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Existence, Uniqueness, and Global Exponential Stability (Theorem 3.7)

Formalization of Theorem 3.7 of Nwakpa, Izuchukwu, and Okeke (`arXiv:2511.18638`):
when $\mathcal{T}$ is $h$-strongly pseudomonotone on $\mathcal{C}$ with modulus $\mu > 0$ and
$\beta$-Lipschitz continuous, the MVI solution $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$
exists uniquely and is a globally exponentially stable equilibrium point of the FBF dynamical
system Eq. `(3.2)` for every $0 < \lambda < \frac{1}{1 + \beta^2}$.

## Main declarations

* `mviSolutionSet_subsingleton_of_hStronglyPseudomonotone`: uniqueness of the MVI solution.
* `exists_mem_mviSolutionSet_of_hStronglyPseudomonotone`,
  `existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone`: unconditional existence and
  uniqueness of the MVI solution under $h$-strong pseudomonotonicity and Lipschitz continuity.
* `norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone`: key residual lower bound Eq. `(3.26)`.
* `norm_sub_sq_le_exp_of_hStronglyPseudomonotone`: exponential squared-norm decay
  $\|x(t) - \bar{c}\|^2 \le \|x(0) - \bar{c}\|^2 e^{-\alpha t}$ for strong global solutions.
* `isGloballyExponentiallyStable_fbfVectorField`,
  `existsUnique_isGloballyExponentiallyStable_fbfVectorField`: Theorem 3.7 (existence, uniqueness,
  global exponential stability, and explicit exponential decay rate).

## Source correspondence

- `Dynamical_system_for_MVIP.tex` (`arXiv:2511.18638`), Section 3,
  Theorem 3.7:
  - Existence & uniqueness: `mviSolutionSet_subsingleton_of_hStronglyPseudomonotone`,
    `exists_mem_mviSolutionSet_of_hStronglyPseudomonotone`,
    `existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone`.
  - Residual bound Eq. `(3.26)`: `norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone`.
  - Exponential decay & stability: `norm_sub_sq_le_exp_of_hStronglyPseudomonotone`,
    `isGloballyExponentiallyStable_fbfVectorField`,
    `existsUnique_isGloballyExponentiallyStable_fbfVectorField`.

## Formalization Notes

- While the paper's proof of Theorem 3.7 omits the existence step and begins by fixing a solution
  $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$, existence and uniqueness of $\bar{c}$ follow
  directly from the theorem's standing hypotheses (Hahn–Banach affine minorization of $h$,
  coercivity from $h$-strong pseudomonotonicity, Ky Fan / Brouwer equilibrium on finite convex
  hulls, weak compactness, and Minty's trick), as proved in
  `existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone` and
  `existsUnique_isGloballyExponentiallyStable_fbfVectorField`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_18638

section GlobalExponentialStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Uniqueness of the solution to MVI `(1.1)` when $\mathcal{T}$ is $h$-strongly
pseudomonotone on $\mathcal{C}$ with modulus $\mu > 0$. -/
theorem mviSolutionSet_subsingleton_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {μ : ℝ} {T : H → H} (hsp : IsHStronglyPseudomonotoneOnSet C h μ T) :
    (mviSolutionSet T h C).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  have hmvi1 := hc₁.2.2.2 c₂ hc₂.1 hc₂.2.1 hc₂.2.2.1
  have hmvi2 := hc₂.2.2.2 c₁ hc₁.1 hc₁.2.1 hc₁.2.2.1
  have hstrong := hsp.2 c₁ hc₁.1 c₂ hc₂.1 hc₁.2.1 hc₁.2.2.1 hc₂.2.1 hc₂.2.2.1 hmvi1
  have hneg : ⟪T c₂, c₁ - c₂⟫_ℝ = -⟪T c₂, c₂ - c₁⟫_ℝ := by
    rw [← inner_neg_right]; congr 1; abel
  have hzero : ‖c₁ - c₂‖ = 0 := by
    have hsq_le : μ * ‖c₁ - c₂‖ ^ 2 ≤ 0 := by linarith
    have hsq_nonpos : ‖c₁ - c₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hsp.1
    nlinarith [norm_nonneg (c₁ - c₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

omit [CompleteSpace H] in
private lemma coercivity_norm_sub_le_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {μ : ℝ} {T : H → H}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ C,
      ⟪T u, u - x₀⟫_ℝ + ((h u).toReal - (h x₀).toReal) ≤ 0 → ‖u - x₀‖ ≤ R := by
  have hμ : 0 < μ := hsp.1
  have hx₀_bot : h x₀ ≠ ⊥ := hh_prop.ne_bot x₀
  have hx₀_top : h x₀ ≠ ⊤ := hfin x₀ hx₀
  have hlt : (((h x₀).toReal - 1 : ℝ) : EReal) < h x₀ := by
    conv_rhs => rw [← EReal.coe_toReal hx₀_top hx₀_bot]
    rw [EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨ℓ, c₀, hminor, -⟩ := TauCeti.exists_affine_le_of_lt hh_conv hh_lsc hh_prop.ne_bot hlt
  set C₁ : ℝ := ‖T x₀‖ + ‖ℓ‖
  set C₂ : ℝ := max ((h x₀).toReal - ℓ x₀ - c₀) 0
  refine ⟨Real.sqrt (C₁ ^ 2 / μ ^ 2 + 2 * C₂ / μ), Real.sqrt_nonneg _, fun u huC hle ↦ ?_⟩
  have hu_bot : h u ≠ ⊥ := hh_prop.ne_bot u
  have hu_top : h u ≠ ⊤ := hfin u huC
  have hprem : 0 ≤ ⟪T u, x₀ - u⟫_ℝ + ((h x₀).toReal - (h u).toReal) := by
    have hneg : ⟪T u, x₀ - u⟫_ℝ = -⟪T u, u - x₀⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    linarith
  have hstr := hsp.2 u huC x₀ hx₀ hu_bot hu_top hx₀_bot hx₀_top hprem
  have hmin_u : ℓ u + c₀ ≤ (h u).toReal := by
    have h1 := hminor u
    rw [← EReal.coe_toReal hu_top hu_bot, EReal.coe_le_coe_iff] at h1
    exact h1
  have hcs : ⟪T x₀, x₀ - u⟫_ℝ ≤ ‖T x₀‖ * ‖u - x₀‖ := by
    rw [norm_sub_rev]
    exact real_inner_le_norm _ _
  have hdual : -ℓ (u - x₀) ≤ ‖ℓ‖ * ‖u - x₀‖ := by
    have h1 : |ℓ (u - x₀)| ≤ ‖ℓ‖ * ‖u - x₀‖ := by
      simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (u - x₀)
    exact (neg_le_abs _).trans h1
  have hlin_l : -ℓ u = -ℓ (u - x₀) - ℓ x₀ := by
    rw [map_sub]; ring
  have hC₁ : C₁ * ‖u - x₀‖ = ‖T x₀‖ * ‖u - x₀‖ + ‖ℓ‖ * ‖u - x₀‖ := by
    dsimp only [C₁]; ring
  have hquad : μ * ‖u - x₀‖ ^ 2 ≤ C₁ * ‖u - x₀‖ + C₂ := by
    have hle_C₂ : (h x₀).toReal - ℓ x₀ - c₀ ≤ C₂ := le_max_left _ _
    linarith
  have hyoung : C₁ * ‖u - x₀‖ ≤ (μ / 2) * ‖u - x₀‖ ^ 2 + C₁ ^ 2 / (2 * μ) := by
    rw [add_div', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ)]
    · nlinarith [sq_nonneg (μ * ‖u - x₀‖ - C₁)]
    · positivity
  have hhalf : (μ / 2) * ‖u - x₀‖ ^ 2 ≤ C₁ ^ 2 / (2 * μ) + C₂ := by linarith
  have hsq : ‖u - x₀‖ ^ 2 ≤ C₁ ^ 2 / μ ^ 2 + 2 * C₂ / μ := by
    have hdiv := div_le_div_of_nonneg_right hhalf (half_pos hμ).le
    rwa [show (μ / 2) * ‖u - x₀‖ ^ 2 / (μ / 2) = ‖u - x₀‖ ^ 2 by field_simp,
      show (C₁ ^ 2 / (2 * μ) + C₂) / (μ / 2) = C₁ ^ 2 / μ ^ 2 + 2 * C₂ / μ by field_simp] at hdiv
  exact (Real.sqrt_sq (norm_nonneg (u - x₀))).symm ▸ Real.sqrt_le_sqrt hsq

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma lowerSemicontinuousOn_toReal_of_finiteOn {C K : Set H} {h : H → EReal}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_lsc : LowerSemicontinuous h)
    (hfin : ∀ x ∈ C, h x ≠ ⊤) (hKC : K ⊆ C) :
    LowerSemicontinuousOn (fun u ↦ (h u).toReal) K := by
  intro u hu r hr
  have hu_bot : h u ≠ ⊥ := hh_prop.ne_bot u
  have hu_top : h u ≠ ⊤ := hfin u (hKC hu)
  have hlt : (r : EReal) < h u := by
    rw [← EReal.coe_toReal hu_top hu_bot, EReal.coe_lt_coe_iff]
    exact hr
  have hnhds : ∀ᶠ v in 𝓝 u, (r : EReal) < h v := hh_lsc u (r : EReal) hlt
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with v hv hvK
  have hv_bot : h v ≠ ⊥ := hh_prop.ne_bot v
  have hv_top : h v ≠ ⊤ := hfin v (hKC hvK)
  rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_lt_coe_iff] at hv
  exact hv

omit [CompleteSpace H] in
private lemma exists_dualMVI_finite_convexHull {C : Set H} {h : H → EReal} {T : H → H}
    {β μ : ℝ} (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {x₀ : H} {R : ℝ}
    (hcoer : ∀ u ∈ C, ⟪T u, u - x₀⟫_ℝ + ((h u).toReal - (h x₀).toReal) ≤ 0 → ‖u - x₀‖ ≤ R)
    {F : Finset H} (hFC : (F : Set H) ⊆ C) (hx₀F : x₀ ∈ F) :
    ∃ u ∈ C ∩ Metric.closedBall x₀ R,
      ∀ z ∈ F, 0 ≤ ⟪T z, z - u⟫_ℝ + ((h z).toReal - (h u).toReal) := by
  let K : Set H := convexHull ℝ (F : Set H)
  have hKC : K ⊆ C := convexHull_min hFC hC_conv
  have hK_ne : K.Nonempty := ⟨x₀, subset_convexHull ℝ (F : Set H) hx₀F⟩
  have hK_comp : IsCompact K := F.finite_toSet.isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (F : Set H)
  let φ : H → H → ℝ := fun z u ↦ ⟪T u, u - z⟫_ℝ + ((h u).toReal - (h z).toReal)
  have hdiag : ∀ u ∈ K, φ u u ≤ 0 := fun u _ ↦ by simp [φ]
  have hconc : ∀ u ∈ K, ConcaveOn ℝ K (fun z ↦ φ z u) := by
    intro u _
    refine ⟨hK_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hconv_on := TauCeti.convexOn_toReal hh_conv hh_prop.ne_bot
    have hz₁_dom : z₁ ∈ {x | h x ≠ ⊤} := hfin z₁ (hKC hz₁)
    have hz₂_dom : z₂ ∈ {x | h x ≠ ⊤} := hfin z₂ (hKC hz₂)
    have hconv_h : (h (a • z₁ + b • z₂)).toReal ≤ a * (h z₁).toReal + b * (h z₂).toReal := by
      simpa only [smul_eq_mul] using hconv_on.2 hz₁_dom hz₂_dom ha hb hab
    have hvec : u - (a • z₁ + b • z₂) = a • (u - z₁) + b • (u - z₂) := by
      calc u - (a • z₁ + b • z₂) = (a + b) • u - (a • z₁ + b • z₂) := by rw [hab, one_smul]
        _ = a • (u - z₁) + b • (u - z₂) := by rw [add_smul, smul_sub, smul_sub]; module
    have hlin : ⟪T u, u - (a • z₁ + b • z₂)⟫_ℝ =
        a * ⟪T u, u - z₁⟫_ℝ + b * ⟪T u, u - z₂⟫_ℝ := by
      rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hu_eq : a * (h u).toReal + b * (h u).toReal = (h u).toReal := by
      linear_combination (h u).toReal * hab
    dsimp only [φ, smul_eq_mul]
    linarith
  have hlsc : ∀ z ∈ K, LowerSemicontinuousOn (fun u ↦ φ z u) K := by
    intro z _
    have hcont : Continuous (fun u ↦ ⟪T u, u - z⟫_ℝ - (h z).toReal) :=
      (hT_lip.continuous.inner (continuous_id.sub continuous_const)).sub continuous_const
    have hlsc_h := lowerSemicontinuousOn_toReal_of_finiteOn hh_prop hh_lsc hfin hKC
    have hsum := hcont.continuousOn.lowerSemicontinuousOn.add hlsc_h
    have heq : (fun u ↦ ⟪T u, u - z⟫_ℝ - (h z).toReal + (h u).toReal) = fun u ↦ φ z u :=
      funext fun u ↦ by dsimp only [φ]; ring
    rwa [← heq]
  obtain ⟨u, huK, hu_le⟩ := exists_isKyFanEquilibriumPtOn_of_concaveOn
    hK_ne hK_comp hK_conv hdiag hconc hlsc
  have huC : u ∈ C := hKC huK
  have hx₀K : x₀ ∈ K := subset_convexHull ℝ (F : Set H) hx₀F
  have hcoer_u : ‖u - x₀‖ ≤ R := hcoer u huC (hu_le x₀ hx₀K)
  refine ⟨u, ⟨huC, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hcoer_u)⟩,
    fun z hzF ↦ ?_⟩
  have hzK : z ∈ K := subset_convexHull ℝ (F : Set H) hzF
  have hzC : z ∈ C := hKC hzK
  have hle_z := hu_le z hzK
  have hprem : 0 ≤ ⟪T u, z - u⟫_ℝ + ((h z).toReal - (h u).toReal) := by
    have hneg : ⟪T u, z - u⟫_ℝ = -⟪T u, u - z⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    dsimp only [φ] at hle_z
    linarith
  have hstr := hsp.2 u huC z hzC (hh_prop.ne_bot u) (hfin u huC)
    (hh_prop.ne_bot z) (hfin z hzC) hprem
  exact (mul_nonneg hsp.1.le (sq_nonneg _)).trans hstr

omit [CompleteSpace H] in
private lemma isClosed_toWeakSpace_dualMVISlice {C B : Set H} {h : H → EReal} {T : H → H}
    (hBC : B ⊆ C) (hB_cl : IsClosed B) (hB_conv : Convex ℝ B)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hfin : ∀ x ∈ C, h x ≠ ⊤) (z : H) :
    IsClosed (toWeakSpace ℝ H ''
      {u ∈ B | 0 ≤ ⟪T z, z - u⟫_ℝ + ((h z).toReal - (h u).toReal)}) := by
  let Wz : Set H := {u ∈ B | 0 ≤ ⟪T z, z - u⟫_ℝ + ((h z).toReal - (h u).toReal)}
  have hWz_cl : IsClosed Wz := by
    rw [← isSeqClosed_iff_isClosed]
    intro u uBar hu_mem hu_lim
    have huBar_B : uBar ∈ B :=
      hB_cl.mem_of_tendsto hu_lim (Eventually.of_forall fun n ↦ (hu_mem n).1)
    refine ⟨huBar_B, ?_⟩
    by_contra! hlt
    set r : ℝ := (⟪T z, z - uBar⟫_ℝ + (h z).toReal + (h uBar).toReal) / 2
    have hr_gt : ⟪T z, z - uBar⟫_ℝ + (h z).toReal < r := by dsimp only [r]; linarith
    have hr_lt : r < (h uBar).toReal := by dsimp only [r]; linarith
    have huBar_bot : h uBar ≠ ⊥ := hh_prop.ne_bot uBar
    have huBar_top : h uBar ≠ ⊤ := hfin uBar (hBC huBar_B)
    have h_ereal_lt : (r : EReal) < h uBar := by
      rw [← EReal.coe_toReal huBar_top huBar_bot, EReal.coe_lt_coe_iff]
      exact hr_lt
    have hev_h : ∀ᶠ n in atTop, (r : EReal) < h (u n) :=
      hu_lim.eventually (hh_lsc uBar (r : EReal) h_ereal_lt)
    have htend_in : Tendsto (fun n ↦ ⟪T z, z - u n⟫_ℝ + (h z).toReal) atTop
        (𝓝 (⟪T z, z - uBar⟫_ℝ + (h z).toReal)) :=
      ((continuous_const.inner (continuous_const.sub continuous_id)).add
        continuous_const).continuousAt.tendsto.comp hu_lim
    have hev_in : ∀ᶠ n in atTop, ⟪T z, z - u n⟫_ℝ + (h z).toReal < r :=
      htend_in.eventually (Iio_mem_nhds hr_gt)
    obtain ⟨n, hn_h, hn_in⟩ := (hev_h.and hev_in).exists
    have hun_bot : h (u n) ≠ ⊥ := hh_prop.ne_bot (u n)
    have hun_top : h (u n) ≠ ⊤ := hfin (u n) (hBC (hu_mem n).1)
    rw [← EReal.coe_toReal hun_top hun_bot, EReal.coe_lt_coe_iff] at hn_h
    have hle_n := (hu_mem n).2
    linarith
  have hWz_conv : Convex ℝ Wz := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    refine ⟨hB_conv hu₁.1 hu₂.1 ha hb hab, ?_⟩
    have hconv_on := TauCeti.convexOn_toReal hh_conv hh_prop.ne_bot
    have hconv_h : (h (a • u₁ + b • u₂)).toReal ≤ a * (h u₁).toReal + b * (h u₂).toReal := by
      simpa only [smul_eq_mul] using
        hconv_on.2 (hfin u₁ (hBC hu₁.1)) (hfin u₂ (hBC hu₂.1)) ha hb hab
    have hvec : z - (a • u₁ + b • u₂) = a • (z - u₁) + b • (z - u₂) := by
      calc z - (a • u₁ + b • u₂) = (a + b) • z - (a • u₁ + b • u₂) := by rw [hab, one_smul]
        _ = a • (z - u₁) + b • (z - u₂) := by rw [add_smul, smul_sub, smul_sub]; module
    have hlin : ⟪T z, z - (a • u₁ + b • u₂)⟫_ℝ =
        a * ⟪T z, z - u₁⟫_ℝ + b * ⟪T z, z - u₂⟫_ℝ := by
      rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hz_eq : a * (h z).toReal + b * (h z).toReal = (h z).toReal := by
      linear_combination (h z).toReal * hab
    have h1 := mul_nonneg ha hu₁.2
    have h2 := mul_nonneg hb hu₂.2
    linarith
  change IsClosed (toWeakSpace ℝ H '' Wz)
  rw [← hWz_cl.closure_eq, hWz_conv.toWeakSpace_closure ℝ]
  exact isClosed_closure

omit [CompleteSpace H] in
private lemma mem_mviSolutionSet_of_dualMVI {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hT_lip : LipschitzWith (Real.toNNReal β) T)
    {cBar : H} (hcBar_C : cBar ∈ C)
    (hminty : ∀ z ∈ C, 0 ≤ ⟪T z, z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal)) :
    cBar ∈ mviSolutionSet T h C := by
  have hcBar_bot : h cBar ≠ ⊥ := hh_prop.ne_bot cBar
  have hcBar_top : h cBar ≠ ⊤ := hfin cBar hcBar_C
  refine ⟨hcBar_C, hcBar_bot, hcBar_top, fun z hzC _ _ ↦ ?_⟩
  have h_all : ∀ σ : ℝ, 0 < σ → σ < 1 →
      0 ≤ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal) := by
    intro σ hσ0 hσ1
    set yσ : H := σ • z + (1 - σ) • cBar
    have hyσ_C : yσ ∈ C :=
      hC_conv hzC hcBar_C hσ0.le (sub_nonneg.mpr hσ1.le) (add_sub_cancel _ _)
    have hconv_on := TauCeti.convexOn_toReal hh_conv hh_prop.ne_bot
    have hconv_ineq : (h yσ).toReal ≤ σ * (h z).toReal + (1 - σ) * (h cBar).toReal := by
      simpa only [smul_eq_mul, yσ] using
        hconv_on.2 (hfin z hzC) hcBar_top hσ0.le (sub_nonneg.mpr hσ1.le) (add_sub_cancel _ _)
    have hminty_yσ := hminty yσ hyσ_C
    have hyσ_sub : yσ - cBar = σ • (z - cBar) := by
      dsimp only [yσ]; module
    rw [hyσ_sub, inner_smul_right] at hminty_yσ
    have hmul_σ : 0 ≤ σ * (⟪T yσ, z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal)) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul_σ hσ0
  have htend_σ : Tendsto (fun σ : ℝ ↦
      ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal))
      (𝓝[>] 0) (𝓝 (⟪T cBar, z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal))) := by
    have hcurve : Continuous (fun σ : ℝ ↦ σ • z + (1 - σ) • cBar) :=
      (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul
        continuous_const)
    have h0 : (0 : ℝ) • z + (1 - (0 : ℝ)) • cBar = cBar := by simp
    have hT_cont : ContinuousAt T ((0 : ℝ) • z + (1 - (0 : ℝ)) • cBar) := by
      simpa only [h0] using hT_lip.continuous.continuousAt (x := cBar)
    have hcomp : ContinuousAt (fun σ : ℝ ↦ T (σ • z + (1 - σ) • cBar)) (0 : ℝ) :=
      ContinuousAt.comp hT_cont hcurve.continuousAt
    have hsum_cont : ContinuousAt
        (fun σ : ℝ ↦ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal))
        (0 : ℝ) :=
      (hcomp.inner continuousAt_const).add continuousAt_const
    simpa only [h0] using hsum_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_σ : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      0 ≤ ⟪T (σ • z + (1 - σ) • cBar), z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with σ hσ0 hσ1
    exact h_all σ hσ0 hσ1
  exact ge_of_tendsto htend_σ hev_σ

/-- Existence of a solution to MVI `(1.1)` when $\mathcal{C}$ is nonempty, closed, and convex,
$h$ is proper, convex, lower semicontinuous, and finite on $\mathcal{C}$, and $\mathcal{T}$ is
Lipschitz continuous and $h$-strongly pseudomonotone on $\mathcal{C}$. -/
theorem exists_mem_mviSolutionSet_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T) :
    ∃ cBar : H, cBar ∈ mviSolutionSet T h C := by
  classical
  obtain ⟨x₀, hx₀⟩ := hC_ne
  obtain ⟨R, hR, hcoer⟩ := coercivity_norm_sub_le_of_hStronglyPseudomonotone
    hh_prop hh_conv hh_lsc hfin hsp hx₀
  let B : Set H := C ∩ Metric.closedBall x₀ R
  have hx₀B : x₀ ∈ B := ⟨hx₀, Metric.mem_closedBall_self hR⟩
  have hB_cl : IsClosed B := hC_cl.inter Metric.isClosed_closedBall
  have hB_conv : Convex ℝ B := hC_conv.inter (convex_closedBall x₀ R)
  have hB_comp : IsCompact (toWeakSpace ℝ H '' B) := by
    have hcl_C : IsClosed (toWeakSpace ℝ H '' C) := by
      rw [← hC_cl.closure_eq, hC_conv.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have himg : toWeakSpace ℝ H '' B =
        (toWeakSpace ℝ H '' C) ∩ (toWeakSpace ℝ H '' Metric.closedBall x₀ R) :=
      Set.image_inter (toWeakSpace ℝ H).injective
    rw [himg]
    exact (InnerProductSpace.isCompact_toWeakSpace_closedBall x₀ R).inter_left hcl_C
  let W : H → Set H := fun z ↦
    {u ∈ B | 0 ≤ ⟪T z, z - u⟫_ℝ + ((h z).toReal - (h u).toReal)}
  have hW_closed : ∀ z : H, IsClosed (toWeakSpace ℝ H '' W z) :=
    fun z ↦ isClosed_toWeakSpace_dualMVISlice Set.inter_subset_left hB_cl hB_conv
      hh_prop hh_conv hh_lsc hfin z
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' B
  let X : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' C
  let Fset : WeakSpace ℝ H → Set (WeakSpace ℝ H) :=
    fun w ↦ toWeakSpace ℝ H '' W ((toWeakSpace ℝ H).symm w)
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ H x₀, mem_image_of_mem _ hx₀B⟩
  have hfip : ∀ A ⊆ X, A.Finite → A.Nonempty → (⋂ w ∈ A, (Fset w ∩ K)).Nonempty := by
    intro A hAX hAfin _
    let F' : Finset H := insert x₀ (hAfin.toFinset.image (toWeakSpace ℝ H).symm)
    have hF'C : (F' : Set H) ⊆ C := by
      intro y hy
      simp only [F', Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image,
        Finset.mem_coe, Finite.mem_toFinset] at hy
      rcases hy with rfl | ⟨w, hwA, rfl⟩
      · exact hx₀
      · obtain ⟨z, hzC, hz_eq⟩ := hAX hwA
        simpa [← hz_eq] using hzC
    obtain ⟨u, huB, hu_dual⟩ := exists_dualMVI_finite_convexHull hC_conv hh_prop hh_conv hh_lsc
      hfin hT_lip hsp hcoer hF'C (Finset.mem_insert_self x₀ _)
    refine ⟨toWeakSpace ℝ H u, mem_iInter₂.mpr fun w hwA ↦
      ⟨mem_image_of_mem _ ⟨huB, hu_dual _ (Finset.mem_insert_of_mem ?_)⟩,
        mem_image_of_mem _ huB⟩⟩
    exact Finset.mem_image.mpr ⟨w, hAfin.mem_toFinset.mpr hwA, rfl⟩
  obtain ⟨y, hyK, hy_all⟩ := exists_mem_forall_mem_of_isCompact_of_fip
    hK_ne hB_comp (fun w _ ↦ (hW_closed _).preimage continuous_subtype_val) hfip
  obtain ⟨cBar, hcBar_B, rfl⟩ := hyK
  have hminty : ∀ z ∈ C, 0 ≤ ⟪T z, z - cBar⟫_ℝ + ((h z).toReal - (h cBar).toReal) := by
    intro z hzC
    have hmem := hy_all (toWeakSpace ℝ H z) (mem_image_of_mem _ hzC)
    rw [LinearEquiv.symm_apply_apply] at hmem
    obtain ⟨u, huW, hu_eq⟩ := hmem
    have huc : u = cBar := (toWeakSpace ℝ H).injective hu_eq
    exact huc ▸ huW.2
  exact ⟨cBar, mem_mviSolutionSet_of_dualMVI hC_conv hh_prop hh_conv hfin hT_lip
    hcBar_B.1 hminty⟩

/-- Existence and uniqueness of the solution to MVI `(1.1)` under $h$-strong pseudomonotonicity
and Lipschitz continuity. -/
theorem existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T) :
    ∃! cBar : H, cBar ∈ mviSolutionSet T h C := by
  obtain ⟨cBar, hcBar⟩ := exists_mem_mviSolutionSet_of_hStronglyPseudomonotone
    hC_ne hC_cl hC_conv hh_prop hh_conv hh_lsc hfin hT_lip hsp
  exact ⟨cBar, hcBar,
    fun y hy ↦ mviSolutionSet_subsingleton_of_hStronglyPseudomonotone hsp hy hcBar⟩

/-- Key residual lower bound (Eq. `(3.26)`): Under $h$-strong pseudomonotonicity with
modulus $\mu > 0$ and $\beta$-Lipschitz continuity, every $x \in \mathcal{H}$ and
$\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$ satisfy
$\frac{\lambda \mu}{1 + \lambda(\mu + \beta)} \|x - \bar{c}\| \le \|x - y(x)\|$. -/
theorem norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C) (x : H) :
    ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) * ‖x - cBar‖ ≤
      ‖x - fbfAuxMap h T lam x‖ := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hμ : 0 < μ := hsp.1
  set y : H := fbfAuxMap h T lam x
  have hy_top : h y ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hh_prop hh_conv hh_lsc hlam _
  have hy_bot : h y ≠ ⊥ := hh_prop.ne_bot y
  have hy_C : y ∈ C := hdom y hy_top
  have hmvi := hcBar.2.2.2 y hy_C hy_bot hy_top
  have hstrong := hsp.2 cBar hcBar.1 y hy_C hcBar.2.1 hcBar.2.2.1 hy_bot hy_top hmvi
  rw [norm_sub_rev] at hstrong
  have hprox := inner_sub_proximalOp_le hh_prop hh_conv hh_lsc hlam
    (x - (lam : ℝ) • T x) hcBar.2.2.1
  change ⟪x - (lam : ℝ) • T x - y, cBar - y⟫_ℝ ≤
    (lam : ℝ) * ((h cBar).toReal - (h y).toReal) at hprox
  have hinner_Tx : ⟪T x, cBar - y⟫_ℝ ≤
      β * ‖x - y‖ * ‖y - cBar‖ + ((h y).toReal - (h cBar).toReal) - μ * ‖y - cBar‖ ^ 2 := by
    have hsplit : ⟪T x, cBar - y⟫_ℝ = ⟪T x - T y, cBar - y⟫_ℝ - ⟪T y, y - cBar⟫_ℝ := by
      have hcy : cBar - y = -(y - cBar) := by abel
      rw [inner_sub_left, hcy, inner_neg_right, inner_neg_right]
      ring
    have hcs : ⟪T x - T y, cBar - y⟫_ℝ ≤ ‖T x - T y‖ * ‖y - cBar‖ := by
      rw [show cBar - y = -(y - cBar) by abel, inner_neg_right]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hlip : ‖T x - T y‖ ≤ β * ‖x - y‖ := by
      have := hT_lip.dist_le_mul x y
      simpa [dist_eq_norm, Real.coe_toNNReal β hβ.le] using this
    have hmul : ‖T x - T y‖ * ‖y - cBar‖ ≤ (β * ‖x - y‖) * ‖y - cBar‖ :=
      mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    linarith
  have hlam_Tx : (lam : ℝ) * ⟪T x, cBar - y⟫_ℝ ≤
      (lam : ℝ) * β * ‖x - y‖ * ‖y - cBar‖ +
        (lam : ℝ) * ((h y).toReal - (h cBar).toReal) - (lam : ℝ) * μ * ‖y - cBar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinner_Tx hlam_pos.le
    linarith
  have hprox_split : ⟪x - y, cBar - y⟫_ℝ - (lam : ℝ) * ⟪T x, cBar - y⟫_ℝ ≤
      (lam : ℝ) * ((h cBar).toReal - (h y).toReal) := by
    have hvec : x - (lam : ℝ) • T x - y = (x - y) - (lam : ℝ) • T x := by module
    rwa [hvec, inner_sub_left, real_inner_smul_left] at hprox
  have hquad : (lam : ℝ) * μ * ‖y - cBar‖ ^ 2 ≤
      (1 + (lam : ℝ) * β) * ‖x - y‖ * ‖y - cBar‖ := by
    have hcs2 : ⟪x - y, y - cBar⟫_ℝ ≤ ‖x - y‖ * ‖y - cBar‖ := real_inner_le_norm _ _
    have hneg2 : ⟪x - y, cBar - y⟫_ℝ = -⟪x - y, y - cBar⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    linarith
  have hy_bound : ‖y - cBar‖ ≤ ((1 + (lam : ℝ) * β) / ((lam : ℝ) * μ)) * ‖x - y‖ := by
    rcases eq_or_ne ‖y - cBar‖ 0 with hy0 | hy_ne
    · rw [hy0]
      exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (norm_nonneg _)
    · have hy_pos : 0 < ‖y - cBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy_ne)
      have hlin : (lam : ℝ) * μ * ‖y - cBar‖ ≤ (1 + (lam : ℝ) * β) * ‖x - y‖ := by
        nlinarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' (mul_pos hlam_pos hμ)).mpr hlin
  have hx_tri : ‖x - cBar‖ ≤ ((1 + (lam : ℝ) * (μ + β)) / ((lam : ℝ) * μ)) * ‖x - y‖ := by
    have htri : ‖x - cBar‖ ≤ ‖x - y‖ + ‖y - cBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - cBar)
    have hsum : ‖x - y‖ + ((1 + (lam : ℝ) * β) / ((lam : ℝ) * μ)) * ‖x - y‖ =
        ((1 + (lam : ℝ) * (μ + β)) / ((lam : ℝ) * μ)) * ‖x - y‖ := by
      field_simp [(mul_pos hlam_pos hμ).ne']
      ring
    linarith
  have hden_pos : 0 < 1 + (lam : ℝ) * (μ + β) := by positivity
  have hnum_pos : 0 < (lam : ℝ) * μ := mul_pos hlam_pos hμ
  rw [div_mul_eq_mul_div] at hx_tri
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have h1 := (le_div_iff₀' hnum_pos).mp hx_tri
  linarith

omit [CompleteSpace H] in
private lemma locallyAC_trajectory_sub_const_stab {h : H → EReal} {T : H → H} {lam : ℝ≥0} {x₀ : H}
    {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) (cBar : H) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t - cBar) a b := by
  have hρ : 0 < b + 1 := by linarith
  have hx_ab : AbsolutelyContinuousOnInterval x a b := by
    refine (hx.1 (b + 1) hρ).mono ?_
    rw [uIcc_of_le hab, uIcc_of_le hρ.le]
    exact Icc_subset_Icc ha (by linarith)
  have hc_ab : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ cBar) a b :=
    (LipschitzWith.const cBar).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hx_ab.sub hc_ab

private lemma ae_deriv_norm_sub_sq_le_stab {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ ‖x s - cBar‖ ^ 2) t ≤
        -2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 := by
  filter_upwards [hx.2.1] with t ht
  have hsub : HasDerivAt (fun s ↦ x s - cBar) (fbfVectorField h T lam (x t)) t := by
    simpa using ht.sub_const cBar
  have hnorm_sq : HasDerivAt (fun s ↦ ‖x s - cBar‖ ^ 2)
      (2 * ⟪fbfVectorField h T lam (x t), x t - cBar⟫_ℝ) t := by
    have hinner := HasDerivAt.inner ℝ hsub hsub
    have hrewrite : (fun s ↦ ⟪x s - cBar, x s - cBar⟫_ℝ) = (fun s ↦ ‖x s - cBar‖ ^ 2) :=
      funext fun s ↦ real_inner_self_eq_norm_sq _
    rw [hrewrite, real_inner_comm] at hinner
    convert hinner using 1
    ring
  rw [hnorm_sq.deriv]
  have hdiss := inner_fbfVectorField_sub_le hA hlam hcBar (x t)
  linarith

/-- Theorem 3.7 (Exponential squared-norm decay): Under $h$-strong pseudomonotonicity with
modulus $\mu > 0$, $\beta$-Lipschitz continuity, and $0 < \lambda < \frac{1}{1 + \beta^2}$, every
strong global solution $x(t)$ satisfies
$\|x(t) - \bar{c}\|^2 \le \|x(0) - \bar{c}\|^2 e^{-\alpha t}$ for all $t \ge 0$, where
$\alpha = 2[1 - \lambda(1 + \beta^2)]
\left(\frac{\lambda \mu}{1 + \lambda(\mu + \beta)}\right)^2$. -/
theorem norm_sub_sq_le_exp_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - cBar‖ ^ 2 ≤ ‖x₀ - cBar‖ ^ 2 * Real.exp
      (-(2 * (1 - (lam : ℝ) * (1 + β ^ 2)) *
        ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) ^ 2) * t) := by
  have hLyap : HasMVILyapunovAssumptions C h T β :=
    ⟨hC_ne, hC_cl, hC_conv, ⟨cBar, hcBar⟩, hβ, hT_lip, hh_prop, hh_conv, hh_lsc, hdom, hfin,
      hsp.isHPseudomonotoneOnSet.hasGeneralMonotonicityOn⟩
  have hcoeff_pos : 0 < 1 - (lam : ℝ) * (1 + β ^ 2) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    linarith
  set κ : ℝ := (lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))
  set α : ℝ := 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * κ ^ 2
  have hκ_pos : 0 < κ := by
    have hμ : 0 < μ := hsp.1
    dsimp only [κ]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hφ_ac : ∀ a b, 0 ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (fun s ↦ ‖x s - cBar‖ ^ 2) a b :=
    fun a b ha hab ↦
      locallyAC_norm_sq (locallyAC_trajectory_sub_const_stab hx cBar) a b ha hab
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Ici 0),
      deriv (fun u ↦ ‖x u - cBar‖ ^ 2) s ≤ -α * ‖x s - cBar‖ ^ 2 + 0 := by
    filter_upwards [ae_deriv_norm_sub_sq_le_stab hLyap hlam hcBar hx] with s hs
    have hres_ge := norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone hh_prop hh_conv hh_lsc
      hdom hβ hT_lip hsp hlam hcBar (x s)
    have hsq_ge : κ ^ 2 * ‖x s - cBar‖ ^ 2 ≤ ‖x s - fbfAuxMap h T lam (x s)‖ ^ 2 := by
      have hmul := mul_self_le_mul_self (mul_nonneg hκ_pos.le (norm_nonneg _)) hres_ge
      nlinarith
    have hmul2 : α * ‖x s - cBar‖ ^ 2 ≤
        2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x s - fbfAuxMap h T lam (x s)‖ ^ 2 := by
      have hnonneg : 0 ≤ 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) := by positivity
      calc α * ‖x s - cBar‖ ^ 2
          = (2 * (1 - (lam : ℝ) * (1 + β ^ 2))) * (κ ^ 2 * ‖x s - cBar‖ ^ 2) := by
            dsimp only [α]; ring
        _ ≤ (2 * (1 - (lam : ℝ) * (1 + β ^ 2))) * ‖x s - fbfAuxMap h T lam (x s)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge hnonneg
    linarith
  have hgron := le_mul_exp_add_div_of_ae_deriv_le hφ_ac hα_pos le_rfl hderiv ht
  rw [hx.2.2, zero_div, add_zero] at hgron
  exact hgron

/-- Theorem 3.7 (Global exponential stability of the unique MVI solution): Under $h$-strong
pseudomonotonicity with modulus $\mu > 0$, $\beta$-Lipschitz continuity, and
$0 < \lambda < \frac{1}{1 + \beta^2}$, the unique solution $\bar{c}$ of MVI `(1.1)` is a
globally exponentially stable equilibrium point of the FBF dynamical system Eq. `(3.2)`. -/
theorem isGloballyExponentiallyStable_fbfVectorField {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C) :
    IsGloballyExponentiallyStable (fbfVectorField h T lam) cBar := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hlamβ : (lam : ℝ) * (Real.toNNReal β : ℝ) < 1 := by
    rw [Real.coe_toNNReal β hβ.le]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    nlinarith [sq_nonneg (β - 1)]
  have heq : IsEquilibriumPoint (fbfVectorField h T lam) cBar :=
    (mem_mviSolutionSet_iff_fbfVectorField_eq_zero hh_prop hh_conv hh_lsc hdom hlam hT_lip
      hlamβ cBar).mp hcBar
  set α : ℝ := 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) *
    ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) ^ 2
  have hcoeff_pos : 0 < 1 - (lam : ℝ) * (1 + β ^ 2) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    linarith
  have hμ : 0 < μ := hsp.1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  refine ⟨heq, 1, α / 2, zero_lt_one, half_pos hα_pos, fun ω hω t ht ↦ ?_⟩
  have hstrong_sol := isStrongGlobalFBFSol_of_isAutonomousFlowSol hh_prop hh_conv hh_lsc hlam
    hT_lip hω
  have hsq := norm_sub_sq_le_exp_of_hStronglyPseudomonotone hC_ne hC_cl hC_conv hh_prop hh_conv
    hh_lsc hdom hfin hβ hT_lip hsp hlam hlam_lt hcBar hstrong_sol ht
  have hrhs_eq : ‖ω 0 - cBar‖ ^ 2 * Real.exp (-α * t) =
      (1 * ‖ω 0 - cBar‖ * Real.exp (-(α / 2) * t)) ^ 2 := by
    have hexp_sq : Real.exp (-α * t) = (Real.exp (-(α / 2) * t)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [hexp_sq]; ring
  rw [hrhs_eq] at hsq
  have hnonneg : 0 ≤ 1 * ‖ω 0 - cBar‖ * Real.exp (-(α / 2) * t) := by positivity
  nlinarith [norm_nonneg (ω t - cBar)]

/-- Theorem 3.7 (Unconditional existence, uniqueness, and global exponential stability): Under
nonempty closed convex $\mathcal{C}$, proper convex lower semicontinuous $h$ finite on
$\mathcal{C}$ with $\mathrm{dom}\,h \subseteq \mathcal{C}$, $\beta$-Lipschitz $h$-strongly
pseudomonotone $\mathcal{T}$ on $\mathcal{C}$ with modulus $\mu > 0$, and
$0 < \lambda < \frac{1}{1 + \beta^2}$, there exists a unique solution
$\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$, and $\bar{c}$ is a globally exponentially
stable equilibrium point of Eq. `(3.2)` satisfying the exponential decay bound
$\|x(t) - \bar{c}\|^2 \le \|x_0 - \bar{c}\|^2 e^{-\alpha t}$ for all strong global solutions. -/
theorem existsUnique_isGloballyExponentiallyStable_fbfVectorField {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2)) :
    ∃! cBar : H, cBar ∈ mviSolutionSet T h C ∧
      IsGloballyExponentiallyStable (fbfVectorField h T lam) cBar ∧
      ∀ {x₀ : H} {x : ℝ → H}, IsStrongGlobalFBFSol h T lam x₀ x → ∀ {t : ℝ}, 0 ≤ t →
        ‖x t - cBar‖ ^ 2 ≤ ‖x₀ - cBar‖ ^ 2 * Real.exp
          (-(2 * (1 - (lam : ℝ) * (1 + β ^ 2)) *
            ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) ^ 2) * t) := by
  obtain ⟨cBar, hcBar, huniq⟩ := existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone
    hC_ne hC_cl hC_conv hh_prop hh_conv hh_lsc hfin hT_lip hsp
  refine ⟨cBar, ⟨hcBar, ?_, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  · exact isGloballyExponentiallyStable_fbfVectorField hC_ne hC_cl hC_conv hh_prop hh_conv
      hh_lsc hdom hfin hβ hT_lip hsp hlam hlam_lt hcBar
  · intro x₀ x hx t ht
    exact norm_sub_sq_le_exp_of_hStronglyPseudomonotone hC_ne hC_cl hC_conv hh_prop hh_conv
      hh_lsc hdom hfin hβ hT_lip hsp hlam hlam_lt hcBar hx ht

end GlobalExponentialStability

end Papers.arxiv_2511_18638
