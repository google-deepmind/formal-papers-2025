module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20219.StochasticPolyak

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Positive-Part Subdifferential Trichotomy and Uncapped `SPS_+` Convergence (Corollary 1)

Formalizes the first half of Appendix D (`sec:more_results`, `main.tex:1232-1289`) of Orabona and
D'Orazio (`arXiv:2505.20219v2`):
* Subdifferential trichotomy of `y ↦ max (f y - c) 0` (`main.tex:1252-1260`) and the resulting
  `L`-self-bounded subgradient norm bound `‖g_h‖ ^ 2 ≤ 2 * L * (h(x, ξ) + f(xStar, ξ) - f*(ξ))`
  for `SPS_+` (`main.tex:1261-1266`).
* **Corollary 1 (`main.tex:1235-1289`):** running uncapped Algorithm 1 (`γ = ∞`, formalized via
  `uncappedGenPolyakIter` using `detPolyakMap`) on `h = spsPlusTransform f xStar` achieves
  `E[F(\bar{x}_T)] - F(xStar) ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / T +
  √(2 * L * (F(xStar) - E[inf_x f(x, ξ)])) * ‖x₀ - xStar‖ / √T` simultaneously for the average
  expected suboptimality, the ergodic iterate average `\bar{x}_T = (1 / T) • ∑_{t < T} x_t`, and
  the best iterate `min_{t < T} F(x_t)`.

## Main declarations

* `Papers.arxiv_2505_20219.subdifferential_posPart_sub_of_lt`,
  `Papers.arxiv_2505_20219.subdifferential_posPart_sub_of_gt`,
  `Papers.arxiv_2505_20219.subdifferential_posPart_sub_of_eq`,
  `Papers.arxiv_2505_20219.subdifferential_posPart_sub_trichotomy`:
  exact subdifferential trichotomy of `max (f · - c) 0` (`main.tex:1252-1260`).
* `Papers.arxiv_2505_20219.spsPlusTransform_subgrad_norm_sq_le`:
  subgradient norm bound for `SPS_+` (`main.tex:1261-1266`).
* `Papers.arxiv_2505_20219.uncappedGenPolyakIter`,
  `Papers.arxiv_2505_20219.uncappedGenPolyakIter_def`,
  `Papers.arxiv_2505_20219.spsPlus_uncapped_pathwise_bound`,
  `Papers.arxiv_2505_20219.spsPlus_uncapped_convergence`:
  uncapped Algorithm 1 trajectory and Corollary 1 (`main.tex:1235-1289`).

## Source correspondence & notes

Read against `main.tex` (`arXiv:2505.20219v2`, lines 1232–1289).
In Corollary 1 (`main.tex:1240`), `\E[\sqrt{2L(F(\bx^\star)-\E[\inf_{\bx} f(\bx,\bxi)])}` has an
unclosed outer `\E[` macro around a deterministic constant (already integrated over `\bxi`, cf.
`main.tex:1280-1283`); the mathematical constant is
`√(2 * L * (F(xStar) - ∫ s, sInf (range (f · s)) ∂D))`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_20219

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

/-! ### Finite-sum integral helpers -/

section SumIntegralHelpers

private lemma integrable_sum_range' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) μ := by
  induction T with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    ∫ ω, (∑ t ∈ Finset.range T, f t ω) ∂μ = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hsum : Integrable (fun ω ↦ ∑ t ∈ Finset.range k, f t ω) μ :=
      integrable_sum_range' fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum (hf k (Nat.lt_succ_self k)),
      ih (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)), ← Finset.sum_range_succ]

end SumIntegralHelpers

/-! ### Subdifferential trichotomy of `max (f · - c) 0` and `SPS_+` norm bound -/

section PosPartSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- 1D ray slice `t ↦ f (x + t • v)` of any convex function `f : H → ℝ` is continuous on `ℝ`. -/
private lemma continuous_ray_of_convexOn {f : H → ℝ} (hconv : ConvexOn ℝ univ f) (x v : H) :
    Continuous (fun t : ℝ ↦ f (x + t • v)) := by
  have h1d : ConvexOn ℝ univ (fun t : ℝ ↦ f (x + t • v)) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hpt : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
      calc x + (a * s + b * t) • v
          = (a + b) • x + (a • (s • v) + b • (t • v)) := by
            rw [hab, one_smul, add_smul, mul_smul, mul_smul]
        _ = a • (x + s • v) + b • (x + t • v) := by rw [add_smul, smul_add, smul_add]; abel
    simpa only [smul_eq_mul, hpt] using hconv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hcont_on : ContinuousOn (fun t : ℝ ↦ f (x + t • v)) (interior (univ : Set ℝ)) :=
    h1d.continuousOn_interior
  rwa [interior_univ, continuousOn_univ] at hcont_on

/-- **Subdifferential of `max (f · - c) 0` when `f x < c` (`main.tex:1257`):**
if `f` is convex and `f x < c`, then `∂(max (f · - c) 0)(x) = {0}`. -/
theorem subdifferential_posPart_sub_of_lt {f : H → ℝ} {c : ℝ} {x : H}
    (hconv : ConvexOn ℝ univ f) (hlt : f x < c) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x = {0} := by
  ext g
  rw [mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff]
  have hx0 : max (f x - c) 0 = 0 := max_eq_right (by linarith)
  constructor
  · intro hg
    by_contra hgne
    have hcont := (continuous_ray_of_convexOn hconv x g).continuousAt (x := (0 : ℝ))
    have hlt0 : f (x + (0 : ℝ) • g) < c := by simpa using hlt
    have hev : ∀ᶠ t : ℝ in 𝓝 0, f (x + t • g) < c :=
      hcont.eventually (gt_mem_nhds hlt0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set t : ℝ := δ / 2
    have ht_pos : 0 < t := by positivity
    have hft : f (x + t • g) < c := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith)
    have hsub := hg (x + t • g)
    rw [hx0, zero_add, innerₗ_apply_apply, add_sub_cancel_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      max_eq_right (by linarith : f (x + t • g) - c ≤ 0)] at hsub
    have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgne)
    nlinarith
  · rintro rfl y
    rw [hx0, map_zero, zero_add]
    exact le_max_right _ 0

/-- **Subdifferential of `max (f · - c) 0` when `c < f x` (`main.tex:1256`):**
if `f` is convex and `c < f x`, then `∂(max (f · - c) 0)(x) = ∂f(x)`. -/
theorem subdifferential_posPart_sub_of_gt {f : H → ℝ} {c : ℝ} {x : H}
    (hconv : ConvexOn ℝ univ f) (hgt : c < f x) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x =
      TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x := by
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  have hx_pos : max (f x - c) 0 = f x - c := max_eq_left (by linarith)
  constructor
  · intro hg y
    have hcont := (continuous_ray_of_convexOn hconv x (y - x)).continuousAt (x := (0 : ℝ))
    have hgt0 : c < f (x + (0 : ℝ) • (y - x)) := by simpa using hgt
    have hev : ∀ᶠ t : ℝ in 𝓝 0, c < f (x + t • (y - x)) :=
      hcont.eventually (lt_mem_nhds hgt0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hft : c < f (x + t • (y - x)) := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (by linarith))
    have hsub := hg (x + t • (y - x))
    rw [hx_pos, add_sub_cancel_left, map_smul, LinearMap.smul_apply,
      max_eq_left (by linarith : 0 ≤ f (x + t • (y - x)) - c)] at hsub
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ x) (mem_univ y) (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    rw [← hcomb] at hcv
    simp only [smul_eq_mul] at hsub hcv
    have hmul : t * (innerₗ H (y - x) g) ≤ t * (f y - f x) := by linarith
    have hle := le_of_mul_le_mul_left hmul ht_pos
    linarith
  · intro hg y
    rw [hx_pos]
    exact (by linarith [hg y] : (f x - c) + innerₗ H (y - x) g ≤ f y - c).trans (le_max_left _ 0)

/-- Scaled subgradients `α • g` (`α ∈ [0, 1]`, `g ∈ ∂f(x)`) belong to `∂(max (f · - c) 0)(x)`
whenever `f x = c` (`main.tex:1258`, forward inclusion on general inner product spaces). -/
theorem smul_mem_subdifferential_posPart_sub_of_eq {f : H → ℝ} {c α : ℝ} {x g : H}
    (heq : f x = c) (hα : α ∈ Icc (0 : ℝ) 1)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    α • g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  have hx0 : max (f x - c) 0 = 0 := by simp [heq]
  rw [hx0, zero_add, map_smul]
  have hsub : innerₗ H (y - x) g ≤ f y - c := by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp hg y
    linarith [heq]
  have hmul : α * innerₗ H (y - x) g ≤ α * (f y - c) := mul_le_mul_of_nonneg_left hsub hα.1
  refine hmul.trans ?_
  by_cases hfy : 0 ≤ f y - c
  · exact (mul_le_of_le_one_left hfy hα.2).trans (le_max_left _ 0)
  ·exact (mul_nonpos_of_nonneg_of_nonpos hα.1 (le_of_not_ge hfy)).trans (le_max_right _ 0)

/-- **Subdifferential of `max (f · - c) 0` when `f x = c` (`main.tex:1258`):**
on a finite-dimensional real inner product space, for convex `f` with `f x = c`,
`∂(max (f · - c) 0)(x) = {z | ∃ α ∈ Icc 0 1, ∃ g ∈ ∂f(x), α • g = z}`. -/
theorem subdifferential_posPart_sub_of_eq [FiniteDimensional ℝ H] {f : H → ℝ} {c : ℝ} {x : H}
    (hconv : ConvexOn ℝ univ f) (heq : f x = c) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x =
      {z : H | ∃ α ∈ Icc (0 : ℝ) 1,
        ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x, α • g = z} := by
  set S := TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x
  set K : Set H := Set.image2 (· • ·) (Icc (0 : ℝ) 1) S
  change TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x = K
  apply Subset.antisymm
  · intro w hw
    by_contra hwK
    have hbot : ∀ y : H, (f y : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
    have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
      simpa [EReal.coe_le_coe_iff] using hconv.convex_epigraph
    have hS_ne : S.Nonempty := subdifferential_nonempty_of_convexOn_finiteDimensional hconv x
    obtain ⟨g₀, hg₀⟩ := hS_ne
    have h0_mem : (0 : H) ∈ K := ⟨0, ⟨le_rfl, zero_le_one⟩, g₀, hg₀, zero_smul ℝ g₀⟩
    have hK_ne : K.Nonempty := ⟨0, h0_mem⟩
    have hS_compact : IsCompact S := by
      have hsing : S = TauCeti.subgradientImage (innerₗ H) (fun y ↦ (f y : EReal)) {x} :=
        (TauCeti.subgradientImage_singleton (innerₗ H) (f := fun y ↦ (f y : EReal)) x).symm
      rw [hsing]
      exact TauCeti.isCompact_subgradientImage hepi hbot isCompact_singleton
        (by simp [interior_univ])
    have hK_compact : IsCompact K := by
      dsimp only [K]
      rw [← Set.image_prod]
      exact (isCompact_Icc.prod hS_compact).image (continuous_fst.smul continuous_snd)
    have hS_conv : Convex ℝ S := TauCeti.convex_subdifferential (innerₗ H) _ x
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨α₁, ⟨hα₁0, hα₁1⟩, g₁, hg₁, rfl⟩ _ ⟨α₂, ⟨hα₂0, hα₂1⟩, g₂, hg₂, rfl⟩ a b ha hb hab
      set β : ℝ := a * α₁ + b * α₂
      have hβ0 : 0 ≤ β := by positivity
      have hβ1 : β ≤ 1 := by dsimp only [β]; nlinarith
      rcases hβ0.eq_or_lt with hβ_eq | hβ_pos
      · have ha0 : a * α₁ = 0 := by dsimp only [β] at hβ_eq; nlinarith
        have hb0 : b * α₂ = 0 := by dsimp only [β] at hβ_eq; nlinarith
        rw [smul_smul, smul_smul, ha0, hb0, zero_smul, zero_smul, add_zero]
        exact h0_mem
      · refine ⟨β, ⟨hβ0, hβ1⟩, (a * α₁ / β) • g₁ + (b * α₂ / β) • g₂, ?_, ?_⟩
        · refine hS_conv hg₁ hg₂ (by positivity) (by positivity) ?_
          rw [← add_div]; exact div_self hβ_pos.ne'
        · dsimp only
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hβ_pos.ne',
            mul_div_cancel₀ _ hβ_pos.ne', ← smul_smul, ← smul_smul]
    obtain ⟨v, hvK, hproj⟩ :=
      exists_norm_eq_iInf_of_complete_convex hK_ne hK_compact.isComplete hK_conv w
    rw [norm_eq_iInf_iff_real_inner_le_zero hK_conv hvK] at hproj
    set d : H := w - v
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun hwv ↦ hwK (hwv ▸ hvK)
    have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    have hsep_lt : ⟪v, d⟫ < ⟪w, d⟫ := by
      have hid : ⟪w, d⟫ - ⟪v, d⟫ = ‖d‖ ^ 2 := by
        rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]
      linarith
    have hsep_K : ∀ k ∈ K, ⟪k, d⟫ ≤ ⟪v, d⟫ := fun k hk ↦ by
      have hp := hproj k hk
      rw [real_inner_comm] at hp
      have hid : ⟪k - v, d⟫ = ⟪k, d⟫ - ⟪v, d⟫ := inner_sub_left k v d
      linarith
    have hstep_seq : ∀ n : ℕ,
        ∃ gn ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal))
          (x + (1 / ((n : ℝ) + 1)) • d),
        ⟪w, d⟫ ≤ max ⟪gn, d⟫ 0 := fun n ↦ by
      set t : ℝ := 1 / ((n : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      obtain ⟨gn, hgn⟩ :=
        subdifferential_nonempty_of_convexOn_finiteDimensional hconv (x + t • d)
      refine ⟨gn, hgn, ?_⟩
      have hw_ineq := apply_add_inner_le_of_mem_subdifferential hw (x + t • d)
      have hx0 : max (f x - c) 0 = 0 := by simp [heq]
      rw [hx0, zero_add, add_sub_cancel_left, inner_smul_right] at hw_ineq
      have hgn_ineq := apply_add_inner_le_of_mem_subdifferential hgn x
      rw [show x - (x + t • d) = -(t • d) by abel, inner_neg_right, inner_smul_right, heq]
        at hgn_ineq
      have hmax_le : max (f (x + t • d) - c) 0 ≤ t * max ⟪gn, d⟫ 0 := by
        have h1 : f (x + t • d) - c ≤ t * ⟪gn, d⟫ := by linarith
        rcases le_total (f (x + t • d) - c) 0 with hle0 | hge0
        · rw [max_eq_right hle0]
          exact mul_nonneg ht_pos.le (le_max_right _ 0)
        · rw [max_eq_left hge0]
          exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) ht_pos.le)
      exact le_of_mul_le_mul_left (hw_ineq.trans hmax_le) ht_pos
    choose gn hgn_mem hgn_ineq using hstep_seq
    set G := {z : H × H | z.1 ∈ Metric.closedBall x ‖d‖ ∧
      z.2 ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) z.1}
    have hG_compact : IsCompact G :=
      TauCeti.isCompact_setOf_mem_subdifferential hepi hbot (isCompact_closedBall x ‖d‖)
        (by simp [interior_univ])
    have hu_mem : ∀ n : ℕ, (x + (1 / ((n : ℝ) + 1)) • d, gn n) ∈ G := fun n ↦ by
      refine ⟨?_, hgn_mem n⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hle1 : (1 / ((n : ℝ) + 1)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg d)).trans_eq (one_mul _)
    obtain ⟨⟨z₁, gStar⟩, hzG, φ, hφ_mono, hφ_lim⟩ := hG_compact.isSeqCompact hu_mem
    have h1_lim : Tendsto (fun n : ℕ ↦ x + (1 / ((φ n : ℝ) + 1)) • d) atTop (𝓝 x) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((φ n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.add (h0.smul_const d)
    have hz₁_eq : z₁ = x :=
      tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_lim) h1_lim
    have hgStar_S : gStar ∈ S := by dsimp only [S]; exact hz₁_eq ▸ hzG.2
    have hgStar_K : gStar ∈ K := ⟨1, ⟨zero_le_one, le_rfl⟩, gStar, hgStar_S, one_smul ℝ gStar⟩
    have h2_lim : Tendsto (fun n : ℕ ↦ gn (φ n)) atTop (𝓝 gStar) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hmax_lim : Tendsto (fun n : ℕ ↦ max ⟪gn (φ n), d⟫ 0) atTop (𝓝 (max ⟪gStar, d⟫ 0)) :=
      ((h2_lim.inner tendsto_const_nhds).max tendsto_const_nhds)
    have hw_le_max : ⟪w, d⟫ ≤ max ⟪gStar, d⟫ 0 :=
      ge_of_tendsto hmax_lim (Eventually.of_forall fun n ↦ hgn_ineq (φ n))
    have h0_le_v : 0 ≤ ⟪v, d⟫ := by simpa using hsep_K 0 h0_mem
    have hg_le_v : ⟪gStar, d⟫ ≤ ⟪v, d⟫ := hsep_K gStar hgStar_K
    have hmax_le_v : max ⟪gStar, d⟫ 0 ≤ ⟪v, d⟫ := max_le hg_le_v h0_le_v
    linarith
  · rintro _ ⟨α, hα, g, hg, rfl⟩
    exact smul_mem_subdifferential_posPart_sub_of_eq heq hα hg

/-- **Full subdifferential trichotomy of `max (f · - c) 0` (`main.tex:1252-1260`):**
on a finite-dimensional real inner product space, for convex `f`:
`∂(max (f · - c) 0)(x)` equals `{0}` if `f x < c`, `∂f(x)` if `c < f x`, and
`{α • g | α ∈ [0, 1], g ∈ ∂f(x)}` if `f x = c`. -/
theorem subdifferential_posPart_sub_trichotomy [FiniteDimensional ℝ H] {f : H → ℝ} (c : ℝ) {x : H}
    (hconv : ConvexOn ℝ univ f) :
    (f x < c →
      TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x = {0}) ∧
    (c < f x →
      TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x =
        TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) ∧
    (f x = c →
      TauCeti.subdifferential (innerₗ H) (fun y ↦ ((max (f y - c) 0 : ℝ) : EReal)) x =
        {z : H | ∃ α ∈ Icc (0 : ℝ) 1,
          ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x, α • g = z}) :=
  ⟨subdifferential_posPart_sub_of_lt hconv, subdifferential_posPart_sub_of_gt hconv,
    subdifferential_posPart_sub_of_eq hconv⟩

/-- **`SPS_+` subgradient norm-squared bound (`main.tex:1261-1266`):** for any convex
`L`-self-bounded function `f` whose subdifferential is nonempty everywhere (automatic when `H` is
finite-dimensional) and any reference point `xStar : H`, every subgradient
`g_h ∈ ∂(max (f · - f xStar) 0)(x)` satisfies
`‖g_h‖ ^ 2 ≤ 2 * L * (max (f x - f xStar) 0 + f xStar - sInf (range f))`. -/
theorem spsPlusTransform_subgrad_norm_sq_le {f : H → ℝ} {L : ℝ} {xStar x g_h : H}
    (hconv : ConvexOn ℝ univ f) (hsb : IsSelfBounded f L)
    (hsub_ne : ∀ y : H, (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y).Nonempty)
    (hg_h : g_h ∈ TauCeti.subdifferential (innerₗ H)
      (fun y ↦ ((max (f y - f xStar) 0 : ℝ) : EReal)) x) :
    ‖g_h‖ ^ 2 ≤ 2 * L * (max (f x - f xStar) 0 + f xStar - sInf (range f)) := by
  have hL_nn : 0 ≤ L := hsb.nonneg
  have hinf_le : sInf (range f) ≤ f xStar := csInf_le hsb.bddBelow (mem_range_self xStar)
  have hrhs_nn : 0 ≤ max (f x - f xStar) 0 + f xStar - sInf (range f) := by
    have h0 : 0 ≤ max (f x - f xStar) 0 := le_max_right _ 0
    linarith
  rcases eq_or_ne g_h 0 with rfl | hg_ne
  · rw [norm_zero, zero_pow two_ne_zero]
    positivity
  · rcases lt_trichotomy (f x) (f xStar) with hlt | heq | hgt
    · rw [subdifferential_posPart_sub_of_lt hconv hlt, mem_singleton_iff] at hg_h
      exact False.elim (hg_ne hg_h)
    · have hpt : ∀ t ∈ Ioi (0 : ℝ),
          ‖g_h‖ ^ 2 ≤ 2 * L * (f (x + t • g_h) - sInf (range f)) := fun t ht ↦ by
        have ht_pos : 0 < t := ht
        have hsub1 := apply_add_inner_le_of_mem_subdifferential hg_h (x + t • g_h)
        have hx0 : max (f x - f xStar) 0 = 0 := by simp [heq]
        rw [hx0, zero_add, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
          at hsub1
        have hgn_pos : 0 < ‖g_h‖ := norm_pos_iff.mpr hg_ne
        have hpos_lhs : 0 < t * ‖g_h‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hgn_pos)
        have hf_gt : 0 < f (x + t • g_h) - f xStar := by
          by_contra hle
          rw [max_eq_right (not_lt.mp hle)] at hsub1
          linarith
        rw [max_eq_left hf_gt.le] at hsub1
        obtain ⟨wt, hwt⟩ := hsub_ne (x + t • g_h)
        have hwt_ineq := apply_add_inner_le_of_mem_subdifferential hwt x
        rw [show x - (x + t • g_h) = -(t • g_h) by abel, inner_neg_right, inner_smul_right]
          at hwt_ineq
        have hcs : ⟪wt, g_h⟫ ≤ ‖wt‖ * ‖g_h‖ := real_inner_le_norm wt g_h
        have hmul_le : (t * ‖g_h‖) * ‖g_h‖ ≤ (t * ‖g_h‖) * ‖wt‖ := by
          calc (t * ‖g_h‖) * ‖g_h‖ = t * ‖g_h‖ ^ 2 := by ring
            _ ≤ f (x + t • g_h) - f xStar := hsub1
            _ = f (x + t • g_h) - f x := by rw [heq]
            _ ≤ t * ⟪wt, g_h⟫ := by linarith
            _ ≤ t * (‖wt‖ * ‖g_h‖) := mul_le_mul_of_nonneg_left hcs ht_pos.le
            _ = (t * ‖g_h‖) * ‖wt‖ := by ring
        have hnorm_le : ‖g_h‖ ≤ ‖wt‖ := le_of_mul_le_mul_left hmul_le (mul_pos ht_pos hgn_pos)
        exact (pow_le_pow_left₀ hgn_pos.le hnorm_le 2).trans (hsb.norm_sq_le hwt)
      have hcont_ray := continuous_ray_of_convexOn hconv x g_h
      have hlim_rhs : Tendsto (fun t : ℝ ↦ 2 * L * (f (x + t • g_h) - sInf (range f)))
          (𝓝[>] 0) (𝓝 (2 * L * (f x - sInf (range f)))) := by
        have hc : Continuous (fun t : ℝ ↦ 2 * L * (f (x + t • g_h) - sInf (range f))) :=
          continuous_const.mul (hcont_ray.sub continuous_const)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hlim := ge_of_tendsto hlim_rhs (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hpt))
      have hx0 : max (f x - f xStar) 0 = 0 := by simp [heq]
      rwa [hx0, zero_add, ← heq]
    · rw [subdifferential_posPart_sub_of_gt hconv hgt] at hg_h
      have h1 := hsb.norm_sq_le hg_h
      have hx_pos : max (f x - f xStar) 0 = f x - f xStar := max_eq_left (by linarith)
      rw [hx_pos, sub_add_cancel]
      exact h1

end PosPartSubdifferential

/-! ### Uncapped Algorithm 1 (`γ = ∞`) and Corollary 1 (`SPS_+` convergence) -/

section UncappedSPSPlus

/-- Uncapped Algorithm 1 (`γ = ∞`) iterate sequence `x_{t+1} = detPolyakMap (h · ξ_t) (G · ξ_t) x_t`
(`main.tex:1237`). -/
noncomputable def uncappedGenPolyakIter {H S : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (h : H → S → ℝ) (G : H → S → H) (ξ : ℕ → S) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ detPolyakMap (fun y ↦ h y (ξ t)) (fun y ↦ G y (ξ t)) x

/-- Defining formula for `uncappedGenPolyakIter`. -/
theorem uncappedGenPolyakIter_def {H S : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (h : H → S → ℝ) (G : H → S → H) (ξ : ℕ → S) (x₀ : H) (t : ℕ) :
    uncappedGenPolyakIter h G ξ x₀ t =
      Nat.rec x₀ (fun k x ↦ detPolyakMap (fun y ↦ h y (ξ k)) (fun y ↦ G y (ξ k)) x) t := by
  rfl

@[simp, grind =] theorem uncappedGenPolyakIter_zero {H S : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (h : H → S → ℝ) (G : H → S → H) (ξ : ℕ → S) (x₀ : H) :
    uncappedGenPolyakIter h G ξ x₀ 0 = x₀ := by
  rfl

@[simp, grind =] theorem uncappedGenPolyakIter_succ {H S : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (h : H → S → ℝ) (G : H → S → H) (ξ : ℕ → S) (x₀ : H) (t : ℕ) :
    uncappedGenPolyakIter h G ξ x₀ (t + 1) =
      detPolyakMap (fun y ↦ h y (ξ t)) (fun y ↦ G y (ξ t))
        (uncappedGenPolyakIter h G ξ x₀ t) := by
  rfl

private noncomputable def uncappedPrefixMap {H S : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (h : H → S → ℝ) (G : H → S → H) (x₀ : H) : (t : ℕ) → (Fin t → S) → H
  | 0, _ => x₀
  | t + 1, p =>
      let x := uncappedPrefixMap h G x₀ t (Fin.init p)
      let s := p (Fin.last t)
      detPolyakMap (fun y ↦ h y s) (fun y ↦ G y s) x

private lemma uncappedGenPolyakIter_eq_prefixMap {H S : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (h : H → S → ℝ) (G : H → S → H) (ξ : ℕ → S) (x₀ : H) (t : ℕ) :
    uncappedGenPolyakIter h G ξ x₀ t =
      uncappedPrefixMap h G x₀ t (fun i : Fin t ↦ ξ i.val) := by
  induction t with
  | zero => rfl
  | succ k ih => rw [uncappedGenPolyakIter_succ, ih]; rfl

private lemma measurable_detPolyakStep {H S : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace S]
    {h : H → S → ℝ} {G : H → S → H} (hh : Measurable (Function.uncurry h))
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : H × S ↦ detPolyakMap (fun y ↦ h y p.2) (fun y ↦ G y p.2) p.1) := by
  classical
  have heq : (fun p : H × S ↦ detPolyakMap (fun y ↦ h y p.2) (fun y ↦ G y p.2) p.1) =
      fun p : H × S ↦ if G p.1 p.2 = 0 then p.1
        else p.1 - (h p.1 p.2 / ‖G p.1 p.2‖ ^ 2) • G p.1 p.2 := by
    ext p; exact detPolyakMap_def (fun y ↦ h y p.2) (fun y ↦ G y p.2) p.1
  rw [heq]
  have hset : MeasurableSet {p : H × S | G p.1 p.2 = 0} := hG isClosed_singleton.measurableSet
  have hstep : Measurable (fun p : H × S ↦ p.1 - (h p.1 p.2 / ‖G p.1 p.2‖ ^ 2) • G p.1 p.2) :=
    measurable_fst.sub ((hh.div ((continuous_norm.measurable.comp hG).pow_const 2)).smul hG)
  exact Measurable.ite hset measurable_fst hstep

private lemma measurable_uncappedPrefixMap {H S : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace S]
    {h : H → S → ℝ} {G : H → S → H} (hh : Measurable (Function.uncurry h))
    (hG : Measurable (Function.uncurry G)) (x₀ : H) (t : ℕ) :
    Measurable (uncappedPrefixMap h G x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hinit : Measurable (fun p : Fin (k + 1) → S ↦ Fin.init p) :=
      Measurable.of_eval fun (i : Fin k) ↦ measurable_pi_apply i.castSucc
    have hlast : Measurable (fun p : Fin (k + 1) → S ↦ p (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    exact (measurable_detPolyakStep hh hG).comp ((ih.comp hinit).prodMk hlast)

/-- Measurability of the `t`-th iterate of `uncappedGenPolyakIter`. -/
theorem uncappedGenPolyakIter_measurable {H S Ω : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace S]
    [MeasurableSpace Ω] {h : H → S → ℝ} {G : H → S → H} {ξ : ℕ → Ω → S}
    (hh : Measurable (Function.uncurry h)) (hG : Measurable (Function.uncurry G))
    (hξ : ∀ k : ℕ, Measurable (ξ k)) (x₀ : H) (t : ℕ) :
    Measurable (fun ω ↦ uncappedGenPolyakIter h G (fun k ↦ ξ k ω) x₀ t) := by
  have heq : (fun ω ↦ uncappedGenPolyakIter h G (fun k ↦ ξ k ω) x₀ t) =
      fun ω ↦ uncappedPrefixMap h G x₀ t (fun i : Fin t ↦ ξ i.val ω) :=
    funext fun ω ↦ uncappedGenPolyakIter_eq_prefixMap h G (fun k ↦ ξ k ω) x₀ t
  rw [heq]
  exact (measurable_uncappedPrefixMap hh hG x₀ t).comp
    (Measurable.of_eval fun (i : Fin t) ↦ hξ i.val)

/-- Independence of `uncappedGenPolyakIter` at step `t` from the fresh sample `ξ_t`. -/
theorem uncappedGenPolyakIter_indepFun {H S Ω : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {h : H → S → ℝ} {G : H → S → H} {ξ : ℕ → Ω → S}
    (hh : Measurable (Function.uncurry h)) (hG : Measurable (Function.uncurry G))
    (hξ : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P) (x₀ : H) (t : ℕ) :
    (fun ω ↦ uncappedGenPolyakIter h G (fun k ↦ ξ k ω) x₀ t) ⟂ᵢ[P] (ξ t) := by
  let A : Finset ℕ := Finset.range t
  let B : Finset ℕ := {t}
  have hdisj : Disjoint A B := Finset.disjoint_singleton_right.mpr (by simp [A])
  have hAB := hindep.indepFun_finset A B hdisj hξ
  let φ : (A → S) → H := fun f ↦
    uncappedPrefixMap h G x₀ t (fun i : Fin t ↦ f ⟨i.val, Finset.mem_range.mpr i.isLt⟩)
  let ψ : (B → S) → S := fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
  have hφ : Measurable φ := (measurable_uncappedPrefixMap hh hG x₀ t).comp
    (Measurable.of_eval fun (i : Fin t) ↦
      measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : A))
  have hψ : Measurable ψ := measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : B)
  have hcomp := hAB.comp hφ hψ
  have heqL : φ ∘ (fun ω (i : A) ↦ ξ i ω) =
      fun ω ↦ uncappedGenPolyakIter h G (fun k ↦ ξ k ω) x₀ t :=
    funext fun ω ↦ (uncappedGenPolyakIter_eq_prefixMap h G (fun k ↦ ξ k ω) x₀ t).symm
  have heqR : ψ ∘ (fun ω (j : B) ↦ ξ j ω) = ξ t := rfl
  rwa [heqL, heqR] at hcomp

/-- **Corollary 1 pathwise inequality (`eq:lemma_sps_smooth_eq1`, `main.tex:1269-1273`):**
along any sample sequence `ξ : ℕ → S`, uncapped `SPS_+` (`uncappedGenPolyakIter` on
`h = spsPlusTransform f xStar`) satisfies `‖x_t - xStar‖ ≤ ‖x₀ - xStar‖` for all `t` and
`∑_{t < T} h_t(x_t) ^ 2 / (4 * L * (h_t(x_t) + f_t(xStar) - f_t*)) ≤ (1 / 2) * ‖x₀ - xStar‖ ^ 2`. -/
theorem spsPlus_uncapped_pathwise_bound {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} {f : H → S → ℝ} {G_h : H → S → H} {ξ_seq : ℕ → S} {x₀ xStar : H} (hL : 0 < L)
    (hconv : ∀ s : S, ConvexOn ℝ univ (fun y ↦ f y s))
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ f y s) L)
    (hsub_f_ne : ∀ (y : H) (s : S),
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z s : EReal)) y).Nonempty)
    (hG_h : ∀ (y : H) (s : S),
      G_h y s ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (spsPlusTransform f xStar z s : EReal)) y) :
    let h := spsPlusTransform f xStar
    let x := uncappedGenPolyakIter h G_h ξ_seq x₀
    (∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2) ∧
    (∀ T : ℕ,
      ∑ t ∈ Finset.range T,
          (h (x t) (ξ_seq t)) ^ 2 /
            (4 * L * (h (x t) (ξ_seq t) + f xStar (ξ_seq t) -
              sInf (range fun y ↦ f y (ξ_seq t)))) ≤
        (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) := by
  intro h x
  have hstep : ∀ t : ℕ,
      (h (x t) (ξ_seq t)) ^ 2 /
          (4 * L * (h (x t) (ξ_seq t) + f xStar (ξ_seq t) -
            sInf (range fun y ↦ f y (ξ_seq t)))) ≤
        (1 / 2 : ℝ) * ‖x t - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x (t + 1) - xStar‖ ^ 2 := fun t ↦ by
    set s : S := ξ_seq t
    set xt : H := x t
    set gt : H := G_h xt s
    have hxt1 : x (t + 1) = detPolyakMap (fun y ↦ h y s) (fun y ↦ G_h y s) xt :=
      uncappedGenPolyakIter_succ h G_h ξ_seq x₀ t
    have hgt_sub : gt ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) xt :=
      hG_h xt s
    have hh_nn : 0 ≤ h xt s := spsPlusTransform_nonneg f xStar xt s
    have hinf_le : sInf (range fun y ↦ f y s) ≤ f xStar s :=
      csInf_le (hsb s).bddBelow (mem_range_self xStar)
    by_cases hgt0 : gt = 0
    · have hx1_eq : x (t + 1) = xt := by
        rw [hxt1, detPolyakMap_of_eq_zero _ _ hgt0]
      have hh0 : h xt s = 0 := by
        have hsub0 := apply_add_inner_le_of_mem_subdifferential hgt_sub xStar
        rw [hgt0, inner_zero_left, add_zero, show h xStar s = 0 from spsPlusTransform_self _ _ _]
          at hsub0
        linarith
      rw [hx1_eq, hh0]
      norm_num
    · have hx1_eq : x (t + 1) = xt - (h xt s / ‖gt‖ ^ 2) • gt := by
        rw [hxt1, detPolyakMap_of_ne_zero _ _ hgt0]
      have hgn_sq : 0 < ‖gt‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgt0)
      have hsub_star : h xt s ≤ ⟪gt, xt - xStar⟫ := by
        have h1 := apply_add_inner_le_of_mem_subdifferential hgt_sub xStar
        rw [show xStar - xt = -(xt - xStar) by abel, inner_neg_right,
          show h xStar s = 0 from spsPlusTransform_self _ _ _] at h1
        linarith
      have hsq_exp : ‖x (t + 1) - xStar‖ ^ 2 =
          ‖xt - xStar‖ ^ 2 - 2 * (h xt s / ‖gt‖ ^ 2) * ⟪gt, xt - xStar⟫ +
            (h xt s) ^ 2 / ‖gt‖ ^ 2 := by
        rw [hx1_eq, show xt - (h xt s / ‖gt‖ ^ 2) • gt - xStar =
          (xt - xStar) - (h xt s / ‖gt‖ ^ 2) • gt by abel,
          norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul,
          Real.norm_of_nonneg (div_nonneg hh_nn hgn_sq.le), mul_pow]
        field_simp [hgn_sq.ne']
      have hdesc : (h xt s) ^ 2 / (2 * ‖gt‖ ^ 2) ≤
          (1 / 2 : ℝ) * ‖xt - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x (t + 1) - xStar‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsub_star
          (div_nonneg hh_nn hgn_sq.le : 0 ≤ h xt s / ‖gt‖ ^ 2)
        have hdiv2 : (h xt s / ‖gt‖ ^ 2) * h xt s = (h xt s) ^ 2 / ‖gt‖ ^ 2 := by ring
        have hdiv_half : (h xt s) ^ 2 / (2 * ‖gt‖ ^ 2) = (1 / 2 : ℝ) * ((h xt s) ^ 2 / ‖gt‖ ^ 2) :=
          by ring
        linarith
      rcases hh_nn.eq_or_lt with hh_eq0 | hh_pos
      · rw [← hh_eq0]
        have : (0 : ℝ) ^ 2 / (4 * L * (0 + f xStar s - sInf (range fun y ↦ f y s))) = 0 := by
          norm_num
        rw [this]
        exact (by positivity : (0 : ℝ) ≤ (h xt s) ^ 2 / (2 * ‖gt‖ ^ 2)).trans hdesc
      · have hgt_sub' : gt ∈ TauCeti.subdifferential (innerₗ H)
            (fun z ↦ ((max (f z s - f xStar s) 0 : ℝ) : EReal)) xt := by
          have hfun : (fun z ↦ (h z s : EReal)) =
              fun z ↦ ((max (f z s - f xStar s) 0 : ℝ) : EReal) :=
            funext fun z ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (spsPlusTransform_def f xStar z s)
          rwa [hfun] at hgt_sub
        have hnorm_bound : ‖gt‖ ^ 2 ≤
            2 * L * (h xt s + f xStar s - sInf (range fun y ↦ f y s)) := by
          dsimp only [h]; rw [spsPlusTransform_def]
          exact spsPlusTransform_subgrad_norm_sq_le (hconv s) (hsb s) (fun y ↦ hsub_f_ne y s)
            hgt_sub'
        refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_).trans hdesc
        linarith
  have hnorm_mono : ∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := fun t ↦ by
    induction t with
    | zero => simp [x]
    | succ k ih =>
      have hk := hstep k
      have hnn : 0 ≤ (h (x k) (ξ_seq k)) ^ 2 /
          (4 * L * (h (x k) (ξ_seq k) + f xStar (ξ_seq k) -
            sInf (range fun y ↦ f y (ξ_seq k)))) := by
        have h1 : 0 ≤ h (x k) (ξ_seq k) := spsPlusTransform_nonneg _ _ _ _
        have h2 : sInf (range fun y ↦ f y (ξ_seq k)) ≤ f xStar (ξ_seq k) :=
          csInf_le (hsb (ξ_seq k)).bddBelow (mem_range_self xStar)
        exact div_nonneg (sq_nonneg _) (by nlinarith)
      linarith
  refine ⟨hnorm_mono, fun T ↦ ?_⟩
  have htel : ∑ t ∈ Finset.range T,
      ((h (x t) (ξ_seq t)) ^ 2 /
        (4 * L * (h (x t) (ξ_seq t) + f xStar (ξ_seq t) -
          sInf (range fun y ↦ f y (ξ_seq t))))) ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x T - xStar‖ ^ 2 := by
    induction T with
    | zero => simp [x]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep k]
  linarith [sq_nonneg ‖x T - xStar‖]

/-- Pointwise quadratic domination for `f` and `spsPlusTransform f xStar` under
`L`-self-boundedness: `|f y s - f xStar s| ≤ 3 * L * ‖y - xStar‖ ^ 2 + (f xStar s - f_s*)`. -/
private lemma abs_sub_le_of_selfBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {L : ℝ} {xStar y : H} (hsb : IsSelfBounded f L)
    (hsub_ne : ∀ z : H, (TauCeti.subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty) :
    |f y - f xStar| ≤ 3 * L * ‖y - xStar‖ ^ 2 + (f xStar - sInf (range f)) := by
  have hL : 0 ≤ L := hsb.nonneg
  set δ : ℝ := f xStar - sInf (range f)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (csInf_le hsb.bddBelow (mem_range_self xStar))
  set d : ℝ := ‖y - xStar‖
  have hd : 0 ≤ d := norm_nonneg _
  rw [abs_le]
  constructor
  · obtain ⟨g₀, hg₀⟩ := hsub_ne xStar
    have h1 := apply_add_inner_le_of_mem_subdifferential hg₀ y
    have hcs : |⟪g₀, y - xStar⟫| ≤ ‖g₀‖ * d := abs_real_inner_le_norm g₀ (y - xStar)
    have hgn : ‖g₀‖ ^ 2 ≤ 2 * L * δ := hsb.norm_sq_le hg₀
    have hprod : (‖g₀‖ * d) ^ 2 ≤ (δ + L * d ^ 2 / 2) ^ 2 := by
      calc (‖g₀‖ * d) ^ 2 = ‖g₀‖ ^ 2 * d ^ 2 := mul_pow _ _ 2
        _ ≤ (2 * L * δ) * d ^ 2 := mul_le_mul_of_nonneg_right hgn (sq_nonneg d)
        _ ≤ (δ + L * d ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (δ - L * d ^ 2 / 2)]
    have hle : ‖g₀‖ * d ≤ δ + L * d ^ 2 / 2 := by
      have hr_nn : 0 ≤ δ + L * d ^ 2 / 2 := by positivity
      by_contra! hlt
      nlinarith [mul_nonneg (norm_nonneg g₀) hd]
    have hneg_cs : -(‖g₀‖ * d) ≤ ⟪g₀, y - xStar⟫ := (abs_le.mp hcs).1
    linarith [mul_nonneg hL (sq_nonneg d)]
  · by_cases hpos : f y - f xStar ≤ 0
    · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hL) (sq_nonneg d)]
    · push Not at hpos
      obtain ⟨gy, hgy⟩ := hsub_ne y
      have h1 := apply_add_inner_le_of_mem_subdifferential hgy xStar
      rw [show xStar - y = -(y - xStar) by abel, inner_neg_right] at h1
      have hle_cs : f y - f xStar ≤ ‖gy‖ * d :=
        (by linarith : f y - f xStar ≤ ⟪gy, y - xStar⟫).trans (real_inner_le_norm _ _)
      have hgn : ‖gy‖ ^ 2 ≤ 2 * L * ((f y - f xStar) + δ) := by
        have h2 := hsb.norm_sq_le hgy
        have heq : f y - sInf (range f) = (f y - f xStar) + δ := by dsimp only [δ]; ring
        rwa [heq] at h2
      have hsq : (f y - f xStar) ^ 2 ≤ 2 * L * ((f y - f xStar) + δ) * d ^ 2 :=
        (pow_le_pow_left₀ hpos.le hle_cs 2).trans
          (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hgn (sq_nonneg d))
      by_contra! hgt
      nlinarith [sq_nonneg ((f y - f xStar) - L * d ^ 2), sq_nonneg (δ - L * d ^ 2)]

/-- Sedrakyan / Cauchy–Schwarz expectation bound (`main.tex:1275-1282`): for nonnegative
integrable `X, Δ : Ω → ℝ` (`0 < L`) with `E[X] = m` and `E[Δ] = σ`,
`m ^ 2 / (4 * L * (m + σ)) ≤ E[X ^ 2 / (4 * L * (X + Δ))]`. -/
private lemma expectation_ratio_sq_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Δ : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hX_nn : ∀ ω : Ω, 0 ≤ X ω) (hΔ_nn : ∀ ω : Ω, 0 ≤ Δ ω)
    (hX_int : Integrable X P) (hΔ_int : Integrable Δ P) :
    Integrable (fun ω ↦ (X ω) ^ 2 / (4 * L * (X ω + Δ ω))) P ∧
      (∫ ω, X ω ∂P) ^ 2 / (4 * L * ((∫ ω, X ω ∂P) + ∫ ω, Δ ω ∂P)) ≤
        ∫ ω, (X ω) ^ 2 / (4 * L * (X ω + Δ ω)) ∂P := by
  have hmeas_q : AEStronglyMeasurable (fun ω ↦ (X ω) ^ 2 / (4 * L * (X ω + Δ ω))) P :=
    (hX_int.aestronglyMeasurable.pow 2).div₀
      ((hX_int.aestronglyMeasurable.add hΔ_int.aestronglyMeasurable).const_mul (4 * L))
  have hdom_q : ∀ ω : Ω, 0 ≤ (X ω) ^ 2 / (4 * L * (X ω + Δ ω)) ∧
      (X ω) ^ 2 / (4 * L * (X ω + Δ ω)) ≤ X ω / (4 * L) := fun ω ↦ by
    have hx := hX_nn ω
    have hδ := hΔ_nn ω
    refine ⟨div_nonneg (sq_nonneg _) (by positivity), ?_⟩
    rcases hx.eq_or_lt with hx0 | hx_pos
    · rw [← hx0]; norm_num
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_pos hL hx_pos).le hδ]
  have hq_int : Integrable (fun ω ↦ (X ω) ^ 2 / (4 * L * (X ω + Δ ω))) P :=
    Integrable.mono' (hX_int.div_const (4 * L)) hmeas_q
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hdom_q ω).1]; exact (hdom_q ω).2)
  refine ⟨hq_int, ?_⟩
  set m : ℝ := ∫ ω, X ω ∂P
  set σ : ℝ := ∫ ω, Δ ω ∂P
  have hm_nn : 0 ≤ m := integral_nonneg hX_nn
  have hσ_nn : 0 ≤ σ := integral_nonneg hΔ_nn
  rcases (add_nonneg hm_nn hσ_nn).eq_or_lt with hsum0 | hsum_pos
  · have hm0 : m = 0 := by linarith
    rw [hm0, zero_pow two_ne_zero, zero_div]
    exact integral_nonneg fun ω ↦ (hdom_q ω).1
  · rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
    · have hΔ_ae : Δ =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg hΔ_nn hΔ_int).mp hσ0.symm
      have hcongr : (fun ω ↦ (X ω) ^ 2 / (4 * L * (X ω + Δ ω))) =ᵐ[P]
          fun ω ↦ X ω / (4 * L) := by
        filter_upwards [hΔ_ae] with ω hω
        rw [show Δ ω = 0 from hω, add_zero]
        rcases eq_or_ne (X ω) 0 with hx0 | hxne
        · rw [hx0]; norm_num
        · field_simp [hL.ne', hxne]
      rw [← hσ0, add_zero, integral_congr_ae hcongr, integral_div]
      dsimp only [m]
      have hm_pos : 0 < m := by linarith
      exact le_of_eq (by field_simp [hL.ne', hm_pos.ne'])
    · set c : ℝ := m / (m + σ)
      have hc_nn : 0 ≤ c := div_nonneg hm_nn hsum_pos.le
      have hpt : ∀ ω : Ω, (2 * c * X ω - c ^ 2 * (X ω + Δ ω)) / (4 * L) ≤
          (X ω) ^ 2 / (4 * L * (X ω + Δ ω)) := fun ω ↦ by
        have hx := hX_nn ω
        have hδ := hΔ_nn ω
        rcases (add_nonneg hx hδ).eq_or_lt with hy0 | hy_pos
        · have hx0 : X ω = 0 := by linarith
          have hδ0 : Δ ω = 0 := by linarith
          rw [hx0, hδ0]; norm_num
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (X ω - c * (X ω + Δ ω))]
      set Y_sum : Ω → ℝ := fun ω ↦ X ω + Δ ω
      have hY_int : Integrable Y_sum P := hX_int.add hΔ_int
      have hint_lhs : Integrable
          (fun ω ↦ (2 * c * X ω - c ^ 2 * Y_sum ω) / (4 * L)) P :=
        (((hX_int.const_mul (2 * c)).sub (hY_int.const_mul (c ^ 2))).div_const (4 * L))
      have hineq := integral_mono hint_lhs hq_int hpt
      rw [integral_div, integral_sub (hX_int.const_mul (2 * c)) (hY_int.const_mul (c ^ 2)),
        integral_const_mul, integral_const_mul] at hineq
      have hY_exp : ∫ ω, Y_sum ω ∂P = m + σ := integral_add hX_int hΔ_int
      rw [hY_exp] at hineq
      have hident : (2 * c * m - c ^ 2 * (m + σ)) / (4 * L) = m ^ 2 / (4 * L * (m + σ)) := by
        dsimp only [c]
        field_simp [hL.ne', hsum_pos.ne']
        ring
      rwa [hident] at hineq

/-- **Corollary 1 (`main.tex:1235-1289`):** for convex `L`-self-bounded component losses
`f(·, s)` (`0 < L`, `0 < T`) on a finite-dimensional real inner product space (or any separable
real inner product space with nonempty `∂_x f`), global minimizer `xStar` of `F(x) = E_D[f(x, ξ)]`,
and `h = spsPlusTransform f xStar`, running uncapped Algorithm 1 (`uncappedGenPolyakIter`) yields
`≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / T + √(2 * L * (F(xStar) - E_D[inf_x f(x, ξ)])) * ‖x₀ - xStar‖ / √T`
simultaneously for:
1. the average expected gap `(1 / T) * ∑_{t < T} (E[F(x_t)] - F(xStar))`,
2. the ergodic average iterate `E[F((1 / T) • ∑_{t < T} x_t)] - F(xStar)`, and
3. the best-iterate suboptimality `E[min_{t < T} F(x_t)] - F(xStar)`. -/
theorem spsPlus_uncapped_convergence {H S Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure S}
    [IsProbabilityMeasure D] {L : ℝ} {f : H → S → ℝ} {G_h : H → S → H} {ξ : ℕ → Ω → S}
    {x₀ xStar : H} {T : ℕ} (hL : 0 < L) (hT : 0 < T)
    (hf_meas : Measurable (Function.uncurry f)) (hG_meas : Measurable (Function.uncurry G_h))
    (hconv : ∀ s : S, ConvexOn ℝ univ (fun y ↦ f y s))
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ f y s) L)
    (hsub_f_ne : ∀ (y : H) (s : S),
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z s : EReal)) y).Nonempty)
    (hmin_F : IsMinOn (expectedObj f D) univ xStar)
    (hG_sub : ∀ (y : H) (s : S),
      G_h y s ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (spsPlusTransform f xStar z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P)
    (hint_star : Integrable (fun s ↦ f xStar s) D)
    (hint_inf : Integrable (fun s ↦ sInf (range fun y ↦ f y s)) D) :
    let h := spsPlusTransform f xStar
    let F := expectedObj f D
    let x := fun t ω ↦ uncappedGenPolyakIter h G_h (fun k ↦ ξ k ω) x₀ t
    let σStar : ℝ := F xStar - ∫ s, sInf (range fun y ↦ f y s) ∂D
    let bound : ℝ := 2 * L * ‖x₀ - xStar‖ ^ 2 / T +
      Real.sqrt (2 * L * σStar) * ‖x₀ - xStar‖ / Real.sqrt T
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (∫ ω, F (x t ω) ∂P - F xStar) ≤ bound ∧
    (∫ ω, F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) ∂P - F xStar) ≤ bound ∧
    (∫ ω, (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
      (fun t ↦ F (x t ω)) ∂P - F xStar) ≤ bound := by
  intro h F x σStar bound
  set δ_s : S → ℝ := fun s ↦ f xStar s - sInf (range fun y ↦ f y s)
  have hδ_nn : ∀ s : S, 0 ≤ δ_s s := fun s ↦
    sub_nonneg.mpr (csInf_le (hsb s).bddBelow (mem_range_self xStar))
  have hint_δ : Integrable δ_s D := hint_star.sub hint_inf
  have hσ_eq : σStar = ∫ s, δ_s s ∂D := by
    dsimp only [σStar, F, δ_s]
    rw [expectedObj_def, integral_sub hint_star hint_inf]
  have hσ_nn : 0 ≤ σStar := hσ_eq ▸ integral_nonneg hδ_nn
  have hint_f_y : ∀ y : H, Integrable (fun s ↦ f y s) D := fun y ↦ by
    have hdom : Integrable (fun s ↦ |f xStar s| + (3 * L * ‖y - xStar‖ ^ 2 + δ_s s)) D :=
      hint_star.norm.add ((integrable_const _).add hint_δ)
    refine Integrable.mono' hdom
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]
    have habs := abs_sub_le_of_selfBounded (xStar := xStar) (y := y) (hsb s) (fun z ↦ hsub_f_ne z s)
    have htri : |f y s| ≤ |f xStar s| + |f y s - f xStar s| := by
      simpa using abs_add_le (f xStar s) (f y s - f xStar s)
    dsimp only [δ_s] at habs ⊢
    linarith
  have hexpObj_eq : ∀ {g : H → S → ℝ}, expectedObj g D = fun y ↦ ∫ s, g y s ∂D :=
    fun {g} ↦ funext fun y ↦ expectedObj_def g D y
  have hh_meas : Measurable (Function.uncurry h) := by
    have heq : Function.uncurry h =
        fun p : H × S ↦ max (f p.1 p.2 - f xStar p.2) 0 := by
      ext ⟨y, s⟩; exact spsPlusTransform_def f xStar y s
    rw [heq]
    exact (hf_meas.sub (hf_meas.comp (measurable_const.prodMk measurable_snd))).max
      measurable_const
  have hpath_all : ∀ ω : Ω,
      (∀ t : ℕ, ‖x t ω - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2) ∧
      (∀ K : ℕ,
        ∑ t ∈ Finset.range K,
            (h (x t ω) (ξ t ω)) ^ 2 /
              (4 * L * (h (x t ω) (ξ t ω) + f xStar (ξ t ω) -
                sInf (range fun y ↦ f y (ξ t ω)))) ≤
          (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) := fun ω ↦
    spsPlus_uncapped_pathwise_bound hL hconv hsb hsub_f_ne hG_sub
  have hx_meas : ∀ t : ℕ, Measurable (x t) := fun t ↦
    uncappedGenPolyakIter_measurable hh_meas hG_meas hξ_meas x₀ t
  have hstep_int : ∀ t : ℕ,
      Integrable (fun ω ↦ h (x t ω) (ξ t ω)) P ∧
      Integrable (fun ω ↦ expectedObj h D (x t ω)) P ∧
      Integrable (fun ω ↦ F (x t ω)) P ∧
      ∫ ω, h (x t ω) (ξ t ω) ∂P = ∫ ω, expectedObj h D (x t ω) ∂P := fun t ↦ by
    have hX_law : HasLaw (x t) (P.map (x t)) P := hasLaw_map (hx_meas t).aemeasurable
    have hmap_prob : IsProbabilityMeasure (P.map (x t)) :=
      (Measure.isProbabilityMeasure_map_iff (hx_meas t).aemeasurable).mpr ‹_›
    have hnorm_map : Integrable (fun y : H ↦ ‖y - xStar‖ ^ 2) (P.map (x t)) := by
      have hcont_sq : Continuous (fun y : H ↦ ‖y - xStar‖ ^ 2) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
      refine (integrable_map_measure hcont_sq.measurable.aestronglyMeasurable
        (hx_meas t).aemeasurable).mpr ?_
      refine Integrable.mono' (integrable_const (‖x₀ - xStar‖ ^ 2))
        ((continuous_norm.measurable.comp ((hx_meas t).sub measurable_const)).pow_const 2
          |>.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hpath_all ω).1 t
    have hdom_h_prod : Integrable
        (fun p : H × S ↦ 3 * L * ‖p.1 - xStar‖ ^ 2 + δ_s p.2) ((P.map (x t)).prod D) :=
      ((hnorm_map.const_mul (3 * L)).comp_fst D).add (hint_δ.comp_snd (P.map (x t)))
    have hint_h_prod : Integrable (Function.uncurry h) ((P.map (x t)).prod D) := by
      refine Integrable.mono' hdom_h_prod hh_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      change ‖spsPlusTransform f xStar p.1 p.2‖ ≤ 3 * L * ‖p.1 - xStar‖ ^ 2 + δ_s p.2
      rw [Real.norm_of_nonneg (spsPlusTransform_nonneg f xStar p.1 p.2), spsPlusTransform_def]
      have habs := abs_sub_le_of_selfBounded (xStar := xStar) (y := p.1) (hsb p.2)
        (fun z ↦ hsub_f_ne z p.2)
      refine max_le ?_ (add_nonneg (by positivity) (hδ_nn p.2))
      exact (le_abs_self _).trans habs
    have hdom_f_prod : Integrable
        (fun p : H × S ↦ |f xStar p.2| + (3 * L * ‖p.1 - xStar‖ ^ 2 + δ_s p.2))
        ((P.map (x t)).prod D) :=
      (hint_star.norm.comp_snd (P.map (x t))).add hdom_h_prod
    have hint_f_prod : Integrable (Function.uncurry f) ((P.map (x t)).prod D) := by
      refine Integrable.mono' hdom_f_prod hf_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      change ‖f p.1 p.2‖ ≤ |f xStar p.2| + (3 * L * ‖p.1 - xStar‖ ^ 2 + δ_s p.2)
      rw [Real.norm_eq_abs]
      have habs := abs_sub_le_of_selfBounded (xStar := xStar) (y := p.1) (hsb p.2)
        (fun z ↦ hsub_f_ne z p.2)
      have htri : |f p.1 p.2| ≤ |f xStar p.2| + |f p.1 p.2 - f xStar p.2| := by
        simpa using abs_add_le (f xStar p.2) (f p.1 p.2 - f xStar p.2)
      linarith
    have hindep_t := uncappedGenPolyakIter_indepFun hh_meas hG_meas hξ_meas hindep x₀ t
    have hjoint_law : HasLaw (fun ω ↦ (x t ω, ξ t ω)) ((P.map (x t)).prod D) P :=
      hindep_t.hasLaw_prod hX_law (hlaw t)
    have hint_sample : Integrable (fun ω ↦ h (x t ω) (ξ t ω)) P :=
      hjoint_law.integrable_comp hint_h_prod
    have hint_H : Integrable (fun ω ↦ expectedObj h D (x t ω)) P :=
      hX_law.integrable_comp (hexpObj_eq ▸ hint_h_prod.integral_prod_left)
    have hint_F_map : Integrable F (P.map (x t)) := by
      dsimp only [F]
      rw [hexpObj_eq]
      exact hint_f_prod.integral_prod_left
    have hint_F : Integrable (fun ω ↦ F (x t ω)) P :=
      hX_law.integrable_comp hint_F_map
    have hH_meas : StronglyMeasurable (expectedObj h D) :=
      hexpObj_eq ▸ hh_meas.stronglyMeasurable.integral_prod_right
    have heq : ∫ ω, h (x t ω) (ξ t ω) ∂P = ∫ ω, expectedObj h D (x t ω) ∂P := by
      calc ∫ ω, h (x t ω) (ξ t ω) ∂P
          = ∫ p, Function.uncurry h p ∂((P.map (x t)).prod D) :=
            hjoint_law.integral_comp hh_meas.stronglyMeasurable.aestronglyMeasurable
        _ = ∫ y, (∫ s, h y s ∂D) ∂(P.map (x t)) := integral_prod (Function.uncurry h) hint_h_prod
        _ = ∫ y, expectedObj h D y ∂(P.map (x t)) := by simp_rw [expectedObj_def]
        _ = ∫ ω, expectedObj h D (x t ω) ∂P :=
            (hX_law.integral_comp hH_meas.aestronglyMeasurable).symm
    exact ⟨hint_sample, hint_H, hint_F, heq⟩
  set m : ℕ → ℝ := fun t ↦ ∫ ω, expectedObj h D (x t ω) ∂P
  have hm_nn : ∀ t : ℕ, 0 ≤ m t := fun t ↦
    integral_nonneg fun ω ↦ by
      rw [expectedObj_def]
      exact integral_nonneg fun s ↦ spsPlusTransform_nonneg f xStar _ s
  have hint_δ_ξ : ∀ t : ℕ, Integrable (fun ω ↦ δ_s (ξ t ω)) P := fun t ↦
    (hlaw t).integrable_comp hint_δ
  have hexp_δ_ξ : ∀ t : ℕ, ∫ ω, δ_s (ξ t ω) ∂P = σStar := fun t ↦ by
    have hδ_meas : AEStronglyMeasurable δ_s D := hint_δ.aestronglyMeasurable
    rw [hσ_eq]
    exact (hlaw t).integral_comp hδ_meas
  have hsum_ratio_le :
      ∑ t ∈ Finset.range T, (m t) ^ 2 / (4 * L * (m t + σStar)) ≤
        (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    have hterm := fun t : ℕ ↦ expectation_ratio_sq_ge hL
      (fun ω ↦ spsPlusTransform_nonneg f xStar (x t ω) (ξ t ω))
      (fun ω ↦ hδ_nn (ξ t ω)) (hstep_int t).1 (hint_δ_ξ t)
    have hsum_le1 : ∑ t ∈ Finset.range T, (m t) ^ 2 / (4 * L * (m t + σStar)) ≤
        ∑ t ∈ Finset.range T, ∫ ω, (h (x t ω) (ξ t ω)) ^ 2 /
          (4 * L * (h (x t ω) (ξ t ω) + δ_s (ξ t ω))) ∂P := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have ht := (hterm t).2
      rwa [(hstep_int t).2.2.2, hexp_δ_ξ t] at ht
    have hpath_T : ∀ ω : Ω,
        ∑ t ∈ Finset.range T, (h (x t ω) (ξ t ω)) ^ 2 /
          (4 * L * (h (x t ω) (ξ t ω) + δ_s (ξ t ω))) ≤
          (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := fun ω ↦ by
      simpa only [δ_s, add_sub_assoc] using (hpath_all ω).2 T
    have hint_sum := integrable_sum_range' (T := T) fun t _ ↦ (hterm t).1
    have hint_mono := integral_mono hint_sum (integrable_const _) hpath_T
    rw [integral_sum_range' (fun t _ ↦ (hterm t).1), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hint_mono
    exact hsum_le1.trans hint_mono
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set M : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, m t
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hm_nn t)
  have hM_bound : M ≤ bound := by
    rcases (add_nonneg hM_nn hσ_nn).eq_or_lt with h0 | hpos_Mσ
    · have hM0 : M = 0 := by linarith
      rw [hM0]; dsimp only [bound]; positivity
    · rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
      · have hsum_lin : ∑ t ∈ Finset.range T, m t / (4 * L) ≤ (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
          refine (le_of_eq ?_).trans hsum_ratio_le
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← hσ0, add_zero]
          rcases eq_or_ne (m t) 0 with hmt0 | hmt_ne
          · rw [hmt0]; norm_num
          · field_simp [hL.ne', hmt_ne]
        rw [← Finset.sum_div] at hsum_lin
        have hsum_le : ∑ t ∈ Finset.range T, m t ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hsum_lin (by positivity : 0 ≤ 4 * L)
          rw [mul_div_cancel₀ _ (by positivity : 4 * L ≠ 0)] at hm
          linarith
        have hM_le1 : M ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / T := by
          dsimp only [M]
          have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (T : ℝ))
          rwa [show (1 / (T : ℝ)) * (2 * L * ‖x₀ - xStar‖ ^ 2) =
            2 * L * ‖x₀ - xStar‖ ^ 2 / T by ring] at hm
        refine hM_le1.trans ?_
        dsimp only [bound]; rw [← hσ0, mul_zero, Real.sqrt_zero, zero_mul, zero_div, add_zero]
      · set S_m : ℝ := ∑ t ∈ Finset.range T, m t
        set S_y : ℝ := ∑ t ∈ Finset.range T, (m t + σStar)
        have hSy_eq : S_y = S_m + (T : ℝ) * σStar := by
          dsimp only [S_y, S_m]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hSm_nn : 0 ≤ S_m := Finset.sum_nonneg fun t _ ↦ hm_nn t
        have hSy_pos : 0 < S_y := by rw [hSy_eq]; positivity
        set c : ℝ := S_m / S_y
        have hsed : S_m ^ 2 / (4 * L * S_y) ≤
            ∑ t ∈ Finset.range T, (m t) ^ 2 / (4 * L * (m t + σStar)) := by
          have hpt : ∀ t ∈ Finset.range T,
              (2 * c * m t - c ^ 2 * (m t + σStar)) / (4 * L) ≤
                (m t) ^ 2 / (4 * L * (m t + σStar)) := fun t _ ↦ by
            have hy_pos : 0 < m t + σStar := add_pos_of_nonneg_of_pos (hm_nn t) hσ_pos
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (m t - c * (m t + σStar))]
          have hsum := Finset.sum_le_sum hpt
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
          have hid : (2 * c * S_m - c ^ 2 * S_y) / (4 * L) = S_m ^ 2 / (4 * L * S_y) := by
            dsimp only [c]; field_simp [hL.ne', hSy_pos.ne']; ring
          rwa [hid] at hsum
        have hM_quad : M ^ 2 / (4 * L * (M + σStar)) ≤ ‖x₀ - xStar‖ ^ 2 / (2 * T) := by
          have h1 : M ^ 2 / (4 * L * (M + σStar)) =
              (1 / (T : ℝ)) * (S_m ^ 2 / (4 * L * S_y)) := by
            have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
            have h4L_ne : 4 * L * S_y ≠ 0 := by positivity
            have hM_div : M = S_m / (T : ℝ) := one_div_mul_eq_div (T : ℝ) S_m
            have hM_add : M + σStar = S_y / (T : ℝ) := by
              rw [hM_div, hSy_eq, add_div, mul_div_cancel_left₀ _ hT_ne]
            rw [hM_add, hM_div, div_pow,
              div_eq_iff (by positivity : 4 * L * (S_y / (T : ℝ)) ≠ 0),
              div_eq_iff (pow_ne_zero 2 hT_ne)]
            calc S_m ^ 2
                = (S_m ^ 2 / (4 * L * S_y)) * (4 * L * S_y) :=
                    (div_mul_cancel₀ _ h4L_ne).symm
              _ = ((1 / (T : ℝ)) * (T : ℝ)) * ((S_m ^ 2 / (4 * L * S_y)) * (4 * L * S_y)) := by
                    rw [one_div_mul_cancel hT_ne, one_mul]
              _ = ((1 / (T : ℝ)) * (S_m ^ 2 / (4 * L * S_y))) *
                    (4 * L * ((S_y / (T : ℝ)) * (T : ℝ))) * (T : ℝ) := by
                    rw [div_mul_cancel₀ S_y hT_ne]; ring
              _ = (1 / (T : ℝ)) * (S_m ^ 2 / (4 * L * S_y)) *
                    (4 * L * (S_y / (T : ℝ))) * (T : ℝ) ^ 2 := by ring
          rw [h1]
          have hm := mul_le_mul_of_nonneg_left (hsed.trans hsum_ratio_le)
            (by positivity : 0 ≤ 1 / (T : ℝ))
          linarith [show (1 / (T : ℝ)) * ((1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) =
            ‖x₀ - xStar‖ ^ 2 / (2 * T) by ring]
        set A : ℝ := 2 * L * ‖x₀ - xStar‖ ^ 2 / T
        have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
        have hquad_ineq : M ^ 2 ≤ A * (M + σStar) := by
          have hden : 0 < 4 * L * (M + σStar) := by positivity
          have hm := (div_le_iff₀ hden).mp hM_quad
          have hr : ‖x₀ - xStar‖ ^ 2 / (2 * T) * (4 * L * (M + σStar)) = A * (M + σStar) := by
            dsimp only [A]; field_simp [hT_pos.ne']; ring
          linarith
        have hsq_le : (M - A / 2) ^ 2 ≤ (Real.sqrt (A * σStar) + A / 2) ^ 2 := by
          have hsqA : (Real.sqrt (A * σStar)) ^ 2 = A * σStar :=
            Real.sq_sqrt (mul_nonneg hA_nn hσ_nn)
          have hnn_rt : 0 ≤ Real.sqrt (A * σStar) * A := mul_nonneg (Real.sqrt_nonneg _) hA_nn
          nlinarith
        have hM_le_A : M ≤ A + Real.sqrt (A * σStar) := by
          by_contra! hgt
          have hpos_r : 0 ≤ Real.sqrt (A * σStar) + A / 2 := by positivity
          nlinarith
        have hrt_eq : Real.sqrt (A * σStar) =
            Real.sqrt (2 * L * σStar) * ‖x₀ - xStar‖ / Real.sqrt T := by
          dsimp only [A]
          have hrew : 2 * L * ‖x₀ - xStar‖ ^ 2 / T * σStar =
              (2 * L * σStar) * ‖x₀ - xStar‖ ^ 2 / T := by ring
          rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (norm_nonneg _)]
        dsimp only [bound]
        linarith
  have hF_le_H : ∀ y : H, F y - F xStar ≤ expectedObj h D y := fun y ↦
    (expectedObj_spsPlusTransform_bounds (hint_f_y y) hint_star).2
  have hF_conv : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
    dsimp only [F]
    rw [expectedObj_def, expectedObj_def, expectedObj_def]
    have hpt : ∀ s : S, f (a • y + b • z) s ≤ a * f y s + b * f z s := fun s ↦ by
      simpa only [smul_eq_mul] using (hconv s).2 (mem_univ y) (mem_univ z) ha hb hab
    have hm := integral_mono (hint_f_y (a • y + b • z))
      (((hint_f_y y).const_mul a).add ((hint_f_y z).const_mul b)) hpt
    simp only [Pi.add_apply] at hm
    rwa [integral_add ((hint_f_y y).const_mul a) ((hint_f_y z).const_mul b),
      integral_const_mul, integral_const_mul] at hm
  have havg_gap_le : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (∫ ω, F (x t ω) ∂P - F xStar) ≤ M := by
    dsimp only [M, m]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
    have hc : F xStar = ∫ _ : Ω, F xStar ∂P := by rw [integral_const, probReal_univ, one_smul]
    rw [hc, ← integral_sub (hstep_int t).2.2.1 (integrable_const _)]
    exact integral_mono ((hstep_int t).2.2.1.sub (integrable_const _)) (hstep_int t).2.1
      fun ω ↦ hF_le_H (x t ω)
  have hbar_meas : Measurable (fun ω : Ω ↦ (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) := by
    have hsum_m : ∀ k : ℕ, Measurable (fun ω : Ω ↦ ∑ t ∈ Finset.range k, x t ω) := fun k ↦ by
      induction k with
      | zero => exact measurable_const
      | succ j ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hx_meas j)
    exact (hsum_m T).const_smul (1 / (T : ℝ))
  have hF_smeas : StronglyMeasurable F := by
    dsimp only [F]; rw [hexpObj_eq]; exact hf_meas.stronglyMeasurable.integral_prod_right
  have hbar_pt : ∀ ω : Ω,
      0 ≤ F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) - F xStar ∧
      F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) - F xStar ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (F (x t ω) - F xStar) := fun ω ↦ by
    refine ⟨sub_nonneg.mpr (hmin_F (mem_univ _)), ?_⟩
    have hj := hF_conv.map_sum_le (t := Finset.range T) (w := fun _ ↦ 1 / (T : ℝ))
      (p := fun t ↦ x t ω) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hT_pos.ne'])
      (fun _ _ ↦ mem_univ _)
    rw [← Finset.smul_sum] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hsum_sub : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (F (x t ω) - F xStar) =
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, F (x t ω)) - F xStar := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']
    rw [hsum_sub]
    linarith
  have hint_fgap : ∀ t : ℕ, Integrable (fun ω : Ω ↦ F (x t ω) - F xStar) P := fun t ↦
    (hstep_int t).2.2.1.sub (integrable_const (F xStar))
  have hint_sum_gap : Integrable
      (fun ω : Ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (F (x t ω) - F xStar)) P :=
    (integrable_sum_range' fun t _ ↦ hint_fgap t).const_mul _
  have hint_bar_gap : Integrable
      (fun ω : Ω ↦ F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) - F xStar) P := by
    refine Integrable.mono' hint_sum_gap
      ((hF_smeas.measurable.comp hbar_meas).sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hbar_pt ω).1]
    exact (hbar_pt ω).2
  have hint_bar : Integrable
      (fun ω : Ω ↦ F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω)) P :=
    (hint_bar_gap.add (integrable_const (F xStar))).congr
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  have hergodic_le : (∫ ω, F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) ∂P - F xStar) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (∫ ω, F (x t ω) ∂P - F xStar) := by
    have hlhs : ∫ ω, F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) ∂P - F xStar =
        ∫ ω, (F ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω) - F xStar) ∂P := by
      rw [integral_sub hint_bar (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hlhs]
    have hm := integral_mono hint_bar_gap hint_sum_gap fun ω ↦ (hbar_pt ω).2
    rw [integral_const_mul, integral_sum_range' (fun t _ ↦ hint_fgap t)] at hm
    refine hm.trans_eq (congrArg ((1 / (T : ℝ)) * ·) (Finset.sum_congr rfl fun t _ ↦ ?_))
    rw [integral_sub (hstep_int t).2.2.1 (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hne_T : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hinf_meas : Measurable
      (fun ω : Ω ↦ (Finset.range T).inf' hne_T (fun t ↦ F (x t ω))) := by
    have hm_k : ∀ (k : ℕ) (hk : (Finset.range (k + 1)).Nonempty),
        Measurable (fun ω : Ω ↦ (Finset.range (k + 1)).inf' hk (fun t ↦ F (x t ω))) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have heq : (fun ω : Ω ↦ (Finset.range 1).inf' hk (fun t ↦ F (x t ω))) =
            fun ω ↦ F (x 0 ω) := funext fun ω ↦ by simp
        rw [heq]; exact hF_smeas.measurable.comp (hx_meas 0)
      | succ j ih =>
        intro hk
        have hj_ne : (Finset.range (j + 1)).Nonempty := by simp
        have heq : (fun ω : Ω ↦ (Finset.range (j + 2)).inf' hk (fun t ↦ F (x t ω))) =
            fun ω ↦ min ((Finset.range (j + 1)).inf' hj_ne (fun t ↦ F (x t ω)))
              (F (x (j + 1) ω)) := funext fun ω ↦ by
          apply le_antisymm
          · rw [le_min_iff]
            exact ⟨Finset.le_inf' hj_ne _ fun t ht ↦ Finset.inf'_le _
                (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))),
              Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self (j + 1)))⟩
          · rw [Finset.le_inf'_iff]
            intro t ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp ht) with hlt | rfl
            · exact min_le_of_left_le (Finset.inf'_le _ (Finset.mem_range.mpr hlt))
            · exact min_le_right _ _
        rw [heq]
        exact (ih hj_ne).min (hF_smeas.measurable.comp (hx_meas (j + 1)))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    exact hm_k k hne_T
  have hbest_pt : ∀ ω : Ω,
      0 ≤ (Finset.range T).inf' hne_T (fun t ↦ F (x t ω)) - F xStar ∧
      (Finset.range T).inf' hne_T (fun t ↦ F (x t ω)) - F xStar ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (F (x t ω) - F xStar) := fun ω ↦ by
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, Finset.le_inf'_iff]
      intro t _; exact hmin_F (mem_univ _)
    · have hle_each : ∀ t ∈ Finset.range T,
          (Finset.range T).inf' hne_T (fun k ↦ F (x k ω)) - F xStar ≤ F (x t ω) - F xStar :=
        fun t ht ↦ sub_le_sub_right (Finset.inf'_le _ ht) _
      have hsum := Finset.sum_le_sum hle_each
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (T : ℝ))
      rwa [show (1 / (T : ℝ)) * ((T : ℝ) *
        ((Finset.range T).inf' hne_T (fun k ↦ F (x k ω)) - F xStar)) =
        (Finset.range T).inf' hne_T (fun k ↦ F (x k ω)) - F xStar by field_simp [hT_pos.ne']] at hm
  have hint_best_gap : Integrable
      (fun ω : Ω ↦ (Finset.range T).inf' hne_T (fun t ↦ F (x t ω)) - F xStar) P := by
    refine Integrable.mono' hint_sum_gap
      (hinf_meas.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hbest_pt ω).1]
    exact (hbest_pt ω).2
  have hint_best : Integrable
      (fun ω : Ω ↦ (Finset.range T).inf' hne_T (fun t ↦ F (x t ω))) P :=
    (hint_best_gap.add (integrable_const (F xStar))).congr
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  have hbest_le :
      (∫ ω, (Finset.range T).inf' hne_T (fun t ↦ F (x t ω)) ∂P - F xStar) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (∫ ω, F (x t ω) ∂P - F xStar) := by
    have hlhs : ∫ ω, (Finset.range T).inf' hne_T (fun t ↦ F (x t ω)) ∂P - F xStar =
        ∫ ω, ((Finset.range T).inf' hne_T (fun t ↦ F (x t ω)) - F xStar) ∂P := by
      rw [integral_sub hint_best (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hlhs]
    have hm := integral_mono hint_best_gap hint_sum_gap fun ω ↦ (hbest_pt ω).2
    rw [integral_const_mul, integral_sum_range' (fun t _ ↦ hint_fgap t)] at hm
    refine hm.trans_eq (congrArg ((1 / (T : ℝ)) * ·) (Finset.sum_congr rfl fun t _ ↦ ?_))
    rw [integral_sub (hstep_int t).2.2.1 (integrable_const _), integral_const, probReal_univ,
      one_smul]
  exact ⟨havg_gap_le.trans hM_bound,
    hergodic_le.trans (havg_gap_le.trans hM_bound),
    hbest_le.trans (havg_gap_le.trans hM_bound)⟩

end UncappedSPSPlus

end Papers.arxiv_2505_20219

end
