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

public import Papers.arxiv_2505_20219.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen

/-!
# Generalized Surrogate Functions, Approximate LSUC, and Pathwise Regret Bounds

Formalizes the generalized nonnegative surrogate objective $\psi(x) = \frac{1}{2} h(x)^2$, its
convexity and subdifferential chain rule, approximate local star upper curvature (LSUC), the
one-step approximate-LSUC descent lemma, and deterministic pathwise / online-regret guarantees for
Algorithm 1 (`genPolyakStep` / `genPolyakIter`).

## Main declarations

* `Papers.arxiv_2505_20219.convexOn_genSurrogate`,
  `Papers.arxiv_2505_20219.smul_mem_subdifferential_genSurrogate`,
  `Papers.arxiv_2505_20219.mem_subdifferential_genSurrogate_iff`,
  `Papers.arxiv_2505_20219.subdifferential_genSurrogate_eq_singleton_zero`: convexity and full
  subdifferential characterization of $\psi = \frac{1}{2} h^2$.
* `Papers.arxiv_2505_20219.not_hasApproxLSUCAt_norm_grad`: counterexample showing the literal
  `‖g‖`-LSUC statement fails on $h(x) = 2|x|$.
* `Papers.arxiv_2505_20219.hasApproxLSUCAtSubgrad_genSurrogate`,
  `Papers.arxiv_2505_20219.hasApproxLSUCAt_genSurrogate_of_differentiableAt`,
  `Papers.arxiv_2505_20219.hasApproxLSUCAt_genSurrogate_of_norm_sq_le`: sharp repaired
  approximate `‖g‖^2`-LSUC bounds for induced subgradients, differentiable points, zero
  subgradients, and bounded-subgradient points.
* `Papers.arxiv_2505_20219.one_step_approxLSUC_descent`: one-step descent under approximate LSUC.
* `Papers.arxiv_2505_20219.genPolyak_pathwise_master_step`,
  `Papers.arxiv_2505_20219.genPolyak_pathwise_selfBounded_step_sq`,
  `Papers.arxiv_2505_20219.genPolyak_pathwise_selfBounded_sum_one`,
  `Papers.arxiv_2505_20219.genPolyak_pathwise_selfBounded_sum_two`,
  `Papers.arxiv_2505_20219.genPolyak_pathwise_lipschitz_avg`: pathwise and online-regret bounds
  for `genPolyakStep`.

## Source correspondence

Read against `main.tex` (`arXiv:2505.20219v2`):

* Section 5 (`main.tex:369-440`): generalized surrogate $\psi = \frac{1}{2} h^2$, Lemma 2
  (`main.tex:397-422`), and Lemma 3 (`\label{lemma:master_revised}`, `main.tex:426-435`).
* Remark 3 and Appendix C (`main.tex:527-529`, `1104-1160`, `1204-1210`): pathwise master step,
  $L$-self-bounded regret sums, $G$-Lipschitz average bound, and quadratic-growth recursion step.

## Formalization Notes

Lemma 2 (`main.tex:398`) literally states `‖g‖`-LSUC instead of `‖g‖^2`-LSUC (the proof at
`main.tex:414` uses `\frac{1}{2 \|g\|^2}`) and omits qualification on the induced subgradient
`h(x) • g` with `g ≠ 0`. Both issues are documented in `README.md#formalization-notes` and
witnessed by `Papers.arxiv_2505_20219.not_hasApproxLSUCAt_norm_grad`.
-/

public section

namespace Papers.arxiv_2505_20219

open Filter Set
open scoped RealInnerProductSpace Topology

/-! ### Convexity and subdifferential calculus for `genSurrogate` -/

section GenSurrogateSubdiff

/-- If `h : H → ℝ` is convex and everywhere nonnegative, then `genSurrogate h` is convex. -/
theorem convexOn_genSurrogate {H : Type*} [AddCommMonoid H] [Module ℝ H] {h : H → ℝ}
    (hconv : ConvexOn ℝ univ h) (hnonneg : ∀ x : H, 0 ≤ h x) :
    ConvexOn ℝ univ (genSurrogate h) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [genSurrogate_def, smul_eq_mul]
  have h1 : h (a • x + b • y) ≤ a * h x + b * h y := by
    simpa only [smul_eq_mul] using hconv.2 hx hy ha hb hab
  have hsq1 := pow_le_pow_left₀ (hnonneg _) h1 2
  have hdiff : a * (h x) ^ 2 + b * (h y) ^ 2 - (a * h x + b * h y) ^ 2 =
      a * b * (h x - h y) ^ 2 := by
    calc a * (h x) ^ 2 + b * (h y) ^ 2 - (a * h x + b * h y) ^ 2
        = (a + b) * (a * (h x) ^ 2 + b * (h y) ^ 2) - (a * h x + b * h y) ^ 2 := by
          rw [hab, one_mul]
      _ = a * b * (h x - h y) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (h x - h y))]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma apply_le_of_zero_mem_subdifferential {f : H → ℝ} {x : H}
    (hg : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (y : H) : f x ≤ f y := by
  have h1 := apply_add_inner_le_of_mem_subdifferential hg y
  rw [inner_zero_left, add_zero] at h1; exact h1

/-- Subgradient chain rule for `genSurrogate`: whenever `0 ≤ h x` and `g ∈ ∂h(x)`, the scaled
vector `(h x) • g` belongs to `∂(genSurrogate h)(x)`. -/
theorem smul_mem_subdifferential_genSurrogate {h : H → ℝ} {x g : H} (hx : 0 ≤ h x)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x) :
    (h x) • g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (genSurrogate h z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro y
  have hg_ineq := apply_add_inner_le_of_mem_subdifferential hg y
  have hmul : h x * ⟪g, y - x⟫ ≤ h x * (h y - h x) := mul_le_mul_of_nonneg_left (by linarith) hx
  have hdiff : genSurrogate h y - genSurrogate h x =
      h x * (h y - h x) + (1 / 2 : ℝ) * (h y - h x) ^ 2 := by simp only [genSurrogate_def]; ring
  rw [innerₗ_apply_apply, real_inner_comm, real_inner_smul_left]
  linarith [sq_nonneg (h y - h x)]

private lemma inner_le_mul_sub_of_mem_subdifferential_genSurrogate {h : H → ℝ}
    (hconv : ConvexOn ℝ univ h) {x h₀ : H} (hx : 0 < h x)
    (hh₀ : h₀ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (genSurrogate h z : EReal)) x)
    (z : H) : ⟪h₀, z - x⟫ ≤ h x * (h z - h x) := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap (k := ℝ) x z
  let φ : ℝ → ℝ := h ∘ L
  have hφ_cont : Continuous φ :=
    continuousOn_univ.mp ((hconv.comp_affineMap L).continuousOn isOpen_univ)
  have hφ_tend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (h x)) := by
    rw [← show φ 0 = h x by simp [φ, L]]
    exact hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_tend : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (φ t + h x) * (h z - h x))
      (𝓝[>] (0 : ℝ)) (𝓝 (h x * (h z - h x))) := by
    rw [show h x * (h z - h x) = (1 / 2 : ℝ) * (h x + h x) * (h z - h x) by ring]
    exact ((hφ_tend.add tendsto_const_nhds).const_mul (1 / 2 : ℝ)).mul_const (h z - h x)
  have h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ⟪h₀, z - x⟫ ≤ (1 / 2 : ℝ) * (φ t + h x) * (h z - h x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hφ_tend.eventually (Ioi_mem_nhds hx)]
      with t ht hφt
    have hsub := apply_add_inner_le_of_mem_subdifferential hh₀ (L t)
    rw [show L t - x = t • (z - x) by simp [L, AffineMap.lineMap_apply_module'],
      real_inner_smul_right] at hsub
    have h_conv_t : φ t ≤ (1 - t) * h x + t * h z := by
      dsimp only [φ, Function.comp_apply, L]; rw [AffineMap.lineMap_apply_module]
      simpa only [smul_eq_mul] using
        hconv.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have h_mul := mul_le_mul_of_nonneg_left (show φ t - h x ≤ t * (h z - h x) by linarith)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (φ t + h x))
    have h_alg : genSurrogate h (L t) - genSurrogate h x =
        (1 / 2 : ℝ) * (φ t + h x) * (φ t - h x) := by
      simp only [genSurrogate_def, φ, Function.comp_apply]; ring
    exact le_of_mul_le_mul_left (by linarith) ht.1
  exact ge_of_tendsto h_tend h_ev

/-- Complete subdifferential characterization of `genSurrogate h` at points where `0 < h x`:
every subgradient of `genSurrogate h` at `x` has the form `(h x) • g` for some `g ∈ ∂h(x)`. -/
theorem mem_subdifferential_genSurrogate_iff {h : H → ℝ} (hconv : ConvexOn ℝ univ h)
    {x h₀ : H} (hx : 0 < h x) :
    h₀ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (genSurrogate h z : EReal)) x ↔
      ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x, h₀ = (h x) • g := by
  refine ⟨fun hh₀ ↦ ⟨(h x)⁻¹ • h₀, ?_, (smul_inv_smul₀ hx.ne' h₀).symm⟩, ?_⟩
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_comm, real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left
      (inner_le_mul_sub_of_mem_subdifferential_genSurrogate hconv hx hh₀ z) (inv_nonneg.2 hx.le)
    rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul] at hmul; linarith
  · rintro ⟨g, hg, rfl⟩; exact smul_mem_subdifferential_genSurrogate hx.le hg

/-- At any zero `h x = 0` of a convex function `h`, the subdifferential of `genSurrogate h` at `x`
is `{0}`. -/
theorem subdifferential_genSurrogate_eq_singleton_zero {h : H → ℝ} (hconv : ConvexOn ℝ univ h)
    {x : H} (hx : h x = 0) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (genSurrogate h z : EReal)) x = {0} := by
  ext h₀; rw [mem_singleton_iff]; constructor
  · intro hh₀; by_contra hne
    let φ : ℝ → ℝ := fun t : ℝ ↦ h (x + t • h₀)
    let C : ℝ := max |φ 1| |φ (-1)|
    have hφ_conv : ConvexOn ℝ univ φ := by
      have heq : φ = h ∘ AffineMap.lineMap (k := ℝ) x (x + h₀) := by
        ext s; dsimp only [φ, Function.comp_apply]
        rw [AffineMap.lineMap_apply_module]; congr 1; module
      rw [heq]; exact hconv.comp_affineMap (AffineMap.lineMap (k := ℝ) x (x + h₀))
    have hφ0 : φ 0 = 0 := by simp [φ, hx]
    have hnorm_pos : 0 < ‖h₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
    let t : ℝ := min (1 / 2) (‖h₀‖ ^ 2 / (C ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hnorm_pos (by positivity))
    have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h_upp : φ t ≤ t * C := by
      have hc := hφ_conv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
        (sub_nonneg.2 ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, mul_one, hφ0, zero_add] at hc
      exact hc.trans
        (mul_le_mul_of_nonneg_left ((le_abs_self (φ 1)).trans (le_max_left _ _)) ht_pos.le)
    have h_low : -(t * C) ≤ φ t := by
      have h1t : 0 < 1 + t := by linarith
      have hc := hφ_conv.2 (mem_univ t) (mem_univ (-1 : ℝ))
        (div_nonneg zero_le_one h1t.le) (div_nonneg ht_pos.le h1t.le) (by field_simp)
      rw [show (1 / (1 + t)) • t + (t / (1 + t)) • (-1 : ℝ) = 0 by
        simp only [smul_eq_mul]; field_simp; ring, hφ0] at hc
      simp only [smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc h1t.le
      rw [mul_zero, show (1 + t) * (1 / (1 + t) * φ t + t / (1 + t) * φ (-1)) =
        φ t + t * φ (-1) by field_simp] at hmul
      have hle_c : φ (-1) ≤ C := (le_abs_self (φ (-1))).trans (le_max_right _ _)
      have hneg := mul_le_mul_of_nonneg_left hle_c ht_pos.le
      linarith
    have h_sq : (φ t) ^ 2 ≤ t ^ 2 * C ^ 2 := by
      simpa only [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg (φ t)) (abs_le.2 ⟨h_low, h_upp⟩) 2
    have hsub := apply_add_inner_le_of_mem_subdifferential hh₀ (x + t • h₀)
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsub
    simp only [genSurrogate_def, hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hsub
    have h_div : ‖h₀‖ ^ 2 ≤ (1 / 2 : ℝ) * t * C ^ 2 := le_of_mul_le_mul_left
      (by have hps : (1 / 2 : ℝ) * (φ t) ^ 2 = (1 / 2 : ℝ) * (h (x + t • h₀)) ^ 2 := rfl; linarith)
      ht_pos
    have hC_lt : C ^ 2 / (C ^ 2 + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have ht_le : t ≤ ‖h₀‖ ^ 2 / (C ^ 2 + 1) := min_le_right _ _
    have h_contra : (1 / 2 : ℝ) * t * C ^ 2 < ‖h₀‖ ^ 2 := calc
      (1 / 2 : ℝ) * t * C ^ 2 ≤ (1 / 2 : ℝ) * (‖h₀‖ ^ 2 / (C ^ 2 + 1)) * C ^ 2 := by gcongr
      _ = (1 / 2 : ℝ) * ‖h₀‖ ^ 2 * (C ^ 2 / (C ^ 2 + 1)) := by ring
      _ < (1 / 2 : ℝ) * ‖h₀‖ ^ 2 * 1 := by gcongr
      _ < ‖h₀‖ ^ 2 := by linarith [hnorm_pos]
    linarith
  · rintro rfl; rw [zero_mem_subdifferential_iff_isMinOn]; intro y hy
    simp only [genSurrogate_def, hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)

end GenSurrogateSubdiff

/-! ### Approximate LSUC of `genSurrogate` and Lemma 2 erratum witness -/

section ApproxLSUC

private lemma two_mul_sqrt_genSurrogate_mul {H : Type*} {h : H → ℝ} {x xStar : H}
    (hx : 0 ≤ h x) (hxStar : 0 ≤ h xStar) :
    2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) = h x * h xStar := by
  have hprod : genSurrogate h x * genSurrogate h xStar = (h x * h xStar / 2) ^ 2 := by
    simp only [genSurrogate_def]; ring
  rw [hprod, Real.sqrt_sq (by positivity)]; ring

/-- **Erratum counterexample for Lemma 2 (`main.tex:398`):** `h(x) = 2 * |x|` is convex and
nonnegative with global minimizer `0`, `2 ∈ ∂h(1)`, and `4 ∈ ∂(genSurrogate h)(1)`, yet
`genSurrogate h` fails `‖(2 : ℝ)‖`-approximate LSUC at `y = 1` with respect to `xStar = 0`. -/
theorem not_hasApproxLSUCAt_norm_grad :
    let h : ℝ → ℝ := fun x ↦ 2 * |x|
    ConvexOn ℝ univ h ∧ (∀ x : ℝ, 0 ≤ h x) ∧ IsMinOn h univ 0 ∧
    (2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z : EReal)) 1 ∧
    (4 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (genSurrogate h z : EReal)) 1 ∧
    ¬ HasApproxLSUCAt (genSurrogate h) 0 1 ‖(2 : ℝ)‖
      (2 * Real.sqrt (genSurrogate h 1 * genSurrogate h 0) - genSurrogate h 0) := by
  intro h
  have hconv : ConvexOn ℝ univ h := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [h, smul_eq_mul]
    calc 2 * |a * x + b * y|
        ≤ 2 * (|a * x| + |b * y|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two
      _ = a * (2 * |x|) + b * (2 * |y|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  have hnonneg : ∀ x : ℝ, 0 ≤ h x := fun x ↦ by simp only [h]; positivity
  have hmin : IsMinOn h univ 0 := fun x hx ↦ by
    simp only [h, abs_zero, mul_zero]; exact mul_nonneg zero_le_two (abs_nonneg x)
  have hg : (2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z : EReal)) 1 := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    simp only [h, abs_one, mul_one, innerₗ_apply_apply, Real.inner_apply]; linarith [le_abs_self y]
  have hpsi : (4 : ℝ) ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (genSurrogate h z : EReal)) 1 := by
    rw [show (4 : ℝ) = h 1 • (2 : ℝ) by simp only [h, abs_one, mul_one, smul_eq_mul]; norm_num]
    exact smul_mem_subdifferential_genSurrogate (hnonneg 1) hg
  refine ⟨hconv, hnonneg, hmin, hg, hpsi, fun happrox ↦ ?_⟩
  have hineq := (hasApproxLSUCAt_iff.1 happrox).2 4 hpsi
  rw [show genSurrogate h 0 = 0 by simp [genSurrogate_def, h],
    show genSurrogate h 1 = 2 by simp [genSurrogate_def, h]; norm_num,
    show ‖(2 : ℝ)‖ = 2 by norm_num, show ‖(4 : ℝ)‖ = 4 by norm_num] at hineq
  simp only [Real.inner_apply] at hineq; norm_num at hineq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Repaired Lemma 2 (single induced subgradient, `g ≠ 0`):** if `0 ≤ h x`, `0 ≤ h xStar`, and
`g ∈ ∂h(x)` with `g ≠ 0`, then `genSurrogate h` satisfies approximate `‖g‖ ^ 2`-LSUC around `x`
for the induced subgradient `(h x) • g` with error `2 * √(ψ x * ψ xStar) - ψ xStar`. -/
theorem hasApproxLSUCAtSubgrad_genSurrogate {h : H → ℝ} {xStar x g : H} (hx : 0 ≤ h x)
    (hxStar : 0 ≤ h xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x) (hg_ne : g ≠ 0) :
    HasApproxLSUCAtSubgrad (genSurrogate h) xStar x ((h x) • g) (‖g‖ ^ 2)
      (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
  rw [hasApproxLSUCAtSubgrad_iff]
  refine ⟨hgn_pos, smul_mem_subdifferential_genSurrogate hx hg, ?_⟩
  have h1 := apply_add_inner_le_of_mem_subdifferential hg xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at h1
  have h_mul := mul_le_mul_of_nonneg_left (show h x - ⟪g, x - xStar⟫ ≤ h xStar by linarith) hx
  have h_norm_smul : ‖(h x) • g‖ ^ 2 = (h x) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hx, mul_pow]
  have h_lhs : (1 / (2 * ‖g‖ ^ 2)) * ‖(h x) • g‖ ^ 2 = (1 / 2 : ℝ) * (h x) ^ 2 := by
    rw [h_norm_smul]; have hne : ‖g‖ ^ 2 ≠ 0 := hgn_pos.ne'; field_simp
  rw [h_lhs, two_mul_sqrt_genSurrogate_mul hx hxStar,
    show ⟪(h x) • g, xStar - x⟫ = -(h x * ⟪g, x - xStar⟫) by
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, real_inner_smul_left]]
  simp only [genSurrogate_def]; linarith

/-- For the zero subgradient `0 ∈ ∂h(x)` with `0 ≤ h x`, `genSurrogate h` satisfies exact
single-subgradient `lam`-LSUC at `(x, 0)` for every `lam > 0`. -/
theorem hasLSUCAtSubgrad_genSurrogate_zero {h : H → ℝ} {xStar x : H} {lam : ℝ} (hx : 0 ≤ h x)
    (hlam : 0 < lam)
    (hg : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x) :
    HasLSUCAtSubgrad (genSurrogate h) xStar x 0 lam := by
  rw [hasLSUCAtSubgrad_iff]
  refine ⟨hlam, by simpa only [smul_zero] using smul_mem_subdifferential_genSurrogate hx hg, ?_⟩
  have hsq := pow_le_pow_left₀ hx (apply_le_of_zero_mem_subdifferential hg xStar) 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    inner_zero_left, sub_zero, genSurrogate_def]; linarith

/-- For `0 ∈ ∂h(x)` with `0 ≤ h x`, `genSurrogate h` satisfies approximate single-subgradient
`lam`-LSUC at `(x, 0)` with error `2 * √(ψ x * ψ xStar) - ψ xStar` for every `lam > 0`. -/
theorem hasApproxLSUCAtSubgrad_genSurrogate_zero {h : H → ℝ} {xStar x : H} {lam : ℝ}
    (hx : 0 ≤ h x) (hlam : 0 < lam)
    (hg : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x) :
    HasApproxLSUCAtSubgrad (genSurrogate h) xStar x 0 lam
      (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  have hex := hasLSUCAtSubgrad_genSurrogate_zero (xStar := xStar) hx hlam hg
  rw [hasLSUCAtSubgrad_iff] at hex; rw [hasApproxLSUCAtSubgrad_iff]
  refine ⟨hlam, hex.2.1, ?_⟩
  have hsq := pow_le_pow_left₀ hx (apply_le_of_zero_mem_subdifferential hg xStar) 2
  have hpsi_le : genSurrogate h x ≤ genSurrogate h xStar := by
    simp only [genSurrogate_def]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsqrt : genSurrogate h x ≤ Real.sqrt (genSurrogate h x * genSurrogate h xStar) := by
    conv_lhs => rw [← Real.sqrt_sq (genSurrogate_nonneg h x)]
    exact Real.sqrt_le_sqrt
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hpsi_le (genSurrogate_nonneg h x))
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub, neg_sub, inner_zero_left, sub_zero]; linarith [genSurrogate_nonneg h x]

/-- When `h` is convex and `h x = 0`, `genSurrogate h` satisfies full approximate `lam`-LSUC
around `x` for every `lam > 0`. -/
theorem hasApproxLSUCAt_genSurrogate_of_eq_zero {h : H → ℝ} (hconv : ConvexOn ℝ univ h)
    {xStar x : H} (hx : h x = 0) {lam : ℝ} (hlam : 0 < lam) :
    HasApproxLSUCAt (genSurrogate h) xStar x lam
      (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  rw [hasApproxLSUCAt_iff]; refine ⟨hlam, fun h₀ hh₀ ↦ ?_⟩
  rw [subdifferential_genSurrogate_eq_singleton_zero hconv hx, mem_singleton_iff] at hh₀
  subst hh₀; simp [show genSurrogate h x = 0 by simp [genSurrogate_def, hx]]

/-- **Repaired Lemma 2 (differentiable point, `gradient h x ≠ 0`):** on a Hilbert space, if `h` is
convex and differentiable at `x` with `0 ≤ h x`, `0 ≤ h xStar`, and `gradient h x ≠ 0`, then
`genSurrogate h` satisfies full approximate `‖gradient h x‖ ^ 2`-LSUC around `x`. -/
theorem hasApproxLSUCAt_genSurrogate_of_differentiableAt [CompleteSpace H] {h : H → ℝ}
    (hconv : ConvexOn ℝ univ h) {xStar x : H} (hx : 0 ≤ h x) (hxStar : 0 ≤ h xStar)
    (hd : DifferentiableAt ℝ h x) (hg : gradient h x ≠ 0) :
    HasApproxLSUCAt (genSurrogate h) xStar x (‖gradient h x‖ ^ 2)
      (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  have hgn : 0 < ‖gradient h x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  rcases hx.eq_or_lt with hx0 | hxpos
  · exact hasApproxLSUCAt_genSurrogate_of_eq_zero hconv hx0.symm hgn
  · rw [hasApproxLSUCAt_iff]; refine ⟨hgn, fun h₀ hh₀ ↦ ?_⟩
    obtain ⟨g, hg_sub, rfl⟩ := (mem_subdifferential_genSurrogate_iff hconv hxpos).1 hh₀
    have heq : g = gradient h x := eq_gradient_of_mem_subdifferential hg_sub hd
    subst heq; exact (hasApproxLSUCAtSubgrad_iff.1
      (hasApproxLSUCAtSubgrad_genSurrogate hxpos.le hxStar hg_sub hg)).2.2

/-- **Repaired Lemma 2 (differentiable stationary point, `gradient h x = 0`):** on a Hilbert space,
if `h` is convex and differentiable at `x` with `0 ≤ h x` and `gradient h x = 0`, then
`genSurrogate h` satisfies full approximate `lam`-LSUC around `x` for every `lam > 0`. -/
theorem hasApproxLSUCAt_genSurrogate_of_differentiableAt_eq_zero [CompleteSpace H] {h : H → ℝ}
    (hconv : ConvexOn ℝ univ h) {xStar x : H} (hx : 0 ≤ h x) (hd : DifferentiableAt ℝ h x)
    (hg : gradient h x = 0) {lam : ℝ} (hlam : 0 < lam) :
    HasApproxLSUCAt (genSurrogate h) xStar x lam
      (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · exact hasApproxLSUCAt_genSurrogate_of_eq_zero hconv hx0.symm hlam
  · rw [hasApproxLSUCAt_iff]; refine ⟨hlam, fun h₀ hh₀ ↦ ?_⟩
    obtain ⟨g, hg_sub, rfl⟩ := (mem_subdifferential_genSurrogate_iff hconv hxpos).1 hh₀
    have heq : g = 0 := (eq_gradient_of_mem_subdifferential hg_sub hd).trans hg
    subst heq; simpa only [smul_zero] using (hasApproxLSUCAtSubgrad_iff.1
      (hasApproxLSUCAtSubgrad_genSurrogate_zero (xStar := xStar) hxpos.le hlam hg_sub)).2.2

/-- **Repaired Lemma 2 (bounded-subgradient full LSUC):** if `h` is convex with `0 ≤ h x`,
`0 ≤ h xStar`, and every `g ∈ ∂h(x)` satisfies `‖g‖ ^ 2 ≤ M` (`0 < M`), then `genSurrogate h`
satisfies full approximate `M`-LSUC around `x`. -/
theorem hasApproxLSUCAt_genSurrogate_of_norm_sq_le {h : H → ℝ} (hconv : ConvexOn ℝ univ h)
    {xStar x : H} {M : ℝ} (hx : 0 ≤ h x) (hxStar : 0 ≤ h xStar) (hM : 0 < M)
    (hbdd : ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x, ‖g‖ ^ 2 ≤ M) :
    HasApproxLSUCAt (genSurrogate h) xStar x M
      (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · exact hasApproxLSUCAt_genSurrogate_of_eq_zero hconv hx0.symm hM
  · rw [hasApproxLSUCAt_iff]; refine ⟨hM, fun h₀ hh₀ ↦ ?_⟩
    obtain ⟨g, hg_sub, rfl⟩ := (mem_subdifferential_genSurrogate_iff hconv hxpos).1 hh₀
    rcases eq_or_ne g 0 with rfl | hg_ne
    · simpa only [smul_zero] using (hasApproxLSUCAtSubgrad_iff.1
        (hasApproxLSUCAtSubgrad_genSurrogate_zero (xStar := xStar) hxpos.le hM hg_sub)).2.2
    · have hbase := (hasApproxLSUCAtSubgrad_iff.1
        (hasApproxLSUCAtSubgrad_genSurrogate hxpos.le hxStar hg_sub hg_ne)).2.2
      have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
      have hinv : 1 / (2 * M) ≤ 1 / (2 * ‖g‖ ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hbdd g hg_sub])
      have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖(h x) • g‖)
      linarith

end ApproxLSUC

/-! ### One-step descent under approximate LSUC (Lemma 3) -/

section OneStepDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step approximate-LSUC descent:** if `ψ` has `eps_t`-approximate `lam_t`-LSUC around `x_t`
at subgradient `g_t`, and `0 ≤ η_t`, then moving to `x_t - η_t • g_t` yields the exact descent
inequality up to step-size excess `(η_t / 2) * (η_t - 1 / lam_t) * ‖g_t‖ ^ 2 + η_t * eps_t`. -/
theorem one_step_approxLSUC_descent {ψ : H → ℝ} {xStar x_t g_t : H} {lam_t eps_t η_t : ℝ}
    (happrox : HasApproxLSUCAtSubgrad ψ xStar x_t g_t lam_t eps_t) (hη : 0 ≤ η_t) :
    η_t * (ψ x_t - ψ xStar) ≤
      ‖xStar - x_t‖ ^ 2 / 2 - ‖xStar - (x_t - η_t • g_t)‖ ^ 2 / 2 +
        (η_t / 2) * (η_t - 1 / lam_t) * ‖g_t‖ ^ 2 + η_t * eps_t := by
  have hexp := TauCeti.norm_sub_smul_sub_sq x_t xStar g_t η_t
  rw [norm_sub_rev xStar x_t, norm_sub_rev xStar (x_t - η_t • g_t)]
  have hcurv := (hasApproxLSUCAtSubgrad_iff.1 happrox).2.2
  rw [show xStar - x_t = -(x_t - xStar) by abel, inner_neg_right] at hcurv
  have hmul := mul_le_mul_of_nonneg_left
    (show ψ x_t - ψ xStar ≤ ⟪g_t, x_t - xStar⟫ - (1 / (2 * lam_t)) * ‖g_t‖ ^ 2 + eps_t by
      linarith) hη
  have halg : η_t * ((1 / (2 * lam_t)) * ‖g_t‖ ^ 2) = (η_t / 2) * (1 / lam_t) * ‖g_t‖ ^ 2 := by
    ring
  nlinarith

/-- Literal Lemma 3 (`lemma:master_revised`) wrapper from full `HasApproxLSUCAt` around `x_t` and
any `g_t ∈ ∂ψ(x_t)`. -/
theorem one_step_approxLSUC_descent_of_hasApproxLSUCAt {ψ : H → ℝ} {xStar x_t g_t : H}
    {lam_t eps_t η_t : ℝ} (happrox : HasApproxLSUCAt ψ xStar x_t lam_t eps_t)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (ψ z : EReal)) x_t) (hη : 0 ≤ η_t) :
    η_t * (ψ x_t - ψ xStar) ≤
      ‖xStar - x_t‖ ^ 2 / 2 - ‖xStar - (x_t - η_t • g_t)‖ ^ 2 / 2 +
        (η_t / 2) * (η_t - 1 / lam_t) * ‖g_t‖ ^ 2 + η_t * eps_t :=
  one_step_approxLSUC_descent (happrox.toSubgrad hg) hη

end OneStepDescent

/-! ### Pathwise master step and online-regret / convergence bounds -/

section PathwiseBounds

private lemma genPolyakStepsize_mul_apply_le {H : Type*} [SeminormedAddCommGroup H]
    {γ : ℝ} {h : H → ℝ} {g x : H} (hγ : 0 ≤ γ) (hx : 0 ≤ h x) :
    genPolyakStepsize γ h g x * h x ≤ γ := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · simpa only [genPolyakStepsize_zero_grad, zero_mul] using hγ
  · rw [genPolyakStepsize_of_ne_zero γ h x hg_ne]
    rcases hx.eq_or_lt with hx0 | hxpos
    · simpa [← hx0] using hγ
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx).trans_eq
        (div_mul_cancel₀ γ hxpos.ne')

private lemma sum_range_le_of_step {a d r : ℕ → ℝ} {T : ℕ}
    (hstep : ∀ t < T, a t ≤ d t - d (t + 1) + r t) :
    ∑ t ∈ Finset.range T, a t ≤ d 0 - d T + ∑ t ∈ Finset.range T, r t := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := ih fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
    have := hstep k (Nat.lt_succ_self k); linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma min_mul_le_genPolyakStepsize_mul_sq {L γ : ℝ} {h : H → ℝ} {g x : H}
    (hL : 0 < L) (hsb : IsSelfBounded h L) (hnonneg : ∀ y : H, 0 ≤ h y)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x) (hg_ne : g ≠ 0) :
    min (1 / (2 * L)) γ * h x ≤ genPolyakStepsize γ h g x * (h x) ^ 2 := by
  have hinf_nonneg : 0 ≤ sInf (range h) :=
    le_csInf (range_nonempty h) fun z ⟨y, hy⟩ ↦ hy ▸ hnonneg y
  have hnorm_sq : ‖g‖ ^ 2 ≤ 2 * L * h x :=
    (hsb.norm_sq_le hg).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  rcases (hnonneg x).eq_or_lt with hx0 | hxpos
  · simp [← hx0]
  · have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
    have h_inv_le : 1 / (2 * L) ≤ h x / ‖g‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hgn_pos]; linarith
    have h_eq : genPolyakStepsize γ h g x * h x = min (h x / ‖g‖ ^ 2) γ := by
      rw [genPolyakStepsize_of_ne_zero γ h x hg_ne, min_mul_of_nonneg _ _ hxpos.le]
      congr 1; · ring
      · exact div_mul_cancel₀ γ hxpos.ne'
    calc min (1 / (2 * L)) γ * h x
        ≤ min (h x / ‖g‖ ^ 2) γ * h x :=
          mul_le_mul_of_nonneg_right (min_le_min_right γ h_inv_le) hxpos.le
      _ = genPolyakStepsize γ h g x * (h x) ^ 2 := by rw [← h_eq]; ring

/-- **Pathwise master one-step inequality** for `genPolyakStep`: holds unconditionally for both
`g_t = 0` and `g_t ≠ 0` when `0 ≤ γ`, `0 ≤ h_t x_t`, `0 ≤ h_t xStar`, and `g_t ∈ ∂h_t(x_t)`. -/
theorem genPolyak_pathwise_master_step {γ : ℝ} {h_t : H → ℝ} {xStar x_t g_t : H} (hγ : 0 ≤ γ)
    (hx : 0 ≤ h_t x_t) (hxStar : 0 ≤ h_t xStar)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h_t y : EReal)) x_t) :
    genPolyakStepsize γ h_t g_t x_t * (h_t x_t) ^ 2 / 2 ≤
      ‖x_t - xStar‖ ^ 2 / 2 - ‖genPolyakStep γ h_t g_t x_t - xStar‖ ^ 2 / 2 +
        (genPolyakStepsize γ h_t g_t x_t / 2) *
          (genPolyakStepsize γ h_t g_t x_t - 1 / ‖g_t‖ ^ 2) * (h_t x_t) ^ 2 * ‖g_t‖ ^ 2 +
        genPolyakStepsize γ h_t g_t x_t * h_t x_t * h_t xStar := by
  rcases eq_or_ne g_t 0 with rfl | hg_ne
  · simp
  · have hstep := one_step_approxLSUC_descent
      (hasApproxLSUCAtSubgrad_genSurrogate hx hxStar hg hg_ne) (genPolyakStepsize_nonneg g_t hγ hx)
    rw [show x_t - genPolyakStepsize γ h_t g_t x_t • ((h_t x_t) • g_t) =
        genPolyakStep γ h_t g_t x_t by rw [genPolyakStep_def, smul_smul],
      norm_sub_rev xStar x_t, norm_sub_rev xStar (genPolyakStep γ h_t g_t x_t),
      show ‖(h_t x_t) • g_t‖ ^ 2 = (h_t x_t) ^ 2 * ‖g_t‖ ^ 2 by
        rw [norm_smul, Real.norm_of_nonneg hx, mul_pow],
      two_mul_sqrt_genSurrogate_mul hx hxStar] at hstep
    simp only [genSurrogate_def] at hstep; linarith

/-- Clean one-step quadratic-distance bound for `genPolyakStep`, discarding the nonpositive
step-size excess term `(η_t - 1 / ‖g_t‖ ^ 2) ≤ 0`. -/
theorem genPolyak_pathwise_step_sq_le {γ : ℝ} {h_t : H → ℝ} {xStar x_t g_t : H} (hγ : 0 ≤ γ)
    (hx : 0 ≤ h_t x_t) (hxStar : 0 ≤ h_t xStar)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h_t y : EReal)) x_t) :
    genPolyakStepsize γ h_t g_t x_t * (h_t x_t) ^ 2 ≤
      ‖x_t - xStar‖ ^ 2 - ‖genPolyakStep γ h_t g_t x_t - xStar‖ ^ 2 + 2 * γ * h_t xStar := by
  have hm := genPolyak_pathwise_master_step hγ hx hxStar hg
  have hexcess : (genPolyakStepsize γ h_t g_t x_t / 2) *
      (genPolyakStepsize γ h_t g_t x_t - 1 / ‖g_t‖ ^ 2) * (h_t x_t) ^ 2 * ‖g_t‖ ^ 2 ≤ 0 := by
    rcases eq_or_ne g_t 0 with rfl | hg_ne
    · simp
    · have hη := genPolyakStepsize_nonneg g_t hγ (h := h_t) hx
      have h1 : (genPolyakStepsize γ h_t g_t x_t / 2) *
          (genPolyakStepsize γ h_t g_t x_t - 1 / ‖g_t‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (sub_nonpos.2 (genPolyakStepsize_le_inv_norm_sq x_t hg_ne))
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _))
        (sq_nonneg _)
  have hlast := mul_le_mul_of_nonneg_right (genPolyakStepsize_mul_apply_le (g := g_t) hγ hx) hxStar
  linarith

/-- One-step quadratic-distance bound for `genPolyakStep` on an `L`-self-bounded nonnegative
function, handling both `g = 0` and `g ≠ 0`. -/
theorem genPolyakStep_selfBounded_sq_le {L γ : ℝ} {h : H → ℝ} {xStar x g : H} (hL : 0 < L)
    (hγ : 0 ≤ γ) (hsb : IsSelfBounded h L) (hnonneg : ∀ y : H, 0 ≤ h y)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x) :
    min (1 / (2 * L)) γ * (h x - h xStar) ≤
      ‖x - xStar‖ ^ 2 - ‖genPolyakStep γ h g x - xStar‖ ^ 2 +
        (2 * γ - min (1 / (2 * L)) γ) * h xStar := by
  have hmin_le : min (1 / (2 * L)) γ * h x ≤
      ‖x - xStar‖ ^ 2 - ‖genPolyakStep γ h g x - xStar‖ ^ 2 + 2 * γ * h xStar := by
    rcases eq_or_ne g 0 with rfl | hg_ne
    · rw [genPolyakStep_zero_grad, sub_self, zero_add]
      calc min (1 / (2 * L)) γ * h x
          ≤ γ * h x := mul_le_mul_of_nonneg_right (min_le_right _ _) (hnonneg x)
        _ ≤ γ * h xStar :=
          mul_le_mul_of_nonneg_left (apply_le_of_zero_mem_subdifferential hg xStar) hγ
        _ ≤ 2 * γ * h xStar := by linarith [mul_nonneg hγ (hnonneg xStar)]
    · exact (min_mul_le_genPolyakStepsize_mul_sq hL hsb hnonneg hg hg_ne).trans
        (genPolyak_pathwise_step_sq_le hγ (hnonneg x) (hnonneg xStar) hg)
  linarith

/-- Sequence-indexed one-step quadratic-distance bound for `genPolyakStep` on `L`-self-bounded
nonnegative functions `h t`. -/
theorem genPolyak_pathwise_selfBounded_step_sq {L γ : ℝ} {h : ℕ → H → ℝ} {x g : ℕ → H}
    {xStar : H} {t : ℕ} (hL : 0 < L) (hγ : 0 ≤ γ) (hsb : IsSelfBounded (h t) L)
    (hnonneg : ∀ y : H, 0 ≤ h t y)
    (hg : g t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h t y : EReal)) (x t))
    (hx_succ : x (t + 1) = genPolyakStep γ (h t) (g t) (x t)) :
    min (1 / (2 * L)) γ * (h t (x t) - h t xStar) ≤
      ‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2 +
        (2 * γ - min (1 / (2 * L)) γ) * h t xStar := by
  rw [hx_succ]; exact genPolyakStep_selfBounded_sq_le hL hγ hsb hnonneg hg

/-- **Pathwise `L`-self-bounded regret bound (form 1):** for `0 < L` and `0 ≤ γ`,
`∑ t ∈ range T, min (1 / (2 * L)) γ * h t (x t) ≤ ‖x 0 - xStar‖ ^ 2 + 2 * γ * ∑ h t xStar`. -/
theorem genPolyak_pathwise_selfBounded_sum_one {L γ : ℝ} {h : ℕ → H → ℝ} {x g : ℕ → H}
    {xStar : H} {T : ℕ} (hL : 0 < L) (hγ : 0 ≤ γ) (hsb : ∀ t < T, IsSelfBounded (h t) L)
    (hnonneg : ∀ t < T, ∀ y : H, 0 ≤ h t y)
    (hg : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h t y : EReal)) (x t))
    (hx_succ : ∀ t < T, x (t + 1) = genPolyakStep γ (h t) (g t) (x t)) :
    ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * h t (x t) ≤
      ‖x 0 - xStar‖ ^ 2 + 2 * γ * ∑ t ∈ Finset.range T, h t xStar := by
  have htel := sum_range_le_of_step
    (a := fun t ↦ min (1 / (2 * L)) γ * h t (x t)) (d := fun t ↦ ‖x t - xStar‖ ^ 2)
    (r := fun t ↦ 2 * γ * h t xStar) fun t ht ↦ by
      have hk := genPolyak_pathwise_selfBounded_step_sq (xStar := xStar) hL hγ (hsb t ht)
        (hnonneg t ht) (hg t ht) (hx_succ t ht)
      linarith
  rw [← Finset.mul_sum (Finset.range T) (fun t ↦ h t xStar) (2 * γ)] at htel
  linarith [sq_nonneg ‖x T - xStar‖]

private lemma selfBounded_step_sum_two_aux {L γ : ℝ} {h : H → ℝ} {x_t x_next g_t xStar : H}
    (hL : 0 < L) (hγ : 0 ≤ γ) (hsb : IsSelfBounded h L) (hnonneg : ∀ y : H, 0 ≤ h y)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x_t)
    (hx_succ : x_next = genPolyakStep γ h g_t x_t) :
    min (1 / (2 * L)) γ * h x_t - γ * h xStar ≤
      (1 / 2 : ℝ) * ‖x_t - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x_next - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * (γ ^ 2 * ‖g_t‖ ^ 2) := by
  rw [hx_succ]
  rcases eq_or_ne g_t 0 with rfl | hgt_ne
  · rw [genPolyakStep_zero_grad, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    have hmin_le := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * L)) γ) (hnonneg x_t)
    linarith [mul_le_mul_of_nonneg_left (apply_le_of_zero_mem_subdifferential hg xStar) hγ]
  · have hm := genPolyak_pathwise_master_step hγ (hnonneg x_t) (hnonneg xStar) hg
    have hgn : ‖g_t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hgt_ne)
    rw [show (genPolyakStepsize γ h g_t x_t / 2) *
          (genPolyakStepsize γ h g_t x_t - 1 / ‖g_t‖ ^ 2) * (h x_t) ^ 2 * ‖g_t‖ ^ 2 =
        (1 / 2 : ℝ) * ((genPolyakStepsize γ h g_t x_t * h x_t) ^ 2 * ‖g_t‖ ^ 2) -
          genPolyakStepsize γ h g_t x_t * (h x_t) ^ 2 / 2 by field_simp] at hm
    have h_eta_le := genPolyakStepsize_mul_apply_le (g := g_t) hγ (hnonneg x_t)
    have h_eta_nonneg := mul_nonneg (genPolyakStepsize_nonneg g_t hγ (hnonneg x_t)) (hnonneg x_t)
    have h_sq_le := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h_eta_nonneg h_eta_le 2) (sq_nonneg ‖g_t‖)
    have h_last := mul_le_mul_of_nonneg_right h_eta_le (hnonneg xStar)
    have h_min_le := min_mul_le_genPolyakStepsize_mul_sq (γ := γ) hL hsb hnonneg hg hgt_ne
    linarith

/-- **Pathwise `L`-self-bounded regret bound (form 2):** preserves the `γ ^ 2 * ‖g t‖ ^ 2` variance
term and reduces the `xStar` coefficient from `2 * γ` to `γ`. -/
theorem genPolyak_pathwise_selfBounded_sum_two {L γ : ℝ} {h : ℕ → H → ℝ} {x g : ℕ → H}
    {xStar : H} {T : ℕ} (hL : 0 < L) (hγ : 0 ≤ γ) (hsb : ∀ t < T, IsSelfBounded (h t) L)
    (hnonneg : ∀ t < T, ∀ y : H, 0 ≤ h t y)
    (hg : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h t y : EReal)) (x t))
    (hx_succ : ∀ t < T, x (t + 1) = genPolyakStep γ (h t) (g t) (x t)) :
    ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * h t (x t) -
        γ * ∑ t ∈ Finset.range T, h t xStar ≤
      (1 / 2 : ℝ) * ‖x 0 - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, γ ^ 2 * ‖g t‖ ^ 2 := by
  have htel := sum_range_le_of_step
    (a := fun t ↦ min (1 / (2 * L)) γ * h t (x t) - γ * h t xStar)
    (d := fun t ↦ (1 / 2 : ℝ) * ‖x t - xStar‖ ^ 2)
    (r := fun t ↦ (1 / 2 : ℝ) * (γ ^ 2 * ‖g t‖ ^ 2)) fun t ht ↦
      selfBounded_step_sum_two_aux hL hγ (hsb t ht) (hnonneg t ht) (hg t ht) (hx_succ t ht)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum (Finset.range T) (fun t ↦ h t xStar) γ,
    ← Finset.mul_sum (Finset.range T) (fun t ↦ γ ^ 2 * ‖g t‖ ^ 2) (1 / 2 : ℝ)] at htel
  linarith [sq_nonneg ‖x T - xStar‖]

private lemma convexOn_sq_div_add {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ici 0) (fun u : ℝ ↦ u ^ 2 / (u + c)) := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have huc : 0 < u + c := by linarith [show 0 ≤ u from hu]
  have hvc : 0 < v + c := by linarith [show 0 ≤ v from hv]
  have hwc : 0 < a * u + b * v + c := by nlinarith [show 0 ≤ u from hu, show 0 ≤ v from hv]
  simp only [smul_eq_mul]; rw [← sub_nonneg]
  rw [show a * (u ^ 2 / (u + c)) + b * (v ^ 2 / (v + c)) -
        (a * u + b * v) ^ 2 / (a * u + b * v + c) =
      a * b * c ^ 2 * (u - v) ^ 2 / ((u + c) * (v + c) * (a * u + b * v + c)) by
    have hb_eq : b = 1 - a := by linarith
    field_simp; rw [hb_eq]; ring]
  positivity

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
  by_contra! hlt; nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma lipschitz_step_sq_le {G γ : ℝ} {h : H → ℝ} {xStar x g : H} (hG : 0 < G)
    (hγ : 0 < γ) (hx : 0 ≤ h x) (hxStar : 0 ≤ h xStar)
    (hlip : ∀ y z : H, |h y - h z| ≤ G * ‖y - z‖)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x) :
    γ * ((h x) ^ 2 / (h x + γ * G ^ 2)) ≤
      ‖x - xStar‖ ^ 2 - ‖genPolyakStep γ h g x - xStar‖ ^ 2 + 2 * γ * h xStar := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · rw [genPolyakStep_zero_grad, sub_self, zero_add]
    have hfrac : (h x) ^ 2 / (h x + γ * G ^ 2) ≤ h x := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos hγ (sq_pos_of_pos hG)]
    calc γ * ((h x) ^ 2 / (h x + γ * G ^ 2)) ≤ γ * h x := mul_le_mul_of_nonneg_left hfrac hγ.le
      _ ≤ γ * h xStar :=
        mul_le_mul_of_nonneg_left (apply_le_of_zero_mem_subdifferential hg xStar) hγ.le
      _ ≤ 2 * γ * h xStar := by linarith [mul_nonneg hγ.le hxStar]
  · have h_eta := genPolyak_pathwise_step_sq_le hγ.le hx hxStar hg
    rcases hx.eq_or_lt with hx0 | hxpos
    · simpa only [← hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        mul_zero] using h_eta
    · have hgn_sq_le : ‖g‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg g)
        (norm_le_of_lipschitz_of_mem_subdifferential hG.le hlip hg) 2
      have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
      set a : ℝ := h x / ‖g‖ ^ 2
      have ha_pos : 0 < a := div_pos hxpos hgn_pos
      have hmin_harm : a * γ / (a + γ) ≤ min a γ := by
        rw [div_le_iff₀ (by positivity)]
        rcases le_total a γ with hab | hba
        · rw [min_eq_left hab]; nlinarith
        · rw [min_eq_right hba]; nlinarith
      have hB_le : γ * ((h x) ^ 2 / (h x + γ * G ^ 2)) ≤ min a γ * h x := by
        have h1 : (h x) ^ 2 / (h x + γ * G ^ 2) ≤ (h x) ^ 2 / (h x + γ * ‖g‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        have h2 : γ * ((h x) ^ 2 / (h x + γ * ‖g‖ ^ 2)) = (a * γ / (a + γ)) * h x := by
          dsimp only [a]; have hgn_ne : ‖g‖ ^ 2 ≠ 0 := hgn_pos.ne'; field_simp
        exact (mul_le_mul_of_nonneg_left h1 hγ.le).trans_eq h2 |>.trans
          (mul_le_mul_of_nonneg_right hmin_harm hxpos.le)
      have hmul_eq : genPolyakStepsize γ h g x * h x = min a γ := by
        rw [genPolyakStepsize_of_ne_zero γ h x hg_ne, min_mul_of_nonneg _ _ hxpos.le]
        dsimp only [a]; congr 1; · ring
        · exact div_mul_cancel₀ γ hxpos.ne'
      exact (hB_le.trans_eq (by rw [sq, ← mul_assoc, hmul_eq])).trans h_eta

/-- **Pathwise `G`-Lipschitz average regret bound:** for `0 < G`, `0 < γ`, `0 < T`, and a sequence
of convex-subgradient `G`-Lipschitz nonnegative functions `h t`, the average value
`(1 / T) * ∑ t ∈ range T, h t (x t)` satisfies the `O(1 / √T) + 2 H_avg(xStar) + G √(2 γ H_avg)`
bound. -/
theorem genPolyak_pathwise_lipschitz_avg {G γ : ℝ} {h : ℕ → H → ℝ} {x g : ℕ → H} {xStar : H}
    {T : ℕ} (hG : 0 < G) (hγ : 0 < γ) (hT : 0 < T) (hnonneg : ∀ t < T, ∀ y : H, 0 ≤ h t y)
    (hlip : ∀ t < T, ∀ y z : H, |h t y - h t z| ≤ G * ‖y - z‖)
    (hg : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h t y : EReal)) (x t))
    (hx_succ : ∀ t < T, x (t + 1) = genPolyakStep γ (h t) (g t) (x t)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t (x t) ≤
      ‖x 0 - xStar‖ ^ 2 / (γ * T) + (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar +
        G * ‖x 0 - xStar‖ / Real.sqrt T +
        G * Real.sqrt (2 * γ / T * ∑ t ∈ Finset.range T, h t xStar) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsum_step := sum_range_le_of_step
    (a := fun t ↦ γ * ((h t (x t)) ^ 2 / (h t (x t) + γ * G ^ 2)))
    (d := fun t ↦ ‖x t - xStar‖ ^ 2) (r := fun t ↦ 2 * γ * h t xStar) fun t ht ↦ by
      have hk := lipschitz_step_sq_le (xStar := xStar) hG hγ (hnonneg t ht (x t))
        (hnonneg t ht xStar) (hlip t ht) (hg t ht)
      rwa [← hx_succ t ht] at hk
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_step
  have hsum_B : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (h t (x t)) ^ 2 / (h t (x t) + γ * G ^ 2) ≤
      ‖x 0 - xStar‖ ^ 2 / (γ * T) + (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar := by
    have h2 : ∑ t ∈ Finset.range T, (h t (x t)) ^ 2 / (h t (x t) + γ * G ^ 2) ≤
        ‖x 0 - xStar‖ ^ 2 / γ + 2 * ∑ t ∈ Finset.range T, h t xStar := by
      refine le_of_mul_le_mul_left ?_ hγ
      rw [show γ * (‖x 0 - xStar‖ ^ 2 / γ + 2 * ∑ t ∈ Finset.range T, h t xStar) =
        ‖x 0 - xStar‖ ^ 2 + 2 * γ * ∑ t ∈ Finset.range T, h t xStar by field_simp]
      linarith [sq_nonneg ‖x T - xStar‖]
    calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (h t (x t)) ^ 2 / (h t (x t) + γ * G ^ 2)
        ≤ (1 / (T : ℝ)) * (‖x 0 - xStar‖ ^ 2 / γ + 2 * ∑ t ∈ Finset.range T, h t xStar) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖x 0 - xStar‖ ^ 2 / (γ * T) + (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar := by
          field_simp
  set u : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t (x t)
  set S : ℝ := ‖x 0 - xStar‖ ^ 2 / (γ * T) + (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h t xStar
  have hsum_star : 0 ≤ ∑ t ∈ Finset.range T, h t xStar :=
    Finset.sum_nonneg fun t ht ↦ hnonneg t (Finset.mem_range.1 ht) xStar
  have hS_nonneg : 0 ≤ S := by positivity
  have hjensen := (convexOn_sq_div_add (mul_pos hγ (sq_pos_of_pos hG))).map_sum_le
    (t := Finset.range T) (w := fun t ↦ (1 / (T : ℝ))) (p := fun t ↦ h t (x t))
    (fun t ht ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
    (fun t ht ↦ hnonneg t (Finset.mem_range.1 ht) (x t))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hu_nonneg : 0 ≤ u := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t ht ↦ hnonneg t (Finset.mem_range.1 ht) (x t))
  have h_quad : (u - S / 2) ^ 2 ≤ (S ^ 2 + 4 * S * γ * G ^ 2) / 4 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < u + γ * G ^ 2)).1 (hjensen.trans hsum_B)
    linarith
  have h_diff_le : u - S / 2 ≤ Real.sqrt (S ^ 2 + 4 * S * γ * G ^ 2) / 2 := by
    have h_sq : (Real.sqrt (S ^ 2 + 4 * S * γ * G ^ 2) / 2) ^ 2 =
        (S ^ 2 + 4 * S * γ * G ^ 2) / 4 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    by_contra! hlt; nlinarith [Real.sqrt_nonneg (S ^ 2 + 4 * S * γ * G ^ 2)]
  have h_sqrt1 : Real.sqrt (S ^ 2 + 4 * S * γ * G ^ 2) ≤ S + 2 * G * Real.sqrt (S * γ) := by
    have hsplit := sqrt_add_le (sq_nonneg S) (by positivity : 0 ≤ 4 * S * γ * G ^ 2)
    rw [Real.sqrt_sq hS_nonneg, show 4 * S * γ * G ^ 2 = (2 * G) ^ 2 * (S * γ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsplit
    rw [show 4 * S * γ * G ^ 2 = (2 * G) ^ 2 * (S * γ) by ring]; exact hsplit
  have h_sqrt2 : Real.sqrt (S * γ) ≤
      ‖x 0 - xStar‖ / Real.sqrt T + Real.sqrt (2 * γ / T * ∑ t ∈ Finset.range T, h t xStar) := by
    rw [show S * γ = ‖x 0 - xStar‖ ^ 2 / T + 2 * γ / T * ∑ t ∈ Finset.range T, h t xStar by
      dsimp only [S]; field_simp]
    have hsplit := sqrt_add_le (by positivity : 0 ≤ ‖x 0 - xStar‖ ^ 2 / (T : ℝ))
      (by positivity : 0 ≤ 2 * γ / (T : ℝ) * ∑ t ∈ Finset.range T, h t xStar)
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsplit; exact hsplit
  have h_final := mul_le_mul_of_nonneg_left h_sqrt2 hG.le
  have h_dist : G * (‖x 0 - xStar‖ / Real.sqrt T +
      Real.sqrt (2 * γ / T * ∑ t ∈ Finset.range T, h t xStar)) =
      G * ‖x 0 - xStar‖ / Real.sqrt T +
        G * Real.sqrt (2 * γ / T * ∑ t ∈ Finset.range T, h t xStar) := by ring
  dsimp only [u, S] at h_diff_le h_final; linarith

end PathwiseBounds

/-! ### Non-vacuity witness on nontrivial inner product spaces -/

section Witnesses

/-- Non-vacuity witness on any nontrivial real inner product space `H`: the `1`-Lipschitz convex
strictly positive objective `h(y) = ‖y‖ + 1` with minimizer `xStar = 0` satisfies
`HasApproxLSUCAtSubgrad (genSurrogate h)` at any nonzero `x` with unit subgradient
`g = ‖x‖⁻¹ • x`. -/
theorem exists_nontrivial_genSurrogate_approxLSUC {H : Type*} [Nontrivial H] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ∃ (h : H → ℝ) (x xStar g : H),
      x ≠ xStar ∧ g ≠ 0 ∧ ConvexOn ℝ univ h ∧ (∀ y : H, 0 ≤ h y) ∧ IsMinOn h univ xStar ∧
      (∀ y z : H, |h y - h z| ≤ 1 * ‖y - z‖) ∧
      g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x ∧
      HasApproxLSUCAtSubgrad (genSurrogate h) xStar x ((h x) • g) (‖g‖ ^ 2)
        (2 * Real.sqrt (genSurrogate h x * genSurrogate h xStar) - genSurrogate h xStar) := by
  let h : H → ℝ := fun y ↦ ‖y‖ + 1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let g : H := ‖x‖⁻¹ • x
  have hx_ne : ‖x‖ ≠ 0 := (norm_pos_iff.2 hx).ne'
  have hg_ne : g ≠ 0 := smul_ne_zero (inv_ne_zero hx_ne) hx
  have hconv : ConvexOn ℝ univ h := by
    refine ⟨convex_univ, fun y hy z hz a b ha hb hab ↦ ?_⟩
    simp only [h, smul_eq_mul]
    have hnorm := (convexOn_univ_norm : ConvexOn ℝ univ (fun w : H ↦ ‖w‖)).2 hy hz ha hb hab
    simp only [smul_eq_mul] at hnorm; linarith
  have hnonneg : ∀ y : H, 0 ≤ h y := fun y ↦ by simp only [h]; positivity
  have hmin : IsMinOn h univ (0 : H) := fun y hy ↦ by
    change ‖(0 : H)‖ + 1 ≤ ‖y‖ + 1; rw [norm_zero]; linarith [norm_nonneg y]
  have hlip : ∀ y z : H, |h y - h z| ≤ 1 * ‖y - z‖ := fun y z ↦ by
    simp only [h, add_sub_add_right_eq_sub, one_mul]; exact abs_norm_sub_norm_le y z
  have hg_sub : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y; dsimp only [h, g]
    rw [innerₗ_apply_apply, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]
    have h_inv_sq : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hx_ne]
    have hcs : ‖x‖⁻¹ * ⟪y, x⟫ ≤ ‖y‖ :=
      (mul_le_mul_of_nonneg_left (real_inner_le_norm y x) (by positivity)).trans_eq
        (by field_simp [hx_ne])
    linarith
  exact ⟨h, x, 0, g, hx, hg_ne, hconv, hnonneg, hmin, hlip, hg_sub,
    hasApproxLSUCAtSubgrad_genSurrogate (hnonneg x) (hnonneg 0) hg_sub hg_ne⟩

end Witnesses

end Papers.arxiv_2505_20219

end
