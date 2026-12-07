module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08017.GelationCriteria

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constructive Gelation Kernels and Local Integrability Analysis

This module formalizes Proposition 6.3 (`\label{prop-gel}`) of Kimura and Miyata
(`arXiv:2506.08017v1`), together with a local-integrability counterexample when $b(0) = 0$ and
$b''(0) = 0$, automatic local integrability and kernel admissibility when $b$ is concave with
$b(0) > 0$, and an explicit rational $\mu = 0$ gelation kernel witness.

## Main declarations

* `Papers.«arxiv-2506.08017».gelationKernel_satisfies_A3_and_pos_raw`,
  `Papers.«arxiv-2506.08017».gelationKernel_satisfies_A3_and_pos`, and
  `Papers.«arxiv-2506.08017».gelationKernel_exhibits_gelation`: Proposition 6.3
  (`\label{prop-gel}`).
* `Papers.«arxiv-2506.08017».gelationKernel_not_locallyIntegrableOn_counterexample`: counterexample
  showing that continuity, nonnegativity, monotonicity, and strict subadditivity of $b$ do not
  alone imply local integrability of `gelationKernel b lam mu eps` on $[0, \infty)^2$.
* `Papers.«arxiv-2506.08017».gelationKernel_locallyIntegrableOn_of_concave_pos_zero`,
  `Papers.«arxiv-2506.08017».gelationKernel_satisfies_A3_and_pos_of_concave_pos_zero`, and
  `Papers.«arxiv-2506.08017».gelationKernel_exhibits_gelation_of_concave_pos_zero`: sufficient
  condition for local integrability and Proposition 6.3 when $b$ is concave with $b(0) > 0$.
* `Papers.«arxiv-2506.08017».rationalGelationKernel_satisfies_A3_mu_zero_witness`: joint
  non-vacuity witness for $b(x) = x / (x + 1)$ and $\mu = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section GelationKernels

/-- **Proposition 6.3 (`\label{prop-gel}`, pointwise algebraic conditions without local
integrability)**:
If $b$ is nonnegative on $[0, \infty)$ and strictly subadditive on $(0, \infty)$, and
$\varepsilon > 0$, $\lambda > 0$, and $\mu \ge 0$, then
$K(x, y) = \max\big(\frac{\lambda x y - \mu(x + y + 1)}{b(x) + b(y) - b(x + y)}, \varepsilon\big)$
is symmetric and nonnegative on $[0, \infty)^2$, satisfies `(A3)`, and satisfies
$K(x, y) \ge \varepsilon > 0$ for all $x, y \ge r > 0$. -/
theorem gelationKernel_satisfies_A3_and_pos_raw {b : ℝ → ℝ}
    (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : StrictSubadditiveOn b (Ioi (0 : ℝ)))
    {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    (∀ x ≥ 0, ∀ y ≥ 0, gelationKernel b lam mu eps x y = gelationKernel b lam mu eps y x) ∧
      (∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ gelationKernel b lam mu eps x y) ∧
      SatisfiesA3 (gelationKernel b lam mu eps) b lam mu ∧
      (∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ gelationKernel b lam mu eps x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ y _
    rw [gelationKernel_def, gelationKernel_def]
    congr 1
    have h1 : lam * x * y - mu * (x + y + 1) = lam * y * x - mu * (y + x + 1) := by ring
    have h2 : b x + b y - b (x + y) = b y + b x - b (y + x) := by
      rw [add_comm (b x) (b y), add_comm x y]
    rw [h1, h2]
  · intro x _ y _
    exact le_trans heps.le (le_max_right _ _)
  · refine ⟨hlam, hmu, fun x hx y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hK_nn : 0 ≤ gelationKernel b lam mu eps 0 y := le_trans heps.le (le_max_right _ _)
      have hb0 : 0 ≤ b 0 := hb_nonneg 0 le_rfl
      have h_lhs : (b (0 + y) - b 0 - b y) * gelationKernel b lam mu eps 0 y ≤ 0 := by
        have : b (0 + y) - b 0 - b y = -b 0 := by simp
        rw [this]
        nlinarith
      have h_rhs : 0 ≤ -lam * 0 * y + mu * (0 + y + 1) := by
        have : -lam * 0 * y + mu * (0 + y + 1) = mu * (y + 1) := by ring
        rw [this]
        positivity
      exact h_lhs.trans h_rhs
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · have hK_nn : 0 ≤ gelationKernel b lam mu eps x 0 := le_trans heps.le (le_max_right _ _)
        have hb0 : 0 ≤ b 0 := hb_nonneg 0 le_rfl
        have h_lhs : (b (x + 0) - b x - b 0) * gelationKernel b lam mu eps x 0 ≤ 0 := by
          have : b (x + 0) - b x - b 0 = -b 0 := by simp
          rw [this]
          nlinarith
        have h_rhs : 0 ≤ -lam * x * 0 + mu * (x + 0 + 1) := by
          have : -lam * x * 0 + mu * (x + 0 + 1) = mu * (x + 1) := by ring
          rw [this]
          positivity
        exact h_lhs.trans h_rhs
      · have hD_pos : 0 < b x + b y - b (x + y) := by
          linarith [hb_sub x hx_pos y hy_pos]
        have hK_ge : (lam * x * y - mu * (x + y + 1)) / (b x + b y - b (x + y)) ≤
            gelationKernel b lam mu eps x y :=
          le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_left hK_ge hD_pos.le
        rw [mul_div_cancel₀ _ hD_pos.ne'] at hmul
        linarith
  · intro r _
    exact ⟨eps, heps, fun x _ y _ ↦ le_max_right _ _⟩

/-- **Proposition 6.3 (`\label{prop-gel}`, kernel conditions)**:
If $b$ is nonnegative on $[0, \infty)$ and strictly subadditive on $(0, \infty)$, and
$K(x, y) = \max\big(\frac{\lambda x y - \mu(x + y + 1)}{b(x) + b(y) - b(x + y)}, \varepsilon\big)$
is locally integrable on $[0, \infty)^2$ with $\varepsilon > 0$, $\lambda > 0$, and $\mu \ge 0$,
then
$K$ is a coagulation kernel satisfying `(A3)` and $\inf_{x, y \ge r} K(x, y) \ge \varepsilon > 0$
for all $r > 0$. -/
theorem gelationKernel_satisfies_A3_and_pos {b : ℝ → ℝ}
    (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_sub : StrictSubadditiveOn b (Ioi (0 : ℝ)))
    {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps)
    (hK_loc : LocallyIntegrableOn (Function.uncurry (gelationKernel b lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsCoagulationKernel (gelationKernel b lam mu eps) ∧
      SatisfiesA3 (gelationKernel b lam mu eps) b lam mu ∧
      (∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ gelationKernel b lam mu eps x y) := by
  obtain ⟨hsymm, hnonneg, hA3, hpos⟩ :=
    gelationKernel_satisfies_A3_and_pos_raw hb_nonneg hb_sub hlam hmu heps
  exact ⟨{ locallyIntegrable := hK_loc, symm := hsymm, nonneg := hnonneg }, hA3, hpos⟩

/-- **Proposition 6.3 (`\label{prop-gel}`, gelation consequence)**:
Any global weak solution to the SCE with kernel `gelationKernel b lam mu eps`, $M_1(0) > 0$,
and $M^b(0) < \infty$ undergoes gelation. -/
theorem gelationKernel_exhibits_gelation {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hb_sub : StrictSubadditiveOn b (Ioi (0 : ℝ)))
    {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps)
    (hK_loc : LocallyIntegrableOn (Function.uncurry (gelationKernel b lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalWeakSolution (gelationKernel b lam mu eps) u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    (hMb_lt : genMomentENNReal u b 0 < ⊤) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 := by
  obtain ⟨hK, hA3, hK_pos⟩ :=
    gelationKernel_satisfies_A3_and_pos hb_nonneg hb_sub hlam hmu heps hK_loc
  exact gelation_of_A3 hK hu hu₀_nonneg hu₀_inL1 hM1_pos hK_pos
    hb hb_nonneg hb_mono hMb_lt hA3

private def counterexampleWeight (x : ℝ) : ℝ :=
  if x ≤ 1 then x - (1 / 8 : ℝ) * x ^ 4 else (11 / 8 : ℝ) - 1 / (2 * x)

private theorem counterexampleWeight_le {x : ℝ} (hx : x ≤ 1) :
    counterexampleWeight x = x - (1 / 8 : ℝ) * x ^ 4 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private theorem counterexampleWeight_ge {x : ℝ} (hx : 1 ≤ x) :
    counterexampleWeight x = (11 / 8 : ℝ) - 1 / (2 * x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · norm_num [counterexampleWeight]
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx_gt)

private theorem counterexampleWeight_continuousOn :
    ContinuousOn counterexampleWeight (Ici (0 : ℝ)) := by
  have h1 : ContinuousOn counterexampleWeight (Icc (0 : ℝ) 1) :=
    (continuous_id.sub (continuous_const.mul (continuous_pow 4))).continuousOn.congr
      fun x hx ↦ counterexampleWeight_le hx.2
  have h2 : ContinuousOn counterexampleWeight (Ici (1 : ℝ)) :=
    (continuousOn_const.sub (continuousOn_const.div
      (continuous_const.mul continuous_id).continuousOn
      fun x hx ↦ by change (2 : ℝ) * x ≠ 0; linarith [mem_Ici.mp hx])).congr
      fun x hx ↦ counterexampleWeight_ge hx
  rw [← Icc_union_Ici_eq_Ici zero_le_one]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici

private def counterexampleDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then 1 - (1 / 2 : ℝ) * x ^ 3 else 1 / (2 * x ^ 2)

private theorem counterexampleDeriv_strictAntiOn :
    StrictAntiOn counterexampleDeriv (Ioi (0 : ℝ)) := by
  have hle : ∀ {z : ℝ}, z ≤ 1 → counterexampleDeriv z = 1 - (1 / 2 : ℝ) * z ^ 3 := fun hz ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hge : ∀ {z : ℝ}, 1 ≤ z → counterexampleDeriv z = 1 / (2 * z ^ 2) := by
    intro z hz
    rcases eq_or_lt_of_le hz with rfl | hz_gt
    · norm_num [counterexampleDeriv]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hz_gt)
  intro x hx y hy hxy
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [hle (hxy.le.trans hy1), hle hy1]
    linarith [pow_lt_pow_left₀ hxy hx.le (by norm_num : 3 ≠ 0)]
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [hge hx1, hge hy1.le]
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    · have hlt1 : counterexampleDeriv 1 < counterexampleDeriv x := by
        rw [hle hx1.le, hle le_rfl]
        linarith [pow_lt_pow_left₀ hx1 hx.le (by norm_num : 3 ≠ 0)]
      have hlt2 : counterexampleDeriv y < counterexampleDeriv 1 := by
        rw [hge le_rfl, hge hy1.le]
        exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
      exact lt_trans hlt2 hlt1

private theorem counterexampleWeight_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt counterexampleWeight (counterexampleDeriv x) x := by
  have hf1 : ∀ z : ℝ,
      HasDerivAt (fun y : ℝ ↦ y - (1 / 8 : ℝ) * y ^ 4) (1 - (1 / 2 : ℝ) * z ^ 3) z := by
    intro z
    convert (hasDerivAt_id z).sub ((hasDerivAt_pow 4 z).const_mul (1 / 8 : ℝ)) using 1
    · ext y; dsimp only [Pi.sub_apply, id_eq]
    · norm_num; ring
  have hf2 : ∀ {z : ℝ}, z ≠ 0 →
      HasDerivAt (fun y : ℝ ↦ (11 / 8 : ℝ) - 1 / (2 * y)) (1 / (2 * z ^ 2)) z := by
    intro z hz
    convert ((hasDerivAt_inv hz).const_mul (-(1 / 2 : ℝ))).const_add (11 / 8 : ℝ) using 1
    · ext y; ring
    · ring
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · dsimp only [counterexampleDeriv]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1.le h]
    exact (hf1 x).congr_of_eventuallyEq
      ((eventually_lt_nhds hx1).mono fun _ hy ↦ counterexampleWeight_le hy.le)
  · have hleft : HasDerivWithinAt counterexampleWeight (counterexampleDeriv 1) (Iic (1 : ℝ)) 1 := by
      have hd := (hf1 1).hasDerivWithinAt (s := Iic (1 : ℝ))
      have heq : (1 - (1 / 2 : ℝ) * (1 : ℝ) ^ 3) = counterexampleDeriv 1 := by
        norm_num [counterexampleDeriv]
      rw [heq] at hd
      exact hd.congr (fun _ hy ↦ counterexampleWeight_le hy) (counterexampleWeight_le le_rfl)
    have hright :
        HasDerivWithinAt counterexampleWeight (counterexampleDeriv 1) (Ici (1 : ℝ)) 1 := by
      have hd := (hf2 one_ne_zero).hasDerivWithinAt (s := Ici (1 : ℝ))
      have heq : (1 / (2 * (1 : ℝ) ^ 2)) = counterexampleDeriv 1 := by
        norm_num [counterexampleDeriv]
      rw [heq] at hd
      exact hd.congr (fun _ hy ↦ counterexampleWeight_ge hy) (counterexampleWeight_ge le_rfl)
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · dsimp only [counterexampleDeriv]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx1)]
    exact (hf2 hx.ne').congr_of_eventuallyEq
      ((eventually_gt_nhds hx1).mono fun _ hy ↦ counterexampleWeight_ge hy.le)

private theorem counterexampleWeight_strictConcaveOn :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) counterexampleWeight := by
  have hordered : ∀ u v a b : ℝ, 0 ≤ u → u < v → 0 < a → 0 < b → a + b = 1 →
      a * counterexampleWeight u + b * counterexampleWeight v <
        counterexampleWeight (a * u + b * v) := by
    intro u v a b hu huv ha hb hab
    let w : ℝ := a * u + b * v
    have hwu : w - u = b * (v - u) := by
      calc a * u + b * v - u = (a + b - 1) * u + b * (v - u) := by ring
        _ = b * (v - u) := by rw [hab]; ring
    have hvw : v - w = a * (v - u) := by
      calc v - (a * u + b * v) = (1 - (a + b)) * v + a * (v - u) := by ring
        _ = a * (v - u) := by rw [hab]; ring
    have huw : u < w := by nlinarith
    have hwv : w < v := by nlinarith
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope counterexampleWeight counterexampleDeriv huw
      (counterexampleWeight_continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu)))
      fun x hx ↦ counterexampleWeight_hasDerivAt (lt_of_le_of_lt hu hx.1)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope counterexampleWeight counterexampleDeriv hwv
      (counterexampleWeight_continuousOn.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (le_trans hu huw.le))))
      fun x hx ↦ counterexampleWeight_hasDerivAt (lt_of_le_of_lt (le_trans hu huw.le) hx.1)
    have hc₁_pos : 0 < c₁ := lt_of_le_of_lt hu hc₁.1
    have hg : counterexampleDeriv c₂ < counterexampleDeriv c₁ :=
      counterexampleDeriv_strictAntiOn hc₁_pos
        (lt_trans hc₁_pos (lt_trans hc₁.2 hc₂.1)) (lt_trans hc₁.2 hc₂.1)
    rw [hs₁, hs₂] at hg
    have hvu_pos : 0 < v - u := sub_pos.mpr huv
    have hnum_eq : a * (counterexampleWeight w - counterexampleWeight u) -
        b * (counterexampleWeight v - counterexampleWeight w) =
        counterexampleWeight w - (a * counterexampleWeight u + b * counterexampleWeight v) := by
      calc a * (counterexampleWeight w - counterexampleWeight u) -
            b * (counterexampleWeight v - counterexampleWeight w)
          = (a + b) * counterexampleWeight w -
              (a * counterexampleWeight u + b * counterexampleWeight v) := by ring
        _ = counterexampleWeight w -
              (a * counterexampleWeight u + b * counterexampleWeight v) := by rw [hab, one_mul]
    have hid : (counterexampleWeight w - counterexampleWeight u) / (w - u) -
        (counterexampleWeight v - counterexampleWeight w) / (v - w) =
        (counterexampleWeight w - (a * counterexampleWeight u + b * counterexampleWeight v)) /
          (a * b * (v - u)) := by
      rw [← hnum_eq, hwu, hvw]
      field_simp [ha.ne', hb.ne', hvu_pos.ne']
    have hnum_pos : 0 < counterexampleWeight w -
        (a * counterexampleWeight u + b * counterexampleWeight v) :=
      (div_pos_iff_of_pos_right (mul_pos (mul_pos ha hb) hvu_pos)).mp (by linarith)
    linarith
  refine ⟨convex_Ici (0 : ℝ), fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  rcases lt_or_gt_of_ne huv with huv_lt | hvu_lt
  · simpa only [smul_eq_mul] using hordered u v a b hu huv_lt ha hb hab
  · simpa only [smul_eq_mul, add_comm] using
      hordered v u b a hv hvu_lt hb ha (add_comm a b ▸ hab)

private theorem dyadicSquare_kernel_ge {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Ioo ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n))
    (hy : y ∈ Ioo ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)) :
    (1 / 2 : ℝ) * (4 : ℝ) ^ n ≤ gelationKernel counterexampleWeight 1 0 1 x y := by
  have hx_pos : 0 < x := lt_trans (by positivity) hx.1
  have hy_pos : 0 < y := lt_trans (by positivity) hy.1
  have hr_le : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hn
  have hx1 : x ≤ 1 := by linarith [hx.2]
  have hy1 : y ≤ 1 := by linarith [hy.2]
  have hxy1 : x + y ≤ 1 := by linarith [hx.2, hy.2]
  set D : ℝ := counterexampleWeight x + counterexampleWeight y - counterexampleWeight (x + y)
  have hD_eq : D = (1 / 4 : ℝ) * x * y * (2 * x ^ 2 + 3 * x * y + 2 * y ^ 2) := by
    dsimp only [D]
    rw [counterexampleWeight_le hx1, counterexampleWeight_le hy1, counterexampleWeight_le hxy1]
    ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  set r : ℝ := (1 / 2 : ℝ) ^ n
  have hr_nn : 0 ≤ r := by positivity
  have hpoly_le : 2 * x ^ 2 + 3 * x * y + 2 * y ^ 2 ≤ 8 * r ^ 2 := by
    have h1 : x ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hx.2.le
    have h2 : x * y ≤ r ^ 2 := by rw [sq]; exact mul_le_mul hx.2.le hy.2.le hy_pos.le hr_nn
    have h3 : y ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hy.2.le
    have h4 : 0 ≤ r ^ 2 := sq_nonneg r
    linarith
  have hD_le : D ≤ 2 * r ^ 2 * (x * y) := by
    rw [hD_eq]
    calc (1 / 4 : ℝ) * x * y * (2 * x ^ 2 + 3 * x * y + 2 * y ^ 2)
        ≤ (1 / 4 : ℝ) * x * y * (8 * r ^ 2) := mul_le_mul_of_nonneg_left hpoly_le (by positivity)
      _ = 2 * r ^ 2 * (x * y) := by ring
  rw [gelationKernel_def, show 1 * x * y - 0 * (x + y + 1) = x * y by ring]
  refine le_trans ?_ (le_max_left _ _)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hD_pos hD_le)
  have hr2 : r ^ 2 = ((4 : ℝ) ^ n)⁻¹ := by
    dsimp only [r]
    rw [← pow_mul, mul_comm n 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      one_div_pow, one_div]
  have hquot_eq : (x * y) / (2 * r ^ 2 * (x * y)) = (1 / 2 : ℝ) * (4 : ℝ) ^ n := by
    calc (x * y) / (2 * r ^ 2 * (x * y))
        = 1 / (2 * r ^ 2) := by field_simp [hx_pos.ne', hy_pos.ne']
      _ = (1 / 2 : ℝ) * (4 : ℝ) ^ n := by rw [hr2]; simp [inv_inv]; ring
  rw [hquot_eq]

/-- **Counterexample to unguarded local integrability in Proposition 6.3
(`Kimura-Miyata-SCE-v2.tex`, lines 1010--1017)**:
Continuity, nonnegativity, monotonicity on $[0, \infty)$, and strict subadditivity on $(0, \infty)$
of the weight $b$ do not guarantee that `gelationKernel b lam mu eps` is locally integrable on
$[0, \infty)^2$. Taking
$$b(x) = \begin{cases} x - \frac{1}{8} x^4 & (x \le 1), \\ \frac{11}{8} - \frac{1}{2x} & (x > 1),
\end{cases}$$
yields $b \in C^1([0, \infty))$ nonnegative, increasing, and strictly concave (hence strictly
subadditive on $(0, \infty)$), while $b(x) + b(y) - b(x + y) = O(x y (x^2 + y^2))$ near $(0, 0)$
produces a non-integrable $r^{-2}$ singularity in `gelationKernel b 1 0 1` on $[0, 1]^2$. -/
theorem gelationKernel_not_locallyIntegrableOn_counterexample :
    ∃ b : ℝ → ℝ,
      ContinuousOn b (Ici (0 : ℝ)) ∧
      (∀ x ≥ 0, 0 ≤ b x) ∧
      MonotoneOn b (Ici (0 : ℝ)) ∧
      StrictSubadditiveOn b (Ioi (0 : ℝ)) ∧
      ¬ LocallyIntegrableOn (Function.uncurry (gelationKernel b 1 0 1))
          (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  have hb_nn : ∀ x ≥ 0, 0 ≤ counterexampleWeight x := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [counterexampleWeight_le hx1]
      have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx hx1
      have hx4 : x ^ 4 ≤ x := by nlinarith
      linarith
    · rw [counterexampleWeight_ge hx1.le]
      have hinv : 1 / (2 * x) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have hb_mono : MonotoneOn counterexampleWeight (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) counterexampleWeight_continuousOn ?_ ?_
    · rw [interior_Ici]
      exact fun x hx ↦ (counterexampleWeight_hasDerivAt hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(counterexampleWeight_hasDerivAt hx).deriv]
      dsimp only [counterexampleDeriv]
      split_ifs with hx1
      · have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.le hx1
        linarith
      · positivity
  have hb_sub : StrictSubadditiveOn counterexampleWeight (Ioi (0 : ℝ)) :=
    strictConcaveOn_strictSubadditiveOn counterexampleWeight_strictConcaveOn (hb_nn 0 le_rfl)
  refine ⟨counterexampleWeight, counterexampleWeight_continuousOn, hb_nn, hb_mono, hb_sub,
    fun hloc ↦ ?_⟩
  let K : ℝ → ℝ → ℝ := gelationKernel counterexampleWeight 1 0 1
  let R : ℕ → Set (ℝ × ℝ) := fun n ↦
    Ioo ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n) ×ˢ
      Ioo ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)
  have hInt : IntegrableOn (Function.uncurry K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hloc.mono_set (prod_mono Icc_subset_Ici_self Icc_subset_Ici_self)).integrableOn_isCompact
      (isCompact_Icc.prod isCompact_Icc)
  have hRn_sub : ∀ n : ℕ, R n ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro n ⟨x, y⟩ ⟨hx, hy⟩
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨⟨by linarith [hx.1, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity],
      hx.2.le.trans hpow_le⟩,
      ⟨by linarith [hy.1, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity],
      hy.2.le.trans hpow_le⟩⟩
  have hRn_vol : ∀ n : ℕ, volume (R n) = ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ n)) := by
    intro n
    have hdiff_nn : 0 ≤ (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1) := by
      have h1 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := by ring
      have h2 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    have hmul : ENNReal.ofReal ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1)) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1)) =
        ENNReal.ofReal (1 / (4 * (4 : ℝ) ^ n)) := by
      refine (ENNReal.ofReal_mul hdiff_nn).symm.trans (congrArg ENNReal.ofReal ?_)
      have h4 : ((1 / 2 : ℝ) ^ n) ^ 2 = 1 / (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
      calc ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1)) * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1))
          = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by ring
        _ = 1 / (4 * (4 : ℝ) ^ n) := by rw [h4]; ring
    simpa only [R, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo] using hmul
  have hRn_disj : Pairwise fun m n ↦ Disjoint (R m) (R n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro p hpm hpn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        simpa [Nat.succ_eq_add_one] using
          pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hlt
      linarith [hpm.1.1, hpn.1.2]
    · have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        simpa [Nat.succ_eq_add_one] using
          pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hlt
      linarith [hpn.1.1, hpm.1.2]
  set M : ℝ := ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.uncurry K p
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * M)
  have hRn_int : ∀ n ∈ Finset.Icc 1 N, (1 / 8 : ℝ) ≤ ∫ p in R n, Function.uncurry K p := by
    intro n hn_mem
    have hn : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
    have hRn_fin : volume (R n) < ⊤ := by rw [hRn_vol n]; exact ENNReal.ofReal_lt_top
    have hmono := integral_mono_ae
      (integrableOn_const (hs := hRn_fin.ne)) (hInt.mono_set (hRn_sub n))
      (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ dyadicSquare_kernel_ge hn hx hy)
    have hconst_val : (∫ _ in R n, (1 / 2 : ℝ) * (4 : ℝ) ^ n) = (1 / 8 : ℝ) := by
      rw [setIntegral_const, measureReal_def, hRn_vol n,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      field_simp
      ring
    linarith
  let S : Set (ℝ × ℝ) := ⋃ n ∈ Finset.Icc 1 N, R n
  have hS_eq : (∫ p in S, Function.uncurry K p) =
      ∑ n ∈ Finset.Icc 1 N, ∫ p in R n, Function.uncurry K p :=
    integral_biUnion_finset (Finset.Icc 1 N)
      (fun _ _ ↦ measurableSet_Ioo.prod measurableSet_Ioo)
      (fun _ _ _ _ hmn ↦ hRn_disj hmn)
      (fun n _ ↦ hInt.mono_set (hRn_sub n))
  have hsum_ge : (N : ℝ) / 8 ≤ ∫ p in S, Function.uncurry K p := by
    rw [hS_eq]
    have h1 := Finset.sum_le_sum hRn_int
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    linarith
  have hS_le_M : (∫ p in S, Function.uncurry K p) ≤ M := by
    refine setIntegral_mono_set hInt ?_ (iUnion₂_subset fun n _ ↦ hRn_sub n).eventuallySubset
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [Function.uncurry, K]
    rw [gelationKernel_def]
    exact le_trans zero_le_one (le_max_right _ _)
  linarith

/-- **Repaired Proposition 6.3 (automatic local integrability when $b$ is concave with
$b(0) > 0$)**:
If $b \in C^0(\overline{\mathbb{R}}_+)$ is concave on $[0, \infty)$ with $b(0) > 0$, then by
`concaveOn_add_le` we have $b(x) + b(y) - b(x + y) \ge b(0) > 0$ for all $x, y \ge 0$, so
`gelationKernel b lam mu eps` is continuous and hence locally integrable on $[0, \infty)^2$. -/
theorem gelationKernel_locallyIntegrableOn_of_concave_pos_zero {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ)))
    (hb_concave : ConcaveOn ℝ (Ici (0 : ℝ)) b)
    (hb0_pos : 0 < b 0) {lam mu eps : ℝ} :
    LocallyIntegrableOn (Function.uncurry (gelationKernel b lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ lam * p.1 * p.2 - mu * (p.1 + p.2 + 1))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (((continuous_const.mul continuous_fst).mul continuous_snd).sub
      (continuous_const.mul
        ((continuous_fst.add continuous_snd).add continuous_const))).continuousOn
  have hb1 : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    hb.comp continuous_fst.continuousOn fun p hp ↦ (mem_prod.mp hp).1
  have hb2 : ContinuousOn (fun p : ℝ × ℝ ↦ b p.2) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    hb.comp continuous_snd.continuousOn fun p hp ↦ (mem_prod.mp hp).2
  have hb12 : ContinuousOn (fun p : ℝ × ℝ ↦ b (p.1 + p.2)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    hb.comp (continuous_fst.add continuous_snd).continuousOn
      fun p hp ↦ add_nonneg (mem_prod.mp hp).1 (mem_prod.mp hp).2
  have hquot : ContinuousOn
      (fun p : ℝ × ℝ ↦ (lam * p.1 * p.2 - mu * (p.1 + p.2 + 1)) /
        (b p.1 + b p.2 - b (p.1 + p.2)))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    refine hnum.div ((hb1.add hb2).sub hb12) fun p hp ↦ ?_
    have hle := concaveOn_add_le hb_concave (mem_prod.mp hp).1 (mem_prod.mp hp).2
    linarith
  have hcont : ContinuousOn (Function.uncurry (gelationKernel b lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    have heq : Function.uncurry (gelationKernel b lam mu eps) =
        fun p : ℝ × ℝ ↦ max ((lam * p.1 * p.2 - mu * (p.1 + p.2 + 1)) /
          (b p.1 + b p.2 - b (p.1 + p.2))) eps := by
      ext ⟨x, y⟩
      exact gelationKernel_def b lam mu eps x y
    rw [heq]
    exact hquot.sup continuousOn_const
  exact hcont.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Ici)

/-- **Repaired Proposition 6.3 (full kernel admissibility when $b$ is concave with $b(0) > 0$)**:
If $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is concave on $[0, \infty)$ with
$b(0) > 0$, then for any $\lambda > 0$, $\mu \ge 0$, and $\varepsilon > 0$,
`gelationKernel b lam mu eps` is automatically a coagulation kernel satisfying `(A3)` and
$\inf_{x, y \ge r} K(x, y) \ge \varepsilon > 0$ for all $r > 0$. -/
theorem gelationKernel_satisfies_A3_and_pos_of_concave_pos_zero {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_concave : ConcaveOn ℝ (Ici (0 : ℝ)) b) (hb0_pos : 0 < b 0)
    {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    IsCoagulationKernel (gelationKernel b lam mu eps) ∧
      SatisfiesA3 (gelationKernel b lam mu eps) b lam mu ∧
      (∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ gelationKernel b lam mu eps x y) := by
  have hb_sub : StrictSubadditiveOn b (Ioi (0 : ℝ)) := fun x hx y hy ↦ by
    linarith [concaveOn_add_le hb_concave (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le]
  exact gelationKernel_satisfies_A3_and_pos hb_nonneg hb_sub hlam hmu heps
    (gelationKernel_locallyIntegrableOn_of_concave_pos_zero hb hb_concave hb0_pos)

/-- **Repaired Proposition 6.3 (gelation consequence for concave weights with $b(0) > 0$)**:
Any global weak solution to the SCE with kernel `gelationKernel b lam mu eps` for a non-decreasing
concave weight $b$ with $b(0) > 0$, $M_1(0) > 0$, and $M^b(0) < \infty$ undergoes gelation. -/
theorem gelationKernel_exhibits_gelation_of_concave_pos_zero {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hb_concave : ConcaveOn ℝ (Ici (0 : ℝ)) b) (hb0_pos : 0 < b 0)
    {lam mu eps : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalWeakSolution (gelationKernel b lam mu eps) u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    (hMb_lt : genMomentENNReal u b 0 < ⊤) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 := by
  obtain ⟨hK, hA3, hK_pos⟩ := gelationKernel_satisfies_A3_and_pos_of_concave_pos_zero
    hb hb_nonneg hb_concave hb0_pos hlam hmu heps
  exact gelation_of_A3 hK hu hu₀_nonneg hu₀_inL1 hM1_pos hK_pos
    hb hb_nonneg hb_mono hMb_lt hA3

/-- **Non-vacuity witness for Proposition 6.3 and Theorem 6.2 ($\mu = 0$)**:
With the bounded strictly subadditive weight $b(x) = \frac{x}{x + 1}$ ($b(0) = 0$) and parameters
$\lambda = 1$, $\mu = 0$, $\varepsilon = \frac{1}{2}$, the gelation kernel
`gelationKernel b 1 0 (1 / 2)` is a valid coagulation kernel satisfying `(A3)` with $\mu = 0$,
uniform strict positivity on $[r, \infty)^2$ for every $r > 0$, and the closed rational form
$$K(x, y) = \frac{(x + 1)(y + 1)(x + y + 1)}{x + y + 2} \qquad (x, y > 0).$$ -/
theorem rationalGelationKernel_satisfies_A3_mu_zero_witness :
    let b : ℝ → ℝ := fun x ↦ x / (x + 1)
    let K : ℝ → ℝ → ℝ := fun x y ↦ (x + 1) * (y + 1) * (x + y + 1) / (x + y + 2)
    ContinuousOn b (Ici (0 : ℝ)) ∧
      (∀ x ≥ 0, 0 ≤ b x) ∧
      MonotoneOn b (Ici (0 : ℝ)) ∧
      StrictSubadditiveOn b (Ioi (0 : ℝ)) ∧
      IsCoagulationKernel (gelationKernel b 1 0 (1 / 2)) ∧
      SatisfiesA3 (gelationKernel b 1 0 (1 / 2)) b 1 0 ∧
      (∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ gelationKernel b 1 0 (1 / 2) x y) ∧
      (∀ x > 0, ∀ y > 0, gelationKernel b 1 0 (1 / 2) x y = K x y) ∧
      IsCoagulationKernel K ∧
      SatisfiesA3 K b 1 0 ∧
      (∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ K x y) := by
  dsimp only
  let b : ℝ → ℝ := fun x ↦ x / (x + 1)
  let K : ℝ → ℝ → ℝ := fun x y ↦ (x + 1) * (y + 1) * (x + y + 1) / (x + y + 2)
  have hb_cont : ContinuousOn b (Ici (0 : ℝ)) :=
    continuousOn_id.div (continuous_id.add continuous_const).continuousOn
      fun x hx ↦ by linarith [mem_Ici.mp hx]
  have hb_nn : ∀ x ≥ 0, 0 ≤ b x := fun x hx ↦ div_nonneg hx (by linarith)
  have hb_mono : MonotoneOn b (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    dsimp only [b]
    rw [div_le_div_iff₀ (by linarith [mem_Ici.mp hx]) (by linarith [mem_Ici.mp hy])]
    nlinarith
  have hdiff_id : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      b x + b y - b (x + y) = x * y * (x + y + 2) / ((x + 1) * (y + 1) * (x + y + 1)) := by
    intro x y hx hy
    dsimp only [b]
    field_simp [(by linarith : x + 1 ≠ 0), (by linarith : y + 1 ≠ 0),
      (by linarith : x + y + 1 ≠ 0)]
    ring
  have hb_sub : StrictSubadditiveOn b (Ioi (0 : ℝ)) := by
    intro x hx y hy
    have h_eq := hdiff_id x y (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le
    have h_pos : 0 < x * y * (x + y + 2) / ((x + 1) * (y + 1) * (x + y + 1)) := by
      have := mem_Ioi.mp hx; have := mem_Ioi.mp hy; positivity
    linarith
  have hK_ge_half : ∀ x ≥ 0, ∀ y ≥ 0, (1 / 2 : ℝ) ≤ K x y := by
    intro x hx y hy
    dsimp only [K]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have h1 : 0 ≤ 2 * x * y * (x + y + 1) := by positivity
    have h2 : 0 ≤ (x + y) ^ 2 := sq_nonneg (x + y)
    linarith
  have h_gel_eq : ∀ x > 0, ∀ y > 0, gelationKernel b 1 0 (1 / 2) x y = K x y := by
    intro x hx y hy
    rw [gelationKernel_def]
    have hquot : (1 * x * y - 0 * (x + y + 1)) / (b x + b y - b (x + y)) = K x y := by
      rw [hdiff_id x y hx.le hy.le]
      dsimp only [K]
      field_simp [hx.ne', hy.ne', (by linarith : x + 1 ≠ 0), (by linarith : y + 1 ≠ 0),
        (by linarith : x + y + 1 ≠ 0), (by linarith : x + y + 2 ≠ 0)]
      ring
    rw [hquot, max_eq_left (hK_ge_half x hx.le y hy.le)]
  have hK_cont : ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 + 1) * (p.2 + 1) * (p.1 + p.2 + 1))
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
      (((continuous_fst.add continuous_const).mul (continuous_snd.add continuous_const)).mul
        ((continuous_fst.add continuous_snd).add continuous_const)).continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + p.2 + 2) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
      ((continuous_fst.add continuous_snd).add continuous_const).continuousOn
    exact hnum.div hden fun p hp ↦ by
      linarith [mem_Ici.mp (mem_prod.mp hp).1, mem_Ici.mp (mem_prod.mp hp).2]
  have hK_is : IsCoagulationKernel K :=
    { locallyIntegrable := hK_cont.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Ici)
      symm := fun x _ y _ ↦ by dsimp only [K]; ring
      nonneg := fun x hx y hy ↦ by dsimp only [K]; positivity }
  have h_gel_loc : LocallyIntegrableOn (Function.uncurry (gelationKernel b 1 0 (1 / 2)))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    refine hK_is.locallyIntegrable.congr ?_
    change ∀ᵐ p ∂volume.restrict (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)),
      Function.uncurry K p = Function.uncurry (gelationKernel b 1 0 (1 / 2)) p
    rw [ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Ici)]
    have hN_null : volume ((({0} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ))) = 0 :=
      measure_union_null
        (by rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul])
        (by rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero])
    have hN_ae : ∀ᵐ p : ℝ × ℝ, p ∉ (({0} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ)) :=
      compl_mem_ae_iff.mpr hN_null
    filter_upwards [hN_ae] with ⟨x, y⟩ hnot ⟨hx, hy⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx fun h ↦ hnot (Or.inl ⟨h.symm, mem_univ y⟩)
    have hy_pos : 0 < y := lt_of_le_of_ne hy fun h ↦ hnot (Or.inr ⟨mem_univ x, h.symm⟩)
    exact (h_gel_eq x hx_pos y hy_pos).symm
  obtain ⟨hK_gel, hA3_gel, hpos_gel⟩ :=
    gelationKernel_satisfies_A3_and_pos hb_nn hb_sub zero_lt_one le_rfl (by norm_num) h_gel_loc
  have hK_A3 : SatisfiesA3 K b 1 0 := by
    refine ⟨zero_lt_one, le_rfl, fun x hx y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [b]
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp [b]
      · have h_eq : (b (x + y) - b x - b y) * K x y = -1 * x * y + 0 * (x + y + 1) := by
          have hsub_eq : b (x + y) - b x - b y =
              -(x * y * (x + y + 2) / ((x + 1) * (y + 1) * (x + y + 1))) := by
            linarith [hdiff_id x y hx_pos.le hy_pos.le]
          rw [hsub_eq]
          dsimp only [K]
          field_simp [(by linarith : x + 1 ≠ 0), (by linarith : y + 1 ≠ 0),
            (by linarith : x + y + 1 ≠ 0), (by linarith : x + y + 2 ≠ 0)]
          ring
        exact h_eq.le
  have hK_pos : ∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ K x y := fun r hr ↦
    ⟨1 / 2, by norm_num, fun x hx y hy ↦ hK_ge_half x (le_trans hr.le hx) y (le_trans hr.le hy)⟩
  exact ⟨hb_cont, hb_nn, hb_mono, hb_sub, hK_gel, hA3_gel, hpos_gel,
    h_gel_eq, hK_is, hK_A3, hK_pos⟩

end GelationKernels

end Papers.arxiv_2506_08017
