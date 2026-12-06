module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.MomentIdentities
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.Monotone

/-!
# Rate of Convergence in Functions with Derivative of Bounded Variation

Formalization of Section 5 (`Rate of Convergence`, lines 363-544) of Deo and Kumar
(`arXiv:2503.02243v1`), proving the Bojanic-Cheng quantitative convergence bound for the
Baskakov-Durrmeyer-Boas-Buck operators `boasBuckDurrmeyerOp` on `MemDBV` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2503_02243.MemDBV`: class `DBV[0, ∞)` of continuous functions on `[0, ∞)` with
  quadratic growth and locally bounded-variation derivative `g`.
* `Papers.arxiv_2503_02243.leftDerivLim`, `Papers.arxiv_2503_02243.rightDerivLim`,
  `Papers.arxiv_2503_02243.centeredDeriv`: one-sided limits `g(x⁻)`, `g(x⁺)` and centered
  auxiliary derivative `f'_x(t)`.
* `Papers.arxiv_2503_02243.durrmeyerCdf`, `Papers.arxiv_2503_02243.durrmeyerCdf_le_of_lt`,
  `Papers.arxiv_2503_02243.one_sub_durrmeyerCdf_le_of_lt`: cumulative distribution kernel
  `ξ_n(x, y)` and tail bounds (Lemma 5.1, with the missing `1 / n` factor restored).
* `Papers.arxiv_2503_02243.boasBuckDurrmeyerOp_sub_le_of_memDBV`,
  `Papers.arxiv_2503_02243.eventually_boasBuckDurrmeyerOp_sub_le_of_memDBV`: quantitative rate
  of convergence on `DBV[0, ∞)` (Theorem 5.1).
* `Papers.arxiv_2503_02243.erratum_lemma5_1_missing_n`: formal witness that the printed Lemma
  5.1 bound without `1 / n` fails to decay as `n → ∞`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat ENNReal
open Filter MeasureTheory Set

/-! ### Class `DBV[0, ∞)`, One-Sided Limits, and Centered Derivative `centeredDeriv` -/

/-- Class `DBV[0, ∞)` of continuous functions `f : ℝ → ℝ` on `[0, ∞)` bounded by
`K_f * (s ^ 2 + 1)` and represented on every `[a, b] ⊆ [0, ∞)` as the indefinite integral of a
locally bounded-variation derivative `g : ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore] def MemDBV (K_f : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ 0 ≤ K_f ∧ (∀ s : ℝ, 0 ≤ s → |f s| ≤ K_f * (s ^ 2 + 1)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → BoundedVariationOn g (Icc a b)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ t in a..b, g t) = f b - f a)

@[simp, grind =]
lemma memDBV_iff {K_f : ℝ} {f g : ℝ → ℝ} :
    MemDBV K_f f g ↔ ContinuousOn f (Ici 0) ∧ 0 ≤ K_f ∧
      (∀ s : ℝ, 0 ≤ s → |f s| ≤ K_f * (s ^ 2 + 1)) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → BoundedVariationOn g (Icc a b)) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ t in a..b, g t) = f b - f a) := Iff.rfl

/-- Existence of the left limit `g(x⁻)` at every `x ∈ (a, b]` for `g` of bounded variation. -/
theorem boundedVariationOn_exists_tendsto_nhdsLT {g : ℝ → ℝ} {a b x : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hax : a < x) (hxb : x ≤ b) :
    ∃ l : ℝ, Tendsto g (𝓝[<] x) (𝓝 l) := by
  obtain ⟨p, q, hp, hq, hgpq⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hne : (Ioo a x).Nonempty := ⟨(a + x) / 2, by linarith, by linarith⟩
  have hsub : Ioo a x ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hxb)
  have hx_mem : x ∈ Icc a b := ⟨hax.le, hxb⟩
  have hp_bdd : BddAbove (p '' Ioo a x) :=
    ⟨p x, by rintro _ ⟨w, hw, rfl⟩; exact hp (hsub hw) hx_mem hw.2.le⟩
  have hq_bdd : BddAbove (q '' Ioo a x) :=
    ⟨q x, by rintro _ ⟨w, hw, rfl⟩; exact hq (hsub hw) hx_mem hw.2.le⟩
  refine ⟨sSup (p '' Ioo a x) - sSup (q '' Ioo a x), ?_⟩
  rw [hgpq]
  exact ((hp.mono hsub).tendsto_nhdsWithin_Ioo_left hne hp_bdd).sub
    ((hq.mono hsub).tendsto_nhdsWithin_Ioo_left hne hq_bdd)

/-- Existence of the right limit `g(x⁺)` at every `x ∈ [a, b)` for `g` of bounded variation. -/
theorem boundedVariationOn_exists_tendsto_nhdsGT {g : ℝ → ℝ} {a b x : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hax : a ≤ x) (hxb : x < b) :
    ∃ r : ℝ, Tendsto g (𝓝[>] x) (𝓝 r) := by
  obtain ⟨p, q, hp, hq, hgpq⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hne : (Ioo x b).Nonempty := ⟨(x + b) / 2, by linarith, by linarith⟩
  have hsub : Ioo x b ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hax)
  have hx_mem : x ∈ Icc a b := ⟨hax, hxb.le⟩
  have hp_bdd : BddBelow (p '' Ioo x b) :=
    ⟨p x, by rintro _ ⟨w, hw, rfl⟩; exact hp hx_mem (hsub hw) hw.1.le⟩
  have hq_bdd : BddBelow (q '' Ioo x b) :=
    ⟨q x, by rintro _ ⟨w, hw, rfl⟩; exact hq hx_mem (hsub hw) hw.1.le⟩
  refine ⟨sInf (p '' Ioo x b) - sInf (q '' Ioo x b), ?_⟩
  rw [hgpq]
  exact ((hp.mono hsub).tendsto_nhdsWithin_Ioo_right hne hp_bdd).sub
    ((hq.mono hsub).tendsto_nhdsWithin_Ioo_right hne hq_bdd)

/-- Left limit `g(x⁻) = lim_{t → x⁻} g(t)` of a real function `g : ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftDerivLim (g : ℝ → ℝ) (x : ℝ) : ℝ := limUnder (𝓝[<] x) g

/-- Right limit `g(x⁺) = lim_{t → x⁺} g(t)` of a real function `g : ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rightDerivLim (g : ℝ → ℝ) (x : ℝ) : ℝ := limUnder (𝓝[>] x) g

theorem leftDerivLim_spec {g : ℝ → ℝ} {x l : ℝ} (hl : Tendsto g (𝓝[<] x) (𝓝 l)) :
    leftDerivLim g x = l := hl.limUnder_eq

theorem rightDerivLim_spec {g : ℝ → ℝ} {x r : ℝ} (hr : Tendsto g (𝓝[>] x) (𝓝 r)) :
    rightDerivLim g x = r := hr.limUnder_eq

theorem boundedVariationOn_tendsto_leftDerivLim {g : ℝ → ℝ} {a b x : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hax : a < x) (hxb : x ≤ b) :
    Tendsto g (𝓝[<] x) (𝓝 (leftDerivLim g x)) :=
  tendsto_nhds_limUnder (boundedVariationOn_exists_tendsto_nhdsLT hg hax hxb)

theorem boundedVariationOn_tendsto_rightDerivLim {g : ℝ → ℝ} {a b x : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hax : a ≤ x) (hxb : x < b) :
    Tendsto g (𝓝[>] x) (𝓝 (rightDerivLim g x)) :=
  tendsto_nhds_limUnder (boundedVariationOn_exists_tendsto_nhdsGT hg hax hxb)

/-- Centered auxiliary function `f'_x(t)` from Section 5 (lines 370-376): equal to
`g(t) - g(x⁻)` for `t < x`, `0` for `t = x`, and `g(t) - g(x⁺)` for `t > x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def centeredDeriv (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t < x then g t - leftDerivLim g x else if t = x then 0 else g t - rightDerivLim g x

lemma centeredDeriv_of_lt {g : ℝ → ℝ} {x t : ℝ} (ht : t < x) :
    centeredDeriv g x t = g t - leftDerivLim g x := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =]
theorem centeredDeriv_self_eq_zero (g : ℝ → ℝ) (x : ℝ) : centeredDeriv g x x = 0 := by
  simp [centeredDeriv]

lemma centeredDeriv_of_gt {g : ℝ → ℝ} {x t : ℝ} (ht : x < t) :
    centeredDeriv g x t = g t - rightDerivLim g x := by
  rw [centeredDeriv, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h.le)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne'

private lemma boundedVariationOn_centeredDeriv_left {g : ℝ → ℝ} {a x : ℝ}
    (hg : BoundedVariationOn g (Icc a x)) : BoundedVariationOn (centeredDeriv g x) (Icc a x) := by
  have hbound : eVariationOn (centeredDeriv g x) (Icc a x) ≤
      eVariationOn g (Icc a x) + edist (leftDerivLim g x) (g x) := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hstep : ∀ i ∈ Finset.range n,
        edist (centeredDeriv g x (u (i + 1))) (centeredDeriv g x (u i)) ≤
          edist (g (u (i + 1))) (g (u i)) +
            if u i < x ∧ u (i + 1) = x then edist (leftDerivLim g x) (g x) else 0 := by
      intro i _
      rcases lt_or_eq_of_le (hus (i + 1)).2 with h2lt | h2eq
      · have h1lt : u i < x := lt_of_le_of_lt (hu (Nat.le_succ i)) h2lt
        rw [centeredDeriv_of_lt h2lt, centeredDeriv_of_lt h1lt,
          ite_eq_right_iff.mpr fun h ↦ False.elim (h2lt.ne h.2), add_zero, edist_sub_right]
      · rcases lt_or_eq_of_le (hus i).2 with h1lt | h1eq
        · rw [centeredDeriv_of_lt h1lt, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h1lt, h2eq⟩),
            h2eq, centeredDeriv_self_eq_zero, edist_comm, ← sub_self (leftDerivLim g x),
            edist_sub_right, edist_comm (leftDerivLim g x) (g x), edist_comm (g x) (g (u i))]
          exact edist_triangle (g (u i)) (g x) (leftDerivLim g x)
        · rw [h1eq, h2eq, centeredDeriv_self_eq_zero, edist_self,
            ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl x h.1), add_zero]; exact zero_le
    have hsum1 : ∑ i ∈ Finset.range n,
        (if u i < x ∧ u (i + 1) = x then edist (leftDerivLim g x) (g x) else 0) ≤
        edist (leftDerivLim g x) (g x) := by
      by_cases hex : ∃ i ∈ Finset.range n, u i < x ∧ u (i + 1) = x
      · obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ False.elim (h hi₀))
        · intro j _ hjne; refine ite_eq_right_iff.mpr ?_; rintro ⟨hj1, hj2⟩
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · have := hu (Nat.succ_le_of_lt hlt); linarith [hj2, hi₀.1]
          · have := hu (Nat.succ_le_of_lt hgt); linarith [hi₀.2, hj1]
        · exact fun hnot ↦ False.elim (hnot hi₀_mem)
      · push Not at hex
        exact (Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (hex i hi h.1 h.2)).trans_le zero_le
    exact (Finset.sum_le_sum hstep).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add (eVariationOn.sum_le hu hus) hsum1)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hg, edist_ne_top _ _⟩) hbound

private lemma boundedVariationOn_centeredDeriv_right {g : ℝ → ℝ} {x b : ℝ}
    (hg : BoundedVariationOn g (Icc x b)) : BoundedVariationOn (centeredDeriv g x) (Icc x b) := by
  have hbound : eVariationOn (centeredDeriv g x) (Icc x b) ≤
      eVariationOn g (Icc x b) + edist (g x) (rightDerivLim g x) := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hstep : ∀ i ∈ Finset.range n,
        edist (centeredDeriv g x (u (i + 1))) (centeredDeriv g x (u i)) ≤
          edist (g (u (i + 1))) (g (u i)) +
            if u i = x ∧ x < u (i + 1) then edist (g x) (rightDerivLim g x) else 0 := by
      intro i _
      rcases lt_or_eq_of_le (hus i).1 with h1gt | h1eq
      · have h2gt : x < u (i + 1) := lt_of_lt_of_le h1gt (hu (Nat.le_succ i))
        rw [centeredDeriv_of_gt h2gt, centeredDeriv_of_gt h1gt,
          ite_eq_right_iff.mpr fun h ↦ False.elim (h1gt.ne' h.1), add_zero, edist_sub_right]
      · rcases lt_or_eq_of_le (hus (i + 1)).1 with h2gt | h2eq
        · rw [centeredDeriv_of_gt h2gt,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h1eq.symm, h2gt⟩),
            ← h1eq, centeredDeriv_self_eq_zero, ← sub_self (rightDerivLim g x),
            edist_sub_right]
          exact edist_triangle (g (u (i + 1))) (g x) (rightDerivLim g x)
        · rw [← h1eq, ← h2eq, centeredDeriv_self_eq_zero, edist_self,
            ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl x h.2), add_zero]; exact zero_le
    have hsum1 : ∑ i ∈ Finset.range n,
        (if u i = x ∧ x < u (i + 1) then edist (g x) (rightDerivLim g x) else 0) ≤
        edist (g x) (rightDerivLim g x) := by
      by_cases hex : ∃ i ∈ Finset.range n, u i = x ∧ x < u (i + 1)
      · obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ False.elim (h hi₀))
        · intro j _ hjne; refine ite_eq_right_iff.mpr ?_; rintro ⟨hj1, hj2⟩
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · have := hu (Nat.succ_le_of_lt hlt); linarith [hj2, hi₀.1]
          · have := hu (Nat.succ_le_of_lt hgt); linarith [hi₀.2, hj1]
        · exact fun hnot ↦ False.elim (hnot hi₀_mem)
      · push Not at hex
        exact (Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge (hex i hi h.1) h.2)).trans_le
          zero_le
    exact (Finset.sum_le_sum hstep).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add (eVariationOn.sum_le hu hus) hsum1)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hg, edist_ne_top _ _⟩) hbound

/-- The centered function `centeredDeriv g x` has bounded variation on `[a, b]` whenever `g`
does and `a ≤ x ≤ b`. -/
theorem boundedVariationOn_centeredDeriv {g : ℝ → ℝ} {a b x : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hax : a ≤ x) (hxb : x ≤ b) :
    BoundedVariationOn (centeredDeriv g x) (Icc a b) := by
  have h1 := boundedVariationOn_centeredDeriv_left (hg.mono (Icc_subset_Icc_right hxb))
  have h2 := boundedVariationOn_centeredDeriv_right (hg.mono (Icc_subset_Icc_left hax))
  have hsplit := eVariationOn.Icc_add_Icc (centeredDeriv g x) (s := univ) hax hxb (mem_univ x)
  simp only [univ_inter] at hsplit; rw [BoundedVariationOn, ← hsplit]
  exact ENNReal.add_ne_top.mpr ⟨h1, h2⟩

/-- Pointwise bound `|centeredDeriv g x s| ≤ V_s^x(centeredDeriv g x)` for `a ≤ s ≤ x`. -/
theorem abs_centeredDeriv_le_eVariationOn_left {g : ℝ → ℝ} {a s x : ℝ}
    (hg : BoundedVariationOn g (Icc a x)) (has : a ≤ s) (hsx : s ≤ x) :
    |centeredDeriv g x s| ≤ (eVariationOn (centeredDeriv g x) (Icc s x)).toReal := by
  have hbv : BoundedVariationOn (centeredDeriv g x) (Icc s x) :=
    (boundedVariationOn_centeredDeriv hg (has.trans hsx) le_rfl).mono (Icc_subset_Icc_left has)
  have hd := hbv.dist_le (left_mem_Icc.mpr hsx) (right_mem_Icc.mpr hsx)
  rwa [centeredDeriv_self_eq_zero, Real.dist_eq, sub_zero] at hd

/-- Pointwise bound `|centeredDeriv g x s| ≤ V_x^s(centeredDeriv g x)` for `x ≤ s ≤ b`. -/
theorem abs_centeredDeriv_le_eVariationOn_right {g : ℝ → ℝ} {x s b : ℝ}
    (hg : BoundedVariationOn g (Icc x b)) (hxs : x ≤ s) (hsb : s ≤ b) :
    |centeredDeriv g x s| ≤ (eVariationOn (centeredDeriv g x) (Icc x s)).toReal := by
  have hbv : BoundedVariationOn (centeredDeriv g x) (Icc x s) :=
    (boundedVariationOn_centeredDeriv hg le_rfl (hxs.trans hsb)).mono (Icc_subset_Icc_right hsb)
  have hd := hbv.dist_le (right_mem_Icc.mpr hxs) (left_mem_Icc.mpr hxs)
  rwa [centeredDeriv_self_eq_zero, Real.dist_eq, sub_zero] at hd

/-! ### Cumulative Kernel `durrmeyerCdf` and Tail Bounds (Lemma 5.1) -/

/-- Cumulative distribution function `ξ_n(x, y)` of the Baskakov-Durrmeyer-Boas-Buck measure
on `[0, ∞)`, including the point mass `Θ_0(nx) / (S(1) ξ(p_n(x)))` at `0` for `y ≥ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def durrmeyerCdf (B : BoasBuckSetup) (n : ℕ) (x y : ℝ) : ℝ :=
  if y < 0 then 0 else (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) +
    ∫ s in Ioc 0 y, durrmeyerKernel B n x s

lemma durrmeyerCdf_of_lt_zero (B : BoasBuckSetup) (n : ℕ) (x : ℝ) {y : ℝ} (hy : y < 0) :
    durrmeyerCdf B n x y = 0 :=
  show (if y < 0 then 0 else (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) +
    ∫ s in Ioc 0 y, durrmeyerKernel B n x s) = 0 from ite_eq_left_iff.mpr fun h ↦ absurd hy h

lemma durrmeyerCdf_of_nonneg (B : BoasBuckSetup) (n : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    durrmeyerCdf B n x y = (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) +
      ∫ s in Ioc 0 y, durrmeyerKernel B n x s :=
  show (if y < 0 then 0 else (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) +
    ∫ s in Ioc 0 y, durrmeyerKernel B n x s) = _ from
      ite_eq_right_iff.mpr fun h ↦ absurd hy (not_le_of_gt h)

private lemma integrableOn_durrmeyerKernel (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (durrmeyerKernel B n x) (Ioi 0) := by
  simpa only [mul_one] using
    integrableOn_durrmeyerKernel_mul B hn (durrmeyerAdmissible_const n 1) hx

private lemma point_mass_add_setIntegral_durrmeyerKernel (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) :
    (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) +
      ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s = 1 := by
  have h1 := boasBuckDurrmeyerOp_eq_point_add_integral B hn (durrmeyerAdmissible_const n 1) hx
  rw [boasBuckDurrmeyerOp_one B hn hx] at h1; simpa only [mul_one] using h1.symm

/-- Nonnegativity `0 ≤ durrmeyerCdf B n x y` for `n ≥ 1`, `x ≥ 0`, `y : ℝ`. -/
theorem durrmeyerCdf_nonneg (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ durrmeyerCdf B n x y := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [durrmeyerCdf_of_lt_zero B n x hy]
  · rw [durrmeyerCdf_of_nonneg B n x hy]
    have hp0 : 0 ≤ B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x)) :=
      div_nonneg (B.boasBuckPoly_nonneg (by positivity)) (B.denom_pos hn hx).le
    have hint : 0 ≤ ∫ s in Ioc 0 y, durrmeyerKernel B n x s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦ durrmeyerKernel_nonneg B hn hx hs.1.le
    linarith

/-- Monotonicity of `y ↦ durrmeyerCdf B n x y` on `ℝ` for `n ≥ 1`, `x ≥ 0`. -/
theorem monotone_durrmeyerCdf (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) : Monotone (durrmeyerCdf B n x) := by
  intro y₁ y₂ hy
  rcases lt_or_ge y₂ 0 with hy₂ | hy₂
  · rw [durrmeyerCdf_of_lt_zero B n x (lt_of_le_of_lt hy hy₂), durrmeyerCdf_of_lt_zero B n x hy₂]
  · rcases lt_or_ge y₁ 0 with hy₁ | hy₁
    · rw [durrmeyerCdf_of_lt_zero B n x hy₁]; exact durrmeyerCdf_nonneg B hn hx y₂
    · rw [durrmeyerCdf_of_nonneg B n x hy₁, durrmeyerCdf_of_nonneg B n x hy₂]; gcongr 1
      refine setIntegral_mono_set
        ((integrableOn_durrmeyerKernel B hn hx).mono_set Ioc_subset_Ioi_self)
        ?_ (Eventually.of_forall (Ioc_subset_Ioc_right hy))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact durrmeyerKernel_nonneg B hn hx hs.1.le

/-- Tail identity `1 - durrmeyerCdf B n x z = ∫ s in Ioi z, durrmeyerKernel B n x s`
for `z ≥ 0`. -/
theorem one_sub_durrmeyerCdf_eq_setIntegral (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    1 - durrmeyerCdf B n x z = ∫ s in Ioi z, durrmeyerKernel B n x s := by
  have hint := integrableOn_durrmeyerKernel B hn hx
  have hsplit : ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s =
      (∫ s in Ioc 0 z, durrmeyerKernel B n x s) + ∫ s in Ioi z, durrmeyerKernel B n x s := by
    rw [← Ioc_union_Ioi_eq_Ioi hz]
    exact setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := z)) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hz))
  have htot := point_mass_add_setIntegral_durrmeyerKernel B hn hx
  have hcdf := durrmeyerCdf_of_nonneg B n x hz; linarith

/-- Upper bound `durrmeyerCdf B n x y ≤ 1` for `n ≥ 1`, `x ≥ 0`, `y : ℝ`. -/
theorem durrmeyerCdf_le_one (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : durrmeyerCdf B n x y ≤ 1 := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [durrmeyerCdf_of_lt_zero B n x hy]; norm_num
  · have htail := one_sub_durrmeyerCdf_eq_setIntegral B hn hx hy
    have hnn : 0 ≤ ∫ s in Ioi y, durrmeyerKernel B n x s :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        durrmeyerKernel_nonneg B hn hx (hy.trans (mem_Ioi.mp hs).le)
    linarith

private lemma durrmeyerAdmissible_quad_center {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    DurrmeyerAdmissible n (fun s : ℝ ↦ (s - x) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have heq : (fun s : ℝ ↦ (s - x) ^ 2) = fun s : ℝ ↦ s ^ 2 - 2 * x * s + x ^ 2 := by ext s; ring
  rw [heq]
  exact ((durrmeyerAdmissible_sq hn).sub ((durrmeyerAdmissible_id hn1).const_mul (2 * x))).add
    (durrmeyerAdmissible_const n (x ^ 2))

private lemma point_add_integral_div_sq_eq (B : BoasBuckSetup) {n : ℕ} (hn : 2 ≤ n)
    {x c : ℝ} (hx : 0 ≤ x) :
    (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * ((0 - x) ^ 2 / c ^ 2) +
        ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / c ^ 2) =
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x / c ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hadm_sq := durrmeyerAdmissible_quad_center hn x
  have hfub := boasBuckDurrmeyerOp_eq_point_add_integral B hn1 (hadm_sq.const_mul (1 / c ^ 2)) hx
  rw [boasBuckDurrmeyerOp_const_mul B (1 / c ^ 2) hadm_sq hx] at hfub
  have hlin :
      (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) *
          ((1 / c ^ 2) * (0 - x) ^ 2) +
        ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((1 / c ^ 2) * (s - x) ^ 2) =
      (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * ((0 - x) ^ 2 / c ^ 2) +
        ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / c ^ 2) := by
    refine congrArg₂ (· + ·) (by ring) ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  calc (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * ((0 - x) ^ 2 / c ^ 2) +
          ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / c ^ 2)
      = (1 / c ^ 2) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x := by rw [← hlin, ← hfub]
    _ = boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x / c ^ 2 := by ring

/-- Chebyshev-type lower-tail bound (Lemma 5.1, part 1, in exact second-moment form):
for `n ≥ 2` and `0 ≤ y < x`, `ξ_n(x, y) ≤ tilde{B}_n((s - x)^2; x) / (x - y)^2`. -/
theorem durrmeyerCdf_le_div_sq (B : BoasBuckSetup) {n : ℕ} (hn : 2 ≤ n)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) :
    durrmeyerCdf B n x y ≤
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x / (x - y) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hx : 0 ≤ x := hy0.trans hyx.le
  have hxy_sq_pos : 0 < (x - y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hyx)
  have hint_sq := integrableOn_durrmeyerKernel_mul B hn1 (durrmeyerAdmissible_quad_center hn x) hx
  have hint_div : IntegrableOn
      (fun s : ℝ ↦ durrmeyerKernel B n x s * ((s - x) ^ 2 / (x - y) ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_sq.div_const ((x - y) ^ 2)) (fun s _ ↦ by ring) measurableSet_Ioi
  have h0_le : 1 ≤ (0 - x) ^ 2 / (x - y) ^ 2 := by rw [one_le_div hxy_sq_pos]; nlinarith
  have hp0 : 0 ≤ B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x)) :=
    div_nonneg (B.boasBuckPoly_nonneg (by positivity)) (B.denom_pos hn1 hx).le
  have h_int_le : ∫ s in Ioc 0 y, durrmeyerKernel B n x s ≤
      ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / (x - y) ^ 2) := by
    calc ∫ s in Ioc 0 y, durrmeyerKernel B n x s
        ≤ ∫ s in Ioc 0 y, durrmeyerKernel B n x s * ((s - x) ^ 2 / (x - y) ^ 2) := by
          refine setIntegral_mono_on
            ((integrableOn_durrmeyerKernel B hn1 hx).mono_set Ioc_subset_Ioi_self)
            (hint_div.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ ?_
          have hk := durrmeyerKernel_nonneg B hn1 hx hs.1.le
          have hsx : x - y ≤ x - s := by linarith [hs.2]
          have h1 : 1 ≤ (s - x) ^ 2 / (x - y) ^ 2 := by rw [one_le_div hxy_sq_pos]; nlinarith
          nlinarith
      _ ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / (x - y) ^ 2) := by
          refine setIntegral_mono_set hint_div ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact mul_nonneg (durrmeyerKernel_nonneg B hn1 hx (mem_Ioi.mp hs).le) (by positivity)
  rw [durrmeyerCdf_of_nonneg B n x hy0, ← point_add_integral_div_sq_eq B hn hx]
  exact add_le_add (le_mul_of_one_le_right hp0 h0_le) h_int_le

/-- Chebyshev-type upper-tail bound (Lemma 5.1, part 2, in exact second-moment form):
for `n ≥ 2` and `0 < x < z`, `1 - ξ_n(x, z) ≤ tilde{B}_n((s - x)^2; x) / (z - x)^2`. -/
theorem one_sub_durrmeyerCdf_le_div_sq (B : BoasBuckSetup) {n : ℕ} (hn : 2 ≤ n)
    {x z : ℝ} (hx : 0 < x) (hxz : x < z) :
    1 - durrmeyerCdf B n x z ≤
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x / (z - x) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hz : 0 ≤ z := (hx.trans hxz).le
  have hzx_sq_pos : 0 < (z - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxz)
  have hint_sq :=
    integrableOn_durrmeyerKernel_mul B hn1 (durrmeyerAdmissible_quad_center hn x) hx.le
  have hint_div : IntegrableOn
      (fun s : ℝ ↦ durrmeyerKernel B n x s * ((s - x) ^ 2 / (z - x) ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_sq.div_const ((z - x) ^ 2)) (fun s _ ↦ by ring) measurableSet_Ioi
  have hp0_nn : 0 ≤ (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) *
      ((0 - x) ^ 2 / (z - x) ^ 2) :=
    mul_nonneg (div_nonneg (B.boasBuckPoly_nonneg (by positivity)) (B.denom_pos hn1 hx.le).le)
      (by positivity)
  have h_int_le : ∫ s in Ioi z, durrmeyerKernel B n x s ≤
      ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / (z - x) ^ 2) := by
    calc ∫ s in Ioi z, durrmeyerKernel B n x s
        ≤ ∫ s in Ioi z, durrmeyerKernel B n x s * ((s - x) ^ 2 / (z - x) ^ 2) := by
          refine setIntegral_mono_on
            ((integrableOn_durrmeyerKernel B hn1 hx.le).mono_set (Ioi_subset_Ioi hz))
            (hint_div.mono_set (Ioi_subset_Ioi hz)) measurableSet_Ioi fun s hs ↦ ?_
          have hk := durrmeyerKernel_nonneg B hn1 hx.le (hz.trans (mem_Ioi.mp hs).le)
          have hzs : z - x ≤ s - x := by linarith [mem_Ioi.mp hs]
          have h1 : 1 ≤ (s - x) ^ 2 / (z - x) ^ 2 := by rw [one_le_div hzx_sq_pos]; nlinarith
          nlinarith
      _ ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * ((s - x) ^ 2 / (z - x) ^ 2) := by
          refine setIntegral_mono_set hint_div ?_ (Eventually.of_forall (Ioi_subset_Ioi hz))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact mul_nonneg (durrmeyerKernel_nonneg B hn1 hx.le (mem_Ioi.mp hs).le) (by positivity)
  rw [one_sub_durrmeyerCdf_eq_setIntegral B hn1 hx.le hz,
    ← point_add_integral_div_sq_eq B hn hx.le]
  linarith

/-- Repaired Lemma 5.1, part 1: for `n ≥ 2` satisfying
`tilde{B}_n((s - x)^2; x) ≤ C₁ * |η₁(x)| / n` and `0 ≤ y < x`,
`ξ_n(x, y) ≤ C₁ * |η₁(x)| / (n * (x - y)^2)`. -/
theorem durrmeyerCdf_le_of_lt (B : BoasBuckSetup) (l₂ : ℝ → ℝ) {C₁ : ℝ} {n : ℕ} (hn : 2 ≤ n)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x)
    (h_quad : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C₁ * |eta1 B l₂ x| / (n : ℝ)) :
    durrmeyerCdf B n x y ≤ C₁ * |eta1 B l₂ x| / ((n : ℝ) * (x - y) ^ 2) := by
  rw [← div_div]
  exact (durrmeyerCdf_le_div_sq B hn hy0 hyx).trans
    (div_le_div_of_nonneg_right h_quad (sq_nonneg _))

/-- Repaired Lemma 5.1, part 2: for `n ≥ 2` satisfying
`tilde{B}_n((s - x)^2; x) ≤ C₁ * |η₁(x)| / n` and `0 < x < z`,
`1 - ξ_n(x, z) ≤ C₁ * |η₁(x)| / (n * (z - x)^2)`. -/
theorem one_sub_durrmeyerCdf_le_of_lt (B : BoasBuckSetup) (l₂ : ℝ → ℝ) {C₁ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {x z : ℝ} (hx : 0 < x) (hxz : x < z)
    (h_quad : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C₁ * |eta1 B l₂ x| / (n : ℝ)) :
    1 - durrmeyerCdf B n x z ≤ C₁ * |eta1 B l₂ x| / ((n : ℝ) * (z - x) ^ 2) := by
  rw [← div_div]
  exact (one_sub_durrmeyerCdf_le_div_sq B hn hx hxz).trans
    (div_le_div_of_nonneg_right h_quad (sq_nonneg _))

private lemma eventually_quad_central_bound (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ} {M : ℝ}
    (h : HasCentralMomentLimits B l₁ l₂ M) {x : ℝ} (hx : 0 ≤ x)
    (heta : 0 < eta1 B l₂ x) {C₁ : ℝ} (hC₁ : 2 < C₁) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C₁ * |eta1 B l₂ x| / (n : ℝ) := by
  have hε : 0 < (C₁ - 1) * eta1 B l₂ x := mul_pos (by linarith) heta
  have hev := eventually_boasBuckDurrmeyerOp_central_two_le B h.toIsConvergent hx hε
  filter_upwards [eventually_ge_atTop 2, hev] with n hn2 hn_le
  refine ⟨hn2, ?_⟩
  have heq : eta1 B l₂ x + (C₁ - 1) * eta1 B l₂ x = C₁ * |eta1 B l₂ x| := by
    rw [abs_of_pos heta]; ring
  rwa [heq] at hn_le

/-- Asymptotic form of Lemma 5.1, part 1: for `x > 0`, `η₁(x) > 0`, `C₁ > 2`, and `0 ≤ y < x`,
eventually `ξ_n(x, y) ≤ C₁ * |η₁(x)| / (n * (x - y)^2)`. -/
theorem eventually_durrmeyerCdf_le_of_lt (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ} {M : ℝ}
    (h : HasCentralMomentLimits B l₁ l₂ M) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x)
    (heta : 0 < eta1 B l₂ x) {C₁ : ℝ} (hC₁ : 2 < C₁) :
    ∀ᶠ n : ℕ in atTop, durrmeyerCdf B n x y ≤ C₁ * |eta1 B l₂ x| / ((n : ℝ) * (x - y) ^ 2) :=
  (eventually_quad_central_bound B h (hy0.trans hyx.le) heta hC₁).mono fun _ ⟨hn2, hq⟩ ↦
    durrmeyerCdf_le_of_lt B l₂ hn2 hy0 hyx hq

/-- Asymptotic form of Lemma 5.1, part 2: for `0 < x < z`, `η₁(x) > 0`, and `C₁ > 2`,
eventually `1 - ξ_n(x, z) ≤ C₁ * |η₁(x)| / (n * (z - x)^2)`. -/
theorem eventually_one_sub_durrmeyerCdf_le_of_lt (B : BoasBuckSetup) {l₁ l₂ : ℝ → ℝ} {M : ℝ}
    (h : HasCentralMomentLimits B l₁ l₂ M) {x z : ℝ} (hx : 0 < x) (hxz : x < z)
    (heta : 0 < eta1 B l₂ x) {C₁ : ℝ} (hC₁ : 2 < C₁) :
    ∀ᶠ n : ℕ in atTop,
      1 - durrmeyerCdf B n x z ≤ C₁ * |eta1 B l₂ x| / ((n : ℝ) * (z - x) ^ 2) :=
  (eventually_quad_central_bound B h hx.le heta hC₁).mono fun _ ⟨hn2, hq⟩ ↦
    one_sub_durrmeyerCdf_le_of_lt B l₂ hn2 hx hxz hq

/-! ### Rate of Convergence in `DBV[0, ∞)` (Theorem 5.1) -/

private noncomputable def remTerm (g : ℝ → ℝ) (x s : ℝ) : ℝ :=
  if s ≤ x then - ∫ u in s..x, centeredDeriv g x u
  else ∫ u in x..s, centeredDeriv g x u

private lemma ioc_disjoint_ioc_self (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) :=
  Disjoint.mono_right Ioc_subset_Ioi_self Ioc_disjoint_Ioi_same

private lemma memDBV_integral_eq_sub {K_f : ℝ} {f g : ℝ → ℝ} (hf : MemDBV K_f f g)
    {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (∫ u in x..s, g u) = f s - f x := by
  rcases le_or_gt x s with hxs | hsx
  · exact hf.2.2.2.2 x s hx hxs
  · rw [intervalIntegral.integral_symm, hf.2.2.2.2 s x hs hsx.le]
    ring

private lemma memDBV_durrmeyerAdmissible {K_f : ℝ} {f g : ℝ → ℝ} (hf : MemDBV K_f f g)
    {n : ℕ} (hn : 2 ≤ n) :
    DurrmeyerAdmissible n f := by
  rw [durrmeyerAdmissible_iff]
  refine ⟨hf.1.aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self,
    2, by norm_num, by exact_mod_cast (by omega : 2 < n + 1), max K_f 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
  have h1 : |f s| ≤ max K_f 1 * (1 + s ^ (2 : ℕ)) := by
    calc |f s| ≤ K_f * (s ^ 2 + 1) := hf.2.2.1 s hs.le
      _ ≤ max K_f 1 * (s ^ 2 + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max K_f 1 * (1 + s ^ 2) := by ring
  simpa only [Real.rpow_two] using h1

private lemma boundedVariationOn_intervalIntegrable {g : ℝ → ℝ} {a b : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable g volume a b := by
  obtain ⟨p, q, hp, hq, hgpq⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  rw [← uIcc_of_le hab] at hp hq
  rw [hgpq]
  exact hp.intervalIntegrable.sub hq.intervalIntegrable

private lemma centeredDeriv_intervalIntegrable {g : ℝ → ℝ} {a b x : ℝ}
    (hg : BoundedVariationOn g (Icc a b)) (hax : a ≤ x) (hxb : x ≤ b) :
    IntervalIntegrable (centeredDeriv g x) volume a b :=
  boundedVariationOn_intervalIntegrable (boundedVariationOn_centeredDeriv hg hax hxb)
    (hax.trans hxb)

private lemma memDBV_pointwise_decomp {K_f : ℝ} {f g : ℝ → ℝ} (hf : MemDBV K_f f g)
    {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    f s - f x =
      ((rightDerivLim g x + leftDerivLim g x) / 2) * (s - x) +
        ((rightDerivLim g x - leftDerivLim g x) / 2) * |s - x| +
        remTerm g x s := by
  let A : ℝ := (rightDerivLim g x + leftDerivLim g x) / 2
  let D : ℝ := (rightDerivLim g x - leftDerivLim g x) / 2
  have hae_ne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
  rw [← memDBV_integral_eq_sub hf hx hs]
  rcases le_or_gt s x with hsx | hxs
  · rw [intervalIntegral.integral_symm, abs_of_nonpos (sub_nonpos.mpr hsx), remTerm,
      ite_eq_left_iff.mpr fun h ↦ absurd hsx h]
    have hint_c : IntervalIntegrable (centeredDeriv g x) volume s x :=
      centeredDeriv_intervalIntegrable (hf.2.2.2.1 s x hs hsx) hsx le_rfl
    have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc s x → g u = (A - D) + centeredDeriv g x u := by
      filter_upwards [hae_ne] with u hux hu
      rw [Set.uIoc_of_le hsx] at hu
      rw [centeredDeriv_of_lt (lt_of_le_of_ne hu.2 hux)]
      dsimp only [A, D]; ring
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add intervalIntegrable_const hint_c,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [abs_of_pos (sub_pos.mpr hxs), remTerm,
      ite_eq_right_iff.mpr fun h ↦ absurd hxs (not_lt_of_ge h)]
    have hint_c : IntervalIntegrable (centeredDeriv g x) volume x s :=
      centeredDeriv_intervalIntegrable (hf.2.2.2.1 x s hx hxs.le) le_rfl hxs.le
    have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc x s → g u = (A + D) + centeredDeriv g x u := by
      filter_upwards [hae_ne] with u hux hu
      rw [Set.uIoc_of_le hxs.le] at hu
      rw [centeredDeriv_of_gt hu.1]
      dsimp only [A, D]; ring
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add intervalIntegrable_const hint_c,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

private lemma durrmeyerAdmissible_abs_sub (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
    DurrmeyerAdmissible n (fun s : ℝ ↦ |s - x|) :=
  ((durrmeyerAdmissible_id hn).sub (durrmeyerAdmissible_const n x)).abs

private lemma abs_boasBuckDurrmeyerOp_abs_sub_le (B : BoasBuckSetup) (l₂ : ℝ → ℝ)
    {C₁ : ℝ} {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (h_quad : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤
      C₁ * |eta1 B l₂ x| / (n : ℝ)) :
    |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x| ≤
      Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnn : 0 ≤ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x :=
    boasBuckDurrmeyerOp_nonneg B hn1 hx fun s _ ↦ abs_nonneg _
  rw [abs_of_nonneg hnn]
  have hcs := boasBuckDurrmeyerOp_mul_sq_le B hn1
    (by fun_prop : Continuous fun s : ℝ ↦ |s - x|).aestronglyMeasurable
    (by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).aestronglyMeasurable
    (by simpa [sq_abs] using durrmeyerAdmissible_quad_center hn x)
    (by simpa using durrmeyerAdmissible_const n 1) hx
  have hmul1 : (fun s : ℝ ↦ |s - x| * 1) = fun s : ℝ ↦ |s - x| := by ext s; ring
  have hsq : (fun s : ℝ ↦ |s - x| ^ 2) = fun s : ℝ ↦ (s - x) ^ 2 := by ext s; exact sq_abs (s - x)
  have h1 : boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ (1 : ℝ) ^ 2) x = 1 := by
    simpa using boasBuckDurrmeyerOp_one B hn1 hx
  rw [hmul1, hsq, h1, mul_one] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans h_quad)

private lemma fubini_kernel_centeredDeriv (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} (x : ℝ) (hx : 0 ≤ x) {a b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hg : BoundedVariationOn g (Icc a b)) (left_dir : Bool) :
    (∫ s in Ioc a b, durrmeyerKernel B n x s *
        ∫ u in (if left_dir then Ioc s b else Ioc a s), |centeredDeriv g x u|) =
      ∫ u in Ioc a b,
        (∫ s in (if left_dir then Ioc a u else Ioc u b), durrmeyerKernel B n x s) *
          |centeredDeriv g x u| := by
  have hab : a ≤ b := hax.trans hxb
  let μ : Measure ℝ := Measure.restrict volume (Ioc a b)
  have hK_int : Integrable (durrmeyerKernel B n x) μ :=
    (integrableOn_durrmeyerKernel B hn hx).mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  have hc_int : Integrable (fun u : ℝ ↦ |centeredDeriv g x u|) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (centeredDeriv_intervalIntegrable hg hax hxb).abs
  let S : Set (ℝ × ℝ) := if left_dir then {p | p.1 < p.2} else {p | p.2 < p.1}
  let Φ : ℝ × ℝ → ℝ :=
    S.indicator fun p : ℝ × ℝ ↦ durrmeyerKernel B n x p.1 * |centeredDeriv g x p.2|
  have hS_meas : MeasurableSet S := by
    cases left_dir
    · exact (isOpen_lt continuous_snd continuous_fst).measurableSet
    · exact (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hΦ_int : Integrable Φ (μ.prod μ) := (hK_int.mul_prod hc_int).indicator hS_meas
  have h1 :
      ∫ z, Φ z ∂(μ.prod μ) =
        ∫ s in Ioc a b, durrmeyerKernel B n x s *
          ∫ u in (if left_dir then Ioc s b else Ioc a s), |centeredDeriv g x u| := by
    rw [integral_prod Φ hΦ_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← integral_const_mul]
    cases left_dir
    · have heq : Ioc a b ∩ Iio s = Ioo a s := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hs.2⟩, h2⟩⟩
      dsimp only [μ, Φ, S]
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := a) (b := s)), ← heq,
        ← setIntegral_indicator measurableSet_Iio]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp only [indicator, mem_ofPred_eq, mem_Iio]
    · have heq : Ioc a b ∩ Ioi s = Ioc s b := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans h1, h2⟩, h1⟩⟩
      dsimp only [μ, Φ, S]
      rw [ite_eq_left rfl, ite_eq_left rfl, ← heq, ← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp only [indicator, mem_ofPred_eq, mem_Ioi]
  have h2 :
      ∫ z, Φ z ∂(μ.prod μ) =
        ∫ u in Ioc a b,
          (∫ s in (if left_dir then Ioc a u else Ioc u b), durrmeyerKernel B n x s) *
            |centeredDeriv g x u| := by
    rw [integral_prod_symm Φ hΦ_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [← integral_mul_const]
    cases left_dir
    · have heq : Ioc a b ∩ Ioi u = Ioc u b := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩
      dsimp only [μ, Φ, S]
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ← heq,
        ← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [indicator, mem_ofPred_eq, mem_Ioi]
    · have heq : Ioc a b ∩ Iio u = Ioo a u := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hu.2⟩, h2⟩⟩
      dsimp only [μ, Φ, S]
      rw [ite_eq_left rfl, ite_eq_left rfl,
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := a) (b := u)), ← heq,
        ← setIntegral_indicator measurableSet_Iio]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [indicator, mem_ofPred_eq, mem_Iio]
  exact h1.symm.trans h2

private lemma integral_Ioo_one_sqrt_le_sum {Φ : ℝ → ℝ} (hΦ_anti : AntitoneOn Φ (Ici 1))
    (hΦ_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ Φ t) {n : ℕ} (hn : 2 ≤ n) :
    (∫ t in Ioo 1 (Real.sqrt n), Φ t) ≤ ∑ j ∈ Finset.Icc 1 (Nat.sqrt n), Φ (j : ℝ) := by
  let N : ℕ := Nat.sqrt n
  have hN1 : 1 ≤ N := Nat.le_sqrt.mpr (by omega)
  have hsqrt_lt : Real.sqrt n < (N : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt : (n : ℝ) < (((N + 1) * (N + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_sqrt n)
    push_cast at hlt; linarith
  have hint_top : IntegrableOn Φ (Ioc 1 ((N : ℝ) + 1)) := by
    have hanti_u : AntitoneOn Φ (uIcc 1 ((N : ℝ) + 1)) := by
      rw [uIcc_of_le (by linarith)]; exact hΦ_anti.mono Icc_subset_Ici_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      hanti_u.intervalIntegrable
  have h_le_ioc : (∫ t in Ioo 1 (Real.sqrt n), Φ t) ≤ ∫ t in Ioc 1 ((N : ℝ) + 1), Φ t :=
    setIntegral_mono_set hint_top
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hΦ_nn t ht.1.le)
      (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.le.trans hsqrt_lt.le⟩)
  have hpart : ∀ k : ℕ, 1 ≤ k →
      (∫ t in Ioc 1 ((k : ℝ) + 1), Φ t) =
        ∑ j ∈ Finset.Icc 1 k, ∫ t in Ioc (j : ℝ) ((j : ℝ) + 1), Φ t := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton]
    | succ m hm ih =>
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
      have hm2 : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hint_succ : IntegrableOn Φ (Ioc (1 : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) := by
        have hanti_u : AntitoneOn Φ (uIcc (1 : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) := by
          rw [uIcc_of_le (hm1.trans hm2)]; exact hΦ_anti.mono Icc_subset_Ici_self
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hm1.trans hm2)).mp
          hanti_u.intervalIntegrable
      rw [← Ioc_union_Ioc_eq_Ioc hm1 hm2,
        setIntegral_union (ioc_disjoint_ioc_self _ _ _) measurableSet_Ioc
          (hint_succ.mono_set (Ioc_subset_Ioc_right hm2))
          (hint_succ.mono_set (Ioc_subset_Ioc_left hm1)), ih]
      have hicc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hicc, Finset.sum_insert (by simp), add_comm]; push_cast; rfl
  calc (∫ t in Ioo 1 (Real.sqrt n), Φ t) ≤ ∫ t in Ioc 1 ((N : ℝ) + 1), Φ t := h_le_ioc
    _ = ∑ j ∈ Finset.Icc 1 N, ∫ t in Ioc (j : ℝ) ((j : ℝ) + 1), Φ t := hpart N hN1
    _ ≤ ∑ j ∈ Finset.Icc 1 N, Φ (j : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
      have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
      have hterm : (∫ t in Ioc (j : ℝ) ((j : ℝ) + 1), Φ t) ≤
          ∫ _ in Ioc (j : ℝ) ((j : ℝ) + 1), Φ (j : ℝ) :=
        setIntegral_mono_on (hint_top.mono_set (Ioc_subset_Ioc hj1 (by linarith)))
          (integrableOn_const (hs := by simp))
          measurableSet_Ioc fun t ht ↦ hΦ_anti hj1 (hj1.trans ht.1.le) ht.1.le
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hterm; linarith

private lemma change_of_vars_tail {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) {n : ℕ}
    (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1) :
    (∫ u in (fun t : ℝ ↦ x + sgn * (x / t)) '' Ioo 1 (Real.sqrt n),
        (1 / (u - x) ^ 2) * (eVariationOn (centeredDeriv g x) (uIcc x u)).toReal) =
      (1 / x) * ∫ t in Ioo 1 (Real.sqrt n),
        (eVariationOn (centeredDeriv g x) (uIcc x (x + sgn * (x / t)))).toReal := by
  let psi : ℝ → ℝ := fun t ↦ x + sgn * (x / t)
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hderiv : ∀ t ∈ Ioo 1 (Real.sqrt n),
      HasDerivWithinAt psi (-sgn * x / t ^ 2) (Ioo 1 (Real.sqrt n)) t := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    have hd : HasDerivAt (fun s : ℝ ↦ x + sgn * (x * s⁻¹)) (-sgn * x / t ^ 2) t := by
      refine ((hasDerivAt_const t x).add
        (((hasDerivAt_inv ht0).const_mul x).const_mul sgn)).congr_deriv ?_
      simp only [zero_add, div_eq_mul_inv, mul_neg]; ring
    have hfun : psi = fun s : ℝ ↦ x + sgn * (x * s⁻¹) := by ext s; simp [psi, div_eq_mul_inv]
    rw [hfun]; exact hd.hasDerivWithinAt
  have hinj : InjOn psi (Ioo 1 (Real.sqrt n)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁0 : t₁ ≠ 0 := (zero_lt_one.trans ht₁.1).ne'
    have ht₂0 : t₂ ≠ 0 := (zero_lt_one.trans ht₂.1).ne'
    dsimp only [psi] at heq
    have hdiv : x / t₁ = x / t₂ := mul_left_cancel₀ hsgn_ne (add_left_cancel heq)
    exact mul_left_cancel₀ hx.ne' ((div_eq_div_iff ht₁0 ht₂0).mp hdiv).symm
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := zero_lt_one.trans ht.1
  have habs : |-sgn * x / t ^ 2| = x / t ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, hsgn_abs, one_mul, abs_of_pos hx,
      abs_of_pos (sq_pos_of_pos ht_pos)]
  dsimp only [psi]; rw [smul_eq_mul, habs]
  have hsub : x + sgn * (x / t) - x = sgn * (x / t) := by ring
  have hsq : (sgn * (x / t)) ^ 2 = (x / t) ^ 2 := by rcases hsgn with h | h <;> rw [h] <;> ring
  rw [hsub, hsq]; field_simp [hx.ne', ht_pos.ne']

private lemma durrmeyerAdmissible_remTerm {K_f : ℝ} {f g : ℝ → ℝ} (hf : MemDBV K_f f g)
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) : DurrmeyerAdmissible n (remTerm g x) := by
  have hn1 : 1 ≤ n := by omega
  let A : ℝ := (rightDerivLim g x + leftDerivLim g x) / 2
  let D : ℝ := (rightDerivLim g x - leftDerivLim g x) / 2
  let R₀ := fun u : ℝ ↦ (f u - f x) - A * (u - x) - D * |u - x|
  have hrem_eq : ∀ u : ℝ, 0 ≤ u → remTerm g x u = R₀ u := fun u hu ↦ by
    dsimp only [R₀, A, D]; linarith [memDBV_pointwise_decomp hf hx hu]
  have hadm_R₀ : DurrmeyerAdmissible n R₀ :=
    (((memDBV_durrmeyerAdmissible hf hn).sub (durrmeyerAdmissible_const n (f x))).sub
      (((durrmeyerAdmissible_id hn1).sub (durrmeyerAdmissible_const n x)).const_mul A)).sub
      ((durrmeyerAdmissible_abs_sub n x hn1).const_mul D)
  refine hadm_R₀.abs.of_abs_le ?_ fun u hu ↦ by rw [hrem_eq u hu.le]
  refine hadm_R₀.1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (hrem_eq u (mem_Ioi.mp hu).le).symm

private lemma bound_S_n (B : BoasBuckSetup) (l₂ : ℝ → ℝ) {K_f C₁ : ℝ} {f g : ℝ → ℝ}
    (hf : MemDBV K_f f g) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x)
    (h_quad : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C₁ * |eta1 B l₂ x| / (n : ℝ)) :
    |(B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * remTerm g x 0 +
        ∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s| ≤
      (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) *
          ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc (x - x / (j : ℝ)) x)).toReal +
        (x / Real.sqrt n) *
          (eVariationOn (centeredDeriv g x) (Icc (x - x / Real.sqrt n) x)).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hp0 : 0 ≤ B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x)) :=
    div_nonneg (B.boasBuckPoly_nonneg (by positivity)) (B.denom_pos (n := n) hn1 hx.le).le
  have hbv : BoundedVariationOn g (Icc 0 x) := hf.2.2.2.1 0 x le_rfl hx.le
  have hbv_c : BoundedVariationOn (centeredDeriv g x) (Icc 0 x) :=
    boundedVariationOn_centeredDeriv (a := 0) (b := x) hbv hx.le le_rfl
  have hc_int_0x : IntegrableOn (fun u : ℝ ↦ |centeredDeriv g x u|) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
      (centeredDeriv_intervalIntegrable (a := 0) (b := x) hbv hx.le le_rfl).abs
  have hrem0 : |remTerm g x 0| ≤ ∫ u in Ioc 0 x, |centeredDeriv g x u| := by
    rw [remTerm, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, abs_neg,
      intervalIntegral.integral_of_le hx.le,
      ← Real.norm_eq_abs (∫ u in Ioc 0 x, centeredDeriv g x u)]
    exact norm_integral_le_integral_norm _
  have hint_prod_left :
      IntegrableOn (fun s : ℝ ↦ durrmeyerKernel B n x s * ∫ u in Ioc s x, |centeredDeriv g x u|)
        (Ioc 0 x) := by
    have hanti : AntitoneOn (fun s : ℝ ↦ ∫ u in Ioc s x, |centeredDeriv g x u|) (uIcc 0 x) := by
      rw [uIcc_of_le hx.le]; intro s₁ hs₁ _ _ hs12
      exact setIntegral_mono_set (hc_int_0x.mono_set (Ioc_subset_Ioc_left hs₁.1))
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_left hs12))
    refine (((integrableOn_durrmeyerKernel B hn1 hx.le).mono_set Ioc_subset_Ioi_self).bdd_mul
      (c := ∫ u in Ioc 0 x, |centeredDeriv g x u|)
      hanti.intervalIntegrable.aestronglyMeasurable ?_).congr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)]
      exact setIntegral_mono_set hc_int_0x (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_left hs.1.le))
    · exact Eventually.of_forall fun s ↦ mul_comm _ _
  have h_step1 :
      |(B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * remTerm g x 0 +
          ∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s| ≤
        ∫ u in Ioc 0 x, durrmeyerCdf B n x u * |centeredDeriv g x u| := by
    have htri :
        |(B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * remTerm g x 0 +
            ∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s| ≤
          (B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) *
              (∫ u in Ioc 0 x, |centeredDeriv g x u|) +
            ∫ s in Ioc 0 x, durrmeyerKernel B n x s * ∫ u in Ioc s x, |centeredDeriv g x u| := by
      calc _ ≤ |(B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * remTerm g x 0| +
              |∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s| := abs_add_le _ _
        _ ≤ _ := by
          rw [← Real.norm_eq_abs (∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s)]
          refine add_le_add ?_ (norm_integral_le_of_norm_le hint_prod_left ?_)
          · rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_mul_of_nonneg_left hrem0 hp0
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (durrmeyerKernel_nonneg B hn1 hx.le hs.1.le)]
            refine mul_le_mul_of_nonneg_left ?_ (durrmeyerKernel_nonneg B hn1 hx.le hs.1.le)
            rw [remTerm, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, abs_neg,
              intervalIntegral.integral_of_le hs.2, ← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
    have hfub := fubini_kernel_centeredDeriv B hn1 x hx.le le_rfl hx.le le_rfl hbv true
    simp only [ite_true] at hfub; rw [hfub, ← integral_const_mul] at htri
    have hint_c2 : IntegrableOn
        (fun u : ℝ ↦ (∫ s in Ioc 0 u, durrmeyerKernel B n x s) * |centeredDeriv g x u|)
        (Ioc 0 x) := by
      refine hc_int_0x.bdd_mul (c := 1) ?_ ?_
      · have hmono : MonotoneOn (fun u : ℝ ↦ ∫ s in Ioc 0 u, durrmeyerKernel B n x s)
            (uIcc 0 x) := by
          rw [uIcc_of_le hx.le]; intro u₁ _ u₂ _ hu12
          refine setIntegral_mono_set
            ((integrableOn_durrmeyerKernel B hn1 hx.le).mono_set Ioc_subset_Ioi_self)
            ?_ (Eventually.of_forall (Ioc_subset_Ioc_right hu12))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact durrmeyerKernel_nonneg B hn1 hx.le hs.1.le
        exact hmono.intervalIntegrable.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
          fun s hs ↦ durrmeyerKernel_nonneg B hn1 hx.le hs.1.le)]
        calc ∫ s in Ioc 0 u, durrmeyerKernel B n x s
            ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s :=
              setIntegral_mono_set (integrableOn_durrmeyerKernel B hn1 hx.le)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                    exact durrmeyerKernel_nonneg B hn1 hx.le (mem_Ioi.mp hs).le)
                (Eventually.of_forall Ioc_subset_Ioi_self)
          _ ≤ 1 := by linarith [point_mass_add_setIntegral_durrmeyerKernel B hn1 hx.le]
    rw [← integral_add (hc_int_0x.const_mul _) hint_c2] at htri
    refine htri.trans_eq (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_)
    rw [durrmeyerCdf_of_nonneg B n x hu.1.le]; ring
  let δ : ℝ := x / Real.sqrt n
  have hsqrt1 : 1 < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < n)
  have hδ0 : 0 < δ := by positivity
  have hδx : δ < x := div_lt_self hx hsqrt1
  have hxδ0 : 0 ≤ x - δ := by linarith
  have hxδx : x - δ ≤ x := by linarith
  have hint_cdf : IntegrableOn
      (fun u : ℝ ↦ durrmeyerCdf B n x u * |centeredDeriv g x u|) (Ioc 0 x) := by
    refine hc_int_0x.bdd_mul (c := 1) ((monotone_durrmeyerCdf B hn1 hx.le).monotoneOn _
      |>.intervalIntegrable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (durrmeyerCdf_nonneg B hn1 hx.le u)]
    exact durrmeyerCdf_le_one B hn1 hx.le u
  have hsplit : ∫ u in Ioc 0 x, durrmeyerCdf B n x u * |centeredDeriv g x u| =
      (∫ u in Ioc 0 (x - δ), durrmeyerCdf B n x u * |centeredDeriv g x u|) +
        ∫ u in Ioc (x - δ) x, durrmeyerCdf B n x u * |centeredDeriv g x u| := by
    rw [← Ioc_union_Ioc_eq_Ioc hxδ0 hxδx]
    exact setIntegral_union (ioc_disjoint_ioc_self _ _ _) measurableSet_Ioc
      (hint_cdf.mono_set (Ioc_subset_Ioc_right hxδx))
      (hint_cdf.mono_set (Ioc_subset_Ioc_left hxδ0))
  have h_near : (∫ u in Ioc (x - δ) x, durrmeyerCdf B n x u * |centeredDeriv g x u|) ≤
      (x / Real.sqrt n) *
        (eVariationOn (centeredDeriv g x) (Icc (x - x / Real.sqrt n) x)).toReal := by
    let Vδ : ℝ := (eVariationOn (centeredDeriv g x) (Icc (x - δ) x)).toReal
    have h1 : (∫ u in Ioc (x - δ) x, durrmeyerCdf B n x u * |centeredDeriv g x u|) ≤
        ∫ _ in Ioc (x - δ) x, Vδ := by
      refine setIntegral_mono_on (hint_cdf.mono_set (Ioc_subset_Ioc_left hxδ0))
        (integrableOn_const (hs := by simp)) measurableSet_Ioc fun u hu ↦ ?_
      have hc_le : |centeredDeriv g x u| ≤ Vδ :=
        (abs_centeredDeriv_le_eVariationOn_left hbv (by linarith [hu.1]) hu.2).trans
          (ENNReal.toReal_mono (hbv_c.mono (Icc_subset_Icc_left hxδ0))
            (eVariationOn.mono _ (Icc_subset_Icc_left hu.1.le)))
      calc durrmeyerCdf B n x u * |centeredDeriv g x u|
          ≤ 1 * |centeredDeriv g x u| :=
            mul_le_mul_of_nonneg_right (durrmeyerCdf_le_one B hn1 hx.le u) (abs_nonneg _)
        _ ≤ Vδ := by linarith
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    have hlen : x - (x - δ) = x / Real.sqrt n := by dsimp only [δ]; ring
    rwa [hlen] at h1
  have hC1_nn : 0 ≤ C₁ * |eta1 B l₂ x| / (n : ℝ) :=
    (boasBuckDurrmeyerOp_nonneg B hn1 hx.le fun s _ ↦ sq_nonneg (s - x)).trans h_quad
  have hanti_var :
      AntitoneOn (fun u : ℝ ↦ (eVariationOn (centeredDeriv g x) (Icc u x)).toReal) (Icc 0 x) :=
    fun u₁ hu₁ _ _ hu12 ↦ ENNReal.toReal_mono (hbv_c.mono (Icc_subset_Icc_left hu₁.1))
      (eVariationOn.mono _ (Icc_subset_Icc_left hu12))
  have hint_var_majorant : IntegrableOn
      (fun u : ℝ ↦ (1 / (x - u) ^ 2) * (eVariationOn (centeredDeriv g x) (Icc u x)).toReal)
      (Ioc 0 (x - δ)) := by
    have ha_u : AntitoneOn (fun u : ℝ ↦ (eVariationOn (centeredDeriv g x) (Icc u x)).toReal)
        (uIcc 0 (x - δ)) := by
      rw [uIcc_of_le hxδ0]; exact hanti_var.mono (Icc_subset_Icc_right hxδx)
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxδ0).mp
      ha_u.intervalIntegrable).bdd_mul (c := 1 / δ ^ 2) ?_ ?_
    · refine (continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn
        fun u hu ↦ ?_).aestronglyMeasurable measurableSet_Ioc
      have : 0 < x - u := by linarith [hu.2]
      dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hxu : δ ≤ x - u := by linarith [hu.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ0) (by nlinarith)
  have himg_l : (fun t : ℝ ↦ x + (-1) * (x / t)) '' Ioo 1 (Real.sqrt n) = Ioo 0 (x - δ) := by
    ext u; simp only [mem_image, mem_Ioo, neg_one_mul, ← sub_eq_add_neg, δ]; constructor
    · rintro ⟨t, ⟨ht1, hts⟩, rfl⟩
      exact ⟨sub_pos.mpr (div_lt_self hx ht1),
        by linarith [div_lt_div_of_pos_left hx (zero_lt_one.trans ht1) hts]⟩
    · rintro ⟨hu0, hus⟩
      have hxu_pos : 0 < x - u := by linarith
      refine ⟨x / (x - u), ⟨(one_lt_div hxu_pos).mpr (by linarith), ?_⟩,
        by field_simp [hxu_pos.ne']; ring⟩
      rw [div_lt_iff₀ hxu_pos]
      have h1 : x / Real.sqrt n < x - u := by linarith
      have h2 : x < (x - u) * Real.sqrt n := (div_lt_iff₀ (zero_lt_one.trans hsqrt1)).mp h1
      linarith
  have h_far :
      (∫ u in Ioc 0 (x - δ), durrmeyerCdf B n x u * |centeredDeriv g x u|) ≤
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) *
          ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc (x - x / (j : ℝ)) x)).toReal := by
    calc _ ≤ ∫ u in Ioc 0 (x - δ),
            (C₁ * |eta1 B l₂ x| / (n : ℝ)) *
              ((1 / (x - u) ^ 2) * (eVariationOn (centeredDeriv g x) (Icc u x)).toReal) := by
          refine setIntegral_mono_on (hint_cdf.mono_set (Ioc_subset_Ioc_right hxδx))
            (hint_var_majorant.const_mul _) measurableSet_Ioc fun u hu ↦ ?_
          have hcdf_le := durrmeyerCdf_le_of_lt B l₂ hn hu.1.le (by linarith [hu.2]) h_quad
          have hc_le := abs_centeredDeriv_le_eVariationOn_left hbv hu.1.le (by linarith [hu.2])
          calc durrmeyerCdf B n x u * |centeredDeriv g x u|
              ≤ (C₁ * |eta1 B l₂ x| / ((n : ℝ) * (x - u) ^ 2)) *
                  (eVariationOn (centeredDeriv g x) (Icc u x)).toReal :=
                mul_le_mul hcdf_le hc_le (abs_nonneg _)
                  (by rw [← div_div]; exact div_nonneg hC1_nn (sq_nonneg _))
            _ = _ := by rw [← div_div]; ring
      _ = (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ∫ u in Ioo 0 (x - δ),
            (1 / (u - x) ^ 2) * (eVariationOn (centeredDeriv g x) (uIcc x u)).toReal := by
          rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          rw [show (x - u) ^ 2 = (u - x) ^ 2 by ring, uIcc_comm, uIcc_of_le (by linarith [hu.2])]
      _ = (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ((1 / x) * ∫ t in Ioo 1 (Real.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc (x - x / t) x)).toReal) := by
          rw [← himg_l, change_of_vars_tail hx (-1) (Or.inl rfl)]; congr 2
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans ht.1
          have hxt : 0 < x / t := by positivity
          have hle : x + -1 * (x / t) ≤ x := by linarith
          rw [uIcc_comm, uIcc_of_le hle]; ring_nf
      _ ≤ _ := by
          have hsum := integral_Ioo_one_sqrt_le_sum
            (Φ := fun t : ℝ ↦ (eVariationOn (centeredDeriv g x) (Icc (x - x / t) x)).toReal)
            (fun t₁ ht₁ _ _ ht12 ↦ ENNReal.toReal_mono
              (hbv_c.mono (Icc_subset_Icc_left (sub_nonneg.mpr (div_le_self hx.le ht₁))))
              (eVariationOn.mono _ (Icc_subset_Icc_left
                (by linarith [div_le_div_of_nonneg_left hx.le (zero_lt_one.trans_le ht₁) ht12]))))
            (fun _ _ ↦ ENNReal.toReal_nonneg) hn
          calc (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ((1 / x) *
                  ∫ t in Ioo 1 (Real.sqrt n),
                    (eVariationOn (centeredDeriv g x) (Icc (x - x / t) x)).toReal)
              ≤ (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ((1 / x) *
                  ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
                    (eVariationOn (centeredDeriv g x) (Icc (x - x / (j : ℝ)) x)).toReal) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hC1_nn
            _ = _ := by ring
  linarith

private lemma bound_T_n (B : BoasBuckSetup) (l₂ : ℝ → ℝ) {K_f C₁ : ℝ} {f g : ℝ → ℝ}
    (hf : MemDBV K_f f g) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x)
    (h_quad : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C₁ * |eta1 B l₂ x| / (n : ℝ)) :
    |∫ s in Ioi x, durrmeyerKernel B n x s * remTerm g x s| ≤
      (4 * K_f + (K_f + |f x|) / x ^ 2) * (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
        |rightDerivLim g x| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x ^ 2)) *
          |f (2 * x) - x * rightDerivLim g x - f x| +
        (x / Real.sqrt n) *
          (eVariationOn (centeredDeriv g x) (Icc x (x + x / Real.sqrt n))).toReal +
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) *
          ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc x (x + x / (j : ℝ)))).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hx2x : x ≤ 2 * x := by linarith
  have hrem_eq : ∀ u : ℝ, 0 ≤ u → remTerm g x u = (f u - f x) -
      ((rightDerivLim g x + leftDerivLim g x) / 2) * (u - x) -
      ((rightDerivLim g x - leftDerivLim g x) / 2) * |u - x| := fun u hu ↦ by
    linarith [memDBV_pointwise_decomp hf hx.le hu]
  have hint_K_rem :=
    integrableOn_durrmeyerKernel_mul B hn1 (durrmeyerAdmissible_remTerm hf hn hx.le) hx.le
  have hsplit : ∫ s in Ioi x, durrmeyerKernel B n x s * remTerm g x s =
      (∫ s in Ioc x (2 * x), durrmeyerKernel B n x s * remTerm g x s) +
        ∫ s in Ioi (2 * x), durrmeyerKernel B n x s * remTerm g x s := by
    rw [← Ioc_union_Ioi_eq_Ioi hx2x]
    exact setIntegral_union (Ioc_disjoint_Ioi_same (a := x) (b := 2 * x)) measurableSet_Ioi
      (hint_K_rem.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx.le)))
      (hint_K_rem.mono_set (Ioi_subset_Ioi (hx.le.trans hx2x)))
  have hC1_nn : 0 ≤ C₁ * |eta1 B l₂ x| / (n : ℝ) :=
    (boasBuckDurrmeyerOp_nonneg B hn1 hx.le fun s _ ↦ sq_nonneg (s - x)).trans h_quad
  have hbv_r : BoundedVariationOn g (Icc x (2 * x)) := hf.2.2.2.1 x (2 * x) hx.le hx2x
  have hbv_cr : BoundedVariationOn (centeredDeriv g x) (Icc x (2 * x)) :=
    boundedVariationOn_centeredDeriv (a := x) (b := 2 * x) hbv_r le_rfl hx2x
  have hc_int_r : IntegrableOn (fun u : ℝ ↦ |centeredDeriv g x u|) (Ioc x (2 * x)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx2x).mp
      (centeredDeriv_intervalIntegrable (a := x) (b := 2 * x) hbv_r le_rfl hx2x).abs
  have hint_prod_right : IntegrableOn
      (fun s : ℝ ↦ durrmeyerKernel B n x s * ∫ u in Ioc x s, |centeredDeriv g x u|)
      (Ioc x (2 * x)) := by
    have hmono : MonotoneOn (fun s : ℝ ↦ ∫ u in Ioc x s, |centeredDeriv g x u|)
        (uIcc x (2 * x)) := by
      rw [uIcc_of_le hx2x]; intro _ _ s₂ hs₂ hs12
      exact setIntegral_mono_set (hc_int_r.mono_set (Ioc_subset_Ioc_right hs₂.2))
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right hs12))
    refine (((integrableOn_durrmeyerKernel B hn1 hx.le).mono_set
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx.le))).bdd_mul
      (c := ∫ u in Ioc x (2 * x), |centeredDeriv g x u|)
      hmono.intervalIntegrable.aestronglyMeasurable ?_).congr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)]
      exact setIntegral_mono_set hc_int_r (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
    · exact Eventually.of_forall fun s ↦ mul_comm _ _
  have hint_tail_cdf : IntegrableOn
      (fun u : ℝ ↦ (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|) (Ioc x (2 * x)) := by
    have hanti : AntitoneOn (fun u : ℝ ↦ 1 - durrmeyerCdf B n x u) (uIcc x (2 * x)) := by
      rw [uIcc_of_le hx2x]; intro u₁ _ u₂ _ hu12; linarith [monotone_durrmeyerCdf B hn1 hx.le hu12]
    refine hc_int_r.bdd_mul (c := 1) hanti.intervalIntegrable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    have h0 := durrmeyerCdf_nonneg B hn1 hx.le u; have h1 := durrmeyerCdf_le_one B hn1 hx.le u
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  let δ : ℝ := x / Real.sqrt n
  have hsqrt1 : 1 < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < n)
  have hδ0 : 0 < δ := by positivity
  have hδx : δ < x := div_lt_self hx hsqrt1
  have hxd2x : x + δ ≤ 2 * x := by linarith
  have h_mid_step :
      |∫ s in Ioc x (2 * x), durrmeyerKernel B n x s * remTerm g x s| ≤
        ∫ u in Ioc x (2 * x), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u| := by
    have h1 : |∫ s in Ioc x (2 * x), durrmeyerKernel B n x s * remTerm g x s| ≤
        ∫ s in Ioc x (2 * x), durrmeyerKernel B n x s * ∫ u in Ioc x s, |centeredDeriv g x u| := by
      rw [← Real.norm_eq_abs]; refine norm_integral_le_of_norm_le hint_prod_right ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (durrmeyerKernel_nonneg B hn1 hx.le (hx.le.trans hs.1.le))]
      refine mul_le_mul_of_nonneg_left ?_
        (durrmeyerKernel_nonneg B hn1 hx.le (hx.le.trans hs.1.le))
      rw [remTerm, ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt_of_ge h),
        intervalIntegral.integral_of_le hs.1.le,
        ← Real.norm_eq_abs (∫ u in Ioc x s, centeredDeriv g x u)]
      exact norm_integral_le_integral_norm _
    have h_fub := fubini_kernel_centeredDeriv B hn1 x hx.le hx.le le_rfl hx2x hbv_r false
    simp only [ite_eq_right Bool.false_ne_true] at h_fub
    have h_anti_tail : AntitoneOn
        (fun u : ℝ ↦ ∫ s in Ioc u (2 * x), durrmeyerKernel B n x s) (uIcc x (2 * x)) := by
      rw [uIcc_of_le hx2x]; intro u₁ hu₁ _ _ hu12
      refine setIntegral_mono_set
        ((integrableOn_durrmeyerKernel B hn1 hx.le).mono_set
          (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (hx.le.trans hu₁.1))))
        ?_ (Eventually.of_forall (Ioc_subset_Ioc_left hu12))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact durrmeyerKernel_nonneg B hn1 hx.le ((hx.le.trans hu₁.1).trans hs.1.le)
    have h2 : (∫ u in Ioc x (2 * x),
          (∫ s in Ioc u (2 * x), durrmeyerKernel B n x s) * |centeredDeriv g x u|) ≤
        ∫ u in Ioc x (2 * x), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u| := by
      refine setIntegral_mono_on
        (hc_int_r.bdd_mul (c := 1) h_anti_tail.intervalIntegrable.aestronglyMeasurable ?_)
        hint_tail_cdf measurableSet_Ioc fun u hu ↦ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
          fun s hs ↦ durrmeyerKernel_nonneg B hn1 hx.le (hx.le.trans (hu.1.le.trans hs.1.le)))]
        calc ∫ s in Ioc u (2 * x), durrmeyerKernel B n x s
            ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s :=
              setIntegral_mono_set (integrableOn_durrmeyerKernel B hn1 hx.le)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                    exact durrmeyerKernel_nonneg B hn1 hx.le (mem_Ioi.mp hs).le)
                (Eventually.of_forall (Ioc_subset_Ioi_self.trans
                  (Ioi_subset_Ioi (hx.le.trans hu.1.le))))
          _ ≤ 1 := by
            have hp0 : 0 ≤ B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x)) :=
              div_nonneg (B.boasBuckPoly_nonneg (by positivity))
                (B.denom_pos (n := n) hn1 hx.le).le
            linarith [point_mass_add_setIntegral_durrmeyerKernel B hn1 hx.le]
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hu0 : 0 ≤ u := hx.le.trans hu.1.le
        rw [one_sub_durrmeyerCdf_eq_setIntegral B hn1 (z := u) hx.le hu0]
        exact setIntegral_mono_set
          ((integrableOn_durrmeyerKernel B hn1 hx.le).mono_set (Ioi_subset_Ioi hu0))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              exact durrmeyerKernel_nonneg B hn1 hx.le (hu0.trans (mem_Ioi.mp hs).le))
          (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
  have hsplit_mid : ∫ u in Ioc x (2 * x), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u| =
      (∫ u in Ioc x (x + δ), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|) +
        ∫ u in Ioc (x + δ) (2 * x), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u| := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith) hxd2x]
    exact setIntegral_union (ioc_disjoint_ioc_self _ _ _) measurableSet_Ioc
      (hint_tail_cdf.mono_set (Ioc_subset_Ioc_right hxd2x))
      (hint_tail_cdf.mono_set (Ioc_subset_Ioc_left (by linarith)))
  have h_mid_near : (∫ u in Ioc x (x + δ), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|) ≤
      (x / Real.sqrt n) *
        (eVariationOn (centeredDeriv g x) (Icc x (x + x / Real.sqrt n))).toReal := by
    let Vδ : ℝ := (eVariationOn (centeredDeriv g x) (Icc x (x + δ))).toReal
    have h1 : (∫ u in Ioc x (x + δ), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|) ≤
        ∫ _ in Ioc x (x + δ), Vδ := by
      refine setIntegral_mono_on (hint_tail_cdf.mono_set (Ioc_subset_Ioc_right hxd2x))
        (integrableOn_const (hs := by simp)) measurableSet_Ioc fun u hu ↦ ?_
      have hc_le : |centeredDeriv g x u| ≤ Vδ :=
        (abs_centeredDeriv_le_eVariationOn_right hbv_r hu.1.le (hu.2.trans hxd2x)).trans
          (ENNReal.toReal_mono (hbv_cr.mono (Icc_subset_Icc_right hxd2x))
            (eVariationOn.mono _ (Icc_subset_Icc_right hu.2)))
      have hcdf0 := durrmeyerCdf_nonneg B hn1 hx.le u
      calc (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|
          ≤ 1 * |centeredDeriv g x u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ Vδ := by linarith
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    have hlen : x + δ - x = x / Real.sqrt n := by dsimp only [δ]; ring
    rwa [hlen] at h1
  have hmono_var_r : MonotoneOn
      (fun u : ℝ ↦ (eVariationOn (centeredDeriv g x) (Icc x u)).toReal) (Icc x (2 * x)) :=
    fun _ _ u₂ hu₂ hu12 ↦ ENNReal.toReal_mono (hbv_cr.mono (Icc_subset_Icc_right hu₂.2))
      (eVariationOn.mono _ (Icc_subset_Icc_right hu12))
  have hint_var_r_majorant : IntegrableOn
      (fun u : ℝ ↦ (1 / (u - x) ^ 2) * (eVariationOn (centeredDeriv g x) (Icc x u)).toReal)
      (Ioc (x + δ) (2 * x)) := by
    have hm_u : MonotoneOn (fun u : ℝ ↦ (eVariationOn (centeredDeriv g x) (Icc x u)).toReal)
        (uIcc (x + δ) (2 * x)) := by
      rw [uIcc_of_le hxd2x]; exact hmono_var_r.mono (Icc_subset_Icc_left (by linarith))
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxd2x).mp
      hm_u.intervalIntegrable).bdd_mul (c := 1 / δ ^ 2) ?_ ?_
    · refine (continuousOn_const.div ((continuous_id.sub continuous_const).pow 2).continuousOn
        fun u hu ↦ ?_).aestronglyMeasurable measurableSet_Ioc
      have : 0 < u - x := by linarith [hu.1]
      dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hux : δ ≤ u - x := by linarith [hu.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ0) (by nlinarith)
  have himg_r : (fun t : ℝ ↦ x + 1 * (x / t)) '' Ioo 1 (Real.sqrt n) = Ioo (x + δ) (2 * x) := by
    ext u; simp only [mem_image, mem_Ioo, one_mul, δ]; constructor
    · rintro ⟨t, ⟨ht1, hts⟩, rfl⟩
      exact ⟨by linarith [div_lt_div_of_pos_left hx (zero_lt_one.trans ht1) hts],
        by linarith [div_lt_self hx ht1]⟩
    · rintro ⟨hus, hu2x⟩
      have hux_pos : 0 < u - x := by linarith
      refine ⟨x / (u - x), ⟨(one_lt_div hux_pos).mpr (by linarith), ?_⟩,
        by field_simp [hux_pos.ne']; ring⟩
      rw [div_lt_iff₀ hux_pos]
      have h1 : x / Real.sqrt n < u - x := by linarith
      have h2 : x < (u - x) * Real.sqrt n := (div_lt_iff₀ (zero_lt_one.trans hsqrt1)).mp h1
      linarith
  have h_mid_far :
      (∫ u in Ioc (x + δ) (2 * x), (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|) ≤
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) *
          ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc x (x + x / (j : ℝ)))).toReal := by
    calc _ ≤ ∫ u in Ioc (x + δ) (2 * x),
            (C₁ * |eta1 B l₂ x| / (n : ℝ)) *
              ((1 / (u - x) ^ 2) * (eVariationOn (centeredDeriv g x) (Icc x u)).toReal) := by
          refine setIntegral_mono_on (hint_tail_cdf.mono_set (Ioc_subset_Ioc_left (by linarith)))
            (hint_var_r_majorant.const_mul _) measurableSet_Ioc fun u hu ↦ ?_
          have hxu : x < u := by linarith [hu.1]
          have hcdf_le := one_sub_durrmeyerCdf_le_of_lt B l₂ hn (z := u) hx hxu h_quad
          have hc_le := abs_centeredDeriv_le_eVariationOn_right hbv_r hxu.le hu.2
          calc (1 - durrmeyerCdf B n x u) * |centeredDeriv g x u|
              ≤ (C₁ * |eta1 B l₂ x| / ((n : ℝ) * (u - x) ^ 2)) *
                  (eVariationOn (centeredDeriv g x) (Icc x u)).toReal :=
                mul_le_mul hcdf_le hc_le (abs_nonneg _)
                  (by rw [← div_div]; exact div_nonneg hC1_nn (sq_nonneg _))
            _ = _ := by rw [← div_div]; ring
      _ = (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ∫ u in Ioo (x + δ) (2 * x),
            (1 / (u - x) ^ 2) * (eVariationOn (centeredDeriv g x) (uIcc x u)).toReal := by
          rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          rw [uIcc_of_le (by linarith [hu.1])]
      _ = (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ((1 / x) * ∫ t in Ioo 1 (Real.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc x (x + x / t))).toReal) := by
          rw [← himg_r, change_of_vars_tail hx 1 (Or.inr rfl)]; congr 2
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans ht.1
          have hxt : 0 < x / t := by positivity
          rw [one_mul, uIcc_of_le (by linarith)]
      _ ≤ _ := by
          have hsum := integral_Ioo_one_sqrt_le_sum
            (Φ := fun t : ℝ ↦ (eVariationOn (centeredDeriv g x) (Icc x (x + x / t))).toReal)
            (fun t₁ ht₁ _ _ ht12 ↦ ENNReal.toReal_mono
              (hbv_cr.mono (Icc_subset_Icc_right (by linarith [div_le_self hx.le ht₁])))
              (eVariationOn.mono _ (Icc_subset_Icc_right
                (by linarith [div_le_div_of_nonneg_left hx.le (zero_lt_one.trans_le ht₁) ht12]))))
            (fun _ _ ↦ ENNReal.toReal_nonneg) hn
          calc (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ((1 / x) *
                  ∫ t in Ioo 1 (Real.sqrt n),
                    (eVariationOn (centeredDeriv g x) (Icc x (x + x / t))).toReal)
              ≤ (C₁ * |eta1 B l₂ x| / (n : ℝ)) * ((1 / x) *
                  ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
                    (eVariationOn (centeredDeriv g x) (Icc x (x + x / (j : ℝ)))).toReal) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hC1_nn
            _ = _ := by ring
  let C_tail : ℝ := 4 * K_f + (K_f + |f x|) / x ^ 2
  have hadm_sq := durrmeyerAdmissible_quad_center hn x
  have hadm_abs := durrmeyerAdmissible_abs_sub n x hn1
  have hint_K_sq := integrableOn_durrmeyerKernel_mul B hn1 hadm_sq hx.le
  have hint_K_abs := integrableOn_durrmeyerKernel_mul B hn1 hadm_abs hx.le
  have hint_K_sq_mul : IntegrableOn (fun s : ℝ ↦ C_tail * (durrmeyerKernel B n x s * (s - x) ^ 2))
      (Ioi 0) := hint_K_sq.const_mul C_tail
  have hint_K_abs_mul :
      IntegrableOn (fun s : ℝ ↦ |rightDerivLim g x| * (durrmeyerKernel B n x s * |s - x|))
        (Ioi 0) := hint_K_abs.const_mul |rightDerivLim g x|
  have hint_maj_tail : IntegrableOn (fun s : ℝ ↦
      C_tail * (durrmeyerKernel B n x s * (s - x) ^ 2) +
        |rightDerivLim g x| * (durrmeyerKernel B n x s * |s - x|)) (Ioi (2 * x)) :=
    (hint_K_sq_mul.add hint_K_abs_mul).mono_set (Ioi_subset_Ioi (hx.le.trans hx2x))
  have h_far_tail :
      |∫ s in Ioi (2 * x), durrmeyerKernel B n x s * remTerm g x s| ≤
        (4 * K_f + (K_f + |f x|) / x ^ 2) * (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
          |rightDerivLim g x| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) := by
    have hpt : |∫ s in Ioi (2 * x), durrmeyerKernel B n x s * remTerm g x s| ≤
        ∫ s in Ioi (2 * x), (C_tail * (durrmeyerKernel B n x s * (s - x) ^ 2) +
          |rightDerivLim g x| * (durrmeyerKernel B n x s * |s - x|)) := by
      rw [← Real.norm_eq_abs]; refine norm_integral_le_of_norm_le hint_maj_tail ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs2x : 2 * x < s := mem_Ioi.mp hs
      have hxs : x < s := by linarith
      have hs0 : 0 ≤ s := by linarith
      have hk_nn := durrmeyerKernel_nonneg B hn1 hx.le hs0
      have hrem_s : remTerm g x s = (f s - f x) - rightDerivLim g x * (s - x) := by
        rw [hrem_eq s hs0, abs_of_pos (sub_pos.mpr hxs)]; ring
      have hrem_abs : |remTerm g x s| ≤ |f s| + |f x| + |rightDerivLim g x| * |s - x| := by
        rw [hrem_s, abs_of_pos (sub_pos.mpr hxs)]
        calc |(f s - f x) - rightDerivLim g x * (s - x)|
            ≤ |f s - f x| + |rightDerivLim g x * (s - x)| := abs_sub _ _
          _ ≤ (|f s| + |f x|) + |rightDerivLim g x| * (s - x) := by
              rw [abs_mul, abs_of_pos (sub_pos.mpr hxs)]; exact add_le_add_left (abs_sub _ _) _
      have hs_sq_le : s ^ 2 ≤ 4 * (s - x) ^ 2 := by nlinarith
      have h1_le : 1 ≤ (s - x) ^ 2 / x ^ 2 := by rw [one_le_div (sq_pos_of_pos hx)]; nlinarith
      have hquad_dom : |f s| + |f x| ≤ C_tail * (s - x) ^ 2 := by
        calc |f s| + |f x| ≤ K_f * (s ^ 2 + 1) + |f x| := add_le_add_left (hf.2.2.1 s hs0) _
          _ ≤ K_f * (4 * (s - x) ^ 2 + (s - x) ^ 2 / x ^ 2) + |f x| * ((s - x) ^ 2 / x ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left (add_le_add hs_sq_le h1_le) hf.2.1)
                (le_mul_of_one_le_right (abs_nonneg _) h1_le)
          _ = C_tail * (s - x) ^ 2 := by dsimp only [C_tail]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
      calc durrmeyerKernel B n x s * |remTerm g x s|
          ≤ durrmeyerKernel B n x s * (C_tail * (s - x) ^ 2 + |rightDerivLim g x| * |s - x|) :=
            mul_le_mul_of_nonneg_left (by linarith) hk_nn
        _ = _ := by ring
    rw [integral_add (hint_K_sq_mul.mono_set (Ioi_subset_Ioi (hx.le.trans hx2x)))
      (hint_K_abs_mul.mono_set (Ioi_subset_Ioi (hx.le.trans hx2x))),
      integral_const_mul, integral_const_mul] at hpt
    have hC_tail_nn : 0 ≤ C_tail := by have := hf.2.1; dsimp only [C_tail]; positivity
    have hp0_nn : 0 ≤ B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x)) :=
      div_nonneg (B.boasBuckPoly_nonneg (by positivity)) (B.denom_pos (n := n) hn1 hx.le).le
    have hint_sq_le : (∫ s in Ioi (2 * x), durrmeyerKernel B n x s * (s - x) ^ 2) ≤
        C₁ * |eta1 B l₂ x| / (n : ℝ) := by
      calc _ ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * (s - x) ^ 2 :=
            setIntegral_mono_set hint_K_sq
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                  exact mul_nonneg (durrmeyerKernel_nonneg B hn1 hx.le (mem_Ioi.mp hs).le)
                    (sq_nonneg _))
              (Eventually.of_forall (Ioi_subset_Ioi (hx.le.trans hx2x)))
        _ ≤ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x := by
            have hfub := boasBuckDurrmeyerOp_eq_point_add_integral B hn1 hadm_sq hx.le
            have hp0 := mul_nonneg hp0_nn (sq_nonneg (0 - x)); linarith
        _ ≤ C₁ * |eta1 B l₂ x| / (n : ℝ) := h_quad
    have hint_abs_le : (∫ s in Ioi (2 * x), durrmeyerKernel B n x s * |s - x|) ≤
        Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) := by
      calc _ ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * |s - x| :=
            setIntegral_mono_set hint_K_abs
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                  exact mul_nonneg (durrmeyerKernel_nonneg B hn1 hx.le (mem_Ioi.mp hs).le)
                    (abs_nonneg _))
              (Eventually.of_forall (Ioi_subset_Ioi (hx.le.trans hx2x)))
        _ ≤ boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x := by
            have hfub := boasBuckDurrmeyerOp_eq_point_add_integral B hn1 hadm_abs hx.le
            have hp0 := mul_nonneg hp0_nn (abs_nonneg (0 - x)); linarith
        _ ≤ Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) := by
            have hab := abs_boasBuckDurrmeyerOp_abs_sub_le B l₂ hn hx.le h_quad
            have hnn := boasBuckDurrmeyerOp_nonneg B hn1 hx.le fun s _ ↦ abs_nonneg (s - x)
            rwa [abs_of_nonneg hnn] at hab
    calc |∫ s in Ioi (2 * x), durrmeyerKernel B n x s * remTerm g x s|
        ≤ C_tail * (∫ s in Ioi (2 * x), durrmeyerKernel B n x s * (s - x) ^ 2) +
            |rightDerivLim g x| * ∫ s in Ioi (2 * x), durrmeyerKernel B n x s * |s - x| := hpt
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hint_sq_le hC_tail_nn)
            (mul_le_mul_of_nonneg_left hint_abs_le (abs_nonneg _))
  have hbnd_nonneg : 0 ≤ (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x ^ 2)) *
      |f (2 * x) - x * rightDerivLim g x - f x| := by
    rw [← div_div]; exact mul_nonneg (div_nonneg hC1_nn (sq_nonneg x)) (abs_nonneg _)
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Quantitative rate of convergence for Baskakov-Durrmeyer-Boas-Buck operators on `DBV[0, ∞)`
(Theorem 5.1, with display typos and missing `1 / n` factors from Lemma 5.1 repaired). -/
theorem boasBuckDurrmeyerOp_sub_le_of_memDBV (B : BoasBuckSetup) (l₂ : ℝ → ℝ)
    {K_f C₁ : ℝ} {f g : ℝ → ℝ} (hf : MemDBV K_f f g) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x)
    (h_quad : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤ C₁ * |eta1 B l₂ x| / (n : ℝ)) :
    |boasBuckDurrmeyerOp B n f x - f x| ≤
      |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x| *
          |(rightDerivLim g x + leftDerivLim g x) / 2| +
        |(rightDerivLim g x - leftDerivLim g x) / 2| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
          (eVariationOn (centeredDeriv g x) (Icc (x - x / (j : ℝ)) x)).toReal +
        (x / Real.sqrt n) *
          (eVariationOn (centeredDeriv g x) (Icc (x - x / Real.sqrt n) x)).toReal +
        (4 * K_f + (K_f + |f x|) / x ^ 2) * (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
        |rightDerivLim g x| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x ^ 2)) * |f (2 * x) - x * rightDerivLim g x - f x| +
        (x / Real.sqrt n) *
          (eVariationOn (centeredDeriv g x) (Icc x (x + x / Real.sqrt n))).toReal +
        (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
          (eVariationOn (centeredDeriv g x) (Icc x (x + x / (j : ℝ)))).toReal := by
  have hn1 : 1 ≤ n := by omega
  let A : ℝ := (rightDerivLim g x + leftDerivLim g x) / 2
  let D : ℝ := (rightDerivLim g x - leftDerivLim g x) / 2
  have hadm_f := memDBV_durrmeyerAdmissible hf hn
  have hadm_fx := durrmeyerAdmissible_const n (f x)
  have hadm_sx : DurrmeyerAdmissible n (fun s : ℝ ↦ s - x) :=
    (durrmeyerAdmissible_id hn1).sub (durrmeyerAdmissible_const n x)
  have hadm_abs := durrmeyerAdmissible_abs_sub n x hn1
  have hrem_eq : ∀ u : ℝ, 0 ≤ u → remTerm g x u = (f u - f x) - A * (u - x) - D * |u - x| :=
    fun u hu ↦ by have hdec := memDBV_pointwise_decomp hf hx.le hu; dsimp only [A, D]; linarith
  let R₀ : ℝ → ℝ := fun u ↦ (f u - f x) - A * (u - x) - D * |u - x|
  have hadm_R₀ : DurrmeyerAdmissible n R₀ :=
    ((hadm_f.sub hadm_fx).sub (hadm_sx.const_mul A)).sub (hadm_abs.const_mul D)
  have hadm_rem := durrmeyerAdmissible_remTerm hf hn hx.le
  have hop_sub : boasBuckDurrmeyerOp B n f x - f x =
      A * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x +
        D * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x +
        boasBuckDurrmeyerOp B n (remTerm g x) x := by
    have hconst : boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ f x) x = f x := by
      rw [show (fun _ : ℝ ↦ f x) = fun _ : ℝ ↦ f x * 1 from funext fun _ ↦ (mul_one _).symm,
        boasBuckDurrmeyerOp_const_mul B (f x) (durrmeyerAdmissible_const n 1) hx.le,
        boasBuckDurrmeyerOp_one B hn1 hx.le, mul_one]
    have hrem_op : boasBuckDurrmeyerOp B n (remTerm g x) x = boasBuckDurrmeyerOp B n R₀ x := by
      rw [boasBuckDurrmeyerOp_eq_point_add_integral B hn1 hadm_rem hx.le,
        boasBuckDurrmeyerOp_eq_point_add_integral B hn1 hadm_R₀ hx.le, hrem_eq 0 le_rfl]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hrem_eq s (mem_Ioi.mp hs).le]
    rw [← hconst, ← boasBuckDurrmeyerOp_sub B hadm_f hadm_fx hx.le, hrem_op]; dsimp only [R₀]
    rw [boasBuckDurrmeyerOp_sub B ((hadm_f.sub hadm_fx).sub (hadm_sx.const_mul A))
        (hadm_abs.const_mul D) hx.le,
      boasBuckDurrmeyerOp_sub B (hadm_f.sub hadm_fx) (hadm_sx.const_mul A) hx.le,
      boasBuckDurrmeyerOp_const_mul B A hadm_sx hx.le,
      boasBuckDurrmeyerOp_const_mul B D hadm_abs hx.le]; ring
  have hrem_split : boasBuckDurrmeyerOp B n (remTerm g x) x =
      ((B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * remTerm g x 0 +
        ∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s) +
        ∫ s in Ioi x, durrmeyerKernel B n x s * remTerm g x s := by
    have hint := integrableOn_durrmeyerKernel_mul B hn1 hadm_rem hx.le
    rw [boasBuckDurrmeyerOp_eq_point_add_integral B hn1 hadm_rem hx.le,
      ← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le))]; ring
  have hS := bound_S_n B l₂ hf hn hx h_quad
  have hT := bound_T_n B l₂ hf hn hx h_quad
  have hD := abs_boasBuckDurrmeyerOp_abs_sub_le B l₂ hn hx.le h_quad
  rw [hop_sub]
  calc |A * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x +
          D * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x +
          boasBuckDurrmeyerOp B n (remTerm g x) x|
      ≤ |A| * |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x| +
          |D| * |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x| +
          (|(B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))) * remTerm g x 0 +
              ∫ s in Ioc 0 x, durrmeyerKernel B n x s * remTerm g x s| +
            |∫ s in Ioi x, durrmeyerKernel B n x s * remTerm g x s|) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
          (by rw [hrem_split]; exact abs_add_le _ _))
    _ ≤ _ := by
        have hmulD : |D| * |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x| ≤
            |D| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        dsimp only [A, D] at hmulD ⊢; linarith

/-- Asymptotic form of Theorem 5.1: for `MemDBV K_f f g`, `HasCentralMomentLimits B l₁ l₂ M`,
`x > 0`, `η₁(x) > 0`, and `C₁ > 2`, the quantitative `DBV[0, ∞)` convergence bound holds for all
sufficiently large `n`. -/
theorem eventually_boasBuckDurrmeyerOp_sub_le_of_memDBV (B : BoasBuckSetup)
    {l₁ l₂ : ℝ → ℝ} {M K_f C₁ : ℝ} {f g : ℝ → ℝ}
    (hf : MemDBV K_f f g) (h : HasCentralMomentLimits B l₁ l₂ M)
    {x : ℝ} (hx : 0 < x) (heta : 0 < eta1 B l₂ x) (hC₁ : 2 < C₁) :
    ∀ᶠ n : ℕ in atTop,
      |boasBuckDurrmeyerOp B n f x - f x| ≤
        |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s - x) x| *
            |(rightDerivLim g x + leftDerivLim g x) / 2| +
          |(rightDerivLim g x - leftDerivLim g x) / 2| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
          (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc (x - x / (j : ℝ)) x)).toReal +
          (x / Real.sqrt n) *
            (eVariationOn (centeredDeriv g x) (Icc (x - x / Real.sqrt n) x)).toReal +
          (4 * K_f + (K_f + |f x|) / x ^ 2) * (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
          |rightDerivLim g x| * Real.sqrt (C₁ * |eta1 B l₂ x| / (n : ℝ)) +
          (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x ^ 2)) * |f (2 * x) - x * rightDerivLim g x - f x| +
          (x / Real.sqrt n) *
            (eVariationOn (centeredDeriv g x) (Icc x (x + x / Real.sqrt n))).toReal +
          (C₁ * |eta1 B l₂ x| / ((n : ℝ) * x)) * ∑ j ∈ Finset.Icc 1 (Nat.sqrt n),
            (eVariationOn (centeredDeriv g x) (Icc x (x + x / (j : ℝ)))).toReal :=
  (eventually_quad_central_bound B h hx.le heta hC₁).mono fun _ ⟨hn2, hq⟩ ↦
    boasBuckDurrmeyerOp_sub_le_of_memDBV B l₂ hf hn2 hx hq

/-! ### Erratum Witness for Lemma 5.1 (Missing `1 / n` Factor) -/

/-- Formal witness for the omitted `1 / n` factor in Lemma 5.1 (lines 382 and 386 of
`arXiv:2503.02243v1`): on `canonicalBoasBuckSetup` (whose `HasCentralMomentLimits` witness has
`l₂ = 1`) at `x = 1`, `y = 0`, the cumulative kernel `durrmeyerCdf canonicalBoasBuckSetup n 1 0`
tends to `0` as `n → ∞`, whereas the printed bound without `1 / n`,
`C₁ * |η₁(1)| / (1 - 0)^2 = 4 * C₁`, is constant and strictly positive. -/
theorem erratum_lemma5_1_missing_n {C₁ : ℝ} (hC₁ : 0 < C₁) :
    Tendsto (fun n : ℕ ↦ durrmeyerCdf canonicalBoasBuckSetup n 1 0) atTop (𝓝 0) ∧
      C₁ * |eta1 canonicalBoasBuckSetup (fun _ : ℝ ↦ 1) 1| / (1 - 0) ^ 2 = 4 * C₁ ∧
      0 < 4 * C₁ := by
  have hcdf_eq : ∀ n : ℕ, durrmeyerCdf canonicalBoasBuckSetup n 1 0 =
      1 / (Real.exp 1 * Real.exp ((n : ℝ) / 2 + 1)) := by
    intro n
    rw [durrmeyerCdf_of_nonneg canonicalBoasBuckSetup n 1 le_rfl, Ioc_self,
      Measure.restrict_empty, integral_zero_measure, add_zero]
    have hpoly : canonicalBoasBuckSetup.boasBuckPoly 0 ((n : ℝ) * 1) = 1 := by
      rw [BoasBuckSetup.boasBuckPoly_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, BoasBuckSetup.genFunC_def]
      change (Complex.exp 0 *
        Complex.exp (_ * (0 : ℂ) + _ * ((0 : ℂ) ^ 2 / 2) + (0 : ℂ) ^ 3)).re = 1; simp
    have hS1 : canonicalBoasBuckSetup.S 1 = Real.exp 1 := by
      rw [BoasBuckSetup.S_def]; change (Complex.exp (1 : ℝ)).re = Real.exp 1
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
    have hξq : canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n 1) =
        Real.exp ((n : ℝ) / 2 + 1) := by
      rw [BoasBuckSetup.ξ_def, BoasBuckSetup.quadArg_def]
      have hT1 : canonicalBoasBuckSetup.T 1 = 0 := by
        rw [BoasBuckSetup.T_def]; change ((0 : ℂ → ℂ) (1 : ℝ)).re = 0; simp
      have hU1 : canonicalBoasBuckSetup.U 1 = 1 / 2 := by
        rw [BoasBuckSetup.U_def]; change (((1 : ℝ) : ℂ) ^ 2 / 2).re = 1 / 2; norm_num
      have hV1 : canonicalBoasBuckSetup.V 1 = 1 := by
        rw [BoasBuckSetup.V_def]; change (((1 : ℝ) : ℂ) ^ 3).re = 1; norm_num
      have harg : (n : ℝ) ^ 2 * 1 ^ 2 * 0 + (n : ℝ) * 1 * (1 / 2) + 1 = (n : ℝ) / 2 + 1 := by ring
      rw [hT1, hU1, hV1, harg]
      change (Complex.exp (((n : ℝ) / 2 + 1 : ℝ) : ℂ)).re = Real.exp ((n : ℝ) / 2 + 1)
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hpoly, hS1, hξq]
  have hlim : Tendsto (fun n : ℕ ↦ durrmeyerCdf canonicalBoasBuckSetup n 1 0) atTop (𝓝 0) := by
    simp_rw [hcdf_eq]
    have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2 + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop
      ((Real.tendsto_exp_atTop.comp harg).const_mul_atTop (Real.exp_pos 1))
  have heta : eta1 canonicalBoasBuckSetup (fun _ : ℝ ↦ 1) 1 = 4 := by
    rw [eta1_apply]
    have hU_eq : canonicalBoasBuckSetup.U = fun s : ℝ ↦ s ^ 2 / 2 := by
      ext s; rw [BoasBuckSetup.U_def]; change ((s : ℂ) ^ 2 / 2).re = s ^ 2 / 2
      rw [show ((s : ℂ) ^ 2 / 2) = Complex.ofReal (s ^ 2 / 2) by push_cast; rfl, Complex.ofReal_re]
    have hd1 : deriv (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ s := by ext s; simp
    have hd2 : iteratedDeriv 2 canonicalBoasBuckSetup.U 1 = 1 := by
      rw [hU_eq, iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact (hasDerivAt_id (1 : ℝ)).deriv
    rw [hd2]; norm_num
  refine ⟨hlim, ?_, by linarith⟩
  rw [heta, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring

end Papers.arxiv_2503_02243
