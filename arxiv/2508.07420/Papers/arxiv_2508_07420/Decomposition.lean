module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_07420.DecompositionExamples
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Splitting Decomposition and Regularity (`arXiv:2508.07420`, §§2.2, 5.1–5.2)

This module re-exports `Papers.arxiv_2508_07420.DecompositionExamples` and formalizes the explicit
double-splitting construction `(2.7a)`–`(2.7b)` (`decompSmallB`, `decompCapB`), both piecewise and
integral representations, the general $C^1$ splitting theorem, the sharp repaired Lemma 2.4
(`IsRegularDiffusionPhi`), and concrete verifications on the porous medium equations and the
Section 5.2 doubly-degenerate saturating model from Javed, Mitra, and Pop (`arXiv:2508.07420v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.rightSlopeZero`, `decompSmallB`, `decompCapB`,
  `isCanonicalSplitting_decomp`: explicit double-splitting functions and canonical transition
  property.
* `Papers.arxiv_2508_07420.isLinearlyCoercive_decompCapB_of_tendsto`,
  `strictMono_decompCapB_of_tendsto`, `isSplittingPair_decomp_of_tendsto`: linear coercivity,
  global strict monotonicity of `decompCapB`, and general $C^1$ splitting theorem.
* `Papers.arxiv_2508_07420.IsRegularDiffusionPhi`,
  `IsRegularDiffusionPhi.isSplittingPair_decomp`,
  `IsRegularDiffusionPhi.isCanonicalSplitting_decomp`,
  `IsRegularDiffusionPhi.isLinearlyCoercive_decompCapB`,
  `IsRegularDiffusionPhi.strictMono_decompCapB`,
  `IsRegularDiffusionPhi.lipschitzWith_deriv_decompCapB`,
  `IsRegularDiffusionPhi.lipschitzWith_deriv_decompSmallB`,
  `IsRegularDiffusionPhi.decompSmallB_eq_integral_min`,
  `IsRegularDiffusionPhi.decompCapB_eq_integral_min`: sharp regularity conditions for global
  Lipschitz derivatives $(b', B')$ and integral representations.
* `Papers.arxiv_2508_07420.exists_splittingPair_pmeThreeHalvesPhi`,
  `isRegularDiffusionPhi_pmeQuadPhi`, `isRegularDiffusionPhi_toyPhi`,
  `decompSmallB_toyPhi_eq_paperToySmallB`, `decompCapB_toyPhi_eq_paperToyCapB_of_nonneg`,
  `isSplittingPair_paperToySmallB`, `isSplittingPair_paperToy`: concrete model verifications.

## Source correspondence

* `main.tex:455-484`
  in `arXiv:2508.07420v1`: Assumption `(B.1)`, explicit double-splitting integral formulas
  `(2.7a)`–`(2.7b)`, and Lemma 2.4 regularity of $(b, B)$.
* `main.tex:1702-1709, 1810-1833` in `arXiv:2508.07420v1`:
  splitting verifications for porous medium equations and the doubly-degenerate saturating model.

## Formalization Notes

* In `arXiv:2508.07420v1`, Lemma 2.4 (`main.tex:469-484`) states
  global Lipschitz continuity of $b'$ and $B'$ under `(A.1a)` and `(B.1)` alone. As witnessed by
  $\Phi(u) = [u]_+^{3/2}$ (`exists_splittingPair_pmeThreeHalvesPhi` paired with
  `not_lipschitzWith_deriv_of_eq_pmeThreeHalvesPhi`), global Lipschitz continuity of $(b', B')$
  additionally requires Lipschitz continuity of $\Phi'$ on $(0, u^*)$, an inverse-slope Lipschitz
  estimate on $(u^*, \omega)$, and vertical tangency at $\omega$ when $\Phi$ is bounded above, as
  captured by `IsRegularDiffusionPhi`.
* For $s \ge 0$, `decompCapB Φ uStar s` agrees with `(2.7b)` (`B(s) = Φ(s)` on $[0, u^*]$ and
  $\Phi(u^*) + s - u^*$ on $[u^*, \infty)$), and `decompCapB_eq_integral_guarded` is restricted
  to $0 \le s$. For $s < 0$, instead of the constant-$0$ extension permitted at `main.tex:434` and
  written explicitly in Section 5.2 (`main.tex:1828`, `paperToyCapB`), `decompCapB` uses the $C^1$
  extension $\alpha_0 s + \frac{1}{2}(1 - \alpha_0)(s - \arctan s)$ ($\alpha_0 = \Phi'(0^+)$) so
  that `decompCapB` is globally strictly monotone and linearly coercive (`strictMono_decompCapB`,
  `isLinearlyCoercive_decompCapB`), whereas `paperToyCapB` satisfies `IsSplittingPair`
  (`isSplittingPair_paperToy`) without global strict monotonicity or linear coercivity.
-/

public section

namespace Papers.arxiv_2508_07420

open Filter Interval MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Private Lipschitz, Continuity, and Calculus Gluing Helpers -/

private theorem lipschitzOnWith_Icc_of_Ioo {K : ℝ≥0} {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (hlip : LipschitzOnWith K g (Ioo a b)) :
    LipschitzOnWith K g (Icc a b) := by
  rw [← closure_Ioo hab.ne] at hcont ⊢; exact hlip.closure hcont

private theorem lipschitzOnWith_Ici_of_Ioi {K : ℝ≥0} {g : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn g (Ici a)) (hlip : LipschitzOnWith K g (Ioi a)) :
    LipschitzOnWith K g (Ici a) := by
  rw [← closure_Ioi] at hcont ⊢; exact hlip.closure hcont

private theorem lipschitzOnWith_of_inter_Iic_Ici {K₁ K₂ : ℝ≥0} {g : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (ha : a ∈ s) (h₁ : LipschitzOnWith K₁ g (s ∩ Iic a)) (h₂ : LipschitzOnWith K₂ g (s ∩ Ici a)) :
    LipschitzOnWith (max K₁ K₂) g s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at h₁ h₂ ⊢
  have hm₁ : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := mod_cast le_max_left K₁ K₂
  have hm₂ : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := mod_cast le_max_right K₁ K₂
  have key : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → dist (g x) (g y) ≤ (max K₁ K₂ : ℝ≥0) * dist x y := by
    intro x hx y hy hxy
    by_cases hya : y ≤ a
    · exact (h₁ x ⟨hx, hxy.trans hya⟩ y ⟨hy, hya⟩).trans
        (mul_le_mul_of_nonneg_right hm₁ dist_nonneg)
    · push Not at hya
      by_cases hxa : a ≤ x
      · exact (h₂ x ⟨hx, hxa⟩ y ⟨hy, hxa.trans hxy⟩).trans
          (mul_le_mul_of_nonneg_right hm₂ dist_nonneg)
      · push Not at hxa
        have hxa' : dist (g x) (g a) ≤ (max K₁ K₂ : ℝ≥0) * (a - x) := by
          simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxa.le), dist_comm x a] using
            (h₁ x ⟨hx, hxa.le⟩ a ⟨ha, le_rfl⟩).trans (mul_le_mul_of_nonneg_right hm₁ dist_nonneg)
        have hay' : dist (g a) (g y) ≤ (max K₁ K₂ : ℝ≥0) * (y - a) := by
          simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hya.le), dist_comm a y] using
            (h₂ a ⟨ha, le_rfl⟩ y ⟨hy, hya.le⟩).trans (mul_le_mul_of_nonneg_right hm₂ dist_nonneg)
        have hxy_d : dist x y = y - x := by
          rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
        linarith [dist_triangle (g x) (g a) (g y),
          show (max K₁ K₂ : ℝ≥0) * (a - x) + (max K₁ K₂ : ℝ≥0) * (y - a) =
            (max K₁ K₂ : ℝ≥0) * dist x y by rw [hxy_d]; ring]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact key x hx y hy hxy
  · rw [dist_comm (g x), dist_comm x y]; exact key y hy x hx hyx

private theorem lipschitzOnWith_Ici_of_Icc_Ici {K₁ K₂ : ℝ≥0} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h₁ : LipschitzOnWith K₁ g (Icc a b)) (h₂ : LipschitzOnWith K₂ g (Ici b)) :
    LipschitzOnWith (max K₁ K₂) g (Ici a) :=
  lipschitzOnWith_of_inter_Iic_Ici (s := Ici a) hab (by rwa [Ici_inter_Iic])
    (by rwa [Ici_inter_Ici, max_eq_right hab])

private theorem lipschitzWith_of_Iic_Ici {K₁ K₂ : ℝ≥0} {g : ℝ → ℝ} (a : ℝ)
    (h₁ : LipschitzOnWith K₁ g (Iic a)) (h₂ : LipschitzOnWith K₂ g (Ici a)) :
    LipschitzWith (max K₁ K₂) g := by
  rw [← lipschitzOnWith_univ]
  exact lipschitzOnWith_of_inter_Iic_Ici (mem_univ a) (by rwa [univ_inter]) (by rwa [univ_inter])

private theorem continuousOn_of_inter_Iic_Ici {f : ℝ → ℝ} {s : Set ℝ} (a : ℝ)
    (h₁ : ContinuousOn f (s ∩ Iic a)) (h₂ : ContinuousOn f (s ∩ Ici a)) : ContinuousOn f s := by
  intro x hx
  have hc₁ : ContinuousWithinAt f (s ∩ Iic a) x := by
    by_cases hxa : x ≤ a
    · exact h₁ x ⟨hx, hxa⟩
    · refine continuousWithinAt_of_notMem_closure fun hm ↦ hxa ?_
      have hcl := closure_mono (inter_subset_right : s ∩ Iic a ⊆ Iic a) hm
      rwa [isClosed_Iic.closure_eq] at hcl
  have hc₂ : ContinuousWithinAt f (s ∩ Ici a) x := by
    by_cases hax : a ≤ x
    · exact h₂ x ⟨hx, hax⟩
    · refine continuousWithinAt_of_notMem_closure fun hm ↦ hax ?_
      have hcl := closure_mono (inter_subset_right : s ∩ Ici a ⊆ Ici a) hm
      rwa [isClosed_Ici.closure_eq] at hcl
  have hu := hc₁.union hc₂
  rwa [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at hu

private theorem continuous_of_Iic_Ici {f : ℝ → ℝ} (a : ℝ)
    (h₁ : ContinuousOn f (Iic a)) (h₂ : ContinuousOn f (Ici a)) : Continuous f := by
  rw [← continuousOn_univ]
  exact continuousOn_of_inter_Iic_Ici a (by rwa [univ_inter]) (by rwa [univ_inter])

private theorem continuous_of_Iic_Icc_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h₁ : ContinuousOn f (Iic a)) (h₂ : ContinuousOn f (Icc a b)) (h₃ : ContinuousOn f (Ici b)) :
    Continuous f :=
  continuous_of_Iic_Ici a h₁ (continuousOn_of_inter_Iic_Ici b (by rwa [Ici_inter_Iic])
    (by rwa [Ici_inter_Ici, max_eq_right hab]))

private theorem continuousWithinAt_Icc_left {f : ℝ → ℝ} {a b : ℝ}
    (h : Tendsto f (𝓝[>] a) (𝓝 (f a))) : ContinuousWithinAt f (Icc a b) a := by
  have hu : ContinuousWithinAt f (insert a (Ioi a)) a := by
    rw [ContinuousWithinAt, nhdsWithin_insert, tendsto_sup]; exact ⟨tendsto_pure_nhds f a, h⟩
  exact hu.mono fun _ hx ↦ (eq_or_lt_of_le hx.1).imp Eq.symm id

private theorem continuousWithinAt_Icc_right {f : ℝ → ℝ} {a b : ℝ}
    (h : Tendsto f (𝓝[<] b) (𝓝 (f b))) : ContinuousWithinAt f (Icc a b) b := by
  have hu : ContinuousWithinAt f (insert b (Iio b)) b := by
    rw [ContinuousWithinAt, nhdsWithin_insert, tendsto_sup]; exact ⟨tendsto_pure_nhds f b, h⟩
  exact hu.mono fun _ hx ↦ (lt_or_eq_of_le hx.2).symm

private theorem hasDerivAt_and_contDiff_of_off_finset {f f' : ℝ → ℝ} (S : Finset ℝ)
    (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, x ∉ (S : Set ℝ) → HasDerivAt f (f' x) x) :
    (∀ x, HasDerivAt f (f' x) x) ∧ ContDiff ℝ 1 f := by
  classical
  have hall : ∀ a : ℝ, HasDerivAt f (f' a) a := fun a ↦ by
    let U : Set ℝ := ((S.erase a : Finset ℝ) : Set ℝ)ᶜ
    have hU : U ∈ 𝓝 a := (S.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hne : ∀ y ∈ U, y ≠ a → y ∉ (S : Set ℝ) := fun y hy hne hs ↦ hy (by simp [hne, hs])
    have hR : HasDerivWithinAt f (f' a) (Ici a) a :=
      hasDerivWithinAt_Ici_of_tendsto_deriv (s := U ∩ Ioi a)
        (fun y ⟨hyU, hy⟩ ↦ (hd y (hne y hyU hy.ne')).differentiableAt.differentiableWithinAt)
        hf.continuousAt.continuousWithinAt (inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin)
        ((hf'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
          filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hyU hy
            using (hd y (hne y hyU (mem_Ioi.mp hy).ne')).deriv.symm)
    have hL : HasDerivWithinAt f (f' a) (Iic a) a :=
      hasDerivWithinAt_Iic_of_tendsto_deriv (s := U ∩ Iio a)
        (fun y ⟨hyU, hy⟩ ↦ (hd y (hne y hyU hy.ne)).differentiableAt.differentiableWithinAt)
        hf.continuousAt.continuousWithinAt (inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin)
        ((hf'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
          filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hyU hy
            using (hd y (hne y hyU (mem_Iio.mp hy).ne)).deriv.symm)
    simpa using hL.union hR
  exact ⟨hall, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hall x).differentiableAt,
    by rwa [show deriv f = f' from funext fun x ↦ (hall x).deriv]⟩⟩

private theorem strictMono_of_Iic_Icc_Ici {f : ℝ → ℝ} {uStar : ℝ} (hu : 0 ≤ uStar)
    (h₁ : StrictMonoOn f (Iic 0)) (h₂ : StrictMonoOn f (Icc 0 uStar))
    (h₃ : StrictMonoOn f (Ici uStar)) : StrictMono f := by
  have h12 : StrictMonoOn f (Iic uStar) := fun x hx y hy hxy ↦ by
    by_cases hy0 : y ≤ 0
    · exact h₁ (hxy.le.trans hy0) hy0 hxy
    · push Not at hy0
      exact if hx0 : 0 ≤ x then h₂ ⟨hx0, hx⟩ ⟨hy0.le, hy⟩ hxy
        else (h₁ (lt_of_not_ge hx0).le le_rfl (lt_of_not_ge hx0)).trans
          (h₂ ⟨le_rfl, hu⟩ ⟨hy0.le, hy⟩ hy0)
  intro x y hxy
  by_cases hyu : y ≤ uStar
  · exact h12 (hxy.le.trans hyu) hyu hxy
  · push Not at hyu
    exact if hxu : uStar ≤ x then h₃ hxu (hxu.trans hxy.le) hxy
      else (h12 (lt_of_not_ge hxu).le le_rfl (lt_of_not_ge hxu)).trans (h₃ le_rfl hyu.le hyu)

/-! ### Explicit Double-Splitting Construction `(2.7a)`–`(2.7b)` -/

/-- Right-hand limit $\alpha_0 := \lim_{u \to 0^+} \Phi'(u)$ used to extend $B$ to $s < 0$. -/
noncomputable def rightSlopeZero (Φ : ℝ → ℝ) : ℝ := (𝓝[>] (0 : ℝ)).limUnder (deriv Φ)

theorem rightSlopeZero_def (Φ : ℝ → ℝ) :
    rightSlopeZero Φ = (𝓝[>] (0 : ℝ)).limUnder (deriv Φ) := by unfold rightSlopeZero; rfl

/-- Explicit degenerate-diffusion splitting component $b(s)$, equal to $s$ on $(-\infty, u^*]$ and
to the unique $u \in [u^*, \omega)$ solving $\Phi(u) = \Phi(u^*) + s - u^*$ (or $\omega$ after
saturation) for $s > u^*$. -/
noncomputable def decompSmallB (ω : EReal) (Φ : ℝ → ℝ) (uStar s : ℝ) : ℝ :=
  if s ≤ uStar then s
  else
    @dite ℝ (∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ ω.toReal)

@[simp]
theorem decompSmallB_of_le (ω : EReal) (Φ : ℝ → ℝ) {uStar s : ℝ} (hs : s ≤ uStar) :
    decompSmallB ω Φ uStar s = s := by
  unfold decompSmallB; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Explicit strictly increasing coercive splitting component $B(s)$: agrees with `(2.7b)`
($\Phi(s)$ on $[0, u^*]$, $\Phi(u^*) + s - u^*$ on $[u^*, \infty)$) for $s \ge 0$, and on
$(-\infty, 0)$ replaces constant-$0$ extension (`main.tex:434, 1828`) with the custom $C^1$ strictly
increasing coercive branch $\alpha_0 s + \frac{1}{2}(1 - \alpha_0)(s - \arctan s)$, where
$\alpha_0 =$ `rightSlopeZero Φ`. -/
noncomputable def decompCapB (Φ : ℝ → ℝ) (uStar s : ℝ) : ℝ :=
  if s < 0 then
    rightSlopeZero Φ * s + (1 / 2 : ℝ) * (1 - rightSlopeZero Φ) * (s - Real.arctan s)
  else if s ≤ uStar then Φ s else Φ uStar + s - uStar

theorem decompCapB_def (Φ : ℝ → ℝ) (uStar s : ℝ) :
    decompCapB Φ uStar s =
      if s < 0 then
        rightSlopeZero Φ * s + (1 / 2 : ℝ) * (1 - rightSlopeZero Φ) * (s - Real.arctan s)
      else if s ≤ uStar then Φ s else Φ uStar + s - uStar := by unfold decompCapB; rfl

theorem decompCapB_of_neg (Φ : ℝ → ℝ) (uStar : ℝ) {s : ℝ} (hs : s < 0) :
    decompCapB Φ uStar s =
      rightSlopeZero Φ * s + (1 / 2 : ℝ) * (1 - rightSlopeZero Φ) * (s - Real.arctan s) := by
  rw [decompCapB_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

theorem decompCapB_of_mem_Icc (Φ : ℝ → ℝ) {uStar s : ℝ} (hs : s ∈ Icc 0 uStar) :
    decompCapB Φ uStar s = Φ s := by
  rw [decompCapB_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]

theorem decompCapB_of_ge (Φ : ℝ → ℝ) {uStar s : ℝ} (hu : 0 ≤ uStar) (hs : uStar ≤ s) :
    decompCapB Φ uStar s = Φ uStar + s - uStar := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [decompCapB_of_mem_Icc Φ ⟨hu, le_rfl⟩]; ring
  · rw [decompCapB_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hu.trans hgt.le)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

/-- `(decompSmallB, decompCapB)` satisfies the canonical transition-point splitting property. -/
theorem isCanonicalSplitting_decomp (ω : EReal) (Φ : ℝ → ℝ) {uStar : ℝ} (hu : 0 ≤ uStar) :
    IsCanonicalSplitting uStar (decompSmallB ω Φ uStar) (decompCapB Φ uStar) := by
  rw [isCanonicalSplitting_iff]
  refine ⟨fun s hs ↦ decompSmallB_of_le ω Φ hs, fun s hs ↦ ?_⟩
  rw [decompCapB_of_ge Φ hu hs, decompCapB_of_mem_Icc Φ ⟨hu, le_rfl⟩]

private noncomputable def negBranch (α₀ s : ℝ) : ℝ :=
  α₀ * s + (1 / 2 : ℝ) * (1 - α₀) * (s - Real.arctan s)

private noncomputable def negBranchDeriv (α₀ s : ℝ) : ℝ :=
  α₀ + (1 / 2 : ℝ) * (1 - α₀) * (s ^ 2 / (1 + s ^ 2))

private theorem hasDerivAt_negBranch (α₀ s : ℝ) :
    HasDerivAt (negBranch α₀) (negBranchDeriv α₀ s) s := by
  have hne : 1 + s ^ 2 ≠ 0 := by positivity
  have hd := (((hasDerivAt_id s).const_mul α₀).add
    (((hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)).const_mul
      ((1 / 2 : ℝ) * (1 - α₀)))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact (show α₀ * 1 + (1 / 2 : ℝ) * (1 - α₀) * (1 - 1 / (1 + s ^ 2)) = negBranchDeriv α₀ s by
    unfold negBranchDeriv; field_simp; ring) ▸ hd

private theorem negBranchDeriv_bounds {α₀ : ℝ} (hα : α₀ ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s < 0) :
    0 < negBranchDeriv α₀ s ∧ negBranchDeriv α₀ s ≤ 1 := by
  unfold negBranchDeriv
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have hfrac_pos : 0 < s ^ 2 / (1 + s ^ 2) := div_pos (sq_pos_of_neg hs) h1
  have hfrac_le : s ^ 2 / (1 + s ^ 2) ≤ 1 := (div_le_one h1).mpr (by linarith)
  refine ⟨?_, by nlinarith [hα.1, hα.2, hfrac_le]⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · norm_num
  · linarith [hα.1, mul_pos (mul_pos (by positivity : (0 : ℝ) < 1 / 2) (sub_pos.mpr hlt))
      hfrac_pos]

private theorem lipschitzWith_negBranchDeriv {α₀ : ℝ} (hα : α₀ ∈ Icc (0 : ℝ) 1) :
    LipschitzWith 1 (negBranchDeriv α₀) := by
  have hd_nb : ∀ s : ℝ, HasDerivAt (negBranchDeriv α₀)
      ((1 / 2 : ℝ) * (1 - α₀) * (2 * s / (1 + s ^ 2) ^ 2)) s := fun s ↦ by
    have hne : 1 + s ^ 2 ≠ 0 := by positivity
    have hd_sq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    have hd_frac : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) (2 * s / (1 + s ^ 2) ^ 2) s := by
      rw [show (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) = fun x ↦ 1 - (1 + x ^ 2)⁻¹ by
        ext x; have : 1 + x ^ 2 ≠ 0 := by positivity
        field_simp; ring]
      simpa [neg_div] using (hd_sq.inv hne).const_sub 1
    exact (hd_frac.const_mul ((1 / 2 : ℝ) * (1 - α₀))).const_add α₀
  refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hd_nb s).differentiableAt) fun s ↦ ?_
  have h1_pos : 0 < 1 + s ^ 2 := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hd_nb s).deriv, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hα.2)),
    abs_div, abs_of_pos (pow_pos h1_pos 2)]
  have h2s : |2 * s| ≤ (1 + s ^ 2) ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [sq_nonneg (1 - |s|), sq_abs s, sq_nonneg (s ^ 2)]
  nlinarith [hα.1, hα.2, (div_le_one (pow_pos h1_pos 2)).mpr h2s,
    div_nonneg (abs_nonneg (2 * s)) (pow_pos h1_pos 2).le]

/-! ### Inverse Characterization, Saturation Dichotomy, and General $C^1$ Splitting -/

private theorem HasExtraRegularity.differentiableAt_of_mem {ω : EReal} {Φ : ℝ → ℝ} {uStar u : ℝ}
    (hreg : HasExtraRegularity ω Φ uStar) (hu : u ∈ admissibleOpen ω) : DifferentiableAt ℝ Φ u :=
  (hreg.differentiableOn u hu).differentiableAt ((isOpen_admissibleOpen ω).mem_nhds hu)

private theorem HasExtraRegularity.continuousOn_deriv {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ}
    (hreg : HasExtraRegularity ω Φ uStar) : ContinuousOn (deriv Φ) (admissibleOpen ω) := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_admissibleOpen ω) x hx
  obtain ⟨L, hL⟩ := hreg.locallyLipschitz_deriv _
    ((closedBall_subset_ball (half_lt_self hr)).trans hball) (isCompact_closedBall x (r / 2))
  exact (hL.continuousOn.continuousAt (closedBall_mem_nhds x (half_pos hr))).continuousWithinAt

private theorem HasExtraRegularity.deriv_nonneg_of_mem {ω : EReal} {Φ : ℝ → ℝ} {uStar u : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar) (hu : u ∈ admissibleOpen ω) :
    0 ≤ deriv Φ u := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    (hreg.differentiableAt_of_mem hu).hasDerivAt).mono_left (nhdsGT_le_nhdsNE u)) ?_
  filter_upwards [nhdsWithin_le_nhds ((isOpen_admissibleOpen ω).mem_nhds hu),
    self_mem_nhdsWithin] with y hy_mem (hy_gt : u < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hΦ.strictMonoOn hu hy_mem hy_gt).le) (sub_nonneg.mpr hy_gt.le)

private theorem mem_Icc_of_tendsto_deriv_zero {ω : EReal} {Φ : ℝ → ℝ} {uStar α₀ : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hα₀ : Tendsto (deriv Φ) (𝓝[>] 0) (𝓝 α₀)) : α₀ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hu0, huω⟩ := mem_admissibleOpen_iff.mp hreg.uStar_mem
  refine isClosed_Icc.mem_of_tendsto hα₀ ?_
  filter_upwards [Ioo_mem_nhdsGT hu0] with u hu
  exact ⟨hreg.deriv_nonneg_of_mem hΦ (mem_admissibleOpen_iff.mpr
    ⟨hu.1, (EReal.coe_lt_coe_iff.mpr hu.2).trans huω⟩), hreg.deriv_le_one u hu.1 hu.2⟩

private theorem HasExtraRegularity.sub_le_phi_sub {ω : EReal} {Φ : ℝ → ℝ} {uStar u : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hu : uStar ≤ u) (huω : (u : EReal) < ω) : u - uStar ≤ Φ u - Φ uStar := by
  rcases eq_or_lt_of_le hu with rfl | hgt
  · simp
  · have hu0 : 0 < uStar := (mem_admissibleOpen_iff.mp hreg.uStar_mem).1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Φ hgt
      ((hΦ.continuousOn_Icc huω).mono (Icc_subset_Icc_left hu0.le)) fun x hx ↦
        (hreg.differentiableAt_of_mem (mem_admissibleOpen_iff.mpr
          ⟨hu0.trans hx.1, (EReal.coe_lt_coe_iff.mpr hx.2).trans huω⟩)).differentiableWithinAt
    have hc1 := hreg.deriv_ge_one c hc.1 ((EReal.coe_lt_coe_iff.mpr hc.2).trans huω)
    nlinarith [sub_pos.mpr hgt, (eq_div_iff (sub_pos.mpr hgt).ne').mp hslope]

private theorem exists_inv_of_le_phi {ω : EReal} {Φ : ℝ → ℝ} {uStar s v : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hs : uStar < s) (hv : v ∈ admissibleHalfOpen ω) (hy : Φ uStar + s - uStar ≤ Φ v) :
    ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar := by
  have huv : uStar < v := by
    by_contra hle; push Not at hle
    linarith [hΦ.strictMonoOn_admissibleHalfOpen.monotoneOn hv
      (admissibleOpen_subset_admissibleHalfOpen ω hreg.uStar_mem) hle]
  have hvω : (v : EReal) < ω := (mem_admissibleHalfOpen_iff.mp hv).2
  have hu0 : 0 < uStar := (mem_admissibleOpen_iff.mp hreg.uStar_mem).1
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc huv.le
    ((hΦ.continuousOn_Icc hvω).mono (Icc_subset_Icc_left hu0.le)) ⟨by linarith, hy⟩
  exact ⟨u, mem_admissibleOpen_iff.mpr
    ⟨hu0.trans_le hu_mem.1, (EReal.coe_le_coe_iff.mpr hu_mem.2).trans_lt hvω⟩, hu_mem.1, hu_eq⟩

theorem decompSmallB_spec_of_exists {ω : EReal} {Φ : ℝ → ℝ} {uStar s : ℝ}
    (hs : uStar < s) (h : ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar) :
    decompSmallB ω Φ uStar s ∈ admissibleOpen ω ∧ uStar < decompSmallB ω Φ uStar s ∧
      Φ (decompSmallB ω Φ uStar s) = Φ uStar + s - uStar := by
  have heq : decompSmallB ω Φ uStar s = Classical.choose h := by
    unfold decompSmallB; rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs)]
    exact @dite_eq_left_of_eq_true ℝ _ (Classical.propDecidable _) _ _ (eq_true h)
  obtain ⟨hmem, hge, hphi⟩ := Classical.choose_spec h
  rw [heq]; refine ⟨hmem, lt_of_le_of_ne hge fun hEq ↦ ?_, hphi⟩
  rw [← hEq] at hphi; linarith

theorem decompSmallB_eq_of_phi_eq {ω : EReal} {Φ : ℝ → ℝ} {uStar s u : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hs : uStar < s) (hu : u ∈ admissibleOpen ω) (hge : uStar ≤ u)
    (hphi : Φ u = Φ uStar + s - uStar) : decompSmallB ω Φ uStar s = u := by
  obtain ⟨hmem, _, hphi'⟩ := decompSmallB_spec_of_exists hs ⟨u, hu, hge, hphi⟩
  exact hΦ.strictMonoOn.injOn hmem hu (hphi'.trans hphi.symm)

private theorem bddAbove_imp_omega_eq_one {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hbdd : BddAbove (Φ '' admissibleHalfOpen ω)) : ω = 1 := by
  rcases hΦ.omega_cases with h1 | rfl
  · exact h1
  · obtain ⟨M, hM⟩ := hbdd
    have hu0 : 0 < uStar := (mem_admissibleOpen_iff.mp hreg.uStar_mem).1
    let s := uStar + max 1 (M - Φ uStar + 1)
    have hs_gt : uStar < s := lt_add_of_pos_right uStar (lt_max_of_lt_left one_pos)
    have hle : Φ s ≤ M := hM ⟨s, mem_admissibleHalfOpen_iff.mpr
      ⟨(hu0.trans hs_gt).le, EReal.coe_lt_top s⟩, rfl⟩
    linarith [hreg.sub_le_phi_sub hΦ hs_gt.le (EReal.coe_lt_top s),
      le_max_right 1 (M - Φ uStar + 1)]

private theorem not_exists_inv_imp_omega_one {ω : EReal} {Φ : ℝ → ℝ} {uStar s : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar) (hs : uStar < s)
    (hnot : ¬ ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar) :
    ω = 1 ∧ BddAbove (Φ '' admissibleHalfOpen ω) ∧
      (∀ v ∈ admissibleHalfOpen ω, Φ v < Φ uStar + s - uStar) ∧
      decompSmallB ω Φ uStar s = 1 := by
  have hlt_all : ∀ v ∈ admissibleHalfOpen ω, Φ v < Φ uStar + s - uStar := fun v hv ↦ by
    by_contra hle; push Not at hle; exact hnot (exists_inv_of_le_phi hΦ hreg hs hv hle)
  have hbdd : BddAbove (Φ '' admissibleHalfOpen ω) :=
    ⟨Φ uStar + s - uStar, by rintro _ ⟨v, hv, rfl⟩; exact (hlt_all v hv).le⟩
  have hω1 := bddAbove_imp_omega_eq_one hΦ hreg hbdd
  refine ⟨hω1, hbdd, hlt_all, ?_⟩
  unfold decompSmallB
  rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs),
    @dite_eq_right_of_eq_false ℝ _ (Classical.propDecidable _) _ _ (eq_false hnot), hω1]; rfl

private theorem saturation_props_one {Φ : ℝ → ℝ} {uStar : ℝ}
    (hΦ : IsDiffusionPhi 1 Φ) (hreg : HasExtraRegularity 1 Φ uStar)
    (hbdd : BddAbove (Φ '' admissibleHalfOpen 1)) :
    let sMax := uStar + sSup (Φ '' admissibleHalfOpen 1) - Φ uStar
    uStar < sMax ∧
      (∀ s ∈ Ioo uStar sMax, ∃ u ∈ admissibleOpen 1, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar) ∧
      (∀ s ≥ sMax, ¬ ∃ u ∈ admissibleOpen 1, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar) ∧
      (∀ s ≥ sMax, decompSmallB 1 Φ uStar s = 1) := by
  let M := sSup (Φ '' admissibleHalfOpen 1)
  let sMax := uStar + M - Φ uStar
  have hlt_M : ∀ u ∈ admissibleOpen 1, Φ u < M := fun u hu ↦ by
    have hu1 : u < 1 := EReal.coe_lt_coe_iff.mp (mem_admissibleOpen_iff.mp hu).2
    have hw : (u + 1) / 2 ∈ admissibleOpen 1 := mem_admissibleOpen_iff.mpr
      ⟨by linarith [(mem_admissibleOpen_iff.mp hu).1], EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    exact (hΦ.strictMonoOn hu hw (by linarith)).trans_le
      (le_csSup hbdd ⟨(u + 1) / 2, admissibleOpen_subset_admissibleHalfOpen 1 hw, rfl⟩)
  have hsMax_gt : uStar < sMax := by linarith [hlt_M uStar hreg.uStar_mem]
  have hex_of_lt : ∀ s ∈ Ioo uStar sMax,
      ∃ u ∈ admissibleOpen 1, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar := fun s hs ↦ by
    obtain ⟨_, ⟨v, hv, rfl⟩, hvy⟩ := (lt_csSup_iff hbdd
      ⟨0, 0, zero_mem_admissibleHalfOpen (Or.inl rfl), hΦ.map_zero⟩).mp
      (by linarith [hs.2] : Φ uStar + s - uStar < M)
    exact exists_inv_of_le_phi hΦ hreg hs.1 hv hvy.le
  have hnot_of_ge : ∀ s ≥ sMax,
      ¬ ∃ u ∈ admissibleOpen 1, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar := by
    rintro s hs ⟨u, hu_mem, _, hphi⟩; linarith [hlt_M u hu_mem]
  exact ⟨hsMax_gt, hex_of_lt, hnot_of_ge, fun s hs ↦
    (not_exists_inv_imp_omega_one hΦ hreg (hsMax_gt.trans_le hs) (hnot_of_ge s hs)).2.2.2⟩

/-- **Linear coercivity of `decompCapB`**: whenever $\lim_{u \to 0^+} \Phi'(u) = \alpha_0$ exists,
`decompCapB Φ uStar` is linearly coercive on $\mathbb{R}$. -/
theorem isLinearlyCoercive_decompCapB_of_tendsto {ω : EReal} {Φ : ℝ → ℝ} {uStar α₀ : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hα₀ : Tendsto (deriv Φ) (𝓝[>] 0) (𝓝 α₀)) :
    IsLinearlyCoercive (decompCapB Φ uStar) := by
  have hu0 : 0 < uStar := (mem_admissibleOpen_iff.mp hreg.uStar_mem).1
  have hα_mem := mem_Icc_of_tendsto_deriv_zero hΦ hreg hα₀
  have hr : rightSlopeZero Φ = α₀ := hα₀.limUnder_eq
  rw [isLinearlyCoercive_iff]
  refine ⟨1 / 2, by positivity, uStar + Real.pi / 4, by positivity, fun s ↦ ?_⟩
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [decompCapB_of_neg Φ uStar hneg, hr, abs_of_neg hneg]
    have h1 : α₀ * s + (1 / 2 : ℝ) * (1 - α₀) * (s - Real.arctan s) ≤
        (1 / 2 : ℝ) * s + Real.pi / 4 := by
      nlinarith [hα_mem.1, hα_mem.2, Real.neg_pi_div_two_lt_arctan s, Real.pi_pos]
    by_cases hsign : 0 ≤ α₀ * s + (1 / 2 : ℝ) * (1 - α₀) * (s - Real.arctan s)
    · linarith [abs_nonneg (α₀ * s + (1 / 2 : ℝ) * (1 - α₀) * (s - Real.arctan s))]
    · rw [abs_of_neg (lt_of_not_ge hsign)]; linarith [hu0]
  · simp only [abs_zero, mul_zero, zero_sub, decompCapB_of_mem_Icc Φ ⟨le_rfl, hu0.le⟩, hΦ.map_zero]
    linarith [Real.pi_pos]
  · by_cases hs_le : s ≤ uStar
    · rw [abs_of_pos hpos]; linarith [abs_nonneg (decompCapB Φ uStar s), Real.pi_pos]
    · push Not at hs_le
      have hphi_nn := hΦ.nonneg_on uStar (admissibleOpen_subset_admissibleHalfOpen ω hreg.uStar_mem)
      rw [decompCapB_of_ge Φ hu0.le hs_le.le, abs_of_pos hpos,
        abs_of_pos (by linarith : 0 < Φ uStar + s - uStar)]
      linarith [Real.pi_pos]

private noncomputable def decompCapBDeriv (Φ : ℝ → ℝ) (uStar s : ℝ) : ℝ :=
  if s < 0 then negBranchDeriv (rightSlopeZero Φ) s
  else if s = 0 then rightSlopeZero Φ else if s < uStar then deriv Φ s else 1

private theorem hasDerivAt_and_contDiff_decompCapB {ω : EReal} {Φ : ℝ → ℝ} {uStar α₀ : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hα₀ : Tendsto (deriv Φ) (𝓝[>] 0) (𝓝 α₀)) :
    (∀ s, HasDerivAt (decompCapB Φ uStar) (decompCapBDeriv Φ uStar s) s) ∧
      ContDiff ℝ 1 (decompCapB Φ uStar) := by
  classical
  obtain ⟨hu0, huω⟩ := mem_admissibleOpen_iff.mp hreg.uStar_mem
  have hr : rightSlopeZero Φ = α₀ := hα₀.limUnder_eq
  have hB_cont : Continuous (decompCapB Φ uStar) := by
    refine continuous_of_Iic_Icc_Ici hu0.le ?_
      ((hΦ.continuousOn_Icc huω).congr fun s hs ↦ decompCapB_of_mem_Icc Φ hs)
      (((continuous_const.add continuous_id).sub continuous_const).continuousOn.congr
        fun s hs ↦ decompCapB_of_ge Φ hu0.le hs)
    exact (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_negBranch _ s).continuousAt).continuousOn.congr fun s hs ↦
        (lt_or_eq_of_le hs).elim (decompCapB_of_neg Φ uStar) fun h ↦ by
          simp [h, decompCapB_of_mem_Icc Φ ⟨le_rfl, hu0.le⟩, hΦ.map_zero, negBranch]
  have hB'_cont : Continuous (decompCapBDeriv Φ uStar) := by
    refine continuous_of_Iic_Icc_Ici hu0.le ?_ ?_
      ((continuous_const (y := (1 : ℝ))).continuousOn.congr fun s hs ↦ by
        simp [decompCapBDeriv, not_lt.mpr (hu0.le.trans hs), (hu0.trans_le hs).ne', not_lt.mpr hs])
    · exact (lipschitzWith_negBranchDeriv
        (hr ▸ mem_Icc_of_tendsto_deriv_zero hΦ hreg hα₀)).continuous.continuousOn.congr
        fun s hs ↦ (lt_or_eq_of_le hs).elim (fun h ↦ by simp [decompCapBDeriv, h])
          fun h ↦ by simp [h, decompCapBDeriv, negBranchDeriv]
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · refine continuousWithinAt_Icc_left ?_
        simp only [decompCapBDeriv, lt_irrefl, ↓reduceIte, hr]
        refine hα₀.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hu0] with y hy
        simp [decompCapBDeriv, not_lt.mpr hy.1.le, hy.1.ne', hy.2]
      · have hx_mem : x ∈ admissibleOpen ω := mem_admissibleOpen_iff.mpr
          ⟨hx_pos, (EReal.coe_le_coe_iff.mpr hx.2).trans_lt huω⟩
        have heq_on : ∀ y ∈ Icc 0 uStar, 0 < y → decompCapBDeriv Φ uStar y = deriv Φ y :=
          fun y hy hy0 ↦ by
            rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
            · simp [decompCapBDeriv, not_lt.mpr hy0.le, hy0.ne', hreg.deriv_at_uStar]
            · simp [decompCapBDeriv, not_lt.mpr hy0.le, hy0.ne', hy_lt]
        refine (((hreg.continuousOn_deriv x hx_mem).continuousAt
          ((isOpen_admissibleOpen ω).mem_nhds hx_mem)).continuousWithinAt
            (s := Icc 0 uStar)).congr_of_eventuallyEq ?_ (heq_on x hx hx_pos)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos), self_mem_nhdsWithin] with y hy0 hy
          using heq_on y hy hy0
  refine hasDerivAt_and_contDiff_of_off_finset {0, uStar} hB_cont hB'_cont fun s hs ↦ ?_
  have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  have hsu : s ≠ uStar := fun h ↦ hs (by simp [h])
  rcases lt_or_gt_of_ne hs0 with hlt | hgt
  · have hev : decompCapB Φ uStar =ᶠ[𝓝 s] negBranch (rightSlopeZero Φ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht using decompCapB_of_neg Φ uStar ht
    simpa [decompCapBDeriv, hlt] using (hasDerivAt_negBranch _ s).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hsu with hsu_lt | hus_gt
    · have hev : decompCapB Φ uStar =ᶠ[𝓝 s] Φ := by
        filter_upwards [Ioo_mem_nhds hgt hsu_lt] with t ht
          using decompCapB_of_mem_Icc Φ ⟨ht.1.le, ht.2.le⟩
      simpa [decompCapBDeriv, not_lt.mpr hgt.le, hs0, hsu_lt] using
        (hreg.differentiableAt_of_mem (mem_admissibleOpen_iff.mpr
          ⟨hgt, (EReal.coe_lt_coe_iff.mpr hsu_lt).trans huω⟩)).hasDerivAt.congr_of_eventuallyEq hev
    · have hev : decompCapB Φ uStar =ᶠ[𝓝 s] fun r ↦ Φ uStar + r - uStar := by
        filter_upwards [Ioi_mem_nhds hus_gt] with t ht using decompCapB_of_ge Φ hu0.le ht.le
      simpa [decompCapBDeriv, not_lt.mpr hgt.le, hs0, not_lt.mpr hus_gt.le] using
        (((hasDerivAt_id s).const_add (Φ uStar)).sub_const uStar).congr_of_eventuallyEq hev

private noncomputable def decompSmallBDeriv (ω : EReal) (Φ : ℝ → ℝ) (uStar s : ℝ) : ℝ :=
  if s ≤ uStar then 1
  else if (decompSmallB ω Φ uStar s : EReal) < ω then 1 / deriv Φ (decompSmallB ω Φ uStar s)
  else 0

private theorem decompSmallBDeriv_of_le (ω : EReal) (Φ : ℝ → ℝ) {uStar s : ℝ} (hs : s ≤ uStar) :
    decompSmallBDeriv ω Φ uStar s = 1 := by
  unfold decompSmallBDeriv; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private theorem decompSmallBDeriv_of_lt (ω : EReal) (Φ : ℝ → ℝ) {uStar s : ℝ} (hs : uStar < s)
    (hlt : (decompSmallB ω Φ uStar s : EReal) < ω) :
    decompSmallBDeriv ω Φ uStar s = 1 / deriv Φ (decompSmallB ω Φ uStar s) := by
  unfold decompSmallBDeriv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs),
    ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

private theorem decompSmallBDeriv_of_not_lt (ω : EReal) (Φ : ℝ → ℝ) {uStar s : ℝ} (hs : uStar < s)
    (hge : ¬ (decompSmallB ω Φ uStar s : EReal) < ω) :
    decompSmallBDeriv ω Φ uStar s = 0 := by
  unfold decompSmallBDeriv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs),
    ite_eq_right_iff.mpr fun h ↦ absurd h hge]

private theorem decompSmallB_lt_omega_iff_exists {ω : EReal} {Φ : ℝ → ℝ} {uStar s : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar) (hs : uStar < s) :
    (decompSmallB ω Φ uStar s : EReal) < ω ↔
      ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar := by
  refine ⟨fun hlt ↦ ?_, fun hex ↦
    (mem_admissibleOpen_iff.mp (decompSmallB_spec_of_exists hs hex).1).2⟩
  by_contra hnot
  obtain ⟨hω1, _, _, hb1⟩ := not_exists_inv_imp_omega_one hΦ hreg hs hnot
  rw [hb1, hω1] at hlt; exact lt_irrefl _ hlt

private theorem continuousAt_and_hasDerivAt_decompSmallB_of_open {ω : EReal} {Φ : ℝ → ℝ}
    {uStar s₀ : ℝ} (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hs₀ : uStar < s₀)
    (hev_ex : ∀ᶠ s in 𝓝 s₀, ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar) :
    ContinuousAt (decompSmallB ω Φ uStar) s₀ ∧
      HasDerivAt (decompSmallB ω Φ uStar) (1 / deriv Φ (decompSmallB ω Φ uStar s₀)) s₀ := by
  set b := decompSmallB ω Φ uStar
  obtain ⟨hu₀_mem, hu₀_gt, hphi₀⟩ :=
    decompSmallB_spec_of_exists (ω := ω) (Φ := Φ) hs₀ hev_ex.self_of_nhds
  have hcont : ContinuousAt b s₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_admissibleOpen ω) (b s₀) hu₀_mem
    let δu := min (ε / 2) (min (r / 2) ((b s₀ - uStar) / 2))
    have hδu : 0 < δu := lt_min (half_pos hε) (lt_min (half_pos hr) (half_pos (sub_pos.mpr hu₀_gt)))
    have hδu_r : δu < r :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
    have hu₁_mem : b s₀ - δu ∈ admissibleOpen ω := hball (by
      simpa [Real.dist_eq, abs_of_pos hδu] using hδu_r)
    have hu₂_mem : b s₀ + δu ∈ admissibleOpen ω := hball (by
      simpa [Real.dist_eq, abs_of_pos hδu] using hδu_r)
    have hphi₁ : Φ (b s₀ - δu) < Φ (b s₀) := hΦ.strictMonoOn hu₁_mem hu₀_mem (by linarith)
    have hphi₂ : Φ (b s₀) < Φ (b s₀ + δu) := hΦ.strictMonoOn hu₀_mem hu₂_mem (by linarith)
    obtain ⟨δ₁, hδ₁, hmem_ex⟩ := Metric.eventually_nhds_iff.mp hev_ex
    let δ := min δ₁ (min (s₀ - uStar) (min (Φ (b s₀) - Φ (b s₀ - δu)) (Φ (b s₀ + δu) - Φ (b s₀))))
    refine ⟨δ, lt_min hδ₁ (lt_min (sub_pos.mpr hs₀)
      (lt_min (sub_pos.mpr hphi₁) (sub_pos.mpr hphi₂))), fun s hs_dist ↦ ?_⟩
    have hs_abs : |s - s₀| < δ := by simpa [Real.dist_eq] using hs_dist
    have hδ_su : δ ≤ s₀ - uStar := (min_le_right _ _).trans (min_le_left _ _)
    have hs_gt : uStar < s := by linarith [neg_abs_le (s - s₀)]
    obtain ⟨hbs_mem, _, hphis⟩ := decompSmallB_spec_of_exists hs_gt
      (hmem_ex (hs_dist.trans_le (min_le_left _ _)))
    have hd_phi : |Φ (b s) - Φ (b s₀)| <
        min (Φ (b s₀) - Φ (b s₀ - δu)) (Φ (b s₀ + δu) - Φ (b s₀)) := by
      rw [show Φ (b s) - Φ (b s₀) = s - s₀ by
        change Φ (decompSmallB ω Φ uStar s) - Φ (decompSmallB ω Φ uStar s₀) = s - s₀
        rw [hphis, hphi₀]; ring]
      exact hs_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hlt_low : b s₀ - δu < b s := by
      by_contra hle; push Not at hle
      linarith [hΦ.strictMonoOn.monotoneOn hbs_mem hu₁_mem hle, neg_abs_le (Φ (b s) - Φ (b s₀)),
        min_le_left (Φ (b s₀) - Φ (b s₀ - δu)) (Φ (b s₀ + δu) - Φ (b s₀))]
    have hlt_high : b s < b s₀ + δu := by
      by_contra hge; push Not at hge
      linarith [hΦ.strictMonoOn.monotoneOn hu₂_mem hbs_mem hge, le_abs_self (Φ (b s) - Φ (b s₀)),
        min_le_right (Φ (b s₀) - Φ (b s₀ - δu)) (Φ (b s₀ + δu) - Φ (b s₀))]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left (ε / 2) (min (r / 2) ((b s₀ - uStar) / 2))],
      by linarith [min_le_left (ε / 2) (min (r / 2) ((b s₀ - uStar) / 2))]⟩
  refine ⟨hcont, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, one_div]
  have hdΦ := hasDerivAt_iff_tendsto_slope.mp (hreg.differentiableAt_of_mem hu₀_mem).hasDerivAt
  have hd_pos := hreg.deriv_ge_one (b s₀) hu₀_gt (mem_admissibleOpen_iff.mp hu₀_mem).2
  have hb_nhds : Tendsto b (𝓝[≠] s₀) (𝓝[≠] (b s₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀), nhdsWithin_le_nhds hev_ex,
      self_mem_nhdsWithin] with s hs_gt hex (hs_ne : s ≠ s₀)
    obtain ⟨_, _, hphis⟩ := decompSmallB_spec_of_exists hs_gt hex
    rw [mem_compl_iff, mem_singleton_iff]
    intro hEq
    have hpeq : Φ (decompSmallB ω Φ uStar s) = Φ (decompSmallB ω Φ uStar s₀) := congrArg Φ hEq
    exact hs_ne (by linarith [hphis, hphi₀, hpeq])
  refine ((hdΦ.comp hb_nhds).inv₀ (by positivity)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀), nhdsWithin_le_nhds hev_ex,
    self_mem_nhdsWithin] with s hs_gt hex _
  obtain ⟨_, _, hphis⟩ := decompSmallB_spec_of_exists hs_gt hex
  change (slope Φ (b s₀) (b s))⁻¹ = slope b s₀ s
  rw [slope_def_field, slope_def_field, inv_div]
  change (b s - b s₀) / (Φ (decompSmallB ω Φ uStar s) - Φ (decompSmallB ω Φ uStar s₀)) = _
  rw [hphis, hphi₀, show Φ uStar + s - uStar - (Φ uStar + s₀ - uStar) = s - s₀ by ring]

private theorem continuousWithinAt_decompSmallB_uStar {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar) :
    ContinuousWithinAt (decompSmallB ω Φ uStar) (Ici uStar) uStar := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_admissibleOpen ω) uStar hreg.uStar_mem
  let δu := min (ε / 2) (r / 2)
  have hδu : 0 < δu := lt_min (half_pos hε) (half_pos hr)
  have hδu_r : δu < r := (min_le_right (ε / 2) (r / 2)).trans_lt (half_lt_self hr)
  have hu₂_mem : uStar + δu ∈ admissibleOpen ω := hball (by
    simpa [Real.dist_eq, abs_of_pos hδu] using hδu_r)
  refine ⟨Φ (uStar + δu) - Φ uStar, sub_pos.mpr (hΦ.strictMonoOn hreg.uStar_mem hu₂_mem
    (by linarith)), fun s hs_ge hs_dist ↦ ?_⟩
  rcases eq_or_lt_of_le hs_ge with rfl | hs_gt
  · simp [hε]
  · have hs_sub : s - uStar < Φ (uStar + δu) - Φ uStar := by
      simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)] using hs_dist
    obtain ⟨hbs_mem, hbs_gt, hphis⟩ := decompSmallB_spec_of_exists hs_gt
      (exists_inv_of_le_phi hΦ hreg hs_gt (admissibleOpen_subset_admissibleHalfOpen ω hu₂_mem)
        (by linarith))
    have hbs_lt : decompSmallB ω Φ uStar s < uStar + δu := by
      by_contra hge; push Not at hge
      linarith [hΦ.strictMonoOn.monotoneOn hu₂_mem hbs_mem hge]
    rw [decompSmallB_of_le ω Φ le_rfl, Real.dist_eq, abs_of_pos (sub_pos.mpr hbs_gt)]
    linarith [min_le_left (ε / 2) (r / 2)]

private theorem hasDerivAt_and_contDiff_decompSmallB {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hsat : BddAbove (Φ '' admissibleHalfOpen ω) → Tendsto (deriv Φ) (𝓝[<] ω.toReal) atTop) :
    (∀ s, HasDerivAt (decompSmallB ω Φ uStar) (decompSmallBDeriv ω Φ uStar s) s) ∧
      ContDiff ℝ 1 (decompSmallB ω Φ uStar) := by
  classical
  by_cases hbdd : BddAbove (Φ '' admissibleHalfOpen ω)
  · have hω1 := bddAbove_imp_omega_eq_one hΦ hreg hbdd; subst hω1
    let M := sSup (Φ '' admissibleHalfOpen 1)
    let sMax := uStar + M - Φ uStar
    obtain ⟨hsMax_gt, hex_of_lt, _, hb_eq_one⟩ := saturation_props_one hΦ hreg hbdd
    obtain ⟨hu0, hu1_er⟩ := mem_admissibleOpen_iff.mp hreg.uStar_mem
    have hu1 : uStar < 1 := EReal.coe_lt_coe_iff.mp hu1_er
    have hb_sMax_lim : Tendsto (decompSmallB 1 Φ uStar) (𝓝[<] sMax) (𝓝 1) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      let r := max uStar (1 - min (ε / 2) ((1 - uStar) / 2))
      have hr_pos : 0 < r := hu0.trans_le (le_max_left _ _)
      have hr_lt1 : r < 1 := max_lt hu1 (by
        linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hu1))])
      have hr_mem : r ∈ admissibleOpen 1 := mem_admissibleOpen_iff.mpr
        ⟨hr_pos, EReal.coe_lt_coe_iff.mpr hr_lt1⟩
      have hw_mem : (r + 1) / 2 ∈ admissibleOpen 1 := mem_admissibleOpen_iff.mpr
        ⟨by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      have hphi_r : Φ r < M := (hΦ.strictMonoOn hr_mem hw_mem (by linarith)).trans_le
        (le_csSup hbdd ⟨(r + 1) / 2, admissibleOpen_subset_admissibleHalfOpen 1 hw_mem, rfl⟩)
      refine ⟨min (sMax - uStar) (M - Φ r), lt_min (sub_pos.mpr hsMax_gt) (sub_pos.mpr hphi_r),
        fun s (hs_lt : s < sMax) hd ↦ ?_⟩
      have hs_abs : sMax - s < min (sMax - uStar) (M - Φ r) := by
        simpa [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] using hd
      have hs_gt : uStar < s := by linarith [min_le_left (sMax - uStar) (M - Φ r)]
      obtain ⟨hbs_mem, _, hphis⟩ := decompSmallB_spec_of_exists hs_gt (hex_of_lt s ⟨hs_gt, hs_lt⟩)
      have hr_lt_bs : r < decompSmallB 1 Φ uStar s := by
        by_contra hle; push Not at hle
        have := hΦ.strictMonoOn.monotoneOn hbs_mem hr_mem hle
        dsimp [sMax] at hs_abs; linarith [min_le_right (uStar + M - Φ uStar - uStar) (M - Φ r)]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr
        (EReal.coe_lt_coe_iff.mp (mem_admissibleOpen_iff.mp hbs_mem).2)), neg_sub]
      linarith [show 1 - min (ε / 2) ((1 - uStar) / 2) ≤ r from le_max_right _ _,
        min_le_left (ε / 2) ((1 - uStar) / 2)]
    have hb_cont : Continuous (decompSmallB 1 Φ uStar) := by
      refine continuous_of_Iic_Icc_Ici hsMax_gt.le
        (continuous_id.continuousOn.congr fun s hs ↦ decompSmallB_of_le 1 Φ hs) (fun s hs ↦ ?_)
        ((continuous_const (y := (1 : ℝ))).continuousOn.congr fun s hs ↦ hb_eq_one s hs)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · exact (continuousWithinAt_decompSmallB_uStar hΦ hreg).mono Icc_subset_Ici_self
      · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · exact continuousWithinAt_Icc_right (by rwa [hb_eq_one sMax le_rfl])
        · exact (continuousAt_and_hasDerivAt_decompSmallB_of_open hΦ hreg hs_gt
            (Filter.Eventually.mono (Ioo_mem_nhds hs_gt hs_lt) hex_of_lt)).1.continuousWithinAt
    have h_on_Ico : ∀ s ∈ Ico uStar sMax,
        decompSmallBDeriv 1 Φ uStar s = 1 / deriv Φ (decompSmallB 1 Φ uStar s) := fun s hs ↦
      (eq_or_lt_of_le hs.1).elim
        (fun h ↦ by rw [← h, decompSmallBDeriv_of_le 1 Φ le_rfl, decompSmallB_of_le 1 Φ le_rfl,
          hreg.deriv_at_uStar, div_one])
        fun hs_gt ↦ decompSmallBDeriv_of_lt 1 Φ hs_gt
          ((decompSmallB_lt_omega_iff_exists hΦ hreg hs_gt).mpr (hex_of_lt s ⟨hs_gt, hs.2⟩))
    have hb'_cont : Continuous (decompSmallBDeriv 1 Φ uStar) := by
      refine continuous_of_Iic_Icc_Ici hsMax_gt.le
        ((continuous_const (y := (1 : ℝ))).continuousOn.congr fun s hs ↦
          decompSmallBDeriv_of_le 1 Φ hs) (fun s hs ↦ ?_)
        ((continuous_const (y := (0 : ℝ))).continuousOn.congr fun s hs ↦
          decompSmallBDeriv_of_not_lt 1 Φ (hsMax_gt.trans_le hs)
            (by rw [hb_eq_one s hs]; exact lt_irrefl _))
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · have hbsMax : decompSmallBDeriv 1 Φ uStar sMax = 0 := decompSmallBDeriv_of_not_lt 1 Φ
          hsMax_gt (by rw [hb_eq_one sMax le_rfl]; exact lt_irrefl _)
        have hb_nhds : Tendsto (decompSmallB 1 Φ uStar) (𝓝[<] sMax) (𝓝[<] (1 : EReal).toReal) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨hb_sMax_lim, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT hsMax_gt] with y hy
          exact EReal.coe_lt_coe_iff.mp
            (mem_admissibleOpen_iff.mp (decompSmallB_spec_of_exists hy.1 (hex_of_lt y hy)).1).2
        refine continuousWithinAt_Icc_right (hbsMax ▸ ((tendsto_inv_atTop_zero.comp
          ((hsat hbdd).comp hb_nhds)).congr' ?_))
        filter_upwards [Ioo_mem_nhdsLT hsMax_gt] with y hy
          using (one_div _).symm.trans (h_on_Ico y ⟨hy.1.le, hy.2⟩).symm
      · have hs_mem : decompSmallB 1 Φ uStar s ∈ admissibleOpen 1 :=
          (eq_or_lt_of_le hs.1).elim (fun h ↦ by simpa [← h] using hreg.uStar_mem)
            fun hs_gt ↦ (decompSmallB_spec_of_exists hs_gt (hex_of_lt s ⟨hs_gt, hs_lt⟩)).1
        have hderiv_ne : deriv Φ (decompSmallB 1 Φ uStar s) ≠ 0 :=
          (eq_or_lt_of_le hs.1).elim (fun h ↦ by simp [← h, hreg.deriv_at_uStar]) fun hs_gt ↦ by
            obtain ⟨hb_mem, hb_gt, _⟩ := decompSmallB_spec_of_exists hs_gt
              (hex_of_lt s ⟨hs_gt, hs_lt⟩)
            linarith [hreg.deriv_ge_one _ hb_gt (mem_admissibleOpen_iff.mp hb_mem).2]
        refine ((continuousAt_const.div (((hreg.continuousOn_deriv _ hs_mem).continuousAt
          ((isOpen_admissibleOpen 1).mem_nhds hs_mem)).comp hb_cont.continuousAt)
            hderiv_ne).continuousWithinAt (s := Icc uStar sMax)).congr_of_eventuallyEq ?_
          (h_on_Ico s ⟨hs.1, hs_lt⟩)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs_lt), self_mem_nhdsWithin] with y hy1 hy2
          using h_on_Ico y ⟨hy2.1, hy1⟩
    refine hasDerivAt_and_contDiff_of_off_finset {uStar, sMax} hb_cont hb'_cont fun s hs ↦ ?_
    rcases lt_or_gt_of_ne (fun h ↦ hs (by simp [h]) : s ≠ uStar) with hlt | hgt
    · have hev : decompSmallB 1 Φ uStar =ᶠ[𝓝 s] id := by
        filter_upwards [Iio_mem_nhds hlt] with y hy using decompSmallB_of_le 1 Φ hy.le
      exact decompSmallBDeriv_of_le 1 Φ hlt.le ▸ (hasDerivAt_id s).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne (fun h ↦ hs (by simp [h]) : s ≠ sMax) with hlt_m | hgt_m
      · rw [decompSmallBDeriv_of_lt 1 Φ hgt
          ((decompSmallB_lt_omega_iff_exists hΦ hreg hgt).mpr (hex_of_lt s ⟨hgt, hlt_m⟩))]
        exact (continuousAt_and_hasDerivAt_decompSmallB_of_open hΦ hreg hgt
          (Filter.Eventually.mono (Ioo_mem_nhds hgt hlt_m) hex_of_lt)).2
      · have hev : decompSmallB 1 Φ uStar =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt_m] with y hy using hb_eq_one y hy.le
        rw [decompSmallBDeriv_of_not_lt 1 Φ hgt (by rw [hb_eq_one s hgt_m.le]; exact lt_irrefl _)]
        exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  · have hex_all : ∀ s > uStar,
        ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar := fun s hs ↦ by
      by_contra hnot; exact hbdd (not_exists_inv_imp_omega_one hΦ hreg hs hnot).2.1
    have hb_cont : Continuous (decompSmallB ω Φ uStar) :=
      continuous_of_Iic_Ici uStar
        (continuous_id.continuousOn.congr fun s hs ↦ decompSmallB_of_le ω Φ hs) fun s hs ↦
          (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ continuousWithinAt_decompSmallB_uStar hΦ hreg)
            fun hs_gt ↦ (continuousAt_and_hasDerivAt_decompSmallB_of_open hΦ hreg hs_gt
              (Filter.Eventually.mono (Ioi_mem_nhds hs_gt) hex_all)).1.continuousWithinAt
    have h_on_Ici : ∀ s ≥ uStar,
        decompSmallBDeriv ω Φ uStar s = 1 / deriv Φ (decompSmallB ω Φ uStar s) := fun s hs ↦
      (eq_or_lt_of_le hs).elim
        (fun h ↦ by rw [← h, decompSmallBDeriv_of_le ω Φ le_rfl, decompSmallB_of_le ω Φ le_rfl,
          hreg.deriv_at_uStar, div_one])
        fun hs_gt ↦ decompSmallBDeriv_of_lt ω Φ hs_gt
          ((decompSmallB_lt_omega_iff_exists hΦ hreg hs_gt).mpr (hex_all s hs_gt))
    have hb'_cont : Continuous (decompSmallBDeriv ω Φ uStar) := by
      refine continuous_of_Iic_Ici uStar
        ((continuous_const (y := (1 : ℝ))).continuousOn.congr fun s hs ↦
          decompSmallBDeriv_of_le ω Φ hs) fun s hs ↦ ?_
      have hs_mem : decompSmallB ω Φ uStar s ∈ admissibleOpen ω :=
        (eq_or_lt_of_le hs).elim (fun h ↦ by simpa [← h] using hreg.uStar_mem)
          fun hs_gt ↦ (decompSmallB_spec_of_exists hs_gt (hex_all s hs_gt)).1
      have hderiv_ne : deriv Φ (decompSmallB ω Φ uStar s) ≠ 0 :=
        (eq_or_lt_of_le hs).elim (fun h ↦ by simp [← h, hreg.deriv_at_uStar]) fun hs_gt ↦ by
          obtain ⟨hb_mem, hb_gt, _⟩ := decompSmallB_spec_of_exists hs_gt (hex_all s hs_gt)
          linarith [hreg.deriv_ge_one _ hb_gt (mem_admissibleOpen_iff.mp hb_mem).2]
      exact (continuousAt_const.div (((hreg.continuousOn_deriv _ hs_mem).continuousAt
        ((isOpen_admissibleOpen ω).mem_nhds hs_mem)).comp hb_cont.continuousAt)
          hderiv_ne).continuousWithinAt.congr h_on_Ici (h_on_Ici s hs)
    refine hasDerivAt_and_contDiff_of_off_finset {uStar} hb_cont hb'_cont fun s hs ↦ ?_
    rcases lt_or_gt_of_ne (fun h ↦ hs (by simp [h]) : s ≠ uStar) with hlt | hgt
    · have hev : decompSmallB ω Φ uStar =ᶠ[𝓝 s] id := by
        filter_upwards [Iio_mem_nhds hlt] with y hy using decompSmallB_of_le ω Φ hy.le
      exact decompSmallBDeriv_of_le ω Φ hlt.le ▸ (hasDerivAt_id s).congr_of_eventuallyEq hev
    · rw [decompSmallBDeriv_of_lt ω Φ hgt
        ((decompSmallB_lt_omega_iff_exists hΦ hreg hgt).mpr (hex_all s hgt))]
      exact (continuousAt_and_hasDerivAt_decompSmallB_of_open hΦ hreg hgt
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) hex_all)).2

/-- Under `IsDiffusionPhi ω Φ`, `HasExtraRegularity ω Φ uStar`, existence of the right-hand
derivative limit $\alpha_0 = \lim_{u \to 0^+} \Phi'(u)$, and vertical tangency when $\Phi$ is
bounded above, `(decompSmallB ω Φ uStar, decompCapB Φ uStar)` forms a valid `IsSplittingPair`. -/
theorem isSplittingPair_decomp_of_tendsto {ω : EReal} {Φ : ℝ → ℝ} {uStar α₀ : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hα₀ : Tendsto (deriv Φ) (𝓝[>] 0) (𝓝 α₀))
    (hsat : BddAbove (Φ '' admissibleHalfOpen ω) → Tendsto (deriv Φ) (𝓝[<] ω.toReal) atTop) :
    IsSplittingPair ω Φ (decompSmallB ω Φ uStar) (decompCapB Φ uStar) := by
  obtain ⟨hu0, huω⟩ := mem_admissibleOpen_iff.mp hreg.uStar_mem
  have hr : rightSlopeZero Φ = α₀ := hα₀.limUnder_eq
  have hα_mem := mem_Icc_of_tendsto_deriv_zero hΦ hreg hα₀
  obtain ⟨hdb, hCb⟩ := hasDerivAt_and_contDiff_decompSmallB hΦ hreg hsat
  obtain ⟨hdB, hCB⟩ := hasDerivAt_and_contDiff_decompCapB hΦ hreg hα₀
  have hb'_bounds : ∀ s, 0 ≤ deriv (decompSmallB ω Φ uStar) s ∧
      deriv (decompSmallB ω Φ uStar) s ≤ 1 := fun s ↦ by
    rw [(hdb s).deriv]; dsimp [decompSmallBDeriv]
    split_ifs with h1 h2
    · exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨hb_mem, hb_gt, _⟩ := decompSmallB_spec_of_exists (lt_of_not_ge h1)
        ((decompSmallB_lt_omega_iff_exists hΦ hreg (lt_of_not_ge h1)).mp h2)
      have hd_ge := hreg.deriv_ge_one _ hb_gt (mem_admissibleOpen_iff.mp hb_mem).2
      exact ⟨by positivity, div_le_one_of_le₀ hd_ge (by positivity)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hB'_bounds : ∀ s, 0 ≤ deriv (decompCapB Φ uStar) s ∧ deriv (decompCapB Φ uStar) s ≤ 1 :=
    fun s ↦ by
      rw [(hdB s).deriv]; dsimp [decompCapBDeriv]
      split_ifs with h1 h2 h3
      · rw [hr]; exact ⟨(negBranchDeriv_bounds hα_mem h1).1.le, (negBranchDeriv_bounds hα_mem h1).2⟩
      · rw [hr]; exact hα_mem
      · have hs_pos : 0 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        exact ⟨hreg.deriv_nonneg_of_mem hΦ (mem_admissibleOpen_iff.mpr
          ⟨hs_pos, (EReal.coe_lt_coe_iff.mpr h3).trans huω⟩), hreg.deriv_le_one s hs_pos h3⟩
      · exact ⟨zero_le_one, le_rfl⟩
  refine
    { contDiff_b := hCb
      contDiff_B := hCB
      b_zero := decompSmallB_of_le ω Φ hu0.le
      B_zero := by rw [decompCapB_of_mem_Icc Φ ⟨le_rfl, hu0.le⟩, hΦ.map_zero]
      deriv_b_nonneg := fun s ↦ (hb'_bounds s).1
      deriv_b_le_one := fun s ↦ (hb'_bounds s).2
      deriv_B_nonneg := fun s ↦ (hB'_bounds s).1
      deriv_B_le_one := fun s ↦ (hB'_bounds s).2
      deriv_sum_ge_one := fun s ↦ by
        by_cases hs : s ≤ uStar
        · rw [(hdb s).deriv, decompSmallBDeriv_of_le ω Φ hs]; linarith [(hB'_bounds s).1]
        · push Not at hs
          have hB1 : deriv (decompCapB Φ uStar) s = 1 := by
            rw [(hdB s).deriv]
            simp [decompCapBDeriv, not_lt.mpr (hu0.trans hs).le, (hu0.trans hs).ne',
              not_lt.mpr hs.le]
          linarith [(hb'_bounds s).1]
      b_le_omega := fun s _ ↦ by
        by_cases hs : s ≤ uStar
        · rw [decompSmallB_of_le ω Φ hs]; exact (EReal.coe_le_coe_iff.mpr hs).trans huω.le
        · push Not at hs
          by_cases hex : ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar
          · exact (mem_admissibleOpen_iff.mp (decompSmallB_spec_of_exists hs hex).1).2.le
          · obtain ⟨hω1, _, _, hb1⟩ := not_exists_inv_imp_omega_one hΦ hreg hs hex
            rw [hb1, hω1]; rfl
      comp_eq_of_lt := fun s hs hlt ↦ by
        by_cases hsu : s ≤ uStar
        · rw [decompSmallB_of_le ω Φ hsu, decompCapB_of_mem_Icc Φ ⟨hs, hsu⟩]
        · push Not at hsu
          obtain ⟨_, _, hphi⟩ := decompSmallB_spec_of_exists hsu
            ((decompSmallB_lt_omega_iff_exists hΦ hreg hsu).mp hlt)
          rw [decompCapB_of_ge Φ hu0.le hsu.le, hphi]
      ge_of_eq_omega := fun s _ hEq u hu ↦ by
        have hsu : uStar < s := by
          by_contra hle; push Not at hle; rw [decompSmallB_of_le ω Φ hle] at hEq
          exact lt_irrefl (s : EReal)
            (((EReal.coe_le_coe_iff.mpr hle).trans_lt huω).trans_eq hEq.symm)
        have hnot : ¬ ∃ v ∈ admissibleOpen ω, uStar ≤ v ∧ Φ v = Φ uStar + s - uStar := fun hex ↦
          (hEq ▸ (mem_admissibleOpen_iff.mp (decompSmallB_spec_of_exists hsu hex).1).2).false
        rw [decompCapB_of_ge Φ hu0.le hsu.le]
        exact (not_exists_inv_imp_omega_one hΦ hreg hsu hnot).2.2.1 u hu |>.le }

/-- **Global strict monotonicity of `decompCapB`**: whenever $\lim_{u \to 0^+} \Phi'(u) = \alpha_0$
exists, `decompCapB Φ uStar` is strictly increasing on all of $\mathbb{R}$ (using its custom
`arctan` branch on $(-\infty, 0)$). -/
theorem strictMono_decompCapB_of_tendsto {ω : EReal} {Φ : ℝ → ℝ} {uStar α₀ : ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hreg : HasExtraRegularity ω Φ uStar)
    (hα₀ : Tendsto (deriv Φ) (𝓝[>] 0) (𝓝 α₀)) :
    StrictMono (decompCapB Φ uStar) := by
  obtain ⟨hu0, huω⟩ := mem_admissibleOpen_iff.mp hreg.uStar_mem
  have hr : rightSlopeZero Φ = α₀ := hα₀.limUnder_eq
  have hα_mem := mem_Icc_of_tendsto_deriv_zero hΦ hreg hα₀
  obtain ⟨hdB, hCB⟩ := hasDerivAt_and_contDiff_decompCapB hΦ hreg hα₀
  refine strictMono_of_Iic_Icc_Ici hu0.le
    (strictMonoOn_of_deriv_pos (convex_Iic 0) hCB.continuous.continuousOn fun s hs ↦ ?_)
    (fun x hx y hy hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_)
  · rw [interior_Iic, mem_Iio] at hs; rw [(hdB s).deriv]
    simp only [decompCapBDeriv, hs, ↓reduceIte, hr]
    exact (negBranchDeriv_bounds hα_mem hs).1
  · rw [decompCapB_of_mem_Icc Φ hx, decompCapB_of_mem_Icc Φ hy]
    exact hΦ.strictMonoOn_admissibleHalfOpen
      (mem_admissibleHalfOpen_iff.mpr ⟨hx.1, (EReal.coe_le_coe_iff.mpr hx.2).trans_lt huω⟩)
      (mem_admissibleHalfOpen_iff.mpr ⟨hy.1, (EReal.coe_le_coe_iff.mpr hy.2).trans_lt huω⟩) hxy
  · rw [decompCapB_of_ge Φ hu0.le hx, decompCapB_of_ge Φ hu0.le hy]; linarith

/-! ### Sharp Repaired Lemma 2.4 & Integral Representations `(2.7a)`–`(2.7b)` -/

/-- Regularity conditions on $(\omega, \Phi, u^*)$ with constants $(K_1, K_2)$ ensuring that
`(decompSmallB ω Φ uStar, decompCapB Φ uStar)` forms a canonical splitting pair with linearly
coercive $B$ and globally Lipschitz derivatives $(b', B')$. -/
structure IsRegularDiffusionPhi (ω : EReal) (Φ : ℝ → ℝ) (uStar : ℝ) (K₁ K₂ : ℝ≥0) : Prop where
  /-- Admissible diffusion nonlinearity structure on $\Phi$. -/
  toIsDiffusionPhi : IsDiffusionPhi ω Φ
  /-- Differentiability and unit-slope transition conditions at $u^*$. -/
  toHasExtraRegularity : HasExtraRegularity ω Φ uStar
  /-- Lipschitz continuity of $\Phi'$ with constant $K_1$ on $(0, u^*)$. -/
  lipschitzOnWith_deriv_below : LipschitzOnWith K₁ (deriv Φ) (Ioo 0 uStar)
  /-- Inverse-slope Lipschitz estimate on $(u^*, \omega)$. -/
  inv_deriv_lipschitz_above :
    ∀ u v, uStar < u → (u : EReal) < ω → uStar < v → (v : EReal) < ω →
      |1 / deriv Φ u - 1 / deriv Φ v| ≤ (K₂ : ℝ) * |Φ u - Φ v|
  /-- Vertical tangency $\Phi'(u) \to +\infty$ as $u \nearrow \omega$ when $\Phi$ is bounded. -/
  tendsto_deriv_atTop_of_bddAbove :
    BddAbove (Φ '' admissibleHalfOpen ω) → Tendsto (deriv Φ) (𝓝[<] ω.toReal) atTop

/-- Guarded integrand for `decompSmallB` agreeing everywhere on $\mathbb{R}$ with $b'(\rho)$. -/
noncomputable def decompSmallBIntegrand (ω : EReal) (Φ : ℝ → ℝ) (uStar ρ : ℝ) : ℝ :=
  if ρ ≤ uStar then 1
  else if (decompSmallB ω Φ uStar ρ : EReal) < ω then
    min 1 (1 / deriv Φ (decompSmallB ω Φ uStar ρ))
  else 0

/-- Guarded integrand for `decompCapB` agreeing everywhere on $[0, \infty)$ with $B'(\rho)$. -/
noncomputable def decompCapBIntegrand (ω : EReal) (Φ : ℝ → ℝ) (uStar ρ : ℝ) : ℝ :=
  if (decompSmallB ω Φ uStar ρ : EReal) < ω then min 1 (deriv Φ (decompSmallB ω Φ uStar ρ)) else 1

namespace IsRegularDiffusionPhi

theorem exists_tendsto_deriv_zero {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    ∃ α₀ ∈ Icc (0 : ℝ) 1, Tendsto (deriv Φ) (𝓝[>] 0) (𝓝 α₀) := by
  have hu0 : 0 < uStar := (mem_admissibleOpen_iff.mp h.toHasExtraRegularity.uStar_mem).1
  have hcauchy : Cauchy (Filter.map (deriv Φ) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let δ := min uStar (ε / (2 * ((K₁ : ℝ) + 1)))
    refine ⟨deriv Φ '' Ioo 0 δ, Filter.image_mem_map (Ioo_mem_nhdsGT (lt_min hu0 (by positivity))),
      ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hlip := lipschitzOnWith_iff_dist_le_mul.mp h.lipschitzOnWith_deriv_below
      x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
    have hxy : dist x y < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hmul : (K₁ : ℝ) * dist x y ≤ (K₁ : ℝ) * (ε / (2 * ((K₁ : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (hxy.le.trans (min_le_right _ _)) K₁.coe_nonneg
    have hlt_eps : (K₁ : ℝ) * (ε / (2 * ((K₁ : ℝ) + 1))) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [K₁.coe_nonneg]
    exact hlip.trans_lt (hmul.trans_lt hlt_eps)
  obtain ⟨α₀, hα₀⟩ := CompleteSpace.complete hcauchy
  exact ⟨α₀, mem_Icc_of_tendsto_deriv_zero h.toIsDiffusionPhi h.toHasExtraRegularity hα₀, hα₀⟩

theorem isSplittingPair_decomp {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    IsSplittingPair ω Φ (decompSmallB ω Φ uStar) (decompCapB Φ uStar) :=
  let ⟨_, _, hα₀⟩ := h.exists_tendsto_deriv_zero
  isSplittingPair_decomp_of_tendsto h.toIsDiffusionPhi h.toHasExtraRegularity hα₀
    h.tendsto_deriv_atTop_of_bddAbove

/-- For regular $(\omega, \Phi, u^*)$, `(decompSmallB ω Φ uStar, decompCapB Φ uStar)` satisfies
`IsCanonicalSplitting uStar`. -/
theorem isCanonicalSplitting_decomp {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    IsCanonicalSplitting uStar (decompSmallB ω Φ uStar) (decompCapB Φ uStar) :=
  Papers.arxiv_2508_07420.isCanonicalSplitting_decomp ω Φ
    (mem_admissibleOpen_iff.mp h.toHasExtraRegularity.uStar_mem).1.le

theorem isLinearlyCoercive_decompCapB {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    IsLinearlyCoercive (decompCapB Φ uStar) :=
  let ⟨_, _, hα₀⟩ := h.exists_tendsto_deriv_zero
  isLinearlyCoercive_decompCapB_of_tendsto h.toIsDiffusionPhi h.toHasExtraRegularity hα₀

theorem strictMono_decompCapB {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    StrictMono (decompCapB Φ uStar) :=
  let ⟨_, _, hα₀⟩ := h.exists_tendsto_deriv_zero
  strictMono_decompCapB_of_tendsto h.toIsDiffusionPhi h.toHasExtraRegularity hα₀

/-- For regular $(\omega, \Phi, u^*)$, `deriv (decompCapB Φ uStar)` is globally
`max 1 K₁`-Lipschitz. -/
theorem lipschitzWith_deriv_decompCapB {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    LipschitzWith (max 1 K₁) (deriv (decompCapB Φ uStar)) := by
  have hu0 : 0 < uStar := (mem_admissibleOpen_iff.mp h.toHasExtraRegularity.uStar_mem).1
  obtain ⟨α₀, hα_mem, hα₀⟩ := h.exists_tendsto_deriv_zero
  obtain ⟨hdB, hCB⟩ := hasDerivAt_and_contDiff_decompCapB h.toIsDiffusionPhi
    h.toHasExtraRegularity hα₀
  have hfun : deriv (decompCapB Φ uStar) = decompCapBDeriv Φ uStar := funext fun s ↦ (hdB s).deriv
  rw [hfun]
  have hcont : Continuous (decompCapBDeriv Φ uStar) := hfun ▸ hCB.continuous_deriv le_rfl
  have h_neg : LipschitzOnWith 1 (decompCapBDeriv Φ uStar) (Iic 0) := by
    have hnb := (lipschitzWith_negBranchDeriv (hα₀.limUnder_eq ▸ hα_mem)).lipschitzOnWith
      (s := Iic 0)
    rw [lipschitzOnWith_iff_dist_le_mul] at hnb ⊢; intro x hx y hy
    have heq : ∀ z ∈ Iic (0 : ℝ), decompCapBDeriv Φ uStar z = negBranchDeriv (rightSlopeZero Φ) z :=
      fun z hz ↦ (lt_or_eq_of_le hz).elim (fun hlt ↦ by simp [decompCapBDeriv, hlt])
        fun hEq ↦ by simp [hEq, decompCapBDeriv, negBranchDeriv]
    rw [heq x hx, heq y hy]; exact hnb x hx y hy
  have h_mid : LipschitzOnWith K₁ (decompCapBDeriv Φ uStar) (Icc 0 uStar) := by
    refine lipschitzOnWith_Icc_of_Ioo hu0 hcont.continuousOn ?_
    have hl := h.lipschitzOnWith_deriv_below; rw [lipschitzOnWith_iff_dist_le_mul] at hl ⊢
    intro x hx y hy
    simp only [decompCapBDeriv, not_lt.mpr hx.1.le, hx.1.ne', hx.2,
      not_lt.mpr hy.1.le, hy.1.ne', hy.2, ↓reduceIte]
    exact hl x hx y hy
  have h_up : LipschitzOnWith 0 (decompCapBDeriv Φ uStar) (Ici uStar) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    simp [decompCapBDeriv, not_lt.mpr (hu0.le.trans hx), (hu0.trans_le hx).ne', not_lt.mpr hx,
      not_lt.mpr (hu0.le.trans hy), (hu0.trans_le hy).ne', not_lt.mpr hy]
  have h_pos : LipschitzOnWith K₁ (decompCapBDeriv Φ uStar) (Ici 0) := by
    simpa using lipschitzOnWith_Ici_of_Icc_Ici hu0.le h_mid h_up
  exact lipschitzWith_of_Iic_Ici 0 h_neg h_pos

/-- For regular $(\omega, \Phi, u^*)$, `deriv (decompSmallB ω Φ uStar)` is globally
`K₂`-Lipschitz. -/
theorem lipschitzWith_deriv_decompSmallB {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) :
    LipschitzWith K₂ (deriv (decompSmallB ω Φ uStar)) := by
  have hΦ := h.toIsDiffusionPhi; have hreg := h.toHasExtraRegularity
  obtain ⟨hdb, hCb⟩ :=
    hasDerivAt_and_contDiff_decompSmallB hΦ hreg h.tendsto_deriv_atTop_of_bddAbove
  have hfun : deriv (decompSmallB ω Φ uStar) = decompSmallBDeriv ω Φ uStar :=
    funext fun s ↦ (hdb s).deriv
  rw [hfun]
  have hcont : Continuous (decompSmallBDeriv ω Φ uStar) := hfun ▸ hCb.continuous_deriv le_rfl
  have h_low : LipschitzOnWith 0 (decompSmallBDeriv ω Φ uStar) (Iic uStar) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    simp [decompSmallBDeriv_of_le ω Φ hx, decompSmallBDeriv_of_le ω Φ hy]
  have h_inv_lip : ∀ S : Set ℝ,
      (∀ s ∈ S, uStar < s ∧ ∃ u ∈ admissibleOpen ω, uStar ≤ u ∧ Φ u = Φ uStar + s - uStar) →
      LipschitzOnWith K₂ (decompSmallBDeriv ω Φ uStar) S := fun S hS ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    obtain ⟨hbx_mem, hbx_gt, hphix⟩ := decompSmallB_spec_of_exists (hS x hx).1 (hS x hx).2
    obtain ⟨hby_mem, hby_gt, hphiy⟩ := decompSmallB_spec_of_exists (hS y hy).1 (hS y hy).2
    rw [decompSmallBDeriv_of_lt ω Φ (hS x hx).1 (mem_admissibleOpen_iff.mp hbx_mem).2,
      decompSmallBDeriv_of_lt ω Φ (hS y hy).1 (mem_admissibleOpen_iff.mp hby_mem).2,
      Real.dist_eq, Real.dist_eq]
    have hbound := h.inv_deriv_lipschitz_above _ _ hbx_gt (mem_admissibleOpen_iff.mp hbx_mem).2
      hby_gt (mem_admissibleOpen_iff.mp hby_mem).2
    rwa [hphix, hphiy, show Φ uStar + x - uStar - (Φ uStar + y - uStar) = x - y by ring] at hbound
  have h_high : LipschitzOnWith K₂ (decompSmallBDeriv ω Φ uStar) (Ici uStar) := by
    by_cases hbdd : BddAbove (Φ '' admissibleHalfOpen ω)
    · have hω1 := bddAbove_imp_omega_eq_one hΦ hreg hbdd; subst hω1
      let sMax := uStar + sSup (Φ '' admissibleHalfOpen 1) - Φ uStar
      obtain ⟨hsMax_gt, hex_of_lt, _, hb_eq_one⟩ := saturation_props_one hΦ hreg hbdd
      have h_mid : LipschitzOnWith K₂ (decompSmallBDeriv 1 Φ uStar) (Icc uStar sMax) :=
        lipschitzOnWith_Icc_of_Ioo hsMax_gt hcont.continuousOn
          (h_inv_lip _ fun s hs ↦ ⟨hs.1, hex_of_lt s hs⟩)
      have h_sat : LipschitzOnWith 0 (decompSmallBDeriv 1 Φ uStar) (Ici sMax) := by
        rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
        simp [decompSmallBDeriv_of_not_lt 1 Φ (hsMax_gt.trans_le hx)
            (by rw [hb_eq_one x hx]; exact lt_irrefl _),
          decompSmallBDeriv_of_not_lt 1 Φ (hsMax_gt.trans_le hy)
            (by rw [hb_eq_one y hy]; exact lt_irrefl _)]
      simpa using lipschitzOnWith_Ici_of_Icc_Ici hsMax_gt.le h_mid h_sat
    · refine lipschitzOnWith_Ici_of_Ioi hcont.continuousOn (h_inv_lip _ fun s hs ↦ ⟨hs, ?_⟩)
      by_contra hnot; exact hbdd (not_exists_inv_imp_omega_one hΦ hreg hs hnot).2.1
  simpa using lipschitzWith_of_Iic_Ici uStar h_low h_high

/-- Guarded integral representation of `decompSmallB ω Φ uStar s` valid for all
$s \in \mathbb{R}$. -/
theorem decompSmallB_eq_integral_guarded {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) (s : ℝ) :
    decompSmallB ω Φ uStar s = ∫ ρ in (0 : ℝ)..s, decompSmallBIntegrand ω Φ uStar ρ := by
  obtain ⟨hdb, hCb⟩ := hasDerivAt_and_contDiff_decompSmallB h.toIsDiffusionPhi
    h.toHasExtraRegularity h.tendsto_deriv_atTop_of_bddAbove
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun x _ ↦ (hCb.differentiable one_ne_zero x).hasDerivAt)
    ((hCb.continuous_deriv le_rfl).intervalIntegrable 0 s)
  rw [h.isSplittingPair_decomp.b_zero, sub_zero] at hftc; rw [← hftc]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ _ ↦ ?_)
  rw [(hdb ρ).deriv]
  by_cases hle : ρ ≤ uStar
  · simp [decompSmallBDeriv_of_le ω Φ hle, decompSmallBIntegrand, hle]
  · push Not at hle
    by_cases hlt : (decompSmallB ω Φ uStar ρ : EReal) < ω
    · obtain ⟨hb_mem, hb_gt, _⟩ := decompSmallB_spec_of_exists hle
        ((decompSmallB_lt_omega_iff_exists h.toIsDiffusionPhi h.toHasExtraRegularity hle).mp hlt)
      have hd_ge := h.toHasExtraRegularity.deriv_ge_one _ hb_gt (mem_admissibleOpen_iff.mp hb_mem).2
      rw [decompSmallBDeriv_of_lt ω Φ hle hlt, decompSmallBIntegrand,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr hle),
        ite_eq_left_iff.mpr fun h' ↦ absurd hlt h',
        min_eq_right (div_le_one_of_le₀ hd_ge (by positivity))]
    · rw [decompSmallBDeriv_of_not_lt ω Φ hle hlt]
      simp [decompSmallBIntegrand, not_le.mpr hle, hlt]

/-- Guarded integral representation of `decompCapB Φ uStar s` valid for all $s \ge 0$. -/
theorem decompCapB_eq_integral_guarded {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) {s : ℝ} (hs : 0 ≤ s) :
    decompCapB Φ uStar s = ∫ ρ in (0 : ℝ)..s, decompCapBIntegrand ω Φ uStar ρ := by
  obtain ⟨hu0, huω⟩ := mem_admissibleOpen_iff.mp h.toHasExtraRegularity.uStar_mem
  obtain ⟨_, _, hα₀⟩ := h.exists_tendsto_deriv_zero
  obtain ⟨hdB, hCB⟩ := hasDerivAt_and_contDiff_decompCapB h.toIsDiffusionPhi
    h.toHasExtraRegularity hα₀
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun x _ ↦ (hCB.differentiable one_ne_zero x).hasDerivAt)
    ((hCB.continuous_deriv le_rfl).intervalIntegrable 0 s)
  rw [h.isSplittingPair_decomp.B_zero, sub_zero] at hftc; rw [← hftc]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ hρ ↦ ?_)
  rw [Set.uIoc_of_le hs] at hρ; rw [(hdB ρ).deriv]
  rcases lt_trichotomy ρ uStar with hlt_u | rfl | hgt_u
  · have hlt_om : (ρ : EReal) < ω := (EReal.coe_lt_coe_iff.mpr hlt_u).trans huω
    rw [decompCapBIntegrand, decompSmallB_of_le ω Φ hlt_u.le,
      ite_eq_left_iff.mpr fun h' ↦ absurd hlt_om h',
      min_eq_right (h.toHasExtraRegularity.deriv_le_one ρ hρ.1 hlt_u)]
    simp [decompCapBDeriv, not_lt.mpr hρ.1.le, hρ.1.ne', hlt_u]
  · simp [decompCapBDeriv, not_lt.mpr hu0.le, hu0.ne', decompCapBIntegrand, huω,
      h.toHasExtraRegularity.deriv_at_uStar]
  · simp only [decompCapBDeriv, not_lt.mpr hρ.1.le, hρ.1.ne', not_lt.mpr hgt_u.le, ↓reduceIte]
    by_cases hlt_om : (decompSmallB ω Φ uStar ρ : EReal) < ω
    · obtain ⟨hb_mem, hb_gt, _⟩ := decompSmallB_spec_of_exists hgt_u
        ((decompSmallB_lt_omega_iff_exists h.toIsDiffusionPhi h.toHasExtraRegularity hgt_u).mp
          hlt_om)
      simp [decompCapBIntegrand, hlt_om,
        min_eq_left (h.toHasExtraRegularity.deriv_ge_one _ hb_gt
          (mem_admissibleOpen_iff.mp hb_mem).2)]
    · simp [decompCapBIntegrand, hlt_om]

/-- Integral formula $B(s) = \int_0^s \min(1, \Phi'(b(\rho))) \, d\rho$ when $s \ge 0$ and
$b(s) < \omega$. -/
theorem decompCapB_eq_integral_min {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) {s : ℝ} (hs : 0 ≤ s)
    (hlt : (decompSmallB ω Φ uStar s : EReal) < ω) :
    decompCapB Φ uStar s =
      ∫ ρ in (0 : ℝ)..s, min 1 (deriv Φ (decompSmallB ω Φ uStar ρ)) := by
  rw [h.decompCapB_eq_integral_guarded hs]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ hρ ↦ ?_)
  rw [Set.uIoc_of_le hs] at hρ
  simp [decompCapBIntegrand,
    (EReal.coe_le_coe_iff.mpr (h.isSplittingPair_decomp.monotone_b hρ.2)).trans_lt hlt]

/-- Integral formula $b(s) = \int_0^s \min(1, 1 / \Phi'(b(\rho))) \, d\rho$ when $s \ge 0$,
$b(s) < \omega$, and $\Phi' > 0$ on $(0, u^*)$. -/
theorem decompSmallB_eq_integral_min {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ} {K₁ K₂ : ℝ≥0}
    (h : IsRegularDiffusionPhi ω Φ uStar K₁ K₂) (hpos : ∀ u ∈ Ioo 0 uStar, 0 < deriv Φ u)
    {s : ℝ} (hs : 0 ≤ s) (hlt : (decompSmallB ω Φ uStar s : EReal) < ω) :
    decompSmallB ω Φ uStar s =
      ∫ ρ in (0 : ℝ)..s, min 1 (1 / deriv Φ (decompSmallB ω Φ uStar ρ)) := by
  rw [h.decompSmallB_eq_integral_guarded s]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ hρ ↦ ?_)
  rw [Set.uIoc_of_le hs] at hρ
  have hlt_ρ : (decompSmallB ω Φ uStar ρ : EReal) < ω :=
    (EReal.coe_le_coe_iff.mpr (h.isSplittingPair_decomp.monotone_b hρ.2)).trans_lt hlt
  by_cases hle : ρ ≤ uStar
  · rw [decompSmallBIntegrand, ite_eq_left_iff.mpr fun h' ↦ absurd hle h',
      decompSmallB_of_le ω Φ hle]
    rcases lt_or_eq_of_le hle with hlt_u | rfl
    · exact (min_eq_left ((one_le_div (hpos ρ ⟨hρ.1, hlt_u⟩)).mpr
        (h.toHasExtraRegularity.deriv_le_one ρ hρ.1 hlt_u))).symm
    · simp [h.toHasExtraRegularity.deriv_at_uStar]
  · simp [decompSmallBIntegrand, hle, hlt_ρ]

end IsRegularDiffusionPhi

/-! ### Concrete Model Bridges: PME Counterexample, Quadratic PME, and Saturating Toy Model -/

/-- The explicit splitting pair for $\Phi(u) = [u]_+^{3/2}$ at $u^* = 4 / 9$ satisfies
`IsSplittingPair` and agrees with $\Phi$ on $[0, 4 / 9]$. -/
theorem exists_splittingPair_pmeThreeHalvesPhi :
    IsSplittingPair ⊤ pmeThreeHalvesPhi
      (decompSmallB ⊤ pmeThreeHalvesPhi (4 / 9)) (decompCapB pmeThreeHalvesPhi (4 / 9)) ∧
      (∀ s ∈ Icc (0 : ℝ) (4 / 9),
        decompCapB pmeThreeHalvesPhi (4 / 9) s = pmeThreeHalvesPhi s) := by
  have hc : Continuous (deriv pmeThreeHalvesPhi) := by
    rw [show deriv pmeThreeHalvesPhi = fun u ↦ (3 / 2 : ℝ) * Real.sqrt u from
      funext deriv_pmeThreeHalvesPhi]
    exact continuous_const.mul Real.continuous_sqrt
  have hlim : Tendsto (deriv pmeThreeHalvesPhi) (𝓝[>] 0) (𝓝 0) := by
    simpa [deriv_pmeThreeHalvesPhi] using (hc.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨isSplittingPair_decomp_of_tendsto isDiffusionPhi_pmeThreeHalvesPhi
    hasExtraRegularity_pmeThreeHalvesPhi hlim fun hbdd ↦ absurd
      (bddAbove_imp_omega_eq_one isDiffusionPhi_pmeThreeHalvesPhi
        hasExtraRegularity_pmeThreeHalvesPhi hbdd)
      (fun h ↦ (EReal.coe_lt_top (1 : ℝ)).ne h.symm),
    fun s hs ↦ decompCapB_of_mem_Icc pmeThreeHalvesPhi hs⟩

/-- The quadratic porous-medium nonlinearity $\Phi(u) = [u]_+^2$ satisfies `IsRegularDiffusionPhi`
at $\omega = \infty$ and $u^* = 1 / 2$ with Lipschitz constants $K_1 = K_2 = 2$. -/
theorem isRegularDiffusionPhi_pmeQuadPhi :
    IsRegularDiffusionPhi ⊤ pmeQuadPhi (1 / 2) 2 2 where
  toIsDiffusionPhi := isDiffusionPhi_pmeQuadPhi
  toHasExtraRegularity := hasExtraRegularity_pmeQuadPhi
  lipschitzOnWith_deriv_below := lipschitzOnWith_deriv_pmeQuadPhi
  inv_deriv_lipschitz_above := fun _ _ hu _ hv _ ↦ abs_inv_deriv_sub_le_pmeQuadPhi hu hv
  tendsto_deriv_atTop_of_bddAbove := fun hbdd ↦ absurd
    (bddAbove_imp_omega_eq_one isDiffusionPhi_pmeQuadPhi hasExtraRegularity_pmeQuadPhi hbdd)
    (fun h ↦ (EReal.coe_lt_top (1 : ℝ)).ne h.symm)

/-- The saturating nonlinearity `toyPhi` satisfies `IsRegularDiffusionPhi` at $\omega = 1$ and
$u^* = 1 / \sqrt{2}$ with Lipschitz constants $K_1 = K_2 = 3$. -/
theorem isRegularDiffusionPhi_toyPhi :
    IsRegularDiffusionPhi 1 toyPhi (1 / Real.sqrt 2) 3 3 where
  toIsDiffusionPhi := isDiffusionPhi_toyPhi
  toHasExtraRegularity := hasExtraRegularity_toyPhi
  lipschitzOnWith_deriv_below := lipschitzOnWith_deriv_toyPhi
  inv_deriv_lipschitz_above := fun _ _ hu huω hv hvω ↦
    abs_inv_deriv_sub_le_toyPhi hu (EReal.coe_lt_coe_iff.mp huω) hv (EReal.coe_lt_coe_iff.mp hvω)
  tendsto_deriv_atTop_of_bddAbove := fun _ ↦ tendsto_deriv_toyPhi_one

/-- `decompSmallB 1 toyPhi (1 / Real.sqrt 2)` equals `paperToySmallB` on all of $\mathbb{R}$. -/
theorem decompSmallB_toyPhi_eq_paperToySmallB (s : ℝ) :
    decompSmallB 1 toyPhi (1 / Real.sqrt 2) s = paperToySmallB s := by
  obtain ⟨hsq2_pos, hu_sq, hu_lt1, h2_div⟩ := toy_uStar_facts
  have hphi_uStar : toyPhi (1 / Real.sqrt 2) = 1 - 1 / Real.sqrt 2 := by
    rw [toyPhi_of_mem_Ico ⟨by positivity, hu_lt1⟩, hu_sq,
      show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by linarith [hu_sq],
      Real.sqrt_sq (by positivity)]
  have hnot_ge : ∀ t ≥ Real.sqrt 2, ¬ ∃ u ∈ admissibleOpen 1, 1 / Real.sqrt 2 ≤ u ∧
      toyPhi u = toyPhi (1 / Real.sqrt 2) + t - 1 / Real.sqrt 2 := by
    rintro t ht ⟨u, hu_mem, _, hphi⟩
    have hu_lt : u < 1 := EReal.coe_lt_coe_iff.mp (mem_admissibleOpen_iff.mp hu_mem).2
    rw [toyPhi_of_mem_Ico ⟨(mem_admissibleOpen_iff.mp hu_mem).1.le, hu_lt⟩, hphi_uStar] at hphi
    linarith [Real.sqrt_pos.mpr (by nlinarith [(mem_admissibleOpen_iff.mp hu_mem).1, hu_lt] :
      0 < 1 - u ^ 2), show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring, h2_div]
  by_cases hs1 : s ≤ 1 / Real.sqrt 2
  · rw [decompSmallB_of_le 1 toyPhi hs1, paperToySmallB_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
  · push Not at hs1
    rw [paperToySmallB_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs1)]
    by_cases hs2 : s ≤ Real.sqrt 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs2 h]
      rcases eq_or_lt_of_le hs2 with rfl | hs_lt
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          Real.sqrt_one]
        exact (not_exists_inv_imp_omega_one isDiffusionPhi_toyPhi hasExtraRegularity_toyPhi hs1
          (hnot_ge _ le_rfl)).2.2.2
      · let u := Real.sqrt (1 - (Real.sqrt 2 - s) ^ 2)
        have hdiff_lt : Real.sqrt 2 - s < 1 / Real.sqrt 2 := by
          linarith [show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring, h2_div]
        have h1m : 1 / 2 < 1 - (Real.sqrt 2 - s) ^ 2 := by nlinarith [hu_sq, sub_pos.mpr hs_lt]
        have hsq_half : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
          rw [← hu_sq, Real.sqrt_sq (by positivity)]
        have hu_ge : 1 / Real.sqrt 2 ≤ u := hsq_half ▸ Real.sqrt_le_sqrt h1m.le
        have hu_lt : u < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
        have hu_mem : u ∈ admissibleOpen 1 := mem_admissibleOpen_iff.mpr
          ⟨(div_pos one_pos hsq2_pos).trans_le hu_ge, EReal.coe_lt_coe_iff.mpr hu_lt⟩
        refine decompSmallB_eq_of_phi_eq isDiffusionPhi_toyPhi hs1 hu_mem hu_ge ?_
        rw [toyPhi_of_mem_Ico ⟨(mem_admissibleOpen_iff.mp hu_mem).1.le, hu_lt⟩, hphi_uStar,
          Real.sq_sqrt (by positivity), show 1 - (1 - (Real.sqrt 2 - s) ^ 2) =
            (Real.sqrt 2 - s) ^ 2 by ring, Real.sqrt_sq (sub_pos.mpr hs_lt).le]
        linarith [show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring, h2_div]
    · push Not at hs2; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs2)]
      exact (not_exists_inv_imp_omega_one isDiffusionPhi_toyPhi hasExtraRegularity_toyPhi hs1
        (hnot_ge s hs2.le)).2.2.2

/-- On $[0, \infty)$, `decompCapB toyPhi (1 / Real.sqrt 2)` equals `paperToyCapB`. -/
theorem decompCapB_toyPhi_eq_paperToyCapB_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    decompCapB toyPhi (1 / Real.sqrt 2) s = paperToyCapB s := by
  obtain ⟨hsq2_pos, hu_sq, hu_lt1, h2_div⟩ := toy_uStar_facts
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [decompCapB_of_mem_Icc toyPhi ⟨le_rfl, (div_pos one_pos hsq2_pos).le⟩, paperToyCapB_def]
    simp
  · rw [paperToyCapB_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_pos)]
    by_cases hsu : s ≤ 1 / Real.sqrt 2
    · rw [decompCapB_of_mem_Icc toyPhi ⟨hs_pos.le, hsu⟩,
        toyPhi_of_mem_Ico ⟨hs_pos.le, hsu.trans_lt hu_lt1⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd hsu h]
    · push Not at hsu
      rw [decompCapB_of_ge toyPhi (div_pos one_pos hsq2_pos).le hsu.le,
        toyPhi_of_mem_Ico ⟨(div_pos one_pos hsq2_pos).le, hu_lt1⟩, hu_sq,
        show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by linarith [hu_sq],
        Real.sqrt_sq (by positivity), ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hsu)]
      linarith [show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring, h2_div]

/-- `paperToySmallB` and `decompCapB toyPhi (1 / Real.sqrt 2)` form a splitting pair with globally
$3$-Lipschitz derivatives. -/
theorem isSplittingPair_paperToySmallB :
    IsSplittingPair 1 toyPhi paperToySmallB (decompCapB toyPhi (1 / Real.sqrt 2)) ∧
      LipschitzWith 3 (deriv paperToySmallB) := by
  rw [← funext decompSmallB_toyPhi_eq_paperToySmallB]
  exact ⟨isRegularDiffusionPhi_toyPhi.isSplittingPair_decomp,
    isRegularDiffusionPhi_toyPhi.lipschitzWith_deriv_decompSmallB⟩

/-- The paper's actual Section 5.2 splitting `(paperToySmallB, paperToyCapB)` (with constant-$0$
extension of `paperToyCapB` on $(-\infty, 0]$) satisfies `IsSplittingPair 1 toyPhi` directly. -/
theorem isSplittingPair_paperToy :
    IsSplittingPair 1 toyPhi paperToySmallB paperToyCapB := by
  obtain ⟨hsq2_pos, _, hu_lt1, _⟩ := toy_uStar_facts
  have hsp : IsSplittingPair 1 toyPhi paperToySmallB (decompCapB toyPhi (1 / Real.sqrt 2)) :=
    isSplittingPair_paperToySmallB.1
  let B := decompCapB toyPhi (1 / Real.sqrt 2)
  have hB0 : deriv B 0 = 0 := by
    have hcont : Tendsto (deriv B) (𝓝[>] (0 : ℝ)) (𝓝 (deriv B 0)) :=
      (hsp.contDiff_B.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : ContinuousAt (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2)) 0 :=
        continuousAt_id.div (((continuous_const.sub (continuous_pow 2)).sqrt).continuousAt)
          (by norm_num)
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hev : deriv B =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦ x / Real.sqrt (1 - x ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hsq2_pos)] with x hx
      have hBeq : B =ᶠ[𝓝 x] toyPhi := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          using decompCapB_of_mem_Icc toyPhi ⟨hy.1.le, hy.2.le⟩
      rw [hBeq.deriv_eq, deriv_toyPhi_of_mem_Ioo ⟨hx.1, hx.2.trans hu_lt1⟩]
    exact tendsto_nhds_unique hcont (hlim.congr' hev.symm)
  let dB : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else deriv B s
  have hpt_cont : Continuous paperToyCapB := by
    refine continuous_of_Iic_Ici (0 : ℝ)
      ((continuous_const (y := (0 : ℝ))).continuousOn.congr fun s hs ↦ by
        rw [paperToyCapB_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hs) h)
      (hsp.contDiff_B.continuous.continuousOn.congr fun s hs ↦
        (decompCapB_toyPhi_eq_paperToyCapB_of_nonneg hs).symm)
  have hdB_cont : Continuous dB := by
    refine continuous_of_Iic_Ici (0 : ℝ)
      ((continuous_const (y := (0 : ℝ))).continuousOn.congr fun s hs ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hs) h)
      ((hsp.contDiff_B.continuous_deriv le_rfl).continuousOn.congr fun s hs ↦ by
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hpos
        · dsimp [dB]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hB0]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos))
  obtain ⟨hd, hCB⟩ := hasDerivAt_and_contDiff_of_off_finset {0} hpt_cont hdB_cont fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · have hev : paperToyCapB =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
          using by rw [paperToyCapB_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
      dsimp [dB]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : paperToyCapB =ᶠ[𝓝 s] B := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
          using (decompCapB_toyPhi_eq_paperToyCapB_of_nonneg ht.le).symm
      dsimp [dB]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
      exact (hsp.contDiff_B.differentiable one_ne_zero s).hasDerivAt.congr_of_eventuallyEq hev
  have hd_eq (s : ℝ) : deriv paperToyCapB s = dB s := (hd s).deriv
  refine
    { contDiff_b := hsp.contDiff_b
      contDiff_B := hCB
      b_zero := hsp.b_zero
      B_zero := by rw [paperToyCapB_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      deriv_b_nonneg := hsp.deriv_b_nonneg
      deriv_b_le_one := hsp.deriv_b_le_one
      deriv_B_nonneg := fun s ↦ by
        rw [hd_eq]; dsimp [dB]; split_ifs
        · exact le_rfl
        · exact hsp.deriv_B_nonneg s
      deriv_B_le_one := fun s ↦ by
        rw [hd_eq]; dsimp [dB]; split_ifs
        · exact zero_le_one
        · exact hsp.deriv_B_le_one s
      deriv_sum_ge_one := fun s ↦ by
        rw [hd_eq]; dsimp [dB]; split_ifs with hs
        · have hev : paperToySmallB =ᶠ[𝓝 s] id := by
            filter_upwards [Iio_mem_nhds (hs.trans_lt (div_pos one_pos hsq2_pos))] with t ht
            rw [paperToySmallB_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]; rfl
          rw [hev.deriv_eq, (hasDerivAt_id s).deriv, add_zero]
        · exact hsp.deriv_sum_ge_one s
      b_le_omega := hsp.b_le_omega
      comp_eq_of_lt := fun s hs hlt ↦ by
        rw [← decompCapB_toyPhi_eq_paperToyCapB_of_nonneg hs]; exact hsp.comp_eq_of_lt s hs hlt
      ge_of_eq_omega := fun s hs hEq u hu ↦ by
        rw [← decompCapB_toyPhi_eq_paperToyCapB_of_nonneg hs]
        exact hsp.ge_of_eq_omega s hs hEq u hu }

end Papers.arxiv_2508_07420
