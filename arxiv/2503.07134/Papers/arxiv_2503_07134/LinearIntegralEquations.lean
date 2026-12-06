module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_07134.Spaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Volterra and Finite-Interval Integral Equations

This module formalizes the finite-interval kernel and linear integral equation theory from
Appendix II.1 of Nico Tauchnitz's *Optimal control problems with free right end point*
(`arXiv:2503.07134`) in Lean with standard axioms, developing:

* Kernels `IsContInTPiecewiseContInS` that are continuous in the outer time variable `t` and
  piecewise continuous in the inner time variable `s`, together with construction from composite
  controls, uniform norm bounds, equicontinuity in `t`, piecewise continuity of
  `s ↦ max_t ‖A(t, s)‖`, and continuity of linear Volterra integral operators.
* Existence and uniqueness in `C([t₀, t₁], E)` and `PC([t₀, t₁], E)` for linear Volterra integral
  equations (`ζ(t) = x(t) - ∫ τ..t, (A(t, s) x(s) + a(s)) ds`) for arbitrary `τ ∈ [t₀, t₁]`.
* Existence and uniqueness in `C([t₀, t₁], E)` for finite-interval linear integral equations
  (half-line integral equations and linear piecewise-`C¹` ODEs are in `LinearHalfLineODE`).

## Main declarations

* `IsPiecewiseContinuousOn.of_continuousExtension_pieces`, `IsPiecewiseContinuousOn.clm_apply`.
* `IsContInTPiecewiseContInS`, `isContInTPiecewiseContInS_def`, `isContInTPiecewiseContInS_iff`,
  `isContInTPiecewiseContInS_comp_of_isClosed`, `isContInTPiecewiseContInS_comp`,
  `isContInTPiecewiseContInS_const_fst`, `IsContInTPiecewiseContInS.exists_norm_le`,
  `IsContInTPiecewiseContInS.uniform_equicontinuous_fst`,
  `IsContInTPiecewiseContInS.isPiecewiseContinuousOn_snd`,
  `IsContInTPiecewiseContInS.isPiecewiseContinuousOn_sSup_norm_fst`,
  `IsContInTPiecewiseContInS.continuousOn_volterraIntegral_ae`.
* `existsUnique_continuousOn_volterra`, `existsUnique_isPiecewiseContinuousOn_volterra`,
  `existsUnique_continuousOn_linearIntegral`.

## Source correspondence

* `II-Differentialgleichung.tex` (`DefinitionSTSTAbbildung`, lines 53–59):
  `IsContInTPiecewiseContInS`, `isContInTPiecewiseContInS_def`, `isContInTPiecewiseContInS_iff`.
* `II-Differentialgleichung.tex` (`LemmaDGL1`, lines 61–100):
  `IsContInTPiecewiseContInS.isPiecewiseContinuousOn_sSup_norm_fst`,
  `existsUnique_continuousOn_volterra`.
* `II-Differentialgleichung.tex` (`LemmaDGL2`, lines 102–123):
  `existsUnique_isPiecewiseContinuousOn_volterra`.
* `II-Differentialgleichung.tex` (`LemmaDGL3`, lines 125–133):
  `existsUnique_continuousOn_linearIntegral`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_07134

/-! ### Piecewise Continuity and Measurability Helpers -/

section Helpers

private lemma exists_mem_Ico_of_mem_Ico_sorted {a b : ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ i : Fin (N + 1), t ∈ Ico (s i.castSucc) (s i.succ) := by
  classical
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ ht.1⟩⟩
  set j := S.max' hS
  have hj : s j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hjlast : j ≠ Fin.last (N + 1) := fun h ↦ by rw [h, hslast] at hj; exact hj.not_gt ht.2
  refine ⟨j.castPred hjlast, by simpa only [Fin.castSucc_castPred] using hj, ?_⟩
  by_contra! hle
  have hlt : j < (j.castPred hjlast).succ := by
    simpa only [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hjlast)
  exact (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt

private lemma tendsto_nhdsLT_of_continuousWithinAt_Icc_lie {F : Type*} [TopologicalSpace F]
    {f : ℝ → F} {a b : ℝ} (hab : a < b) (hb : ContinuousWithinAt f (Icc a b) b) :
    Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  refine hb.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with u hua hub
  exact ⟨hua.le, hub.le⟩

/-- A function admitting strictly increasing breakpoints `a = s₀ < s₁ < ... < s_{N+1} = b` and
continuous extensions on each `[sᵢ, sᵢ₊₁]` agreeing with `f` on `[sᵢ, sᵢ₊₁)` (and at `b` on the
last piece) is piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.of_continuousExtension_pieces {F : Type*} [TopologicalSpace F]
    {f : ℝ → F} {a b : ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ} {g : Fin (N + 1) → ℝ → F}
    (hs_mono : StrictMono s) (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b)
    (hg_cont : ∀ i : Fin (N + 1), ContinuousOn (g i) (Icc (s i.castSucc) (s i.succ)))
    (hg_eq : ∀ i : Fin (N + 1), EqOn (g i) f (Ico (s i.castSucc) (s i.succ)))
    (hgb : g (Fin.last N) b = f b) :
    IsPiecewiseContinuousOn f a b := by
  classical
  let S : Finset ℝ := Finset.univ.image (fun j : Fin N ↦ s j.succ.castSucc)
  have hab : a < b := by rw [← hs0, ← hslast]; exact hs_mono Fin.last_pos
  refine ⟨S, fun x hx ↦ ?_, fun t ht ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [← hs0, ← hslast]
    exact ⟨hs_mono (Fin.pos_iff_ne_zero.mpr (Fin.castSucc_ne_zero_iff.mpr (Fin.succ_ne_zero j))),
      hs_mono (Fin.castSucc_lt_last j.succ)⟩
  · rcases ht.1.2.eq_or_lt with htb | htb
    · have hslast' : s (Fin.last N).succ = b := by simpa [Fin.succ_last] using hslast
      have hlt : s (Fin.last N).castSucc < b := hslast' ▸ hs_mono Fin.castSucc_lt_succ
      rw [htb]
      refine ((hg_cont (Fin.last N) b
          (by rw [hslast']; exact right_mem_Icc.mpr hlt.le)).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt),
              self_mem_nhdsWithin] with u hu h
            exact ⟨hu.le, h.2.trans_eq hslast'.symm⟩)).congr_of_eventuallyEq ?_ hgb.symm
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with u hu h
      rcases h.2.eq_or_lt with rfl | hub
      · exact hgb.symm
      · exact (hg_eq (Fin.last N) ⟨hu.le, hub.trans_eq hslast'.symm⟩).symm
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨ht.1.1, htb⟩
      rcases hi.1.eq_or_lt with hsi | hsi
      · have hi0 : i = 0 := by
          by_contra hne
          have hpos : 0 < i.1 := Fin.pos_of_ne_zero hne
          let j : Fin N := ⟨i.1 - 1, by omega⟩
          have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
          apply ht.2
          rw [← hsi, ← hj]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hsi0 : s i.castSucc = a := by rw [hi0, Fin.castSucc_zero, hs0]
        rw [← hsi, hsi0]
        have hs0_cast : s (0 : Fin (N + 1)).castSucc = a := hs0
        have hlt : a < s (0 : Fin (N + 1)).succ := hs0_cast ▸ hs_mono Fin.castSucc_lt_succ
        have hmem0 : a ∈ Icc (s (0 : Fin (N + 1)).castSucc) (s (0 : Fin (N + 1)).succ) := by
          rw [hs0_cast]; exact left_mem_Icc.mpr hlt.le
        refine ((hg_cont 0 a hmem0).mono_of_mem_nhdsWithin
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt),
                self_mem_nhdsWithin] with u hu h
              exact ⟨hs0_cast ▸ h.1, hu.le⟩)).congr_of_eventuallyEq ?_
          ((hg_eq 0 ⟨hs0_cast ▸ le_rfl, hs0_cast ▸ hlt⟩).symm)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with u hu h
        exact (hg_eq 0 ⟨hs0_cast ▸ h.1, hu⟩).symm
      · refine (((hg_cont i).continuousAt (Icc_mem_nhds hsi hi.2)).congr ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds hsi hi.2] with u hu
        exact hg_eq i (Ioo_subset_Ico_self hu)
  · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hr
    obtain ⟨j, rfl⟩ := hr
    have hltR : s j.succ.castSucc < s j.succ.succ := hs_mono Fin.castSucc_lt_succ
    have hR : ContinuousWithinAt f (Ici (s j.succ.castSucc)) (s j.succ.castSucc) := by
      refine ((hg_cont j.succ _ (left_mem_Icc.mpr hltR.le)).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hltR), self_mem_nhdsWithin]
              with u h1 h2; exact ⟨h2, h1.le⟩)).congr_of_eventuallyEq ?_
        ((hg_eq j.succ ⟨le_rfl, hltR⟩).symm)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hltR), self_mem_nhdsWithin] with u h1 h2
      exact (hg_eq j.succ ⟨h2, h1⟩).symm
    have heq_succ : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    have hltL : s j.castSucc.castSucc < s j.castSucc.succ := hs_mono Fin.castSucc_lt_succ
    have hL := tendsto_nhdsLT_of_continuousWithinAt_Icc_lie hltL
      (hg_cont j.castSucc _ (right_mem_Icc.mpr hltL.le))
    refine ⟨hR, g j.castSucc (s j.succ.castSucc), (heq_succ ▸ hL).congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (heq_succ ▸ hltL)), self_mem_nhdsWithin]
      with u h1 h2
    exact hg_eq j.castSucc ⟨h1.le, heq_succ ▸ h2⟩

/-- Pointwise application of a piecewise-continuous operator family to a piecewise-continuous
curve on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.clm_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {x : ℝ → E} {a b : ℝ}
    (hA : IsPiecewiseContinuousOn A a b) (hx : IsPiecewiseContinuousOn x a b) :
    IsPiecewiseContinuousOn (fun t ↦ A t (x t)) a b := by
  classical
  obtain ⟨S₁, hS₁, hc₁, hj₁⟩ := hA
  obtain ⟨S₂, hS₂, hc₂, hj₂⟩ := hx
  refine ⟨S₁ ∪ S₂, by simpa using union_subset hS₁ hS₂, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [Finset.coe_union, Set.mem_sdiff] at ht
    exact (hc₁ t ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩).clm_apply
      (hc₂ t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩)
  · have hsab : s ∈ Ioo a b := (union_subset hS₁ hS₂) (by simpa using hs)
    have hR₁ : ContinuousWithinAt A (Ici s) s := by
      by_cases hs₁ : s ∈ S₁
      · exact (hj₁ s hs₁).1
      · refine (hc₁ s ⟨Ioo_subset_Icc_self hsab, hs₁⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsab.2), self_mem_nhdsWithin] with u h1 h2
        exact ⟨hsab.1.le.trans h2, h1.le⟩
    have hR₂ : ContinuousWithinAt x (Ici s) s := by
      by_cases hs₂ : s ∈ S₂
      · exact (hj₂ s hs₂).1
      · refine (hc₂ s ⟨Ioo_subset_Icc_self hsab, hs₂⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsab.2), self_mem_nhdsWithin] with u h1 h2
        exact ⟨hsab.1.le.trans h2, h1.le⟩
    obtain ⟨l₁, hl₁⟩ : ∃ l : E →L[ℝ] F, Tendsto A (𝓝[<] s) (𝓝 l) := by
      by_cases hs₁ : s ∈ S₁
      · exact (hj₁ s hs₁).2
      · exact ⟨A s, tendsto_nhdsLT_of_continuousWithinAt_Icc_lie hsab.1
          ((hc₁ s ⟨Ioo_subset_Icc_self hsab, hs₁⟩).mono (Icc_subset_Icc_right hsab.2.le))⟩
    obtain ⟨l₂, hl₂⟩ : ∃ l : E, Tendsto x (𝓝[<] s) (𝓝 l) := by
      by_cases hs₂ : s ∈ S₂
      · exact (hj₂ s hs₂).2
      · exact ⟨x s, tendsto_nhdsLT_of_continuousWithinAt_Icc_lie hsab.1
          ((hc₂ s ⟨Ioo_subset_Icc_self hsab, hs₂⟩).mono (Icc_subset_Icc_right hsab.2.le))⟩
    exact ⟨hR₁.clm_apply hR₂, l₁ l₂,
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (l₁, l₂)).comp
        (hl₁.prodMk_nhds hl₂)⟩

end Helpers

/-! ### Kernels Continuous in `t` and Piecewise Continuous in `s` -/

section ContInTPiecewiseContInS

/-- A function `A : ℝ → ℝ → F` is **continuous in `t` and piecewise continuous in `s`** on
`Θ = [t₀, t₁] × [t₀, t₁]` if there exist breakpoints `t₀ = s₀ < s₁ < ... < s_{N+1} = t₁` and
continuous extensions `A_ext i` on `Θᵢ = [t₀, t₁] × [sᵢ, sᵢ₊₁]` agreeing with `A` on
`Zᵢ = [t₀, t₁] × [sᵢ, sᵢ₊₁)` (`i < N`) and `Z_N = Θ_N = [t₀, t₁] × [s_N, t₁]`. -/
@[expose]
def IsContInTPiecewiseContInS {F : Type*} [TopologicalSpace F]
    (A : ℝ → ℝ → F) (t₀ t₁ : ℝ) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A_ext : Fin (N + 1) → ℝ × ℝ → F),
    StrictMono s ∧ s 0 = t₀ ∧ s (Fin.last (N + 1)) = t₁ ∧
    (∀ i : Fin (N + 1),
      ContinuousOn (A_ext i) (Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ))) ∧
    (∀ i : Fin (N + 1),
      EqOn (A_ext i) (fun p : ℝ × ℝ ↦ A p.1 p.2)
        (Icc t₀ t₁ ×ˢ Ico (s i.castSucc) (s i.succ))) ∧
    (∀ t ∈ Icc t₀ t₁, A_ext (Fin.last N) (t, t₁) = A t t₁)

/-- Definitional unfolding of `IsContInTPiecewiseContInS`. -/
lemma isContInTPiecewiseContInS_def {F : Type*} [TopologicalSpace F]
    (A : ℝ → ℝ → F) (t₀ t₁ : ℝ) :
    IsContInTPiecewiseContInS A t₀ t₁ =
      (∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A_ext : Fin (N + 1) → ℝ × ℝ → F),
        StrictMono s ∧ s 0 = t₀ ∧ s (Fin.last (N + 1)) = t₁ ∧
        (∀ i : Fin (N + 1),
          ContinuousOn (A_ext i) (Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ))) ∧
        (∀ i : Fin (N + 1),
          EqOn (A_ext i) (fun p : ℝ × ℝ ↦ A p.1 p.2)
            (Icc t₀ t₁ ×ˢ Ico (s i.castSucc) (s i.succ))) ∧
        (∀ t ∈ Icc t₀ t₁, A_ext (Fin.last N) (t, t₁) = A t t₁)) :=
  rfl

/-- Equivalence characterization of `IsContInTPiecewiseContInS`. -/
@[simp, grind =]
lemma isContInTPiecewiseContInS_iff {F : Type*} [TopologicalSpace F]
    (A : ℝ → ℝ → F) (t₀ t₁ : ℝ) :
    IsContInTPiecewiseContInS A t₀ t₁ ↔
      ∃ (N : ℕ) (s : Fin (N + 2) → ℝ) (A_ext : Fin (N + 1) → ℝ × ℝ → F),
        StrictMono s ∧ s 0 = t₀ ∧ s (Fin.last (N + 1)) = t₁ ∧
        (∀ i : Fin (N + 1),
          ContinuousOn (A_ext i) (Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ))) ∧
        (∀ i : Fin (N + 1),
          EqOn (A_ext i) (fun p : ℝ × ℝ ↦ A p.1 p.2)
            (Icc t₀ t₁ ×ˢ Ico (s i.castSucc) (s i.succ))) ∧
        (∀ t ∈ Icc t₀ t₁, A_ext (Fin.last N) (t, t₁) = A t t₁) :=
  Iff.rfl

/-- `IsContInTPiecewiseContInS A t₀ t₁` implies `t₀ < t₁`. -/
theorem IsContInTPiecewiseContInS.lt {F : Type*} [TopologicalSpace F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁) : t₀ < t₁ := by
  obtain ⟨N, s, _, hs_mono, hs0, hslast, _⟩ := hA
  rw [← hs0, ← hslast]
  exact hs_mono Fin.last_pos

/-- `IsContInTPiecewiseContInS` depends only on values on `[t₀, t₁] × [t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.congr {F : Type*} [TopologicalSpace F]
    {A B : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁)
    (heq : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, B t s = A t s) :
    IsContInTPiecewiseContInS B t₀ t₁ := by
  have hlt := hA.lt.le
  obtain ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, hZ, hlast⟩ := hA
  refine ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, fun i p hp ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : Ico (s i.castSucc) (s i.succ) ⊆ Icc t₀ t₁ := fun u hu ↦
      ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hu.1),
        hu.2.le.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
    dsimp only; rw [hZ i hp]; dsimp only; exact (heq p.1 hp.1 p.2 (hsub hp.2)).symm
  · rw [hlast t ht, heq t ht t₁ (right_mem_Icc.mpr hlt)]

/-- Any function continuous on `[t₀, t₁] × [t₀, t₁]` (`t₀ < t₁`) belongs to
`IsContInTPiecewiseContInS`. -/
theorem isContInTPiecewiseContInS_of_continuousOn {F : Type*} [TopologicalSpace F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2) (Icc t₀ t₁ ×ˢ Icc t₀ t₁)) :
    IsContInTPiecewiseContInS A t₀ t₁ := by
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then t₀ else t₁
  have hs_mono : StrictMono s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [s]
  refine ⟨0, s, fun _ p ↦ A p.1 p.2, hs_mono, rfl, rfl, fun i ↦ ?_, fun _ _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩
  fin_cases i
  simpa [s] using hA

/-- A piecewise-continuous function `A : ℝ → F` on `[t₀, t₁]` (`t₀ < t₁`) yields a kernel
`fun _ s ↦ A s` in `IsContInTPiecewiseContInS`. -/
theorem isContInTPiecewiseContInS_const_fst {F : Type*} [TopologicalSpace F]
    {A : ℝ → F} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn A t₀ t₁) :
    IsContInTPiecewiseContInS (fun _ s ↦ A s) t₀ t₁ := by
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hA.exists_continuousExtension_pieces ht
  refine ⟨N, s, fun i p ↦ g i p.2, hs_mono, hs0, hslast,
    fun i ↦ (hg_cont i).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2),
    fun i _ hp ↦ hg_eq i hp.2, fun _ _ ↦ hgb⟩

/-- Composite kernel `A(t, s) = F t s (u s)` formed from a continuous map `F` on a closed domain
`R ⊆ (ℝ × ℝ) × X` and a piecewise-continuous control `u` on `[t₀, t₁]` (`t₀ < t₁`) lies in
`IsContInTPiecewiseContInS`. -/
theorem isContInTPiecewiseContInS_comp_of_isClosed {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {R : Set ((ℝ × ℝ) × X)} (hR : IsClosed R) {F_map : ℝ → ℝ → X → F}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ F_map q.1.1 q.1.2 q.2) R)
    {u : ℝ → X} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hu : IsPiecewiseContinuousOn u t₀ t₁)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ((t, s), u s) ∈ R) :
    IsContInTPiecewiseContInS (fun t s ↦ F_map t s (u s)) t₀ t₁ := by
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hu.exists_continuousExtension_pieces ht
  refine ⟨N, s, fun i p ↦ F_map p.1 p.2 (g i p.2), hs_mono, hs0, hslast,
    fun i ↦ hF.comp ((continuous_fst.prodMk continuous_snd).continuousOn.prodMk
      ((hg_cont i).comp continuous_snd.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) ↦ hp.2))
      fun (p : ℝ × ℝ) hp ↦ ?_,
    fun i p hp ↦ by dsimp only; rw [hg_eq i hp.2], fun t _ ↦ by dsimp only; rw [hgb]⟩
  have hsub : Icc (s i.castSucc) (s i.succ) ⊆ Icc t₀ t₁ := fun r hr ↦
    ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  dsimp only
  rcases hp.2.2.eq_or_lt with hr | hr
  · have hlt : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
    have hlim : Tendsto (fun r : ℝ ↦ ((p.1, r), g i r)) (𝓝[<] s i.succ)
        (𝓝 ((p.1, s i.succ), g i (s i.succ))) :=
      ((tendsto_const_nhds (x := p.1)).prodMk_nhds
        (tendsto_id.mono_right nhdsWithin_le_nhds)).prodMk_nhds
        (tendsto_nhdsLT_of_continuousWithinAt_Icc_lie hlt
          (hg_cont i _ (right_mem_Icc.mpr hlt.le)))
    have hmem_ev : ∀ᶠ r in 𝓝[<] s i.succ, ((p.1, r), g i r) ∈ R := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with r hr1 hr2
      have hIco : r ∈ Ico (s i.castSucc) (s i.succ) := ⟨hr1.le, hr2⟩
      rw [hg_eq i hIco]
      exact hmem p.1 hp.1 r (hsub (Ico_subset_Icc_self hIco))
    have hne : (𝓝[<] s i.succ).NeBot := nhdsLT_neBot_of_exists_lt ⟨s i.castSucc, hlt⟩
    change ((p.1, p.2), g i p.2) ∈ R
    rw [hr]; exact hR.mem_of_tendsto hlim hmem_ev
  · change ((p.1, p.2), g i p.2) ∈ R
    rw [hg_eq i ⟨hp.2.1, hr⟩]
    exact hmem p.1 hp.1 p.2 (hsub hp.2)

/-- Composite kernel `A(t, s) = F t s (u s)` with `F` continuous on `[t₀, t₁] × [t₀, t₁] × univ`
and `u` piecewise continuous on `[t₀, t₁]` (`t₀ < t₁`) lies in `IsContInTPiecewiseContInS`. -/
theorem isContInTPiecewiseContInS_comp {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    {F_map : ℝ → ℝ → X → F} {t₀ t₁ : ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × X ↦ F_map q.1.1 q.1.2 q.2)
      ((Icc t₀ t₁ ×ˢ Icc t₀ t₁) ×ˢ univ))
    {u : ℝ → X} (ht : t₀ < t₁) (hu : IsPiecewiseContinuousOn u t₀ t₁) :
    IsContInTPiecewiseContInS (fun t s ↦ F_map t s (u s)) t₀ t₁ :=
  isContInTPiecewiseContInS_comp_of_isClosed ((isClosed_Icc.prod isClosed_Icc).prod isClosed_univ)
    hF ht hu fun _ ht' _ hs' ↦ ⟨⟨ht', hs'⟩, trivial⟩

/-- Every kernel in `IsContInTPiecewiseContInS A t₀ t₁` is uniformly norm-bounded on
`[t₀, t₁] × [t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.exists_norm_le {F : Type*} [SeminormedAddCommGroup F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖A t s‖ ≤ M := by
  obtain ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, hZ, hlast⟩ := hA
  have hbdd : ∀ i : Fin (N + 1), ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ), ‖A_ext i p‖ ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hcont i))).bddAbove
    exact ⟨max 0 M, le_max_left _ _, fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩
  choose M hM0 hM using hbdd
  refine ⟨Finset.univ.sup' Finset.univ_nonempty M,
    le_trans (hM0 0) (Finset.le_sup' M (Finset.mem_univ 0)), fun t ht r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with hrt₁ | hrt₁
  · have hslast' : s (Fin.last N).succ = t₁ := by simpa [Fin.succ_last] using hslast
    have hlt_last : s (Fin.last N).castSucc ≤ t₁ := hslast' ▸ (hs_mono Fin.castSucc_lt_succ).le
    rw [hrt₁, ← hlast t ht]
    refine (hM (Fin.last N) (t, t₁) ⟨ht, by rw [hslast']; exact right_mem_Icc.mpr hlt_last⟩).trans
      (Finset.le_sup' M (Finset.mem_univ _))
  · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨hr.1, hrt₁⟩
    change ‖(fun p : ℝ × ℝ ↦ A p.1 p.2) (t, r)‖ ≤ _
    rw [← hZ i (x := (t, r)) ⟨ht, hi⟩]
    exact (hM i (t, r) ⟨ht, Ico_subset_Icc_self hi⟩).trans (Finset.le_sup' M (Finset.mem_univ i))

/-- A kernel in `IsContInTPiecewiseContInS A t₀ t₁` is equicontinuous in `t` uniformly in
`s ∈ [t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.uniform_equicontinuous_fst {F : Type*} [PseudoMetricSpace F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, |t' - t| < δ →
      ∀ s ∈ Icc t₀ t₁, dist (A t' s) (A t s) < ε := by
  obtain ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, hZ, hlast⟩ := hA
  intro ε hε
  have hunif : ∀ i : Fin (N + 1), ∃ δ > 0,
      ∀ p ∈ Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ),
      ∀ q ∈ Icc t₀ t₁ ×ˢ Icc (s i.castSucc) (s i.succ),
      dist p q < δ → dist (A_ext i p) (A_ext i q) < ε := fun i ↦
    Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hcont i)) ε hε
  choose δ hδ0 hδ using hunif
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ0 i,
    fun t ht t' ht' hdist r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with hrt₁ | hrt₁
  · have hslast' : s (Fin.last N).succ = t₁ := by simpa [Fin.succ_last] using hslast
    have hlt_last : s (Fin.last N).castSucc ≤ t₁ := hslast' ▸ (hs_mono Fin.castSucc_lt_succ).le
    have hdist_last : dist (t', t₁) (t, t₁) < Finset.univ.inf' Finset.univ_nonempty δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist
    rw [hrt₁, ← hlast t' ht', ← hlast t ht]
    refine hδ (Fin.last N) (t', t₁) ⟨ht', by rw [hslast']; exact right_mem_Icc.mpr hlt_last⟩
      (t, t₁) ⟨ht, by rw [hslast']; exact right_mem_Icc.mpr hlt_last⟩
      (hdist_last.trans_le (Finset.inf'_le δ (Finset.mem_univ (Fin.last N))))
  · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨hr.1, hrt₁⟩
    have hdist_prod : dist (t', r) (t, r) < Finset.univ.inf' Finset.univ_nonempty δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist
    change dist ((fun p : ℝ × ℝ ↦ A p.1 p.2) (t', r)) ((fun p : ℝ × ℝ ↦ A p.1 p.2) (t, r)) < ε
    rw [← hZ i (x := (t', r)) ⟨ht', hi⟩, ← hZ i (x := (t, r)) ⟨ht, hi⟩]
    exact hδ i (t', r) ⟨ht', Ico_subset_Icc_self hi⟩ (t, r) ⟨ht, Ico_subset_Icc_self hi⟩
      (hdist_prod.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))

/-- For fixed `s ∈ [t₀, t₁]`, `t ↦ A t s` is continuous on `[t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.continuousOn_fst {F : Type*} [TopologicalSpace F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁)
    {r : ℝ} (hr : r ∈ Icc t₀ t₁) : ContinuousOn (fun t ↦ A t r) (Icc t₀ t₁) := by
  obtain ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, hZ, hlast⟩ := hA
  rcases hr.2.eq_or_lt with hrt₁ | hrt₁
  · have hslast' : s (Fin.last N).succ = t₁ := by simpa [Fin.succ_last] using hslast
    have hlt_last : s (Fin.last N).castSucc ≤ t₁ := hslast' ▸ (hs_mono Fin.castSucc_lt_succ).le
    have hcomp : ContinuousOn (fun t ↦ A_ext (Fin.last N) (t, t₁)) (Icc t₀ t₁) :=
      (hcont (Fin.last N)).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, by rw [hslast']; exact right_mem_Icc.mpr hlt_last⟩
    exact hcomp.congr fun t ht ↦ hrt₁ ▸ (hlast t ht).symm
  · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨hr.1, hrt₁⟩
    have hcomp : ContinuousOn (fun t ↦ A_ext i (t, r)) (Icc t₀ t₁) :=
      (hcont i).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Ico_subset_Icc_self hi⟩
    exact hcomp.congr fun t ht ↦ (hZ i (x := (t, r)) ⟨ht, hi⟩).symm

/-- For fixed `t ∈ [t₀, t₁]`, `s ↦ A t s` is piecewise continuous on `[t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.isPiecewiseContinuousOn_snd {F : Type*} [TopologicalSpace F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) : IsPiecewiseContinuousOn (A t) t₀ t₁ := by
  obtain ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, hZ, hlast⟩ := hA
  exact IsPiecewiseContinuousOn.of_continuousExtension_pieces hs_mono hs0 hslast
    (fun i ↦ (hcont i).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hu ↦ ⟨ht, hu⟩)
    (fun i _ hu ↦ hZ i ⟨ht, hu⟩) (hlast t ht)

/-- For fixed `s ∈ [t₀, t₁]`, `{‖A t s‖ | t ∈ [t₀, t₁]}` is bounded above. -/
theorem IsContInTPiecewiseContInS.bddAbove_norm_image_fst {F : Type*} [SeminormedAddCommGroup F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁)
    {r : ℝ} (hr : r ∈ Icc t₀ t₁) :
    BddAbove ((fun t ↦ ‖A t r‖) '' Icc t₀ t₁) :=
  (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hA.continuousOn_fst hr))).bddAbove

/-- For `t, s ∈ [t₀, t₁]`, `‖A t s‖ ≤ sup_{u ∈ [t₀, t₁]} ‖A u s‖`. -/
theorem IsContInTPiecewiseContInS.norm_le_sSup_fst {F : Type*} [SeminormedAddCommGroup F]
    {A : ℝ → ℝ → F} {t₀ t₁ : ℝ} (hA : IsContInTPiecewiseContInS A t₀ t₁)
    {t r : ℝ} (ht : t ∈ Icc t₀ t₁) (hr : r ∈ Icc t₀ t₁) :
    ‖A t r‖ ≤ sSup ((fun u ↦ ‖A u r‖) '' Icc t₀ t₁) :=
  le_csSup (hA.bddAbove_norm_image_fst hr) ⟨t, ht, rfl⟩

/-- The envelope `c(s) = max_{t ∈ [t₀, t₁]} ‖A(t, s)‖` is piecewise continuous on `[t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.isPiecewiseContinuousOn_sSup_norm_fst {F : Type*}
    [SeminormedAddCommGroup F] {A : ℝ → ℝ → F} {t₀ t₁ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) :
    IsPiecewiseContinuousOn (fun r ↦ sSup ((fun t ↦ ‖A t r‖) '' Icc t₀ t₁)) t₀ t₁ := by
  have hlt := hA.lt.le
  obtain ⟨N, s, A_ext, hs_mono, hs0, hslast, hcont, hZ, hlast⟩ := hA
  let g : Fin (N + 1) → ℝ → ℝ := fun i r ↦
    sSup ((fun t ↦ ‖A_ext i (t, r)‖) '' Icc t₀ t₁)
  refine IsPiecewiseContinuousOn.of_continuousExtension_pieces (g := g) hs_mono hs0 hslast
    (fun i ↦ ?_) (fun i r hr ↦ ?_) ?_
  · rw [Metric.continuousOn_iff]
    intro r₀ hr₀ ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_norm.comp_continuousOn (hcont i))) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hbdd : ∀ u ∈ Icc (s i.castSucc) (s i.succ),
        BddAbove ((fun t ↦ ‖A_ext i (t, u)‖) '' Icc t₀ t₁) := fun u hu ↦
      (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn
        ((hcont i).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ ht ↦ ⟨ht, hu⟩))).bddAbove
    have hstep : ∀ u v : ℝ, u ∈ Icc (s i.castSucc) (s i.succ) →
        v ∈ Icc (s i.castSucc) (s i.succ) → dist u v < δ → g i u ≤ g i v + ε / 2 :=
      fun u v hu hv huv ↦ csSup_le ⟨_, ⟨t₀, left_mem_Icc.mpr hlt, rfl⟩⟩ fun _ ⟨t, ht, hteq⟩ ↦ by
        have h1 : dist ‖A_ext i (t, u)‖ ‖A_ext i (t, v)‖ < ε / 2 :=
          hδ_bound (t, u) ⟨ht, hu⟩ (t, v) ⟨ht, hv⟩ (by simpa [Prod.dist_eq] using huv)
        have h2 : ‖A_ext i (t, v)‖ ≤ g i v := le_csSup (hbdd v hv) ⟨t, ht, rfl⟩
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2, hteq]
    have h1 := hstep r r₀ hr hr₀ hdist
    have h2 := hstep r₀ r hr₀ hr (by rwa [dist_comm])
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · dsimp only [g]; congr 1; ext _
    exact exists_congr fun t ↦ and_congr_right fun ht ↦ by
      dsimp only; rw [hZ i (x := (t, r)) ⟨ht, hr⟩]
  · dsimp only [g]; congr 1; ext _
    exact exists_congr fun t ↦ and_congr_right fun ht ↦ by dsimp only; rw [hlast t ht]

/-- For `t ∈ [t₀, t₁]` and bounded `AEStronglyMeasurable` `x` on `[t₀, t₁]`, `s ↦ A t s (x s)`
is interval-integrable on `t₀..t₁`. -/
theorem IsContInTPiecewiseContInS.intervalIntegrable_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ → ℝ → E →L[ℝ] E} {t₀ t₁ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) {t : ℝ} (ht : t ∈ Icc t₀ t₁) {x : ℝ → E}
    (hx_meas : AEStronglyMeasurable x (volume.restrict (Icc t₀ t₁)))
    (hx_bdd : ∃ C : ℝ, ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), ‖x s‖ ≤ C) :
    IntervalIntegrable (fun s ↦ A t s (x s)) volume t₀ t₁ := by
  obtain ⟨M, hM0, hM⟩ := hA.exists_norm_le
  obtain ⟨C, hC⟩ := hx_bdd
  have hmeas_Icc : AEStronglyMeasurable (fun s ↦ A t s (x s)) (volume.restrict (Icc t₀ t₁)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      ((hA.isPiecewiseContinuousOn_snd ht).aestronglyMeasurable.prodMk hx_meas)
  have hmeas_Ioc : AEStronglyMeasurable (fun s ↦ A t s (x s)) (volume.restrict (Ioc t₀ t₁)) :=
    hmeas_Icc.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioc t₀ t₁)), ‖A t s (x s)‖ ≤ M * C := by
    have hsub := ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hC
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with s hs hxs
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hM t ht s (Ioc_subset_Icc_self hs)) hxs (norm_nonneg _) hM0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA.lt.le]
  exact Integrable.of_bound hmeas_Ioc (M * C) hbound

/-- For bounded `AEStronglyMeasurable` `x` on `[t₀, t₁]`, `IsPiecewiseContinuousOn a t₀ t₁`, and
`τ ∈ [t₀, t₁]`, the Volterra integral `t ↦ ∫ s in τ..t, (A t s (x s) + a s)` is continuous on
`[t₀, t₁]`. -/
theorem IsContInTPiecewiseContInS.continuousOn_volterraIntegral_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → ℝ → E →L[ℝ] E} {a x : ℝ → E} {t₀ t₁ τ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) (ha : IsPiecewiseContinuousOn a t₀ t₁)
    (hτ : τ ∈ Icc t₀ t₁) (hx_meas : AEStronglyMeasurable x (volume.restrict (Icc t₀ t₁)))
    (hx_bdd : ∃ C : ℝ, ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), ‖x s‖ ≤ C) :
    ContinuousOn (fun t ↦ ∫ s in τ..t, (A t s (x s) + a s)) (Icc t₀ t₁) := by
  obtain ⟨M, hM0, hM⟩ := hA.exists_norm_le
  obtain ⟨C, hC⟩ := hx_bdd
  have hCa : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), ‖x s‖ ≤ max C 1 :=
    hC.mono fun _ h ↦ h.trans (le_max_left _ _)
  let K : ℝ := max C 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hint_a : IntervalIntegrable a volume t₀ t₁ := ha.intervalIntegrable hA.lt.le
  have hcont_a : ContinuousOn (fun t ↦ ∫ s in τ..t, a s) (Icc t₀ t₁) := by
    rw [← uIcc_of_le hA.lt.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint_a (uIcc_of_le hA.lt.le ▸ hτ)
  have hcont_A : ContinuousOn (fun t ↦ ∫ s in τ..t, A t s (x s)) (Icc t₀ t₁) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    have hlen : 0 < t₁ - t₀ := sub_pos.mpr hA.lt
    let ε₁ : ℝ := ε / (2 * K * (t₁ - t₀))
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hA.uniform_equicontinuous_fst ε₁ (by positivity)
    let δ₂ : ℝ := ε / (2 * (M * K + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun t' ht' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have hint_t := hA.intervalIntegrable_apply ht hx_meas ⟨K, hCa⟩
    have hint_t' := hA.intervalIntegrable_apply ht' hx_meas ⟨K, hCa⟩
    have hsub_t't : (∫ s in τ..t', A t' s (x s)) - ∫ s in τ..t, A t s (x s) =
        (∫ s in τ..t', (A t' s (x s) - A t s (x s))) + ∫ s in t..t', A t s (x s) := by
      have h1 := hint_t'.mono_set (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
        (uIcc_of_le hA.lt.le ▸ ht'))
      have h2 := hint_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
        (uIcc_of_le hA.lt.le ▸ ht'))
      have h3 := hint_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
        (uIcc_of_le hA.lt.le ▸ ht))
      have h4 := hint_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ ht)
        (uIcc_of_le hA.lt.le ▸ ht'))
      have h34 := intervalIntegral.integral_add_adjacent_intervals h3 h4
      rw [intervalIntegral.integral_sub h1 h2, eq_sub_of_add_eq' h34, sub_add_sub_cancel]
    have hC_ae : ∀ᵐ s ∂volume, s ∈ Icc t₀ t₁ → ‖x s‖ ≤ K :=
      (ae_restrict_iff' measurableSet_Icc).mp hCa
    have hbound1 : ‖∫ s in τ..t', (A t' s (x s) - A t s (x s))‖ ≤ ε₁ * K * |t' - τ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [hC_ae] with s hs_ae hs_mem
      have hs_Icc : s ∈ Icc t₀ t₁ :=
        (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
          (uIcc_of_le hA.lt.le ▸ ht')) (uIoc_subset_uIcc hs_mem)
      have hdiff_op : ‖A t' s - A t s‖ < ε₁ := by
        rw [← dist_eq_norm]
        exact hδ₁_bound t ht t' ht' (hdist.trans_le (min_le_left _ _)) s hs_Icc
      rw [← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hdiff_op.le (hs_ae hs_Icc) (norm_nonneg _) (by positivity))
    have hlen_le : |t' - τ| ≤ t₁ - t₀ :=
      abs_sub_le_iff.mpr ⟨by linarith [ht'.2, hτ.1], by linarith [hτ.2, ht'.1]⟩
    have hterm1 : ‖∫ s in τ..t', (A t' s (x s) - A t s (x s))‖ ≤ ε / 2 :=
      hbound1.trans (calc ε₁ * K * |t' - τ| ≤ ε₁ * K * (t₁ - t₀) :=
          mul_le_mul_of_nonneg_left hlen_le (by positivity)
        _ = ε / 2 := by dsimp [ε₁]; field_simp [hK.ne', hlen.ne'])
    have hbound2 : ‖∫ s in t..t', A t s (x s)‖ ≤ (M * K) * |t' - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [hC_ae] with s hs_ae hs_mem
      have hs_Icc : s ∈ Icc t₀ t₁ :=
        (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ ht)
          (uIcc_of_le hA.lt.le ▸ ht')) (uIoc_subset_uIcc hs_mem)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hM t ht s hs_Icc) (hs_ae hs_Icc) (norm_nonneg _) hM0)
    have hterm2 : ‖∫ s in t..t', A t s (x s)‖ < ε / 2 := by
      refine hbound2.trans_lt ?_
      have h1 : |t' - t| < δ₂ := hdist.trans_le (min_le_right _ _)
      calc (M * K) * |t' - t| ≤ (M * K + 1) * |t' - t| :=
            mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _)
        _ < (M * K + 1) * δ₂ := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ε / 2 := by dsimp [δ₂]; field_simp [(by positivity : 0 < M * K + 1)]
    rw [dist_eq_norm, hsub_t't]
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine (hcont_A.add hcont_a).congr fun t ht ↦ ?_
  have hint_t := (hA.intervalIntegrable_apply ht hx_meas ⟨K, hCa⟩).mono_set
    (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
  have hint_at := hint_a.mono_set
    (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
  exact intervalIntegral.integral_add hint_t hint_at

/-- Pointwise-bounded variant of `continuousOn_volterraIntegral_ae`. -/
theorem IsContInTPiecewiseContInS.continuousOn_volterraIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → ℝ → E →L[ℝ] E} {a x : ℝ → E} {t₀ t₁ τ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) (ha : IsPiecewiseContinuousOn a t₀ t₁)
    (hτ : τ ∈ Icc t₀ t₁) (hx_meas : AEStronglyMeasurable x (volume.restrict (Icc t₀ t₁)))
    (hx_bdd : ∃ C : ℝ, ∀ s ∈ Icc t₀ t₁, ‖x s‖ ≤ C) :
    ContinuousOn (fun t ↦ ∫ s in τ..t, (A t s (x s) + a s)) (Icc t₀ t₁) :=
  hA.continuousOn_volterraIntegral_ae ha hτ hx_meas
    ⟨hx_bdd.choose, (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun s hs ↦ hx_bdd.choose_spec s hs)⟩

/-- Piecewise-continuous variant of `continuousOn_volterraIntegral_ae`. -/
theorem IsContInTPiecewiseContInS.continuousOn_volterraIntegral_of_isPiecewiseContinuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → ℝ → E →L[ℝ] E} {a x : ℝ → E} {t₀ t₁ τ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) (ha : IsPiecewiseContinuousOn a t₀ t₁)
    (hτ : τ ∈ Icc t₀ t₁) (hx : IsPiecewiseContinuousOn x t₀ t₁) :
    ContinuousOn (fun t ↦ ∫ s in τ..t, (A t s (x s) + a s)) (Icc t₀ t₁) :=
  let ⟨C, hC⟩ := hx.bddAbove_norm
  hA.continuousOn_volterraIntegral ha hτ hx.aestronglyMeasurable ⟨C, fun s hs ↦ hC ⟨s, hs, rfl⟩⟩

end ContInTPiecewiseContInS

/-! ### Finite-Interval Linear Volterra Equations (`LemmaDGL1` and `LemmaDGL2`) -/

section FiniteVolterra

private noncomputable def volterraKernelOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → ℝ → E →L[ℝ] E) (τ : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  ∫ s in τ..t, A t s (u s)

private lemma intervalIntegral_pow_sub_eq (m : ℕ) (τ a b : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∫ s in a..b, (σ * (s - τ)) ^ m =
      σ * ((σ * (b - τ)) ^ (m + 1) - (σ * (a - τ)) ^ (m + 1)) / ((m : ℝ) + 1) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x ↦ σ * (σ * (x - τ)) ^ (m + 1) / ((m : ℝ) + 1))
        ((σ * (s - τ)) ^ m) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ σ * (x - τ)) (σ * 1) s :=
      ((hasDerivAt_id s).sub_const τ).const_mul σ
    have h2 := ((h1.pow (m + 1)).const_mul σ).div_const ((m : ℝ) + 1)
    convert h2 using 1
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    rcases hσ with rfl | rfl
    · push_cast; field_simp [hm]
    · push_cast; field_simp [hm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.mul (continuous_id.sub continuous_const)).pow m).intervalIntegrable a b)]
  ring

private lemma norm_iterate_volterraKernelOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → ℝ → E →L[ℝ] E} {t₀ t₁ τ M D : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) (hτ : τ ∈ Icc t₀ t₁)
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖A t s‖ ≤ M)
    (hD : 0 ≤ D) {u : ℝ → E}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t₀ t₁)))
    (hu_bdd : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), ‖u s‖ ≤ D) :
    ∀ m ≥ 1,
      ContinuousOn ((volterraKernelOp A τ)^[m] u) (Icc t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁,
        ‖(volterraKernelOp A τ)^[m] u t‖ ≤ (M * |t - τ|) ^ m / (m.factorial : ℝ) * D := by
  have hzero : IsPiecewiseContinuousOn (0 : ℝ → E) t₀ t₁ :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change ContinuousOn (fun t ↦ ∫ s in τ..t, A t s (u s)) (Icc t₀ t₁)
      convert hA.continuousOn_volterraIntegral_ae hzero hτ hu_meas ⟨D, hu_bdd⟩ using 2 with t s
      simp
    · have hC_ae : ∀ᵐ s ∂volume, s ∈ Icc t₀ t₁ → ‖u s‖ ≤ D :=
        (ae_restrict_iff' measurableSet_Icc).mp hu_bdd
      have hbound : ‖∫ s in τ..t, A t s (u s)‖ ≤ (M * D) * |t - τ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        filter_upwards [hC_ae] with s hs_ae hs_mem
        have hs_Icc : s ∈ Icc t₀ t₁ :=
          (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
            (uIcc_of_le hA.lt.le ▸ ht)) (uIoc_subset_uIcc hs_mem)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hM t ht s hs_Icc) (hs_ae hs_Icc) (norm_nonneg _) hM0)
      simpa [volterraKernelOp, pow_one, Nat.factorial_one, div_one, mul_assoc, mul_left_comm,
        mul_comm] using hbound
  | succ k hk ih =>
    have hc_iter : ContinuousOn ((volterraKernelOp A τ)^[k + 1] u) (Icc t₀ t₁) := by
      have ih_bdd : ∃ C : ℝ, ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)),
          ‖(volterraKernelOp A τ)^[k] u s‖ ≤ C := by
        refine ⟨(M * (t₁ - t₀)) ^ k / (k.factorial : ℝ) * D,
          (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ ?_)⟩
        refine (ih.2 s hs).trans ?_
        have hlen : |s - τ| ≤ t₁ - t₀ :=
          abs_sub_le_iff.mpr ⟨by linarith [hs.2, hτ.1], by linarith [hτ.2, hs.1]⟩
        gcongr
      have hmeas_k : AEStronglyMeasurable ((volterraKernelOp A τ)^[k] u)
          (volume.restrict (Icc t₀ t₁)) :=
        (isPiecewiseContinuousOn_of_continuousOn ih.1).aestronglyMeasurable
      rw [Function.iterate_succ_apply']
      change ContinuousOn (fun t ↦ ∫ s in τ..t, A t s (((volterraKernelOp A τ)^[k] u) s))
        (Icc t₀ t₁)
      convert hA.continuousOn_volterraIntegral_ae hzero hτ hmeas_k ih_bdd using 2 with t s
      simp
    refine ⟨hc_iter, fun t ht ↦ ?_⟩
    rw [Function.iterate_succ_apply', volterraKernelOp]
    have hstep_signed : ∀ (a b σ : ℝ), a ≤ b → (σ = 1 ∨ σ = -1) →
        a ∈ Icc t₀ t₁ → b ∈ Icc t₀ t₁ → (∀ s ∈ Ioc a b, |s - τ| = σ * (s - τ)) →
        (if σ = 1 then a = τ ∧ σ * (b - τ) = |b - τ|
          else b = τ ∧ σ * (a - τ) = |a - τ|) →
        ‖∫ s in a..b, A t s (((volterraKernelOp A τ)^[k] u) s)‖ ≤
          (M * (if σ = 1 then |b - τ| else |a - τ|)) ^ (k + 1) /
            ((k + 1).factorial : ℝ) * D := by
      intro a b σ hab hσ haI hbI hsig hba_end
      have hint_rhs : IntervalIntegrable
          (fun s ↦ (M ^ (k + 1) / (k.factorial : ℝ) * D) * (σ * (s - τ)) ^ k) volume a b :=
        (continuous_const.mul ((continuous_const.mul
          (continuous_id.sub continuous_const)).pow k)).intervalIntegrable a b
      have hbound : ‖∫ s in a..b, A t s (((volterraKernelOp A τ)^[k] u) s)‖ ≤
          ∫ s in a..b, (M ^ (k + 1) / (k.factorial : ℝ) * D) * (σ * (s - τ)) ^ k := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hint_rhs
        filter_upwards with s hs
        have hs_Icc : s ∈ Icc t₀ t₁ := ⟨haI.1.trans hs.1.le, hs.2.trans hbI.2⟩
        have h1 := ih.2 s hs_Icc
        rw [hsig s hs] at h1
        calc ‖A t s (((volterraKernelOp A τ)^[k] u) s)‖
            ≤ M * ‖((volterraKernelOp A τ)^[k] u) s‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hM t ht s hs_Icc) (norm_nonneg _))
          _ ≤ M * ((M * (σ * (s - τ))) ^ k / (k.factorial : ℝ) * D) :=
              mul_le_mul_of_nonneg_left h1 hM0
          _ = (M ^ (k + 1) / (k.factorial : ℝ) * D) * (σ * (s - τ)) ^ k := by
              rw [mul_pow, pow_succ']; ring
      refine hbound.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_sub_eq k τ a b σ hσ,
        Nat.factorial_succ]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rcases hσ with rfl | rfl
      · simp only [↓reduceIte, one_mul] at hba_end ⊢
        obtain ⟨haτ, hbt⟩ := hba_end
        rw [haτ, sub_self, zero_pow (Nat.succ_ne_zero k), sub_zero, ← hbt, mul_pow]
        push_cast; field_simp [hkf, hk1]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte] at hba_end ⊢
        obtain ⟨hbτ, hat⟩ := hba_end
        rw [hbτ, sub_self, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_sub]
        have h1 : (M * (-1 * (a - τ))) ^ (k + 1) =
            M ^ (k + 1) * (-1) ^ (k + 1) * (a - τ) ^ (k + 1) := by
          rw [mul_pow, mul_pow, mul_assoc]
        have h2 : (-1 * (a - τ)) ^ (k + 1) = (-1) ^ (k + 1) * (a - τ) ^ (k + 1) := mul_pow _ _ _
        rw [← hat, h1, h2]; push_cast; field_simp [hkf, hk1]
    rcases le_total τ t with hτt | htτ
    · have h1 := hstep_signed τ t 1 hτt (Or.inl rfl) hτ ht
        (fun s hs ↦ by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hs.1.le)])
        (by simp [abs_of_nonneg (sub_nonneg.mpr hτt)])
      simpa using h1
    · rw [← norm_neg, ← intervalIntegral.integral_symm]
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have h1 := hstep_signed t τ (-1) htτ (Or.inr rfl) ht hτ
        (fun s hs ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]; ring)
        (by simp [hne, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)])
      simpa [hne] using h1

/-- **Linear Volterra equation on `C([t₀, t₁], E)`**: for `A` continuous in `t` and piecewise
continuous in `s` on `[t₀, t₁] × [t₀, t₁]`, `a ∈ PC([t₀, t₁], E)`, `ζ ∈ C([t₀, t₁], E)`, and
`τ ∈ [t₀, t₁]`, there is a unique continuous solution `x` on `[t₀, t₁]` to
`ζ(t) = x(t) - ∫ τ..t, (A(t, s) x(s) + a(s)) ds`. -/
theorem existsUnique_continuousOn_volterra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → ℝ → E →L[ℝ] E} {a ζ : ℝ → E} {t₀ t₁ τ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) (ha : IsPiecewiseContinuousOn a t₀ t₁)
    (hζ : ContinuousOn ζ (Icc t₀ t₁)) (hτ : τ ∈ Icc t₀ t₁) :
    ∃ x : ℝ → E,
      ContinuousOn x (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, ζ t = x t - ∫ s in τ..t, (A t s (x s) + a s)) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc t₀ t₁) →
        (∀ t ∈ Icc t₀ t₁, ζ t = y t - ∫ s in τ..t, (A t s (y s) + a s)) →
        EqOn y x (Icc t₀ t₁)) := by
  let ext : C(Icc t₀ t₁, E) → ℝ → E := fun f t ↦
    f ⟨max t₀ (min t t₁), le_max_left _ _, max_le hA.lt.le (min_le_right _ _)⟩
  have hext_cont (f : C(Icc t₀ t₁, E)) : Continuous (ext f) :=
    f.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)
  have hext_eq (f : C(Icc t₀ t₁, E)) {t : ℝ} (ht : t ∈ Icc t₀ t₁) : ext f t = f ⟨t, ht⟩ := by
    have hpt : (⟨max t₀ (min t t₁), le_max_left _ _, max_le hA.lt.le (min_le_right _ _)⟩ :
        Icc t₀ t₁) = ⟨t, ht⟩ := Subtype.ext (by simp [min_eq_left ht.2, max_eq_right ht.1])
    dsimp only [ext]; rw [hpt]
  have hT_cont (f : C(Icc t₀ t₁, E)) :
      ContinuousOn (fun t ↦ ζ t + ∫ s in τ..t, (A t s (ext f s) + a s)) (Icc t₀ t₁) :=
    hζ.add (hA.continuousOn_volterraIntegral ha hτ
      ((hext_cont f).continuousOn.aestronglyMeasurable measurableSet_Icc)
      ⟨‖f‖, fun s _ ↦ f.norm_coe_le_norm _⟩)
  let T : C(Icc t₀ t₁, E) → C(Icc t₀ t₁, E) := fun f ↦
    ⟨fun t ↦ ζ t.1 + ∫ s in τ..t.1, (A t.1 s (ext f s) + a s),
      continuousOn_iff_continuous_domRestrict.mp (hT_cont f)⟩
  obtain ⟨M, hM0, hM⟩ := hA.exists_norm_le
  let c₀ : ℝ := M * (t₁ - t₀)
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg hM0 (sub_nonneg.mpr hA.lt.le)
  have hT_diff (f₁ f₂ : C(Icc t₀ t₁, E)) (m : ℕ) :
      ∀ t ∈ Icc t₀ t₁,
        ext (T^[m] f₁) t - ext (T^[m] f₂) t =
          (volterraKernelOp A τ)^[m] (fun s ↦ ext f₁ s - ext f₂ s) t := by
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', hext_eq _ ht, hext_eq _ ht]
      change (ζ t + ∫ s in τ..t, (A t s (ext (T^[m] f₁) s) + a s)) -
        (ζ t + ∫ s in τ..t, (A t s (ext (T^[m] f₂) s) + a s)) =
        ∫ s in τ..t, A t s (((volterraKernelOp A τ)^[m] (fun s ↦ ext f₁ s - ext f₂ s)) s)
      have hsub1 := (hA.intervalIntegrable_apply ht
        ((hext_cont (T^[m] f₁)).continuousOn.aestronglyMeasurable measurableSet_Icc)
        ⟨‖T^[m] f₁‖, Eventually.of_forall fun _ ↦ (T^[m] f₁).norm_coe_le_norm _⟩).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
      have hsub2 := (hA.intervalIntegrable_apply ht
        ((hext_cont (T^[m] f₂)).continuousOn.aestronglyMeasurable measurableSet_Icc)
        ⟨‖T^[m] f₂‖, Eventually.of_forall fun _ ↦ (T^[m] f₂).norm_coe_le_norm _⟩).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
      have hint_a := (ha.intervalIntegrable hA.lt.le).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hsub1.add hint_a) (hsub2.add hint_a)]
      simp only [add_sub_add_right_eq_sub]
      have hclm : ∀ s : ℝ, A t s (ext (T^[m] f₁) s) - A t s (ext (T^[m] f₂) s) =
          A t s (ext (T^[m] f₁) s - ext (T^[m] f₂) s) := fun s ↦ ((A t s).map_sub _ _).symm
      simp_rw [hclm]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc t₀ t₁ :=
        (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
          (uIcc_of_le hA.lt.le ▸ ht)) hs
      rw [ih s hs_Icc]
  have hLip : ∀ m ≥ 1, ∀ f₁ ∈ (Set.univ : Set C(Icc t₀ t₁, E)),
      ∀ f₂ ∈ (Set.univ : Set C(Icc t₀ t₁, E)),
      dist (T^[m] f₁) (T^[m] f₂) ≤ (c₀ ^ m / (m.factorial : ℝ)) * dist f₁ f₂ := by
    intro m hm f₁ _ f₂ _
    rw [ContinuousMap.dist_le (by positivity)]
    intro ⟨t, ht⟩
    have hu_meas : AEStronglyMeasurable (fun s ↦ ext f₁ s - ext f₂ s)
        (volume.restrict (Icc t₀ t₁)) :=
      ((hext_cont f₁).sub (hext_cont f₂)).continuousOn.aestronglyMeasurable measurableSet_Icc
    have hu_bdd : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), ‖ext f₁ s - ext f₂ s‖ ≤ dist f₁ f₂ :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ by
        rw [hext_eq _ hs, hext_eq _ hs, ← _root_.dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : Icc t₀ t₁))
    have hiter := (norm_iterate_volterraKernelOp_le hA hτ hM0 hM dist_nonneg hu_meas hu_bdd m hm).2
      t ht
    have heq_t : dist ((T^[m] f₁) ⟨t, ht⟩) ((T^[m] f₂) ⟨t, ht⟩) =
        ‖(volterraKernelOp A τ)^[m] (fun s ↦ ext f₁ s - ext f₂ s) t‖ := by
      rw [_root_.dist_eq_norm, ← hT_diff f₁ f₂ m t ht, hext_eq _ ht, hext_eq _ ht]
    rw [heq_t]
    have hlen : |t - τ| ≤ t₁ - t₀ :=
      abs_sub_le_iff.mpr ⟨by linarith [ht.2, hτ.1], by linarith [hτ.2, ht.1]⟩
    have hMc : M * |t - τ| ≤ c₀ := mul_le_mul_of_nonneg_left hlen hM0
    exact hiter.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hMc m) (Nat.cast_nonneg _)) dist_nonneg)
  obtain ⟨x_c, _, hx_fix, hx_uniq, _⟩ :=
    @weissinger_fixed_point C(Icc t₀ t₁, E) _ (completeSpace_continuousMap_Icc (E := E) t₀ t₁)
      Set.univ ⟨0, trivial⟩ isClosed_univ (fun m ↦ c₀ ^ m / (m.factorial : ℝ))
      (fun m _ ↦ div_nonneg (pow_nonneg hc₀_nn m) (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial c₀) T (fun _ _ ↦ trivial) hLip
  refine ⟨ext x_c, (hext_cont x_c).continuousOn, fun t ht ↦ ?_, fun y hy_cont hy_eq ↦ ?_⟩
  · have hfix_t := DFunLike.congr_fun hx_fix ⟨t, ht⟩
    change ζ t + ∫ s in τ..t, (A t s (ext x_c s) + a s) = x_c ⟨t, ht⟩ at hfix_t
    rw [hext_eq _ ht, ← hfix_t]
    abel
  · let y_c : C(Icc t₀ t₁, E) :=
      ⟨fun t ↦ y t.1, continuousOn_iff_continuous_domRestrict.mp hy_cont⟩
    have hy_fix : T y_c = y_c := by
      ext ⟨t, ht⟩
      change ζ t + ∫ s in τ..t, (A t s (ext y_c s) + a s) = y t
      have heq_int : ∫ s in τ..t, (A t s (ext y_c s) + a s) =
          ∫ s in τ..t, (A t s (y s) + a s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc t₀ t₁ :=
          (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
            (uIcc_of_le hA.lt.le ▸ ht)) hs
        rw [hext_eq _ hs_Icc]; rfl
      rw [heq_int, hy_eq t ht]; abel
    intro t ht
    have hval := DFunLike.congr_fun (hx_uniq y_c trivial hy_fix) ⟨t, ht⟩
    dsimp only [y_c] at hval
    change y t = x_c ⟨t, ht⟩ at hval
    rwa [hext_eq _ ht]

/-- **Linear Volterra equation on `PC([t₀, t₁], E)`**: under the assumptions of
`existsUnique_continuousOn_volterra`, for every `ζ ∈ PC([t₀, t₁], E)` and `τ ∈ [t₀, t₁]` there is
a unique piecewise-continuous solution `x` on `[t₀, t₁]` to
`ζ(t) = x(t) - ∫ τ..t, (A(t, s) x(s) + a(s)) ds`. -/
theorem existsUnique_isPiecewiseContinuousOn_volterra {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → ℝ → E →L[ℝ] E} {a ζ : ℝ → E} {t₀ t₁ τ : ℝ}
    (hA : IsContInTPiecewiseContInS A t₀ t₁) (ha : IsPiecewiseContinuousOn a t₀ t₁)
    (hζ : IsPiecewiseContinuousOn ζ t₀ t₁) (hτ : τ ∈ Icc t₀ t₁) :
    ∃ x : ℝ → E,
      IsPiecewiseContinuousOn x t₀ t₁ ∧
      (∀ t ∈ Icc t₀ t₁, ζ t = x t - ∫ s in τ..t, (A t s (x s) + a s)) ∧
      (∀ y : ℝ → E, IsPiecewiseContinuousOn y t₀ t₁ →
        (∀ t ∈ Icc t₀ t₁, ζ t = y t - ∫ s in τ..t, (A t s (y s) + a s)) →
        EqOn y x (Icc t₀ t₁)) := by
  let μ : Measure ℝ := volume.restrict (Icc t₀ t₁)
  let T_raw : (ℝ → E) → ℝ → E := fun u t ↦ ζ t + ∫ s in τ..t, (A t s (u s) + a s)
  have hcongr_int {u v : ℝ → E} (huv : u =ᵐ[μ] v) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
      ∫ s in τ..t, (A t s (u s) + a s) = ∫ s in τ..t, (A t s (v s) + a s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huv] with s hs_ae hs_mem
    have hs_Icc : s ∈ Icc t₀ t₁ :=
      (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
        (uIcc_of_le hA.lt.le ▸ ht)) (uIoc_subset_uIcc hs_mem)
    rw [hs_ae hs_Icc]
  have hf_bdd (g : Lp E ∞ μ) : ∃ C : ℝ, ∀ᵐ s ∂μ, ‖g s‖ ≤ C :=
    ⟨‖g‖, by simpa [Lp.norm_def, lpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp g)⟩
  have hT_pc (f : Lp E ∞ μ) : IsPiecewiseContinuousOn (T_raw f) t₀ t₁ :=
    hζ.add (isPiecewiseContinuousOn_of_continuousOn
      (hA.continuousOn_volterraIntegral_ae ha hτ (Lp.aestronglyMeasurable f) (hf_bdd f)))
  have hT_memLp (f : Lp E ∞ μ) : MemLp (T_raw f) ∞ μ := by
    obtain ⟨C, hC⟩ := (hT_pc f).bddAbove_norm
    exact memLp_top_of_bound (hT_pc f).aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ hC ⟨t, ht, rfl⟩))
  let T : Lp E ∞ μ → Lp E ∞ μ := fun f ↦ (hT_memLp f).toLp (T_raw f)
  obtain ⟨M, hM0, hM⟩ := hA.exists_norm_le
  let c₀ : ℝ := M * (t₁ - t₀)
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg hM0 (sub_nonneg.mpr hA.lt.le)
  have hT_ae_diff (f₁ f₂ : Lp E ∞ μ) (m : ℕ) :
      ⇑(T^[m] f₁ - T^[m] f₂) =ᵐ[μ] (volterraKernelOp A τ)^[m] (⇑(f₁ - f₂)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      have hcoe : ⇑(T (T^[m] f₁) - T (T^[m] f₂)) =ᵐ[μ]
          T_raw (⇑(T^[m] f₁)) - T_raw (⇑(T^[m] f₂)) :=
        (Lp.coeFn_sub _ _).trans ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))
      refine hcoe.trans
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_))
      dsimp only [Pi.sub_apply, T_raw, volterraKernelOp]
      have h1 := (hA.intervalIntegrable_apply ht (Lp.aestronglyMeasurable _)
        (hf_bdd (T^[m] f₁))).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
      have h2 := (hA.intervalIntegrable_apply ht (Lp.aestronglyMeasurable _)
        (hf_bdd (T^[m] f₂))).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
      have hint_a := (ha.intervalIntegrable hA.lt.le).mono_set
        (uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ) (uIcc_of_le hA.lt.le ▸ ht))
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (h1.add hint_a) (h2.add hint_a)]
      simp only [add_sub_add_right_eq_sub]
      have hclm : ∀ s : ℝ, A t s ((⇑(T^[m] f₁)) s) - A t s ((⇑(T^[m] f₂)) s) =
          A t s ((⇑(T^[m] f₁)) s - (⇑(T^[m] f₂)) s) := fun s ↦ ((A t s).map_sub _ _).symm
      simp_rw [hclm]
      refine intervalIntegral.integral_congr_ae ?_
      have hsub_ae : ⇑(T^[m] f₁) - ⇑(T^[m] f₂) =ᵐ[μ] (volterraKernelOp A τ)^[m] (⇑(f₁ - f₂)) :=
        (Lp.coeFn_sub (T^[m] f₁) (T^[m] f₂)).symm.trans ih
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hsub_ae] with s hs_ae hs_mem
      have hs_Icc : s ∈ Icc t₀ t₁ :=
        (uIcc_of_le hA.lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hA.lt.le ▸ hτ)
          (uIcc_of_le hA.lt.le ▸ ht)) (uIoc_subset_uIcc hs_mem)
      rw [show (⇑(T^[m] f₁)) s - (⇑(T^[m] f₂)) s = (⇑(T^[m] f₁) - ⇑(T^[m] f₂)) s from rfl,
        hs_ae hs_Icc]
  have hLip : ∀ m ≥ 1, ∀ f₁ ∈ (Set.univ : Set (Lp E ∞ μ)),
      ∀ f₂ ∈ (Set.univ : Set (Lp E ∞ μ)),
      dist (T^[m] f₁) (T^[m] f₂) ≤ (c₀ ^ m / (m.factorial : ℝ)) * dist f₁ f₂ := by
    intro m hm f₁ _ f₂ _
    have hu_bdd : ∀ᵐ s ∂μ, ‖(⇑(f₁ - f₂)) s‖ ≤ dist f₁ f₂ := by
      simpa [Lp.norm_def, lpNorm, _root_.dist_eq_norm] using
        ae_le_lpNorm_exponent_top (Lp.memLp (f₁ - f₂))
    have hiter := (norm_iterate_volterraKernelOp_le hA hτ hM0 hM dist_nonneg
      (Lp.aestronglyMeasurable _) hu_bdd m hm).2
    have hcoe_neg : ⇑(-T^[m] f₁ + T^[m] f₂) =ᵐ[μ] fun t ↦ -((⇑(T^[m] f₁ - T^[m] f₂)) t) := by
      filter_upwards [Lp.coeFn_add (-T^[m] f₁) (T^[m] f₂), Lp.coeFn_neg (T^[m] f₁),
        Lp.coeFn_sub (T^[m] f₁) (T^[m] f₂)] with t h1 h2 h3
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3]; abel
    have hbound : ∀ᵐ t ∂μ,
        ‖(-T^[m] f₁ + T^[m] f₂) t‖ ≤ (c₀ ^ m / (m.factorial : ℝ)) * dist f₁ f₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hT_ae_diff f₁ f₂ m, hcoe_neg] with
        t ht hteq hneg
      rw [hneg, norm_neg, hteq]
      refine (hiter t ht).trans ?_
      have hlen : |t - τ| ≤ t₁ - t₀ :=
        abs_sub_le_iff.mpr ⟨by linarith [ht.2, hτ.1], by linarith [hτ.2, ht.1]⟩
      have hMc : M * |t - τ| ≤ c₀ := mul_le_mul_of_nonneg_left hlen hM0
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hMc m) (Nat.cast_nonneg _)) dist_nonneg
    rw [Lp.dist_eq_norm, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hbound)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨x_lp, _, hx_fix, hx_uniq, _⟩ := weissinger_fixed_point (X := Lp E ∞ μ)
    ⟨0, trivial⟩ isClosed_univ (fun m _ ↦ by positivity)
    (Real.summable_pow_div_factorial c₀) (A := T) (fun _ _ ↦ trivial) hLip
  let x : ℝ → E := T_raw x_lp
  have hx_ae : x =ᵐ[μ] ⇑x_lp := by
    have h1 : x =ᵐ[μ] ⇑(T x_lp) := (MemLp.coeFn_toLp (hT_memLp x_lp)).symm
    rwa [hx_fix] at h1
  refine ⟨x, hT_pc x_lp, fun t ht ↦ ?_, fun y hy_pc hy_eq ↦ ?_⟩
  · rw [hcongr_int hx_ae ht]; dsimp only [x, T_raw]; abel
  · obtain ⟨C, hC⟩ := hy_pc.bddAbove_norm
    have hy_memLp : MemLp y ∞ μ := memLp_top_of_bound hy_pc.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ hC ⟨t, ht, rfl⟩))
    let y_lp : Lp E ∞ μ := hy_memLp.toLp y
    have hy_ae : ⇑y_lp =ᵐ[μ] y := MemLp.coeFn_toLp hy_memLp
    have hy_fix : T y_lp = y_lp := by
      refine Lp.ext (EventuallyEq.trans (MemLp.coeFn_toLp (hT_memLp y_lp)) ?_)
      refine EventuallyEq.trans ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ ?_)) hy_ae.symm
      dsimp only [T_raw]
      rw [hcongr_int hy_ae ht, hy_eq t ht]; abel
    have hyx_ae : y =ᵐ[μ] x :=
      hy_ae.symm.trans ((congrArg (fun f : Lp E ∞ μ ↦ ⇑f) (hx_uniq y_lp trivial hy_fix)).symm ▸
        hx_ae.symm)
    intro t ht
    have hyeq := hy_eq t ht
    have hxeq : ζ t = x t - ∫ s in τ..t, (A t s (x s) + a s) := by
      rw [hcongr_int hx_ae ht]; dsimp only [x, T_raw]; abel
    rw [hcongr_int hyx_ae ht, hxeq] at hyeq
    exact sub_left_inj.mp hyeq.symm

end FiniteVolterra

/-! ### Finite-Interval Linear Integral Equations (`LemmaDGL3`) -/

section FiniteLinearIntegral

/-- **Linear integral equation on `C([t₀, t₁], E)`**: for `t₀ ≤ t₁`, `A, a ∈ PC([t₀, t₁])`,
`ζ ∈ C([t₀, t₁], E)`, and `τ ∈ [t₀, t₁]`, there exists a unique continuous solution `x` on
`[t₀, t₁]` to `ζ(t) = x(t) - ∫ τ..t, (A(s) x(s) + a(s)) ds`. -/
theorem existsUnique_continuousOn_linearIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {a ζ : ℝ → E} {t₀ t₁ τ : ℝ}
    (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn A t₀ t₁)
    (ha : IsPiecewiseContinuousOn a t₀ t₁) (hζ : ContinuousOn ζ (Icc t₀ t₁))
    (hτ : τ ∈ Icc t₀ t₁) :
    ∃ x : ℝ → E,
      ContinuousOn x (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, ζ t = x t - ∫ s in τ..t, (A s (x s) + a s)) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc t₀ t₁) →
        (∀ t ∈ Icc t₀ t₁, ζ t = y t - ∫ s in τ..t, (A s (y s) + a s)) →
        EqOn y x (Icc t₀ t₁)) := by
  rcases ht.eq_or_lt with hteq | hlt
  · rw [hteq] at hζ hτ ⊢
    refine ⟨ζ, hζ, fun t ht' ↦ ?_, fun y _ hy t ht' ↦ ?_⟩
    · rw [le_antisymm ht'.2 ht'.1, le_antisymm hτ.2 hτ.1]; simp
    · have hyt := hy t ht'
      rw [le_antisymm ht'.2 ht'.1, le_antisymm hτ.2 hτ.1] at hyt
      rw [le_antisymm ht'.2 ht'.1]
      simpa using hyt.symm
  · exact existsUnique_continuousOn_volterra (isContInTPiecewiseContInS_const_fst hlt hA)
      ha hζ hτ

end FiniteLinearIntegral

end Papers.arxiv_2503_07134
