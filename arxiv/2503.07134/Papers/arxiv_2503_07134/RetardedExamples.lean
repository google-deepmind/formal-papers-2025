module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_07134.RetardedArrow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.RetardedSystems

/-!
# Retarded Optimal Control: Delayed Investment Model (`BeispielInvDelay`)

This module formalizes the delayed investment example `BeispielInvDelay` (`4-2-PMP.tex:108-174`,
`4-4-Arrow.tex:111-115`) of Nico Tauchnitz's monograph *Optimal control problems with free right
end point* (`arXiv:2503.07134v1`) under standard Lean axioms, together with refutations and sharp
repairs of the two errata in the solution formulas (`4-2-PMP.tex:154`, `4-2-PMP.tex:168`).

## Main declarations

* `invDelayProblem`, `invDelayUStar`, `invDelayKSeq`, `invDelayKStar`, `invDelayKStar_pieces`:
  delayed investment problem (`K₀ > 0`, `T > 2`) and step-by-step optimal state/control pair.
* `invDelay_admissible`, `invDelay_admissible_ge`, `invDelay_pmp_and_adjoint`: admissibility,
  positivity invariant, unique adjoint `p ∈ PC₁([0, T], ℝ)`, explicit piecewise formulas, and PMP.
* `invDelay_strongLocalMin`, `invDelay_globalMin`: strong local and global optimality via coupled
  retarded Arrow sufficiency (`retarded_arrow_sufficient_coupled` / `_on`).
* `invDelay_l168_claimed_state_erratum`, `invDelay_l154_adjoint_shift_erratum`: disproofs and
  sharp repairs of the `4-2-PMP.tex:168` state-formula erratum and `4-2-PMP.tex:154` adjoint-shift
  erratum.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Delayed Investment Model (`BeispielInvDelay`, `4-2-PMP.tex`, `4-4-Arrow.tex`) -/

section InvDelay

/-- Delayed investment problem (`BeispielInvDelay`). -/
@[expose] def invDelayProblem (K₀ T : ℝ) : RetardedControlProblem ℝ ℝ where
  t₀ := 0; t₁ := T; Δ := 1; x₀ := K₀; u₀ := 0; U := Icc 0 1
  f := fun _ K _ u _ ↦ -(1 - u) * K; φ := fun _ _ L _ v ↦ v * L; S := fun _ ↦ 0

@[simp] lemma invDelayProblem_t₀ (K₀ T : ℝ) : (invDelayProblem K₀ T).t₀ = 0 := rfl
@[simp] lemma invDelayProblem_t₁ (K₀ T : ℝ) : (invDelayProblem K₀ T).t₁ = T := rfl
@[simp] lemma invDelayProblem_Δ (K₀ T : ℝ) : (invDelayProblem K₀ T).Δ = 1 := rfl
@[simp] lemma invDelayProblem_x₀ (K₀ T : ℝ) : (invDelayProblem K₀ T).x₀ = K₀ := rfl
@[simp] lemma invDelayProblem_u₀ (K₀ T : ℝ) : (invDelayProblem K₀ T).u₀ = 0 := rfl
@[simp] lemma invDelayProblem_U (K₀ T : ℝ) : (invDelayProblem K₀ T).U = Icc 0 1 := rfl
@[simp] lemma invDelayProblem_f (K₀ T t K L u v : ℝ) :
    (invDelayProblem K₀ T).f t K L u v = -(1 - u) * K := rfl
@[simp] lemma invDelayProblem_φ (K₀ T t K L u v : ℝ) :
    (invDelayProblem K₀ T).φ t K L u v = v * L := rfl
@[simp] lemma invDelayProblem_S (K₀ T x : ℝ) : (invDelayProblem K₀ T).S x = 0 := rfl

/-- Optimal investment rate `u_*(t) = 1` on `[0, T - 2)` and `0` on `[T - 2, T]`. -/
noncomputable def invDelayUStar (T t : ℝ) : ℝ := if t < T - 2 then 1 else 0

lemma invDelayUStar_def (T : ℝ) :
    invDelayUStar T = fun t ↦ if t < T - 2 then 1 else 0 := by rfl

@[simp, grind =]
lemma invDelayUStar_apply (T t : ℝ) : invDelayUStar T t = if t < T - 2 then 1 else 0 := by rfl

private lemma isAlmostPiecewiseContinuousOn_ite_lt {a b c v₁ v₂ : ℝ} :
    IsAlmostPiecewiseContinuousOn (fun s ↦ if s < c then v₁ else v₂) a b := by
  by_cases hc : c ∈ Ioo a b
  · exact isAlmostPiecewiseContinuousOn_of_pc
      ((isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) hc)
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hc
    rcases hc with hca | hbc
    · exact (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr ⟨fun _ ↦ v₂,
        isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
        fun s hs ↦ ite_eq_right fun h ↦ (hca.trans hs.1).not_gt h⟩
    · exact (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr ⟨fun _ ↦ v₁,
        isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
        fun s hs ↦ ite_eq_left (hs.2.trans_le hbc)⟩

private lemma invDelayUStar_delayed_apc (K₀ T a b : ℝ) :
    IsAlmostPiecewiseContinuousOn
      (fun s ↦ (invDelayProblem K₀ T).delayedControl (invDelayUStar T) (s - 1)) a b := by
  have h1 := isAlmostPiecewiseContinuousOn_ite_lt (a := a) (b := b) (c := 1) (v₁ := 0) (v₂ := 1)
  have h2 :=
    isAlmostPiecewiseContinuousOn_ite_lt (a := a) (b := b) (c := T - 1) (v₁ := 1) (v₂ := 0)
  obtain ⟨r, hr_pc, hr_eq⟩ := (isAlmostPiecewiseContinuousOn_iff _ _ _).mp
    ((h1.prodMk h2).comp_continuous continuous_mul)
  refine (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr ⟨r, hr_pc, fun s hs ↦ ?_⟩
  dsimp only; rw [← hr_eq hs]; dsimp only
  rw [RetardedControlProblem.delayedControl_apply, invDelayProblem_t₀,
    invDelayProblem_u₀, invDelayUStar_apply]
  by_cases h1' : s < 1 <;> by_cases h2' : s < T - 1 <;>
    simp [h1', h2', show s - 1 < 0 ↔ s < 1 from sub_lt_zero,
      show s - 1 < T - 2 ↔ s < T - 1 from by constructor <;> intro <;> linarith]

/-- Explicit step-by-step integral construction of the optimal capital trajectory `K_*` on
`[0, n + 1]`. -/
noncomputable def invDelayKSeq (K₀ T : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => K₀
  | n + 1, t => if t ≤ (n + 1 : ℝ) then invDelayKSeq K₀ T n t else invDelayKSeq K₀ T n (n + 1) +
      ∫ s in ((n + 1 : ℝ))..t,
        (invDelayProblem K₀ T).delayedControl (invDelayUStar T) (s - 1) *
          invDelayKSeq K₀ T n (s - 1)

/-- Optimal capital trajectory `K_*` for `invDelayProblem K₀ T`. -/
noncomputable def invDelayKStar (K₀ T t : ℝ) : ℝ := invDelayKSeq K₀ T (Nat.ceil (max T 0)) t

lemma invDelayKStar_def (K₀ T : ℝ) :
    invDelayKStar K₀ T = fun t ↦ invDelayKSeq K₀ T (Nat.ceil (max T 0)) t := by rfl

@[simp, grind =] lemma invDelayKStar_apply (K₀ T t : ℝ) :
    invDelayKStar K₀ T t = invDelayKSeq K₀ T (Nat.ceil (max T 0)) t := by rfl

private lemma invDelayKSeq_agree {K₀ T : ℝ} {n m : ℕ} (hnm : n ≤ m) {t : ℝ}
    (ht : t ≤ (n + 1 : ℝ)) : invDelayKSeq K₀ T m t = invDelayKSeq K₀ T n t := by
  induction hnm with
  | refl => rfl
  | @step k hk ih =>
    have hle : t ≤ (k + 1 : ℝ) := ht.trans (by exact_mod_cast Nat.succ_le_succ hk)
    simp only [invDelayKSeq, ite_eq_left hle]; exact ih

private lemma invDelayKSeq_props (K₀ T : ℝ) (n : ℕ) :
    TauCeti.IsPiecewiseC1On (invDelayKSeq K₀ T n) 0 (n + 1 : ℝ) ∧ invDelayKSeq K₀ T n 0 = K₀ ∧
    (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 (n + 1 : ℝ) ∧ ∀ t ∈ Ioo 0 (n + 1 : ℝ) \ (F : Set ℝ),
      HasDerivAt (invDelayKSeq K₀ T n)
        ((invDelayProblem K₀ T).delayedControl (invDelayUStar T) (t - 1) *
          (invDelayProblem K₀ T).delayedState (invDelayKSeq K₀ T n) (t - 1)) t) := by
  induction n with
  | zero =>
    refine ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl,
      ⟨∅, by simp, fun t ht ↦ ?_⟩⟩
    have ht1 : t - 1 < 0 := by have := ht.1.2; norm_num at this; linarith
    rw [(invDelayProblem K₀ T).delayedControl_of_lt ht1, invDelayProblem_u₀, zero_mul]
    exact hasDerivAt_const t K₀
  | succ n ih =>
    obtain ⟨hpc1_n, hk0_n, ⟨Fn, hFn_sub, hFn_ode⟩⟩ := ih
    let g : ℝ → ℝ := fun s ↦
      (invDelayProblem K₀ T).delayedControl (invDelayUStar T) (s - 1) * invDelayKSeq K₀ T n (s - 1)
    have hK_sh : ContinuousOn (fun s ↦ invDelayKSeq K₀ T n (s - 1))
        (Icc (n + 1 : ℝ) (n + 2 : ℝ)) :=
      (uIcc_of_le (by positivity : (0 : ℝ) ≤ n + 1) ▸ hpc1_n.continuousOn).comp
        (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨r1, (hr1_pc : IsPiecewiseContinuousOn r1 (n + 1 : ℝ) (n + 2 : ℝ)), hr1_eq⟩ :=
      (isAlmostPiecewiseContinuousOn_iff _ _ _).mp
        (invDelayUStar_delayed_apc K₀ T (n + 1 : ℝ) (n + 2 : ℝ))
    let gRep : ℝ → ℝ := fun s ↦ r1 s * invDelayKSeq K₀ T n (s - 1)
    have hgRep : IsPiecewiseContinuousOn gRep (n + 1 : ℝ) (n + 2 : ℝ) :=
      hr1_pc.smul (isPiecewiseContinuousOn_of_continuousOn hK_sh)
    have heq_g : EqOn g gRep (Ico (n + 1 : ℝ) (n + 2 : ℝ)) := fun s hs ↦ by
      have hr := hr1_eq hs; dsimp only [g, gRep] at *; rw [hr]
    have hprim_eq : EqOn (fun t ↦ invDelayKSeq K₀ T n (n + 1 : ℝ) + ∫ s in (n + 1 : ℝ)..t, g s)
        (fun t ↦ invDelayKSeq K₀ T n (n + 1 : ℝ) + ∫ s in (n + 1 : ℝ)..t, gRep s)
        (Icc (n + 1 : ℝ) (n + 2 : ℝ)) := fun t ht_m ↦ by
      refine congrArg (invDelayKSeq K₀ T n (n + 1 : ℝ) + ·) (intervalIntegral.integral_congr_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (n + 2 : ℝ))] with s hne_s hs_u
      rw [uIoc_of_le ht_m.1] at hs_u
      exact heq_g ⟨hs_u.1.le, (hs_u.2.trans ht_m.2).lt_of_ne hne_s⟩
    have hright_pc1 : TauCeti.IsPiecewiseC1On
        (fun t ↦ invDelayKSeq K₀ T n (n + 1 : ℝ) + ∫ s in (n + 1 : ℝ)..t, g s)
        (n + 1 : ℝ) (n + 2 : ℝ) :=
      ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
        (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hgRep (by linarith))).congr
        (uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ n + 2) ▸ hprim_eq)
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    have hpc1_next : TauCeti.IsPiecewiseC1On (invDelayKSeq K₀ T (n + 1)) 0 (n + 2 : ℝ) :=
      (hpc1_n.if_le hright_pc1 (by positivity) (by linarith) (by simp)).congr fun _ _ ↦ rfl
    have hk0_next : invDelayKSeq K₀ T (n + 1) 0 = K₀ := by
      simpa [invDelayKSeq, show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity] using hk0_n
    obtain ⟨Sg, hSg_sub, hSg_cont, hSg_j⟩ := hgRep
    have hgRep_pc : IsPiecewiseContinuousOn gRep (n + 1 : ℝ) (n + 2 : ℝ) :=
      ⟨Sg, hSg_sub, hSg_cont, hSg_j⟩
    let Fnext : Finset ℝ := insert (n + 1 : ℝ) (Fn ∪ Sg)
    have hF_sub : (Fnext : Set ℝ) ⊆ Ioo 0 (n + 2 : ℝ) := fun x hx ↦ by
      simp only [Fnext, Finset.coe_insert, Finset.coe_union, mem_insert_iff, mem_union,
        Finset.mem_coe] at hx
      rcases hx with rfl | hxn | hxg
      · exact ⟨by positivity, by linarith⟩
      · exact ⟨(hFn_sub hxn).1, (hFn_sub hxn).2.trans (by linarith)⟩
      · exact ⟨(by positivity : (0 : ℝ) < n + 1).trans (hSg_sub hxg).1, (hSg_sub hxg).2⟩
    refine ⟨by rw [hcast]; exact hpc1_next, hk0_next, ⟨Fnext, by rw [hcast]; exact hF_sub, ?_⟩⟩
    intro t ht; rw [hcast] at ht
    rcases lt_or_gt_of_ne (show t ≠ (n : ℝ) + 1 from fun h ↦ ht.2 (by simp [Fnext, h])) with
      hlt | hgt
    · have hode := hFn_ode t ⟨⟨ht.1.1, hlt⟩, fun h ↦ ht.2 (by simp [Fnext, h])⟩
      have hdel_eq : (invDelayProblem K₀ T).delayedState (invDelayKSeq K₀ T (n + 1)) (t - 1) =
          (invDelayProblem K₀ T).delayedState (invDelayKSeq K₀ T n) (t - 1) := by
        simp only [RetardedControlProblem.delayedState_apply, invDelayProblem_t₀]
        rw [invDelayKSeq_agree (Nat.le_succ n) (by linarith [hlt] : t - 1 ≤ (n : ℝ) + 1)]
      rw [hdel_eq]
      exact hode.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < n + 1)
        simp [invDelayKSeq, hs.le])
    · have hftc : HasDerivAt
          (fun u ↦ invDelayKSeq K₀ T n (n + 1 : ℝ) + ∫ s in (n + 1 : ℝ)..u, gRep s) (gRep t) t :=
        (intervalIntegral.integral_hasDerivAt_right
          ((hgRep_pc.intervalIntegrable (by linarith)).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨hgt.le, ht.1.2.le⟩))))
          ⟨Icc (n + 1 : ℝ) (n + 2 : ℝ), Icc_mem_nhds hgt ht.1.2, hgRep_pc.aestronglyMeasurable⟩
          ((hSg_cont t ⟨⟨hgt.le, ht.1.2.le⟩, fun h ↦ ht.2 (by simp [Fnext, h])⟩).continuousAt
            (Icc_mem_nhds hgt ht.1.2))).const_add _
      have hev : invDelayKSeq K₀ T (n + 1) =ᶠ[𝓝 t]
          fun u ↦ invDelayKSeq K₀ T n (n + 1 : ℝ) + ∫ s in (n + 1 : ℝ)..u, gRep s := by
        filter_upwards [Ioo_mem_nhds hgt ht.1.2] with u hu
        simpa [invDelayKSeq, ite_eq_right hu.1.not_ge, g] using hprim_eq (Ioo_subset_Icc_self hu)
      have hg_eq_t : gRep t = (invDelayProblem K₀ T).delayedControl (invDelayUStar T) (t - 1) *
          (invDelayProblem K₀ T).delayedState (invDelayKSeq K₀ T (n + 1)) (t - 1) := by
        have ht1_pos : (invDelayProblem K₀ T).t₀ < t - 1 := by
          simp only [invDelayProblem_t₀]; linarith [(show (0 : ℝ) ≤ n from by positivity)]
        rw [← heq_g ⟨hgt.le, ht.1.2⟩, (invDelayProblem K₀ T).delayedState_of_gt ht1_pos]
        dsimp only [g]
        rw [invDelayKSeq, ite_eq_left (by linarith [ht.1.2] : t - 1 ≤ (n : ℝ) + 1)]
      exact (hg_eq_t ▸ hftc).congr_of_eventuallyEq hev

/-- For any `K₀` and `T > 2`, `(invDelayKStar K₀ T, invDelayUStar T)` is admissible for
`invDelayProblem K₀ T`. -/
theorem invDelay_admissible {K₀ T : ℝ} (hT : 2 < T) :
    (invDelayProblem K₀ T).IsAdmissible (invDelayKStar K₀ T) (invDelayUStar T) := by
  let P := invDelayProblem K₀ T; let N := Nat.ceil (max T 0)
  have hTN : T ≤ (N + 1 : ℝ) := by linarith [le_max_left T 0, Nat.le_ceil (max T 0)]
  obtain ⟨hpc1, hk0, ⟨F, _, hF_ode⟩⟩ := invDelayKSeq_props K₀ T N
  have hpc1_T : TauCeti.IsPiecewiseC1On (invDelayKStar K₀ T) 0 T :=
    hpc1.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le (by positivity)]
                  exact Icc_subset_Icc_right hTN)
  have hu_pc : IsPiecewiseContinuousOn (invDelayUStar T) 0 T :=
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) ⟨by linarith, by linarith⟩
  refine (P.isAdmissible_iff _ _).mpr ⟨hpc1_T, hu_pc,
    fun t _ ↦ by simp only [P, invDelayProblem_U, invDelayUStar_apply]; split_ifs <;> norm_num,
    by simp [P], hk0, ⟨F.filter (· ∈ Ioo 0 T), fun x hx ↦ (Finset.mem_filter.mp hx).2,
      fun t ht ↦ hF_ode t ⟨⟨ht.1.1, ht.1.2.trans_le hTN⟩,
        fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h, ht.1⟩))⟩⟩⟩

/-- Positivity invariant: every admissible trajectory `K` of `invDelayProblem K₀ T` (`K₀ > 0`,
`T > 0`) satisfies `K₀ ≤ K t` for all `t ∈ [0, T]`. -/
theorem invDelay_admissible_ge {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 0 < T)
    {K u : ℝ → ℝ} (hadm : (invDelayProblem K₀ T).IsAdmissible K u) :
    ∀ t ∈ Icc 0 T, K₀ ≤ K t := by
  have hadm' := (invDelayProblem K₀ T).isAdmissible_iff K u |>.mp hadm
  have h_ind : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ (n : ℝ) → K₀ ≤ K t := by
    intro n; induction n with
    | zero =>
      intro t ht hle; rw [le_antisymm (by simpa using hle) ht.1]
      simpa [invDelayProblem_t₀, invDelayProblem_x₀] using hadm'.2.2.2.2.1.ge
    | succ n ih =>
      intro t ht hle
      rcases le_or_gt t (n : ℝ) with h1 | h1
      · exact ih t ht h1
      · have hn_mem : (n : ℝ) ∈ Icc 0 T := ⟨by positivity, h1.le.trans ht.2⟩
        have hint_all := hadm.integral_eq hT.le
        have hint_n := hint_all (n : ℝ) hn_mem; have hint_t := hint_all t ht
        simp only [invDelayProblem_t₀, invDelayProblem_x₀, invDelayProblem_φ, invDelayProblem_Δ]
          at hint_n hint_t
        have hKc : ContinuousOn K (Icc 0 T) := uIcc_of_le hT.le ▸ hadm'.1.continuousOn
        have hint_int := ((isAlmostPiecewiseContinuousOn_delayedControl (invDelayProblem K₀ T)
          hadm'.2.1 hT zero_lt_one).prodMk (isAlmostPiecewiseContinuousOn_of_pc
            (isPiecewiseContinuousOn_of_continuousOn ((invDelayProblem K₀ T
              ).continuousOn_delayedState_sub hKc hadm'.2.2.2.2.1 zero_le_one)))).comp_continuous
          continuous_mul |>.intervalIntegrable hT.le
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl hn_mem))))
          (hint_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl hn_mem))
            (mem_uIcc.mpr (.inl ht))))
        dsimp only at hsplit; simp only [invDelayProblem_t₀, invDelayProblem_Δ] at hsplit
        have hnn : 0 ≤ ∫ s in (n : ℝ)..t, (invDelayProblem K₀ T).delayedControl u (s - 1) *
            (invDelayProblem K₀ T).delayedState K (s - 1) := by
          refine intervalIntegral.integral_nonneg h1.le fun s hs ↦ mul_nonneg
            ((invDelayProblem K₀ T).delayedControl_mem_U hadm'.2.2.1 hadm'.2.2.2.1 zero_le_one
              ⟨hn_mem.1.trans hs.1, hs.2.trans ht.2⟩).1 ?_
          by_cases hle0 : s - 1 ≤ 0
          · rw [(invDelayProblem K₀ T).delayedState_of_le hle0]; exact hK₀.le
          · have hgt0 := lt_of_not_ge hle0
            rw [(invDelayProblem K₀ T).delayedState_of_gt hgt0]; push_cast at hle
            exact hK₀.le.trans (ih (s - 1) ⟨hgt0.le, by linarith [hs.2, ht.2]⟩ (by linarith [hs.2]))
        linarith [ih (n : ℝ) hn_mem le_rfl]
  exact fun t ht ↦ h_ind (Nat.ceil t) t ht (Nat.le_ceil t)

private lemma invDelay_isLipRegularWith (K₀ T γ : ℝ) (hγ : 0 < γ) :
    (invDelayProblem K₀ T).IsLipRegularWith (invDelayKStar K₀ T) γ := by
  let P := invDelayProblem K₀ T
  refine (P.isLipRegularWith_iff _ _).mpr ⟨hγ, ?_, ?_, fun t _ x y _ _ u v ↦ ?_,
    ?_, ?_, ?_, ?_, by simp only [P]; exact differentiableAt_const _⟩
  · simp only [P, invDelayProblem_f]; fun_prop
  · simp only [P, invDelayProblem_φ]; fun_prop
  · simp only [P, invDelayProblem_f, invDelayProblem_φ]
    exact ⟨by fun_prop, differentiableAt_const _, differentiableAt_const _, by fun_prop⟩
  · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.f q.1 z q.2.2.1
      q.2.2.2.1 q.2.2.2.2) q.2.1) = fun q ↦ (-(1 - q.2.2.2.1)) • ContinuousLinearMap.id ℝ ℝ
      from by funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]; ring]; fun_prop
  · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.f q.1 q.2.1 z
      q.2.2.2.1 q.2.2.2.2) q.2.2.1) = fun _ ↦ 0 from by
      funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]]
    exact continuousOn_const
  · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 z q.2.2.1
      q.2.2.2.1 q.2.2.2.2) q.2.1) = fun _ ↦ 0 from by
      funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]]
    exact continuousOn_const
  · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z
      q.2.2.2.1 q.2.2.2.2) q.2.2.1) = fun q ↦ q.2.2.2.2 • ContinuousLinearMap.id ℝ ℝ
      from by funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]; ring]; fun_prop

private lemma invDelay_adjointRHS_eq {K₀ T : ℝ} (p : ℝ → ℝ) {t : ℝ} :
    (invDelayProblem K₀ T).retardedAdjointRHS (invDelayKStar K₀ T) (invDelayUStar T) p t =
      -(1 - invDelayUStar T t) -
        (Icc 0 (T - 1)).indicator (fun s ↦ p (s + 1) * invDelayUStar T s) t := by
  let P := invDelayProblem K₀ T
  rw [RetardedControlProblem.retardedAdjointRHS_apply]
  have h1 : gradient (fun z : ℝ ↦ P.retardedPontryagin t z (P.delayedState (invDelayKStar K₀ T)
      (t - P.Δ)) (invDelayUStar T t) (P.delayedControl (invDelayUStar T) (t - P.Δ)) (p t))
      (invDelayKStar K₀ T t) = 1 - invDelayUStar T t := by
    rw [show (fun z : ℝ ↦ P.retardedPontryagin t z (P.delayedState (invDelayKStar K₀ T) (t - P.Δ))
        (invDelayUStar T t) (P.delayedControl (invDelayUStar T) (t - P.Δ)) (p t)) = fun z ↦
        (1 - invDelayUStar T t) * z + p t * (P.delayedControl (invDelayUStar T) (t - 1) *
          P.delayedState (invDelayKStar K₀ T) (t - 1)) from by
      ext z; simp only [P, RetardedControlProblem.retardedPontryagin_apply, invDelayProblem_φ,
        invDelayProblem_f, invDelayProblem_Δ, RCLike.inner_apply, conj_trivial]; ring]
    simpa using (((hasDerivAt_id' _).const_mul
      (1 - invDelayUStar T t)).add_const _).hasGradientAt.gradient
  have h2 : ∀ s : ℝ, gradient (fun y : ℝ ↦ (invDelayProblem K₀ T).retardedPontryagin (s + 1)
      (invDelayKStar K₀ T (s + 1)) y (invDelayUStar T (s + 1)) (invDelayUStar T s)
      (p (s + 1))) (invDelayKStar K₀ T s) = p (s + 1) * invDelayUStar T s := fun s ↦ by
    rw [show (fun y : ℝ ↦ (invDelayProblem K₀ T).retardedPontryagin (s + 1)
        (invDelayKStar K₀ T (s + 1)) y (invDelayUStar T (s + 1)) (invDelayUStar T s)
        (p (s + 1))) = fun y ↦ (p (s + 1) * invDelayUStar T s) * y +
          (1 - invDelayUStar T (s + 1)) * invDelayKStar K₀ T (s + 1) from by
      ext y; simp only [RetardedControlProblem.retardedPontryagin_apply, invDelayProblem_φ,
        invDelayProblem_f, RCLike.inner_apply, conj_trivial]; ring]
    simpa using (((hasDerivAt_id' _).const_mul
      (p (s + 1) * invDelayUStar T s)).add_const _).hasGradientAt.gradient
  rw [h1]; simp only [invDelayProblem_t₀, invDelayProblem_t₁, invDelayProblem_Δ, h2]

/-- Piecewise formulas for `K_*` on `[0, 1]`, `[1, min 2 (T - 1)]`, and `[2, min 3 (T - 1)]`. -/
theorem invDelayKStar_pieces {K₀ T : ℝ} (hT : 2 < T) :
    (∀ t ∈ Icc 0 1, invDelayKStar K₀ T t = K₀) ∧
    (∀ t ∈ Icc 1 (min 2 (T - 1)), invDelayKStar K₀ T t = K₀ + K₀ * (t - 1)) ∧
    (∀ t ∈ Icc 2 (min 3 (T - 1)),
      invDelayKStar K₀ T t = 2 * K₀ + K₀ * (t - 2) + (1 / 2 : ℝ) * K₀ * (t - 2) ^ 2) := by
  let N := Nat.ceil (max T 0)
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (lt_max_of_lt_left (by linarith))
  have hN2 : 2 ≤ N := Nat.lt_ceil.mpr (by push_cast; exact lt_max_of_lt_left (by linarith))
  have h01 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  have hk01 : ∀ t ∈ Icc 0 1, invDelayKStar K₀ T t = K₀ := fun t ht ↦ by
    rw [invDelayKStar_apply, invDelayKSeq_agree (Nat.zero_le N) (by linarith [ht.2])]; rfl
  have hk12 : ∀ t ∈ Icc 1 (min 2 (T - 1)), invDelayKStar K₀ T t = K₀ + K₀ * (t - 1) := by
    intro t ht
    rw [invDelayKStar_apply, invDelayKSeq_agree hN1
      (by norm_num; linarith [ht.2.trans (min_le_left _ _)])]
    rcases ht.1.eq_or_lt with rfl | hgt1
    · rw [invDelayKSeq, h01, ite_eq_left le_rfl]; simp [invDelayKSeq]
    · rw [invDelayKSeq, h01, ite_eq_right hgt1.not_ge]
      have heq : ∫ s in (1 : ℝ)..t,
          (invDelayProblem K₀ T).delayedControl (invDelayUStar T) (s - 1) *
            invDelayKSeq K₀ T 0 (s - 1) = ∫ _ in (1 : ℝ)..t, K₀ := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hst hs
        rw [uIoc_of_le hgt1.le] at hs
        have hs_lt : s - 1 < T - 2 := by
          linarith [hs.2.lt_of_ne hst, ht.2.trans (min_le_right _ _)]
        rw [(invDelayProblem K₀ T).delayedControl_of_ge (by simp; linarith [hs.1]),
          invDelayUStar_apply, ite_eq_left hs_lt, one_mul]; rfl
      rw [show invDelayKSeq K₀ T 0 1 = K₀ by rfl, heq, intervalIntegral.integral_const, smul_eq_mul]
      ring
  have hk23 : ∀ t ∈ Icc 2 (min 3 (T - 1)),
      invDelayKStar K₀ T t = 2 * K₀ + K₀ * (t - 2) + (1 / 2 : ℝ) * K₀ * (t - 2) ^ 2 := by
    intro t ht
    rw [invDelayKStar_apply, invDelayKSeq_agree hN2
      (by norm_num; linarith [ht.2.trans (min_le_left _ _)])]
    have h2 : invDelayKSeq K₀ T 1 2 = 2 * K₀ := by
      have h := hk12 2 ⟨by norm_num,
        le_min (by norm_num) (by linarith [ht.1, ht.2.trans (min_le_right _ _)])⟩
      rw [invDelayKStar_apply, invDelayKSeq_agree hN1
        (by norm_num : (2 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1)] at h
      linarith
    rcases ht.1.eq_or_lt with rfl | hgt2
    · rw [invDelayKSeq, h11, ite_eq_left le_rfl, h2]; ring
    · rw [invDelayKSeq, h11, ite_eq_right hgt2.not_ge]
      have heq : ∫ s in (2 : ℝ)..t,
          (invDelayProblem K₀ T).delayedControl (invDelayUStar T) (s - 1) *
            invDelayKSeq K₀ T 1 (s - 1) = ∫ s in (2 : ℝ)..t, (K₀ + K₀ * (s - 2)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hst hs
        rw [uIoc_of_le hgt2.le] at hs; have hlt_t := hs.2.lt_of_ne hst
        have hs_lt : s - 1 < T - 2 := by linarith [hlt_t.trans_le (ht.2.trans (min_le_right _ _))]
        have hs1 : s - 1 ∈ Icc 1 (min 2 (T - 1)) := ⟨by linarith [hs.1],
          le_min (by linarith [hlt_t.trans_le (ht.2.trans (min_le_left _ _))]) (by linarith)⟩
        have hK1 := hk12 (s - 1) hs1
        rw [invDelayKStar_apply,
          invDelayKSeq_agree hN1 (by linarith [hs1.2.trans (min_le_left _ _)])] at hK1
        rw [(invDelayProblem K₀ T).delayedControl_of_ge (by simp; linarith [hs.1]),
          invDelayUStar_apply, ite_eq_left hs_lt, one_mul, hK1]; ring
      have hint_2t : ∫ s in (2 : ℝ)..t, (K₀ + K₀ * (s - 2)) =
          K₀ * (t - 2) + (1 / 2 : ℝ) * K₀ * (t - 2) ^ 2 := by
        have hder : ∀ s ∈ uIcc (2 : ℝ) t, HasDerivAt
            (fun r : ℝ ↦ K₀ * (r - 2) + (1 / 2 : ℝ) * K₀ * (r - 2) ^ 2) (K₀ + K₀ * (s - 2)) s :=
          fun s _ ↦ by
            have hs := (hasDerivAt_id' s).sub_const (2 : ℝ)
            convert (hs.const_mul K₀).add ((hs.pow 2).const_mul ((1 / 2 : ℝ) * K₀)) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
            ).intervalIntegrable _ _)]; ring
      rw [h2, heq, hint_2t]; ring
  exact ⟨hk01, hk12, hk23⟩

/-- **Existence, uniqueness, explicit formulas, and PMP verification for `BeispielInvDelay`**
(`4-2-PMP.tex:108-174`). -/
theorem invDelay_pmp_and_adjoint {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 2 < T) :
    let P := invDelayProblem K₀ T
    let KStar := invDelayKStar K₀ T
    let uStar := invDelayUStar T
    ∃ p : ℝ → ℝ, TauCeti.IsPiecewiseC1On p 0 T ∧ p T = 0 ∧
      (∀ t ∈ Icc 0 T, pwDeriv p T t = P.retardedAdjointRHS KStar uStar p t) ∧
      (∀ t ∈ Icc (T - 2) T, p t = T - t) ∧
      (∀ t ∈ Icc (max 0 (T - 3)) (T - 2), p t = 2 + (1 / 2 : ℝ) * ((T - (t + 1)) ^ 2 - 1)) ∧
      (∀ t ∈ Ico 0 (T - 2), 2 < p t ∧ 1 < p (t + 1)) ∧ (∀ t ∈ Icc 0 T, 0 ≤ p t) ∧
      (∀ t ∈ Icc 0 T, P.IsRetardedPMPMaximum KStar uStar p t) ∧
      (∀ q : ℝ → ℝ, TauCeti.IsPiecewiseC1On q 0 T → q T = -gradient P.S (KStar T) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt q (P.retardedAdjointRHS KStar uStar q t) t) →
        EqOn q p (Icc 0 T)) := by
  intro P KStar uStar
  have hadm := invDelay_admissible (K₀ := K₀) hT
  have hlip := (P.isLipRegular_iff _).mpr ⟨1, invDelay_isLipRegularWith K₀ T 1 zero_lt_one⟩
  obtain ⟨p, hp_pc1, hp_T_raw, _, hae_p, hp_uniq⟩ :=
    existsUnique_retarded_adjoint P (by simp [P]; linarith) (by simp [P]) hadm hlip
  have hp_pc1' : TauCeti.IsPiecewiseC1On p 0 T := by
    simpa only [P, invDelayProblem_t₀, invDelayProblem_t₁] using hp_pc1
  have hp_T : p T = 0 := by
    have hg : gradient P.S (KStar T) = 0 := by
      change gradient (fun _ : ℝ ↦ (0 : ℝ)) (KStar T) = 0
      exact (hasDerivAt_const (KStar T) (0 : ℝ)).hasGradientAt.gradient
    rw [show P.t₁ = T from invDelayProblem_t₁ K₀ T] at hp_T_raw
    rw [hp_T_raw, hg, neg_zero]
  have hae_raw : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv p t = P.retardedAdjointRHS KStar uStar p t :=
    (ae_restrict_iff' measurableSet_Icc).mp
      (by simpa only [P, invDelayProblem_t₀, invDelayProblem_t₁] using hae_p)
  have hp_tail : ∀ t ∈ Icc (T - 2) T, p t = T - t := by
    intro t ht
    have hftc := intervalIntegral_deriv_eq_sub_pc1 hp_pc1' (by linarith) ⟨by linarith [ht.1], ht.2⟩
      (right_mem_Icc.mpr (by linarith))
    have hcon : ∫ s in t..T, deriv p s = ∫ _ in t..T, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_raw] with s hs_eq hs_m
      rw [uIoc_of_le ht.2] at hs_m
      have hs_ge : T - 2 ≤ s := ht.1.trans hs_m.1.le
      rw [hs_eq ⟨by linarith [ht.1], hs_m.2⟩, invDelay_adjointRHS_eq]
      simp [ite_eq_right hs_ge.not_gt]
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, hp_T] at hftc; linarith
  have hp_two : p (T - 2) = 2 := by linarith [hp_tail (T - 2) ⟨le_rfl, by linarith⟩]
  have hp_step : ∀ m : ℕ, ∀ t ∈ Icc 0 (T - 2), T - 2 - (m : ℝ) ≤ t → 2 + (T - 2 - t) ≤ p t := by
    intro m; induction m with
    | zero => intro t ht hge; rw [le_antisymm ht.2 (by simpa using hge), hp_two]; linarith
    | succ m ih =>
      intro t ht hge
      rcases le_or_gt (T - 2 - (m : ℝ)) t with hprev | hlt
      · exact ih t ht hprev
      · let b : ℝ := T - 2 - (m : ℝ)
        have hb_le : b ≤ T - 2 := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hb_mem : b ∈ Icc 0 T := ⟨ht.1.trans hlt.le, hb_le.trans (by linarith)⟩
        have hftc := intervalIntegral_deriv_eq_sub_pc1 hp_pc1' (by linarith)
          ⟨ht.1, ht.2.trans (by linarith)⟩ hb_mem
        have hle_int : ∫ _ in t..b, (1 : ℝ) ≤ ∫ s in t..b, (-deriv p s) := by
          refine intervalIntegral.integral_mono_ae_restrict hlt.le intervalIntegrable_const
            ((hp_pc1'.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
              (mem_uIcc.mpr (.inl ⟨ht.1, ht.2.trans (by linarith)⟩))
              (mem_uIcc.mpr (.inl hb_mem)))).neg) ?_
          change ∀ᵐ s ∂volume.restrict (Icc t b), (1 : ℝ) ≤ -deriv p s
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hae_raw, compl_mem_ae_iff.mpr (measure_singleton b)]
            with s hs_eq hs_neb hs_m
          have hs_0T : s ∈ Icc 0 T := ⟨ht.1.trans hs_m.1, hs_m.2.trans hb_mem.2⟩
          have hs_lt : s < T - 2 := (hs_m.2.lt_of_ne hs_neb).trans_le hb_le
          have hs_ind : s ∈ Icc 0 (T - 1) := ⟨hs_0T.1, by linarith⟩
          rw [hs_eq hs_0T, invDelay_adjointRHS_eq, indicator_of_mem hs_ind]
          simp only [invDelayUStar_apply, ite_eq_left hs_lt,
            sub_self, neg_zero, zero_sub, mul_one, neg_neg]
          by_cases hs1 : s + 1 ≤ T - 2
          · push_cast at hge
            linarith [ih (s + 1) ⟨by linarith [hs_0T.1], hs1⟩
              (by linarith [hs_m.1, (show b = T - 2 - (m : ℝ) from rfl)])]
          · linarith [hp_tail (s + 1) ⟨(not_le.mp hs1).le, by linarith⟩]
        have hb_ge : 2 + (T - 2 - b) ≤ p b := by
          rcases le_or_gt 0 b with hb0 | _
          · exact ih b ⟨hb0, hb_le⟩ le_rfl
          · linarith [hb_mem.1]
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul] at hle_int
        linarith
  have hp_ge2 : ∀ t ∈ Ico 0 (T - 2), 2 < p t ∧ 1 < p (t + 1) := by
    intro t ht; obtain ⟨m, _⟩ := exists_nat_gt (T - 2)
    refine ⟨by linarith [hp_step m t (Ico_subset_Icc_self ht) (by linarith [ht.1]), ht.2], ?_⟩
    by_cases ht1 : t + 1 < T - 2
    · linarith [hp_step m (t + 1) ⟨by linarith [ht.1], ht1.le⟩ (by linarith [ht.1])]
    · linarith [hp_tail (t + 1) ⟨not_lt.mp ht1, by linarith [ht.2]⟩, ht.2]
  have hp_nn : ∀ t ∈ Icc 0 T, 0 ≤ p t := fun t ht ↦ by
    by_cases ht2 : t < T - 2
    · linarith [(hp_ge2 t ⟨ht.1, ht2⟩).1]
    · linarith [hp_tail t ⟨not_lt.mp ht2, ht.2⟩, ht.2]
  have hp_prev : ∀ t ∈ Icc (max 0 (T - 3)) (T - 2),
      p t = 2 + (1 / 2 : ℝ) * ((T - (t + 1)) ^ 2 - 1) := by
    intro t ht
    have hftc := intervalIntegral_deriv_eq_sub_pc1 hp_pc1' (by linarith)
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (by linarith)⟩
      ((⟨by linarith, by linarith⟩ : (T - 2) ∈ Icc 0 T))
    have hcon : ∫ s in t..(T - 2), deriv p s = ∫ s in t..(T - 2), (-(T - (s + 1))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_raw, compl_mem_ae_iff.mpr (measure_singleton (T - 2))]
        with s hs_eq hne_s hs_u
      rw [uIoc_of_le ht.2] at hs_u
      have hs_lt : s < T - 2 := hs_u.2.lt_of_ne hne_s
      have hs_0T : s ∈ Icc 0 T :=
        ⟨(le_max_left (0 : ℝ) _).trans (ht.1.trans hs_u.1.le), by linarith⟩
      have hs_ind : s ∈ Icc 0 (T - 1) := ⟨hs_0T.1, by linarith⟩
      rw [hs_eq hs_0T, invDelay_adjointRHS_eq, indicator_of_mem hs_ind]
      simp only [invDelayUStar_apply, ite_eq_left hs_lt, sub_self,
        neg_zero, zero_sub, mul_one, hp_tail (s + 1)
          ⟨by linarith [(le_max_right (0 : ℝ) (T - 3)).trans ht.1, hs_u.1], by linarith⟩]
    have hint_poly : ∫ s in t..(T - 2), (-(T - (s + 1))) =
        -(1 / 2 : ℝ) * ((T - (t + 1)) ^ 2 - 1) := by
      have hder : ∀ s ∈ uIcc t (T - 2), HasDerivAt
          (fun r : ℝ ↦ (1 / 2 : ℝ) * (T - (r + 1)) ^ 2) (-(T - (s + 1))) s := fun s _ ↦ by
        convert ((((hasDerivAt_id' s).add_const (1 : ℝ)).const_sub T).pow 2).const_mul (1 / 2 : ℝ)
          using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.sub (continuous_id.add continuous_const)).neg.intervalIntegrable _ _)]
      ring
    rw [hcon, hint_poly, hp_two] at hftc; linarith
  have hpw_ode : ∀ t ∈ Icc 0 T, pwDeriv p T t = P.retardedAdjointRHS KStar uStar p t := by
    let g_rhs : ℝ → ℝ := fun t ↦ if t < T - 2 then -p (t + 1) else -1
    have h_rhs_eq : EqOn (P.retardedAdjointRHS KStar uStar p) g_rhs (Icc 0 T) := fun t ht_m ↦ by
      rw [invDelay_adjointRHS_eq]
      by_cases hlt2 : t < T - 2
      · rw [indicator_of_mem (⟨ht_m.1, by linarith⟩ : t ∈ Icc 0 (T - 1))]
        simp [g_rhs, hlt2]
      · simp [g_rhs, hlt2]
    have hg_pc : IsPiecewiseContinuousOn g_rhs 0 T := by
      have hp_ext : ContinuousOn (fun t ↦ -p (min (max (t + 1) 0) T)) (Icc 0 T) :=
        (uIcc_of_le (by linarith : (0 : ℝ) ≤ T) ▸ hp_pc1'.continuousOn).neg.comp
          (((continuous_id.add continuous_const).max continuous_const).min
            continuous_const).continuousOn
          fun t _ ↦ ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
      refine ((isPiecewiseContinuousOn_of_continuousOn hp_ext).piecewise_lt (s := T - 2)
        (isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (-1 : ℝ))))
          ⟨by linarith, by linarith⟩).congr fun t ht_m ↦ ?_
      by_cases hlt2 : t < T - 2
      · simp [g_rhs, hlt2, max_eq_left (by linarith [ht_m.1] : (0 : ℝ) ≤ t + 1),
          min_eq_left (by linarith : t + 1 ≤ T)]
      · simp [g_rhs, hlt2]
    have hp_int : EqOn p (fun t ↦ p 0 + ∫ s in (0 : ℝ)..t, g_rhs s) (Icc 0 T) := fun t ht_m ↦ by
      have hftc := intervalIntegral_deriv_eq_sub_pc1 hp_pc1' (by linarith)
        (left_mem_Icc.mpr (by linarith)) ht_m
      have hcon : ∫ s in (0 : ℝ)..t, deriv p s = ∫ s in (0 : ℝ)..t, g_rhs s := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht_m.1,
          ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hae_raw] with s hs_eq hs_m
        have hs_0T : s ∈ Icc 0 T := ⟨hs_m.1.le, hs_m.2.trans ht_m.2⟩
        rw [hs_eq hs_0T, h_rhs_eq hs_0T]
      rw [hcon] at hftc; linarith
    intro t ht_m
    rw [pwDeriv_congr (by linarith : (0 : ℝ) < T) hp_int ht_m, h_rhs_eq ht_m]
    have hshift : pwDeriv (fun u ↦ p 0 + ∫ s in (0 : ℝ)..u, g_rhs s) T t =
        pwDeriv (fun u ↦ ∫ s in (0 : ℝ)..u, g_rhs s) T t := by
      rcases ht_m.2.eq_or_lt with rfl | htb
      · rw [pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl, derivWithin_const_add (p 0)]
      · rw [pwDeriv_of_lt htb, pwDeriv_of_lt htb, derivWithin_const_add (p 0)]
    rw [hshift, pwDeriv_intervalIntegral_eq_of_mem_Icc hg_pc (by linarith) ht_m]
  refine ⟨p, hp_pc1', hp_T, hpw_ode, hp_tail, hp_prev, hp_ge2, hp_nn,
    fun t ht_m ↦ (P.isRetardedPMPMaximum_iff _ _ _ _).mpr fun u hu ↦ ?_, ?_⟩
  · have hK_pos : 0 < KStar t := hK₀.trans_le (invDelay_admissible_ge hK₀ (by linarith) hadm t ht_m)
    simp only [RetardedControlProblem.retardedPontryagin_apply, P, invDelayProblem_φ,
      invDelayProblem_f, invDelayProblem_t₀, invDelayProblem_t₁, invDelayProblem_Δ,
      RCLike.inner_apply, conj_trivial]
    by_cases hlt2 : t < T - 2
    · have ht_ind : t ∈ Icc 0 (T - 1) := ⟨ht_m.1, by linarith⟩
      rw [indicator_of_mem ht_ind, indicator_of_mem ht_ind, show uStar t = 1 by simp [uStar, hlt2]]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2)
        (mul_pos (sub_pos.mpr (hp_ge2 t ⟨ht_m.1, hlt2⟩).2) hK_pos).le]
    · by_cases ht_ind : t ∈ Icc 0 (T - 1)
      · rw [indicator_of_mem ht_ind, indicator_of_mem ht_ind]
        rw [show uStar t = 0 by simp [uStar, hlt2]]
        have hp1_le : p (t + 1) ≤ 1 := by
          rw [hp_tail (t + 1) ⟨by linarith [not_lt.mp hlt2], by linarith [ht_ind.2]⟩]; linarith
        nlinarith [mul_nonneg hu.1 (mul_nonneg (sub_nonneg.mpr hp1_le) hK_pos.le)]
      · rw [indicator_of_notMem ht_ind, indicator_of_notMem ht_ind,
          show uStar t = 0 by simp [uStar, hlt2]]
        nlinarith [mul_nonneg hu.1 hK_pos.le]
  · intro q hq_pc1 hq_T ⟨Fq, hFq⟩
    exact hp_uniq q
      (by simpa only [P, invDelayProblem_t₀, invDelayProblem_t₁] using hq_pc1)
      (by simpa only [P, invDelayProblem_t₁] using hq_T)
      ⟨Fq, by simpa only [P, invDelayProblem_t₀, invDelayProblem_t₁] using hFq⟩

private lemma invDelay_shiftedCoupled_props {K₀ T : ℝ} (_hT : 2 < T) {p : ℝ → ℝ}
    (hp_tail : ∀ t ∈ Icc (T - 2) T, p t = T - t)
    (hp_ge2 : ∀ t ∈ Ico 0 (T - 2), 2 < p t ∧ 1 < p (t + 1)) :
    (∀ t ∈ Icc 0 T, ∀ K ∈ Ioi (0 : ℝ),
      BddAbove ((fun u ↦ (invDelayProblem K₀ T).shiftedCoupledPontryagin
        (invDelayKStar K₀ T) (invDelayUStar T) p t K u) '' (invDelayProblem K₀ T).U)) ∧
    (∀ t ∈ Icc 0 T, ConcaveOn ℝ (Ioi (0 : ℝ))
      (fun K ↦ (invDelayProblem K₀ T).shiftedCoupledHamiltonian
        (invDelayKStar K₀ T) (invDelayUStar T) p t K)) := by
  let P := invDelayProblem K₀ T; let KStar := invDelayKStar K₀ T; let uStar := invDelayUStar T
  have hmax_K : ∀ t ∈ Icc 0 T, ∀ K ∈ Ioi (0 : ℝ), ∀ u ∈ P.U,
      P.shiftedCoupledPontryagin KStar uStar p t K u ≤
        P.shiftedCoupledPontryagin KStar uStar p t K (uStar t) := by
    intro t ht_m K (hK : 0 < K) u hu
    simp only [RetardedControlProblem.shiftedCoupledPontryagin_apply,
      RetardedControlProblem.retardedPontryagin_apply, P, invDelayProblem_φ, invDelayProblem_f,
      invDelayProblem_t₀, invDelayProblem_t₁, invDelayProblem_Δ, RCLike.inner_apply, conj_trivial]
    by_cases hlt2 : t < T - 2
    · have ht_ind : t ∈ Icc 0 (T - 1) := ⟨ht_m.1, by linarith⟩
      rw [indicator_of_mem ht_ind, indicator_of_mem ht_ind, show uStar t = 1 by simp [uStar, hlt2]]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2)
        (mul_pos (sub_pos.mpr (hp_ge2 t ⟨ht_m.1, hlt2⟩).2) hK).le]
    · rw [show uStar t = 0 by simp [uStar, hlt2]]
      by_cases ht_ind : t ∈ Icc 0 (T - 1)
      · rw [indicator_of_mem ht_ind, indicator_of_mem ht_ind]
        have hp1_le : p (t + 1) ≤ 1 := by
          rw [hp_tail (t + 1) ⟨by linarith [not_lt.mp hlt2], by linarith [ht_ind.2]⟩]; linarith
        nlinarith [mul_nonneg hu.1 (mul_nonneg (sub_nonneg.mpr hp1_le) hK.le)]
      · rw [indicator_of_notMem ht_ind, indicator_of_notMem ht_ind]
        nlinarith [mul_nonneg hu.1 hK.le]
  have huStar_mem : ∀ t, uStar t ∈ P.U := fun t ↦ by
    simp only [P, invDelayProblem_U, uStar, invDelayUStar_apply]; split_ifs <;> norm_num
  refine ⟨fun t ht_m K hK ↦
      ⟨P.shiftedCoupledPontryagin KStar uStar p t K (uStar t), ?_⟩, fun t ht_m ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hmax_K t ht_m K hK u hu
  · refine ⟨convex_Ioi 0, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
    have hsup (K : ℝ) (hK : 0 < K) : P.shiftedCoupledHamiltonian KStar uStar p t K =
        P.shiftedCoupledPontryagin KStar uStar p t K (uStar t) := by
      rw [RetardedControlProblem.shiftedCoupledHamiltonian_apply]
      exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨uStar t, huStar_mem t, rfl⟩⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact hmax_K t ht_m K hK u hu)
        fun w hw ↦ ⟨_, ⟨uStar t, huStar_mem t, rfl⟩, hw⟩
    have hKpos : 0 < a • K₁ + b • K₂ := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hK₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hK₁) (mul_nonneg hb (le_of_lt hK₂))
    dsimp only; rw [hsup K₁ hK₁, hsup K₂ hK₂, hsup (a • K₁ + b • K₂) hKpos]
    simp only [RetardedControlProblem.shiftedCoupledPontryagin_apply,
      RetardedControlProblem.retardedPontryagin_apply, P, invDelayProblem_φ, invDelayProblem_f,
      invDelayProblem_t₀, invDelayProblem_t₁, invDelayProblem_Δ, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    have heq1 : a + b = 1 := hab
    by_cases ht_ind : t ∈ Icc 0 (T - 1)
    · simp only [indicator_of_mem ht_ind]
      exact le_of_eq (by linear_combination (p t * (P.delayedControl uStar (t - 1) *
        P.delayedState KStar (t - 1)) + (1 - uStar (t + 1)) * KStar (t + 1)) * heq1)
    · simp only [indicator_of_notMem ht_ind]
      exact le_of_eq (by linear_combination (p t * (P.delayedControl uStar (t - 1) *
        P.delayedState KStar (t - 1))) * heq1)

/-- **Strong local optimality for `BeispielInvDelay`** (`4-4-Arrow.tex:111-115`). -/
theorem invDelay_strongLocalMin {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 2 < T) :
    (invDelayProblem K₀ T).IsStrongLocalMin (invDelayKStar K₀ T) (invDelayUStar T) := by
  let P := invDelayProblem K₀ T; let KStar := invDelayKStar K₀ T; let uStar := invDelayUStar T
  have hadm := invDelay_admissible (K₀ := K₀) hT
  obtain ⟨p, hp_pc1, hp_T, hpw, hp_tail, _, hp_ge2, _, hmax, _⟩ := invDelay_pmp_and_adjoint hK₀ hT
  obtain ⟨hbdd_pos, hconc_pos⟩ := invDelay_shiftedCoupled_props (K₀ := K₀) hT hp_tail hp_ge2
  have hsub_ball : ∀ t ∈ Icc 0 T, Metric.ball (KStar t) K₀ ⊆ Ioi 0 := fun t ht K hK ↦ by
    have hK_dist : |K - KStar t| < K₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hK
    rw [mem_Ioi]
    linarith [(abs_lt.mp hK_dist).1, invDelay_admissible_ge hK₀ (by linarith) hadm t ht]
  refine (retarded_arrow_sufficient_coupled (P := P) (xStar := KStar) (uStar := uStar) (p := p)
    (γ := K₀) (by simp only [P, invDelayProblem_t₀, invDelayProblem_t₁]; linarith)
    (by simp [P]) ⟨fun t x u ↦ -(1 - u) * x, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ by simp [P]⟩
    ⟨fun _ _ _ ↦ 0, fun _ y v ↦ v * y, fun _ _ _ _ _ ↦ by simp [P]⟩ hadm
    (invDelay_isLipRegularWith K₀ T K₀ hK₀) hp_pc1
    (fun t ht K hK ↦ hbdd_pos t (by simpa [P] using ht) K (hsub_ball t (by simpa [P] using ht) hK))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpw t (by simpa only [P, invDelayProblem_t₀, invDelayProblem_t₁] using ht))
    (by have hg : gradient P.S (KStar T) = 0 := by
          change gradient (fun _ : ℝ ↦ (0 : ℝ)) (KStar T) = 0
          exact (hasDerivAt_const (KStar T) (0 : ℝ)).hasGradientAt.gradient
        rw [show P.t₁ = T from invDelayProblem_t₁ K₀ T, hg, neg_zero]; exact hp_T)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hmax t (by simpa [P] using ht))
    (fun t ht ↦ (hconc_pos t (by simpa [P] using ht)).subset
      (hsub_ball t (by simpa [P] using ht)) (convex_ball _ _))
    (convexOn_const (0 : ℝ) (convex_ball _ _))).2

/-- **Global optimality for `BeispielInvDelay`**. -/
theorem invDelay_globalMin {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 2 < T) :
    (invDelayProblem K₀ T).IsGlobalMin (invDelayKStar K₀ T) (invDelayUStar T) := by
  let P := invDelayProblem K₀ T; let KStar := invDelayKStar K₀ T; let uStar := invDelayUStar T
  have hadm := invDelay_admissible (K₀ := K₀) hT
  obtain ⟨p, hp_pc1, hp_T, hpw, hp_tail, _, hp_ge2, _, hmax, _⟩ := invDelay_pmp_and_adjoint hK₀ hT
  obtain ⟨hbdd_pos, hconc_pos⟩ := invDelay_shiftedCoupled_props (K₀ := K₀) hT hp_tail hp_ge2
  refine (P.isGlobalMin_iff _ _).mpr ⟨hadm, fun K u hadm_K ↦ ?_⟩
  have hadm' := (P.isAdmissible_iff _ _).mp hadm; have hadm_K' := (P.isAdmissible_iff _ _).mp hadm_K
  have hle0T : P.t₀ ≤ P.t₁ := by simp only [P, invDelayProblem_t₀, invDelayProblem_t₁]; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (((uIcc_of_le hle0T ▸
    hadm_K'.1.continuousOn).sub (uIcc_of_le hle0T ▸ hadm'.1.continuousOn)).norm :
    ContinuousOn (fun t ↦ ‖K t - KStar t‖) (Icc 0 T))
  let γ := max M 0 + 1
  refine retarded_arrow_sufficient_coupled_on (P := P) (xStar := KStar) (uStar := uStar) (p := p)
    (γ := γ) (V := fun _ ↦ Ioi 0)
    (by simp only [P, invDelayProblem_t₀, invDelayProblem_t₁]; linarith) (by simp [P])
    ⟨fun t x u ↦ -(1 - u) * x, fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ by simp [P]⟩
    ⟨fun _ _ _ ↦ 0, fun _ y v ↦ v * y, fun _ _ _ _ _ ↦ by simp [P]⟩
    hadm (invDelay_isLipRegularWith K₀ T γ (by positivity)) hp_pc1 (fun _ _ ↦ isOpen_Ioi)
    (fun t ht ↦ hK₀.trans_le
      (invDelay_admissible_ge hK₀ (by linarith) hadm t (by simpa [P] using ht)))
    (fun t ht x hx ↦ hbdd_pos t (by simpa [P] using ht) x hx)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpw t (by simpa only [P, invDelayProblem_t₀, invDelayProblem_t₁] using ht))
    (by have hg : gradient P.S (KStar T) = 0 := by
          change gradient (fun _ : ℝ ↦ (0 : ℝ)) (KStar T) = 0
          exact (hasDerivAt_const (KStar T) (0 : ℝ)).hasGradientAt.gradient
        rw [show P.t₁ = T from invDelayProblem_t₁ K₀ T, hg, neg_zero]; exact hp_T)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hmax t (by simpa [P] using ht))
    (fun t ht ↦ hconc_pos t (by simpa [P] using ht)) (convexOn_const (0 : ℝ) (convex_Ioi 0))
    K u hadm_K fun t ht ↦ by
      have ht0T : t ∈ Icc 0 T := by simpa [P] using ht
      exact ⟨hK₀.trans_le (invDelay_admissible_ge hK₀ (by linarith) hadm_K t ht0T),
        (hM (mem_image_of_mem _ ht0T)).trans_lt (by dsimp [γ]; linarith [le_max_left M 0])⟩

/-- **Refutation and sharp repair of the `4-2-PMP.tex:168` state-formula erratum**. -/
theorem invDelay_l168_claimed_state_erratum {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 3 < T) :
    let P := invDelayProblem K₀ T
    let KClaim : ℝ → ℝ := fun t ↦ 2 * K₀ + K₀ * (t - 2) + (1 / 2 : ℝ) * K₀ * ((t - 1) ^ 2 - 1)
    let KPatched : ℝ → ℝ := fun t ↦ if t < 2 then invDelayKStar K₀ T t else KClaim t
    (∀ t ∈ Ioo 2 (min 3 (T - 1)), HasDerivAt KClaim (K₀ * t) t ∧
      P.delayedControl (invDelayUStar T) (t - 1) *
        P.delayedState (invDelayKStar K₀ T) (t - 1) = K₀ * (t - 1) ∧ K₀ * t ≠ K₀ * (t - 1)) ∧
    (∀ t ∈ Ioc 2 (min 3 (T - 1)),
      KClaim t - invDelayKStar K₀ T t = K₀ * (t - 2) ∧ invDelayKStar K₀ T t < KClaim t) ∧
    ¬ P.IsAdmissible KPatched (invDelayUStar T) ∧
    (∀ t ∈ Icc 2 (min 3 (T - 1)),
      invDelayKStar K₀ T t = 2 * K₀ + K₀ * (t - 2) + (1 / 2 : ℝ) * K₀ * (t - 2) ^ 2) ∧
    (∀ t ∈ Ioo 2 (min 3 (T - 1)), HasDerivAt (invDelayKStar K₀ T) (K₀ * (t - 1)) t) := by
  intro P KClaim KPatched
  obtain ⟨_, hk12, hk23⟩ := invDelayKStar_pieces (K₀ := K₀) (by linarith : 2 < T)
  have hclaim_der : ∀ t : ℝ, HasDerivAt KClaim (K₀ * t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).sub_const (2 : ℝ)).const_mul K₀ |>.const_add (2 * K₀)
    have h2 := ((((hasDerivAt_id' t).sub_const (1 : ℝ)).pow 2).sub_const (1 : ℝ)).const_mul
      ((1 / 2 : ℝ) * K₀)
    convert h1.add h2 using 1; ring
  have hrhs_eq : ∀ t ∈ Ioo 2 (min 3 (T - 1)), P.delayedControl (invDelayUStar T) (t - 1) *
      P.delayedState (invDelayKStar K₀ T) (t - 1) = K₀ * (t - 1) := fun t ht ↦ by
    have h1 : t - 1 ∈ Icc 1 (min 2 (T - 1)) := ⟨by linarith [ht.1],
      le_min (by linarith [ht.2.trans_le (min_le_left _ _)])
        (by linarith [ht.2.trans_le (min_le_right _ _)])⟩
    have hlt2 : t - 1 < T - 2 := by linarith [ht.2.trans_le (min_le_right _ _)]
    rw [P.delayedControl_of_ge (by linarith [ht.1] : 0 ≤ t - 1),
      P.delayedState_of_gt (by linarith [ht.1] : 0 < t - 1), invDelayUStar_apply,
      ite_eq_left hlt2, one_mul, hk12 (t - 1) h1]; ring
  have hnot_adm : ¬ P.IsAdmissible KPatched (invDelayUStar T) := by
    intro hadm; obtain ⟨_, _, _, _, _, F, _, hF⟩ := (P.isAdmissible_iff _ _).mp hadm
    obtain ⟨t, ht_oo, ht_nF⟩ :=
      (Set.Ioo_infinite
        (lt_min (by norm_num) (by linarith) : (2 : ℝ) < min 3 (T - 1))).exists_notMem_finset F
    have ht_0T : t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ) := ⟨by
      simp only [P, invDelayProblem_t₀, invDelayProblem_t₁]
      exact ⟨by linarith [ht_oo.1],
        ht_oo.2.trans_le ((min_le_right _ _).trans (by linarith))⟩, ht_nF⟩
    have hd_ode := hF t ht_0T
    have hd_claim : HasDerivAt KPatched (K₀ * t) t :=
      (hclaim_der t).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht_oo.1] with s hs
        exact ite_eq_right (mem_Ioi.mp hs).not_gt)
    have ht1_lt : t - 1 < 2 := by linarith [ht_oo.2.trans_le (min_le_left _ _)]
    have h1 : t - 1 ∈ Icc 1 (min 2 (T - 1)) := ⟨by linarith [ht_oo.1],
      le_min ht1_lt.le (by linarith [ht_oo.2.trans_le (min_le_right _ _)])⟩
    have hdel_pat : P.delayedState KPatched (t - P.Δ) = K₀ * (t - 1) := by
      rw [show P.Δ = 1 from rfl, P.delayedState_of_gt (by linarith [ht_oo.1] : 0 < t - 1)]
      simp only [KPatched, ite_eq_left ht1_lt, hk12 (t - 1) h1]; ring
    have hu_del : P.delayedControl (invDelayUStar T) (t - P.Δ) = 1 := by
      have hlt_u : t - 1 < T - 2 := by linarith [ht_oo.2.trans_le (min_le_right _ _)]
      rw [show P.Δ = 1 from rfl, P.delayedControl_of_ge (by linarith [ht_oo.1] : 0 ≤ t - 1),
        invDelayUStar_apply, ite_eq_left hlt_u]
    have hrhs_val : P.φ t (KPatched t) (P.delayedState KPatched (t - P.Δ))
        (invDelayUStar T t) (P.delayedControl (invDelayUStar T) (t - P.Δ)) = K₀ * (t - 1) := by
      simp only [P, invDelayProblem_φ, hdel_pat, hu_del, one_mul]
    rw [hrhs_val] at hd_ode; linarith [hd_claim.unique hd_ode]
  refine ⟨fun t ht ↦ ⟨hclaim_der t, hrhs_eq t ht, by intro h; linarith⟩,
    fun t ht ↦ ?_, hnot_adm, hk23, fun t ht ↦ ?_⟩
  · have hdiff : KClaim t - invDelayKStar K₀ T t = K₀ * (t - 2) := by
      rw [hk23 t ⟨ht.1.le, ht.2⟩]; dsimp [KClaim]; ring
    exact ⟨hdiff, by have : 0 < K₀ * (t - 2) := mul_pos hK₀ (sub_pos.mpr ht.1); linarith⟩
  · have hder_r : HasDerivAt
        (fun s : ℝ ↦ 2 * K₀ + K₀ * (s - 2) + (1 / 2 : ℝ) * K₀ * (s - 2) ^ 2) (K₀ * (t - 1)) t := by
      have h1 := ((hasDerivAt_id' t).sub_const (2 : ℝ)).const_mul K₀ |>.const_add (2 * K₀)
      have h2 := (((hasDerivAt_id' t).sub_const (2 : ℝ)).pow 2).const_mul ((1 / 2 : ℝ) * K₀)
      convert h1.add h2 using 1; ring
    exact hder_r.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hk23 s (Ioo_subset_Icc_self hs))

/-- **Refutation and sharp repair of the `4-2-PMP.tex:154` adjoint-shift erratum**. -/
theorem invDelay_l154_adjoint_shift_erratum {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 2 < T) :
    let P := invDelayProblem K₀ T
    let KStar := invDelayKStar K₀ T
    let uStar := invDelayUStar T
    ∃ p : ℝ → ℝ, TauCeti.IsPiecewiseC1On p 0 T ∧ p T = 0 ∧
      (∀ t ∈ Icc 0 T, pwDeriv p T t = P.retardedAdjointRHS KStar uStar p t) ∧
      (∀ q : ℝ → ℝ, TauCeti.IsPiecewiseC1On q 0 T → q T = -gradient P.S (KStar T) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt q (P.retardedAdjointRHS KStar uStar q t) t) →
        ∀ t ∈ Ioo (max 0 (T - 3)) (T - 2), q (t + 1) = T - (t + 1) ∧ q (t + 1) < 2) ∧
      (let tMid := (max 0 (T - 3) + (T - 2)) / 2
       tMid ∈ Ico 0 (T - 2) ∧ p (tMid + 1) = T - (tMid + 1) ∧ p (tMid + 1) < 2) ∧
      ¬ (∀ t ∈ Ico 0 (T - 2), 2 < p (t + 1)) ∧ (∀ t ∈ Ico 0 (T - 2), 2 < p t ∧ 1 < p (t + 1)) := by
  intro P KStar uStar
  obtain ⟨p, hp_pc1, hp_T, hpw, hp_tail, _, hp_ge2, _, _, hp_uniq⟩ :=
    invDelay_pmp_and_adjoint hK₀ hT
  let tMid := (max 0 (T - 3) + (T - 2)) / 2
  have hlt_max : max 0 (T - 3) < T - 2 := max_lt (by linarith) (by linarith)
  have htMid_oo : tMid ∈ Ioo (max 0 (T - 3)) (T - 2) :=
    ⟨by dsimp [tMid]; linarith, by dsimp [tMid]; linarith⟩
  have htMid_co : tMid ∈ Ico 0 (T - 2) := ⟨(le_max_left _ _).trans htMid_oo.1.le, htMid_oo.2⟩
  have hmid_val : p (tMid + 1) = T - (tMid + 1) ∧ p (tMid + 1) < 2 := by
    have hval := hp_tail (tMid + 1)
      ⟨by linarith [(le_max_right (0 : ℝ) (T - 3)).trans htMid_oo.1.le], by linarith [htMid_oo.2]⟩
    exact ⟨hval, by linarith [hval, htMid_oo.1, le_max_right (0 : ℝ) (T - 3)]⟩
  refine ⟨p, hp_pc1, hp_T, hpw, ?_, ⟨htMid_co, hmid_val⟩,
    fun h ↦ hmid_val.2.not_gt (h tMid htMid_co), hp_ge2⟩
  intro q hq_pc1 hq_T hFq t ht
  have ht1_tail : t + 1 ∈ Icc (T - 2) T :=
    ⟨by linarith [(le_max_right (0 : ℝ) (T - 3)).trans ht.1.le], by linarith [ht.2]⟩
  have hval : q (t + 1) = T - (t + 1) :=
    ((hp_uniq q hq_pc1 hq_T hFq) ⟨by linarith [(le_max_left (0 : ℝ) (T - 3)).trans ht.1.le],
      ht1_tail.2⟩).trans (hp_tail (t + 1) ht1_tail)
  exact ⟨hval, by linarith [hval, ht.1, le_max_right (0 : ℝ) (T - 3)]⟩

/-- Direct instantiation of `retarded_pontryagin_maximum_principle` on `BeispielInvDelay`,
witnessing non-vacuity of the retarded PMP theorem. -/
theorem invDelay_pmp_witness {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 2 < T) :
    let P := invDelayProblem K₀ T
    let KStar := invDelayKStar K₀ T
    let uStar := invDelayUStar T
    ∃ p : ℝ → ℝ, TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      (∀ᵐ t ∂volume.restrict (Icc P.t₀ P.t₁), deriv p t = P.retardedAdjointRHS KStar uStar p t) ∧
      p P.t₁ = -gradient P.S (KStar P.t₁) ∧
      (∀ᵐ t ∂volume.restrict (Icc P.t₀ P.t₁), P.IsRetardedPMPMaximum KStar uStar p t) :=
  retarded_pontryagin_maximum_principle (invDelayProblem K₀ T)
    (by simp [invDelayProblem]; linarith) (by simp [invDelayProblem])
    (invDelay_strongLocalMin hK₀ hT)
    (((invDelayProblem K₀ T).isLipRegular_iff _).mpr ⟨K₀, invDelay_isLipRegularWith K₀ T K₀ hK₀⟩)

end InvDelay

end Papers.arxiv_2503_07134
