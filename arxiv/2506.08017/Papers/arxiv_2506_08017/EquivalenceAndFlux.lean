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

public import Papers.arxiv_2506_08017.Solutions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Weierstrass

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equivalence of Classical and Weak Solutions

This module formalizes the solution-equivalence results of Section 3 of Kimura and Miyata
(`arXiv:2506.08017v2`): continuity of the gain and loss operators under `(C1)` and `(C3)`, the
forward implication from classical to weak solutions (Proposition 3.4), explicit counterexamples
showing the necessity of `(C1)` and `(C3)` for the reverse implication, and the sharp equivalence
under `(C1)` and `(C3)`. (See `MassFlux.lean` for the ELMP weak-solution equivalence,
Proposition 3.5.)

## Main declarations

* `Papers.«arxiv-2506.08017».gainOp_continuousOn_of_C1` and
  `Papers.«arxiv-2506.08017».lossOp_continuousOn_of_C1_C3`: continuity of $Q_1[u]$ and $Q_2[u]$
  on $\overline{\mathbb{R}}_+ \times [0, T]$ under `(C1)` and `(C3)`.
* `Papers.«arxiv-2506.08017».classicalSolution_imp_weakSolution`: every classical solution with
  $u_0 \in C^0(\overline{\mathbb{R}}_+) \cap L^1_1(\mathbb{R}_+)$ and continuous kernel $K$ is a
  weak solution (forward direction of Proposition 3.4).
* `Papers.«arxiv-2506.08017».weakSolution_not_imp_classicalSolution_counterexample`: explicit
  weak solution for $K \equiv 0$, $u_0(x) = e^{-x}$ violating `(C1)` and `(C2)`.
* `Papers.«arxiv-2506.08017».weakSolution_C1_not_imp_classicalSolution_counterexample`: explicit
  weak solution satisfying `(C1)`, `(C2)`, and `(C4)` but violating `(C3)`.
* `Papers.«arxiv-2506.08017».classicalSolution_iff_weakSolution_of_C1_C3`: repaired equivalence
  of Proposition 3.4 assuming `(C1)` and `(C3)`.

## Source correspondence

* Proposition 3.4 (`Kimura-Miyata-SCE-v2.tex`, lines 342--364):
  `classicalSolution_imp_weakSolution`, `weakSolution_not_imp_classicalSolution_counterexample`,
  `weakSolution_C1_not_imp_classicalSolution_counterexample`,
  `classicalSolution_iff_weakSolution_of_C1_C3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval ContDiff Polynomial

section ClassicalWeakEquivalence

/-- Under `(C1)` and continuity of $K$, the gain operator $Q_1[u]$ is continuous on
$\overline{\mathbb{R}}_+ \times [0, T]$. -/
theorem gainOp_continuousOn_of_C1 {K : ℝ → ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)) :
    ContinuousOn (Function.uncurry (gainOp K u)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) := by
  have hrew : ∀ p ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T,
      Function.uncurry (gainOp K u) p = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        p.1 * K (p.1 * (1 - s)) (p.1 * s) * u (p.1 * s) p.2 * u (p.1 * (1 - s)) p.2 := by
    rintro ⟨x, t⟩ ⟨hx, _⟩
    dsimp only [Function.uncurry_apply_pair]
    rw [gainOp_def]
    congr 1
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hsub := intervalIntegral.integral_comp_mul_left
        (fun y ↦ K (x - y) y * u y t * u (x - y) t) hx_pos.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [← mul_inv_cancel_left₀ hx_pos.ne'
        (∫ y in (0 : ℝ)..x, K (x - y) y * u y t * u (x - y) t), ← hsub,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hxs : x - x * s = x * (1 - s) := by ring
      rw [hxs]
      ring
  refine ContinuousOn.congr ?_ hrew
  refine continuousOn_const.mul ?_
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    q.1.1 * K (q.1.1 * (1 - q.2)) (q.1.1 * q.2) * u (q.1.1 * q.2) q.1.2 *
      u (q.1.1 * (1 - q.2)) q.1.2
  have hF_cont : ContinuousOn F ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * (1 - q.2))
        ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_fst.comp continuous_fst).continuousOn.mul
        (continuousOn_const.sub continuous_snd.continuousOn)
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * q.2)
        ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_fst.comp continuous_fst).continuousOn.mul continuous_snd.continuousOn
    have hK_comp : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ K (q.1.1 * (1 - q.2)) (q.1.1 * q.2))
        ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) :=
      hK_cont.comp (h1.prodMk h2) fun q hq ↦
        ⟨mul_nonneg hq.1.1 (sub_nonneg.mpr hq.2.2), mul_nonneg hq.1.1 hq.2.1⟩
    have hu1_comp : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ u (q.1.1 * q.2) q.1.2)
        ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) :=
      hu_cont.comp (h2.prodMk (continuous_snd.comp continuous_fst).continuousOn) fun q hq ↦
        ⟨mul_nonneg hq.1.1 hq.2.1, hq.1.2⟩
    have hu2_comp : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ u (q.1.1 * (1 - q.2)) q.1.2)
        ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) :=
      hu_cont.comp (h1.prodMk (continuous_snd.comp continuous_fst).continuousOn) fun q hq ↦
        ⟨mul_nonneg hq.1.1 (sub_nonneg.mpr hq.2.2), hq.1.2⟩
    exact (((continuous_fst.comp continuous_fst).continuousOn.mul hK_comp).mul hu1_comp).mul
      hu2_comp
  rintro ⟨x₀, t₀⟩ hp₀
  have hcomp_R : IsCompact ((Icc (0 : ℝ) (x₀ + 1) ×ˢ Icc (0 : ℝ) T) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_R.exists_bound_of_continuousOn
    (hF_cont.mono (prod_mono (prod_mono Icc_subset_Ici_self Subset.rfl) Subset.rfl))
  have hmem_nhds : Icc (0 : ℝ) (x₀ + 1) ×ˢ Icc (0 : ℝ) T ∈
      𝓝[Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T] (x₀, t₀) := by
    rw [mem_nhdsWithin]
    refine ⟨{p : ℝ × ℝ | p.1 < x₀ + 1}, isOpen_lt continuous_fst continuous_const,
      by dsimp; linarith, fun p hp ↦ ⟨⟨hp.2.1, hp.1.le⟩, hp.2.2⟩⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hmem_nhds] with z hz
    have hcont_s : ContinuousOn (fun s ↦ F (z, s)) (uIoc 0 1) := by
      rw [uIoc_of_le zero_le_one]
      exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
        ⟨⟨Icc_subset_Ici_self hz.1, hz.2⟩, Ioc_subset_Icc_self hs⟩
    exact hcont_s.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hmem_nhds] with z hz
    refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact (hM (z, s) ⟨hz, Ioc_subset_Icc_self hs⟩).trans (le_max_left M 0)
  · refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun z hz ↦ ⟨hz, Ioc_subset_Icc_self hs⟩) (x₀, t₀) hp₀

/-- Under `(C1)`, `(C3)`, and continuity of $K$, the loss operator $Q_2[u]$ is continuous on
$\overline{\mathbb{R}}_+ \times [0, T]$. -/
theorem lossOp_continuousOn_of_C1_C3 {K : ℝ → ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T))
    (hloss_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in Ioi (0 : ℝ), K p.1 y * u y p.2)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)) :
    ContinuousOn (Function.uncurry (lossOp K u)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) := by
  have hrew : ∀ p ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T,
      Function.uncurry (lossOp K u) p =
        (∫ y in Ioi (0 : ℝ), K p.1 y * u y p.2) * u p.1 p.2 := by
    rintro ⟨x, t⟩ _
    dsimp only [Function.uncurry_apply_pair]
    rw [lossOp_def, ← integral_mul_const]
    congr 1 with y
    ring
  exact (hloss_cont.mul hu_cont).congr hrew

/-- **Proposition 3.4 (forward direction)**: If $u_0 \in C^0(\overline{\mathbb{R}}_+) \cap
L^1_1(\mathbb{R}_+)$ and $K \in C^0(\overline{\mathbb{R}}_+^2)$ is a coagulation kernel, then
every classical solution to the SCE on $[0, T]$ is a weak solution on $[0, T]$. -/
theorem classicalSolution_imp_weakSolution {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K)
    (hK_cont : ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (hu₀_inL1 : InL1Weighted u₀) (hu : IsClassicalSolution K u₀ T u) :
    IsWeakSolution K u₀ T u := by
  have hgain_cont := gainOp_continuousOn_of_C1 hK_cont hu.u_cont
  have hloss_cont := lossOp_continuousOn_of_C1_C3 hu.u_cont hu.loss_cont
  have hcoag_cont : ContinuousOn (Function.uncurry (coagOp K u))
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) :=
    hgain_cont.sub hloss_cont
  have hu₀_cont : ContinuousOn u₀ (Ici (0 : ℝ)) := by
    refine (hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩).congr fun x hx ↦ ?_
    exact (hu.init_eq x hx).symm
  have hweak_eq : ∀ b : ℝ → ℝ, ContinuousOn b (Ici (0 : ℝ)) →
      ∀ r > 0, ∀ t ∈ Icc (0 : ℝ) T,
        truncGenMoment u b r t = (∫ x in (0 : ℝ)..r, b x * u₀ x) +
          ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s := by
    intro b hb r hr t ht
    obtain ⟨dt_u, _, hderiv, hdt_eq⟩ := hu.hasDeriv_t
    have h_ftc : ∀ x ∈ Icc (0 : ℝ) r,
        ∫ s in (0 : ℝ)..t, b x * coagOp K u x s = b x * u x t - b x * u₀ x := by
      intro x hx
      have hcont_t : ContinuousOn (fun τ ↦ b x * u x τ) (Icc (0 : ℝ) t) :=
        continuousOn_const.mul
          (hu.u_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun s hs ↦ ⟨hx.1, ⟨hs.1, hs.2.trans ht.2⟩⟩)
      have hderiv_s : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivWithinAt (fun τ ↦ b x * u x τ) (b x * coagOp K u x s) (Ioi s) s := by
        intro s hs
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h1 := ((hderiv x hx.1 s hsT).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).const_mul (b x)
        rw [hdt_eq x hx.1 s hsT] at h1
        exact h1.hasDerivWithinAt
      have hint_s : IntervalIntegrable (fun s ↦ b x * coagOp K u x s) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact continuousOn_const.mul
          (hcoag_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun s hs ↦ ⟨hx.1, ⟨hs.1, hs.2.trans ht.2⟩⟩)
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont_t hderiv_s hint_s,
        hu.init_eq x hx.1]
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * coagOp K u p.1 p.2)
        (Ioc 0 r ×ˢ Ioc 0 t) := by
      have hcomp : IsCompact (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) t) := isCompact_Icc.prod isCompact_Icc
      have hcont_p : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 * coagOp K u p.1 p.2)
          (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) t) :=
        (hb.comp continuous_fst.continuousOn (fun p (hp : p ∈ Icc 0 r ×ˢ Icc 0 t) ↦ hp.1.1)).mul
          (hcoag_cont.mono (prod_mono Icc_subset_Ici_self (Icc_subset_Icc le_rfl ht.2)))
      exact ((hcont_p.locallyIntegrableOn
        (measurableSet_Icc.prod measurableSet_Icc)).integrableOn_isCompact hcomp).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hswap : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) =
        ∫ x in (0 : ℝ)..r, ∫ s in (0 : ℝ)..t, b x * coagOp K u x s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hr.le]
      simp_rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le ht.1]
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_int
      exact (integral_integral_swap hprod_int).symm
    have h_ux : IntegrableOn (fun x ↦ b x * u x t) (Ioc 0 r) := by
      have h1 : ContinuousOn (fun x ↦ b x * u x t) (Icc (0 : ℝ) r) :=
        (hb.mono Icc_subset_Ici_self).mul
          (hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx.1, ht⟩)
      exact (ContinuousOn.integrableOn_Icc h1).mono_set Ioc_subset_Icc_self
    have h_u0x : IntegrableOn (fun x ↦ b x * u₀ x) (Ioc 0 r) := by
      have h2 : ContinuousOn (fun x ↦ b x * u₀ x) (Icc (0 : ℝ) r) :=
        (hb.mono Icc_subset_Ici_self).mul (hu₀_cont.mono Icc_subset_Ici_self)
      exact (ContinuousOn.integrableOn_Icc h2).mono_set Ioc_subset_Icc_self
    rw [hswap, truncGenMoment_def, intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
    have h_eq1 : (∫ x in Ioc 0 r, ∫ s in (0 : ℝ)..t, b x * coagOp K u x s) =
        ∫ x in Ioc 0 r, (b x * u x t - b x * u₀ x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ h_ftc x (Ioc_subset_Icc_self hx)
    rw [h_eq1, integral_sub h_ux h_u0x]
    ring
  -- Deduce `M_0(t) ≤ M_0(0)` and `M_1(t) ≤ M_1(0)` on `[0, T]` to establish `(W1)`
  have h_moment_bound : ∀ (b : ℝ → ℝ), ContinuousOn b (Ici (0 : ℝ)) →
      (∀ x ≥ 0, 0 ≤ b x) → (∀ x ≥ 0, ∀ y ≥ 0, b (x + y) ≤ b x + b y) →
      ∀ r > 0, ∀ t ∈ Icc (0 : ℝ) T,
        truncGenMoment u b r t ≤ ∫ x in (0 : ℝ)..r, b x * u₀ x := by
    intro b hb hb_nn hb_sub r hr t ht
    rw [hweak_eq b hb r hr t ht]
    suffices h_nonpos : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) ≤ 0 by
      linarith
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h_loss_prod : IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 s * u p.2 s)
        (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.1 s * u p.2 s)
          ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hK_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2)
            ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          rw [Measure.prod_restrict]
          exact (hK_cont.mono (prod_mono (fun _ (h : _ ∈ Ioc 0 r) ↦ h.1.le)
            (fun _ (h : _ ∈ Ioi 0) ↦ h.le))).aestronglyMeasurable
            (measurableSet_Ioc.prod measurableSet_Ioi)
        have hu1_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 s)
            ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          rw [Measure.prod_restrict]
          exact (hu.u_cont.comp (continuous_fst.continuousOn.prodMk continuousOn_const)
            (fun p (hp : p ∈ Ioc 0 r ×ˢ Ioi 0) ↦ ⟨hp.1.1.le, hsT⟩)).aestronglyMeasurable
            (measurableSet_Ioc.prod measurableSet_Ioi)
        have hu2_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.2 s)
            ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
          rw [Measure.prod_restrict]
          exact (hu.u_cont.comp (continuous_snd.continuousOn.prodMk continuousOn_const)
            (fun p (hp : p ∈ Ioc 0 r ×ˢ Ioi 0) ↦ ⟨hp.2.le, hsT⟩)).aestronglyMeasurable
            (measurableSet_Ioc.prod measurableSet_Ioi)
        exact (hK_m.mul hu1_m).mul hu2_m
      rw [integrable_prod_iff hmeas]
      refine ⟨?_, ?_⟩
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
        exact ((hu.loss_integrable x hx.1.le s hsT).const_mul (u x s)).congr
          (ae_of_all _ fun y ↦ by dsimp only; ring)
      · have hnorm_int : IntegrableOn
            (fun x ↦ (∫ y in Ioi (0 : ℝ), K x y * u y s) * u x s) (Ioc 0 r) := by
          have hcont_x : ContinuousOn (fun x ↦ (∫ y in Ioi (0 : ℝ), K x y * u y s) * u x s)
              (Icc (0 : ℝ) r) :=
            (hu.loss_cont.comp (continuousOn_id.prodMk continuousOn_const)
              (fun x (hx : x ∈ Icc 0 r) ↦ ⟨hx.1, hsT⟩)).mul
              (hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const)
                (fun x (hx : x ∈ Icc 0 r) ↦ ⟨hx.1, hsT⟩))
          exact (ContinuousOn.integrableOn_Icc hcont_x).mono_set Ioc_subset_Icc_self
        refine hnorm_int.congr_fun ?_ measurableSet_Ioc
        intro x hx
        dsimp only
        have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ K x y * u x s * u y s := fun y hy ↦
          mul_nonneg (mul_nonneg (hK.nonneg x hx.1.le y (mem_Ioi.mp hy).le)
            (hu.u_nonneg x hx.1.le s hsT)) (hu.u_nonneg y (mem_Ioi.mp hy).le s hsT)
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn y hy)]
        ring
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hb.mono (Icc_subset_Ici_self : Icc (0 : ℝ) r ⊆ Ici 0))
    obtain ⟨Mb2, hMb2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hb.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (2 * r) ⊆ Ici 0))
    have hloss_b : IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * K p.1 p.2 * u p.1 s * u p.2 s)
        (Ioc 0 r ×ˢ Ioi (0 : ℝ)) := by
      have h1 := (h_loss_prod : Integrable _ _).bdd_mul (c := Mb)
        ((hb.comp continuous_fst.continuousOn
          (fun p (hp : p ∈ Ioc 0 r ×ˢ Ioi 0) ↦ hp.1.1.le)).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioi))
        (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioi) fun p hp ↦
          hMb p.1 (Ioc_subset_Icc_self hp.1))
      exact IntegrableOn.congr_fun h1 (fun p _ ↦ by simp only [Function.comp_apply]; ring)
        (measurableSet_Ioc.prod measurableSet_Ioi)
    have hdiag_tri : IntegrableOn
        ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator
          (fun q ↦ b q.1 * K q.1 q.2 * u q.1 s * u q.2 s))
        (Ioc 0 r ×ˢ Ioc 0 r) :=
      ((hloss_b : Integrable _ _).mono_set (prod_mono Subset.rfl Ioc_subset_Ioi_self)).indicator
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    have hgain_tri : IntegrableOn
        ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator
          (fun q ↦ b (q.1 + q.2) * K q.1 q.2 * u q.1 s * u q.2 s))
        (Ioc 0 r ×ˢ Ioc 0 r) := by
      have hbase := ((h_loss_prod : Integrable _ _).mono_set
        (prod_mono Subset.rfl Ioc_subset_Ioi_self)).bdd_mul (c := Mb2)
        ((hb.comp (continuous_fst.add continuous_snd).continuousOn
          (fun p (hp : p ∈ Ioc 0 r ×ˢ Ioc 0 r) ↦
            add_nonneg hp.1.1.le hp.2.1.le)).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioc))
        (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
          hMb2 (p.1 + p.2) ⟨add_nonneg hp.1.1.le hp.2.1.le, by linarith [hp.1.2, hp.2.2]⟩)
      exact (IntegrableOn.congr_fun hbase
        (fun p _ ↦ by simp only [Function.comp_apply, Pi.add_apply]; ring)
        (measurableSet_Ioc.prod measurableSet_Ioc)).indicator
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    have hid := integral_mul_coagOp_eq (v := fun x ↦ u x s) hK hr.le hgain_tri hdiag_tri hloss_b
    have hcoag_s : (∫ x in (0 : ℝ)..r, b x * coagOp K u x s) =
        ∫ x in (0 : ℝ)..r, b x * coagOp K (fun x _ ↦ u x s) x 0 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [coagOp_def, gainOp_def, lossOp_def]
    rw [hcoag_s, hid]
    have hterm1 : (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
        (b (x + y) - b x - b y) * K x y * u x s * u y s) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hr.le]
      refine setIntegral_nonpos measurableSet_Ioc fun x hx ↦ ?_
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
      refine setIntegral_nonpos measurableSet_Ioc fun y hy ↦ ?_
      have hsub_val : b (x + y) - b x - b y ≤ 0 := by linarith [hb_sub x hx.1.le y hy.1.le]
      have hpos : 0 ≤ K x y * u x s * u y s :=
        mul_nonneg (mul_nonneg (hK.nonneg x hx.1.le y hy.1.le) (hu.u_nonneg x hx.1.le s hsT))
          (hu.u_nonneg y hy.1.le s hsT)
      nlinarith
    have hterm2 : 0 ≤ ∫ x in (0 : ℝ)..r, b x * u x s * ∫ y in Ioi (r - x), K x y * u y s := by
      rw [intervalIntegral.integral_of_le hr.le]
      refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
      refine mul_nonneg (mul_nonneg (hb_nn x hx.1.le) (hu.u_nonneg x hx.1.le s hsT)) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
      exact mul_nonneg (hK.nonneg x hx.1.le y (by linarith [hx.2, mem_Ioi.mp hy]))
        (hu.u_nonneg y (by linarith [hx.2, mem_Ioi.mp hy]) s hsT)
    linarith
  have hu₀_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    rw [← hu.init_eq x (mem_Ioi.mp hx).le]
    exact hu.u_nonneg x (mem_Ioi.mp hx).le 0 (left_mem_Icc.mpr hT.le)
  have hu₀_aem : AEMeasurable u₀ (volume.restrict (Ioi (0 : ℝ))) :=
    (hu₀_cont.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  obtain ⟨hm0_u₀, hm1_u₀⟩ := (inL1Weighted_nonneg_iff_moments hu₀_aem hu₀_nn).mp hu₀_inL1
  have h0_u₀ : IntegrableOn u₀ (Ioi (0 : ℝ)) := by
    rw [momentENNReal_def, genMomentENNReal_lt_top_iff (by simpa using hu₀_aem)
      (by simpa using hu₀_nn)] at hm0_u₀
    simpa using hm0_u₀
  have h1_u₀ : IntegrableOn (fun x ↦ x * u₀ x) (Ioi (0 : ℝ)) := by
    have ha1 : AEMeasurable (fun x : ℝ ↦ x * u₀ x) (volume.restrict (Ioi 0)) :=
      aemeasurable_id.mul hu₀_aem
    have hn1 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u₀ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nn] with x hx0 hfx
      exact mul_nonneg (mem_Ioi.mp hx0).le hfx
    rw [momentENNReal_def, genMomentENNReal_lt_top_iff (by simpa using ha1)
      (by simpa using hn1)] at hm1_u₀
    simpa using hm1_u₀
  refine
    { u_meas := (hu.u_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Icc)
      u_locInt_t := fun t ht r _ ↦
        (ContinuousOn.integrableOn_Icc
          (hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun x (hx : x ∈ Icc 0 r) ↦ ⟨hx.1, ht⟩))).mono_set
          Ioc_subset_Icc_self
      u_linfty := ⟨l1WeightedNorm u₀, ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_⟩
      u_nonneg := ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc)
        fun p hp ↦ hu.u_nonneg p.1 (mem_Ioi.mp hp.1).le p.2 hp.2
      gain_integrable := by
        refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc) fun p hp ↦ ?_
        have hx : 0 < p.1 := mem_Ioi.mp hp.1
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hx.le]
        have hsub : ContinuousOn (fun y ↦ p.1 - y) (Icc (0 : ℝ) p.1) :=
          continuousOn_const.sub continuousOn_id
        have hK_c : ContinuousOn (fun y ↦ K (p.1 - y) y) (Icc (0 : ℝ) p.1) :=
          hK_cont.comp (hsub.prodMk continuousOn_id) fun y hy ↦
            ⟨sub_nonneg.mpr hy.2, hy.1⟩
        have hu1_c : ContinuousOn (fun y ↦ u y p.2) (Icc (0 : ℝ) p.1) :=
          hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
            ⟨hy.1, hp.2⟩
        have hu2_c : ContinuousOn (fun y ↦ u (p.1 - y) p.2) (Icc (0 : ℝ) p.1) :=
          hu.u_cont.comp (hsub.prodMk continuousOn_const) fun y hy ↦
            ⟨sub_nonneg.mpr hy.2, hp.2⟩
        exact (hK_c.mul hu1_c).mul hu2_c
      loss_integrable := by
        refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc) fun p hp ↦ ?_
        have hx : 0 ≤ p.1 := (mem_Ioi.mp hp.1).le
        exact IntegrableOn.congr_fun ((hu.loss_integrable p.1 hx p.2 hp.2).const_mul (u p.1 p.2))
          (fun y _ ↦ by ring) measurableSet_Ioi
      gain_locInt := hgain_cont.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Icc)
      loss_locInt := hloss_cont.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Icc)
      weak_eq := hweak_eq }
  have hut_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hu.u_nonneg x (mem_Ioi.mp hx).le t ht
  have hut_aem : AEMeasurable (fun x ↦ u x t) (volume.restrict (Ioi (0 : ℝ))) :=
    ((hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩).mono
      Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  have h0_ut : IntegrableOn (fun x ↦ u x t) (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ x in Ioi (0 : ℝ), u₀ x) 0
      (b := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
    · exact (ContinuousOn.integrableOn_Icc
        (hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x (hx : x ∈ Icc 0 ((n : ℝ) + 1)) ↦ ⟨hx.1, ht⟩))).mono_set
        Ioc_subset_Icc_self
    · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hbnd := h_moment_bound (fun _ ↦ (1 : ℝ)) continuousOn_const
        (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num) ((n : ℝ) + 1) hn1 t ht
      rw [truncGenMoment_def, intervalIntegral.integral_of_le hn1.le] at hbnd
      rw [intervalIntegral.integral_of_le hn1.le]
      have heq_norm : (∫ x in Ioc 0 ((n : ℝ) + 1), ‖u x t‖) =
          ∫ x in Ioc 0 ((n : ℝ) + 1), 1 * u x t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hu.u_nonneg x hx.1.le t ht), one_mul]
      rw [heq_norm]
      refine hbnd.trans ?_
      rw [intervalIntegral.integral_of_le hn1.le]
      have heq0 : (∫ x in Ioc 0 ((n : ℝ) + 1), (1 : ℝ) * u₀ x) =
          ∫ x in Ioc 0 ((n : ℝ) + 1), u₀ x := by
        refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ one_mul _
      rw [heq0]
      exact setIntegral_mono_set h0_u₀ hu₀_nn Ioc_subset_Ioi_self.eventuallySubset
  have h1_ut : IntegrableOn (fun x ↦ x * u x t) (Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ x in Ioi (0 : ℝ), x * u₀ x) 0
      (b := fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
    · have hcont : ContinuousOn (fun x ↦ x * u x t) (Icc (0 : ℝ) ((n : ℝ) + 1)) :=
        continuousOn_id.mul
          (hu.u_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun x (hx : x ∈ Icc 0 ((n : ℝ) + 1)) ↦ ⟨hx.1, ht⟩))
      exact (ContinuousOn.integrableOn_Icc hcont).mono_set Ioc_subset_Icc_self
    · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hbnd := h_moment_bound (fun x ↦ x) continuousOn_id
        (fun _ hx ↦ hx) (fun _ _ _ _ ↦ le_rfl) ((n : ℝ) + 1) hn1 t ht
      rw [truncGenMoment_def, intervalIntegral.integral_of_le hn1.le] at hbnd
      rw [intervalIntegral.integral_of_le hn1.le]
      have heq_norm : (∫ x in Ioc 0 ((n : ℝ) + 1), ‖x * u x t‖) =
          ∫ x in Ioc 0 ((n : ℝ) + 1), x * u x t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1.le (hu.u_nonneg x hx.1.le t ht))]
      rw [heq_norm]
      refine hbnd.trans ?_
      rw [intervalIntegral.integral_of_le hn1.le]
      refine setIntegral_mono_set h1_u₀ ?_ Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nn] with x hx0 hfx
      exact mul_nonneg (mem_Ioi.mp hx0).le hfx
  have hut_inL1 : InL1Weighted (fun x ↦ u x t) := by
    rw [inL1Weighted_nonneg_iff_moments hut_aem hut_nn]
    have hm0 : momentENNReal (fun x _ ↦ u x t) 0 0 < ⊤ := by
      rw [momentENNReal_def, genMomentENNReal_lt_top_iff (by simpa using hut_aem)
        (by simpa using hut_nn)]
      simpa using h0_ut
    have hm1 : momentENNReal (fun x _ ↦ u x t) 1 0 < ⊤ := by
      have ha1 : AEMeasurable (fun x : ℝ ↦ x * u x t) (volume.restrict (Ioi 0)) :=
        aemeasurable_id.mul hut_aem
      have hn1 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u x t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hut_nn] with x hx0 hfx
        exact mul_nonneg (mem_Ioi.mp hx0).le hfx
      rw [momentENNReal_def, genMomentENNReal_lt_top_iff (by simpa using ha1)
        (by simpa using hn1)]
      simpa using h1_ut
    exact ⟨hm0, hm1⟩
  refine ⟨hut_inL1, ?_⟩
  rw [l1WeightedNorm_nonneg_eq_moments h0_ut h1_ut hut_nn,
    l1WeightedNorm_nonneg_eq_moments h0_u₀ h1_u₀ hu₀_nn,
    moment_zero_order, moment_one_order, moment_zero_order, moment_one_order,
    genMoment_def, genMoment_def, genMoment_def, genMoment_def]
  simp only [one_mul]
  have hle0 : (∫ x in Ioi (0 : ℝ), u x t) ≤ ∫ x in Ioi (0 : ℝ), u₀ x := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 h0_ut tendsto_id) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hbnd := h_moment_bound (fun _ ↦ (1 : ℝ)) continuousOn_const
      (fun _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ by norm_num) r hr t ht
    rw [truncGenMoment_def, intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_of_le hr.le] at hbnd
    rw [id_eq, intervalIntegral.integral_of_le hr.le]
    simp only [one_mul] at hbnd ⊢
    exact hbnd.trans (setIntegral_mono_set h0_u₀ hu₀_nn Ioc_subset_Ioi_self.eventuallySubset)
  have hle1 : (∫ x in Ioi (0 : ℝ), x * u x t) ≤ ∫ x in Ioi (0 : ℝ), x * u₀ x := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 h1_ut tendsto_id) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hbnd := h_moment_bound (fun x ↦ x) continuousOn_id
      (fun _ hx ↦ hx) (fun _ _ _ _ ↦ le_rfl) r hr t ht
    rw [truncGenMoment_def, intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_of_le hr.le] at hbnd
    rw [id_eq, intervalIntegral.integral_of_le hr.le]
    have hn1 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u₀ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nn] with x hx0 hfx
      exact mul_nonneg (mem_Ioi.mp hx0).le hfx
    exact hbnd.trans (setIntegral_mono_set h1_u₀ hn1 Ioc_subset_Ioi_self.eventuallySubset)
  linarith

/-- **Counterexample to the unguarded reverse direction of Proposition 3.4**: With $K \equiv 0$,
$u_0(x) = e^{-x} \in C^0(\overline{\mathbb{R}}_+) \cap L^1_1(\mathbb{R}_+)$, and $T = 1$,
modifying $u(x, t) = e^{-x}$ at the null set $\{x = 1\}$ by setting $u(1, t) = e^{-1} + 1$ yields
a weak solution on $[0, 1]$ that is not a classical solution (violating both `(C1)` continuity
and `(C2)` pointwise initial condition $u(1, 0) = u_0(1)$). -/
theorem weakSolution_not_imp_classicalSolution_counterexample :
    ∃ (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ IsCoagulationKernel K ∧
      ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn u₀ (Ici (0 : ℝ)) ∧ InL1Weighted u₀ ∧
      IsWeakSolution K u₀ T u ∧ ¬ IsClassicalSolution K u₀ T u := by
  let K : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u₀ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let u : ℝ → ℝ → ℝ := fun x _ ↦ if x = 1 then Real.exp (-1) + 1 else Real.exp (-x)
  have hu_ae : ∀ t : ℝ, (fun x ↦ u x t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] u₀ := by
    intro t
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
    simp only [mem_ofPred_eq, u, u₀] at hx
    by_contra hne
    exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  have hcoag_zero : ∀ x t : ℝ, coagOp K u x t = 0 := by
    intro x t
    simp only [coagOp_def, gainOp_def, lossOp_def, K, zero_mul, intervalIntegral.integral_zero,
      mul_zero, integral_zero, sub_self]
  have hu₀_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x :=
    ae_of_all _ fun x ↦ (Real.exp_pos (-x)).le
  have h0_u₀ : IntegrableOn u₀ (Ioi (0 : ℝ)) := by
    simpa [u₀] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have h1_u₀ : IntegrableOn (fun x ↦ x * u₀ x) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun x ↦ 2 * Real.exp (-(1 / 2 : ℝ) * x)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul 2
    refine hdom.mono'
      ((continuous_id.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
    have hexp_half : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
    have h1 : x ≤ 2 * Real.exp (x / 2) := by linarith
    have h2 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [← Real.exp_add]
      ring_nf
    calc x * Real.exp (-x) ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * (Real.exp (-x) * Real.exp (x / 2)) := by ring
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by rw [h2]
  have hu₀_aem : AEMeasurable u₀ (volume.restrict (Ioi (0 : ℝ))) :=
    (Real.continuous_exp.comp continuous_neg).aemeasurable
  have hu₀_inL1 : InL1Weighted u₀ := by
    rw [inL1Weighted_nonneg_iff_moments hu₀_aem hu₀_nn]
    refine ⟨?_, ?_⟩
    · rw [momentENNReal_def, genMomentENNReal_lt_top_iff (by simpa using hu₀_aem)
        (by simpa using hu₀_nn)]
      simpa using h0_u₀
    · have ha1 : AEMeasurable (fun x : ℝ ↦ x * u₀ x) (volume.restrict (Ioi 0)) :=
        aemeasurable_id.mul hu₀_aem
      have hn1 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u₀ x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nn] with x hx0 hfx
        exact mul_nonneg (mem_Ioi.mp hx0).le hfx
      rw [momentENNReal_def, genMomentENNReal_lt_top_iff (by simpa using ha1)
        (by simpa using hn1)]
      simpa using h1_u₀
  refine ⟨K, u₀, 1, u, zero_lt_one,
    ⟨locallyIntegrableOn_const 0, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl⟩,
    continuousOn_const, (Real.continuous_exp.comp continuous_neg).continuousOn, hu₀_inL1, ?_, ?_⟩
  · refine
      { u_meas := by
          have hm : Measurable (Function.uncurry u) :=
            Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
              measurable_const (Real.measurable_exp.comp measurable_fst.neg)
          exact hm.aestronglyMeasurable
        u_locInt_t := fun t _ r _ ↦
          (h0_u₀.mono_set Ioc_subset_Ioi_self).congr
            (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hu_ae t).symm)
        u_linfty := ⟨l1WeightedNorm u₀, ae_of_all _ fun t ↦ ?_⟩
        u_nonneg := ae_of_all _ fun p ↦ by
          dsimp only [u]
          split_ifs
          · linarith [Real.exp_pos (-1)]
          · exact (Real.exp_pos _).le
        gain_integrable := ae_of_all _ fun p ↦ by
          simp only [K, zero_mul, intervalIntegrable_const]
        loss_integrable := ae_of_all _ fun p ↦ by
          simp only [K, zero_mul, integrableOn_zero]
        gain_locInt := by
          have : Function.uncurry (gainOp K u) = fun _ ↦ 0 := by
            ext ⟨x, t⟩
            simp only [Function.uncurry_apply_pair, gainOp_def, K, zero_mul,
              intervalIntegral.integral_zero, mul_zero]
          rw [this]
          exact locallyIntegrableOn_const 0
        loss_locInt := by
          have : Function.uncurry (lossOp K u) = fun _ ↦ 0 := by
            ext ⟨x, t⟩
            simp only [Function.uncurry_apply_pair, lossOp_def, K, zero_mul, integral_zero]
          rw [this]
          exact locallyIntegrableOn_const 0
        weak_eq := fun b _ r hr t _ ↦ ?_ }
    · have hcongr : InL1Weighted (fun x ↦ u x t) ∧
          l1WeightedNorm (fun x ↦ u x t) = l1WeightedNorm u₀ := by
        have hae_w : (fun x ↦ (1 + x) * |u x t|) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
            fun x ↦ (1 + x) * |u₀ x| := by
          filter_upwards [hu_ae t] with x hx
          rw [hx]
        exact ⟨⟨hu₀_inL1.1.congr (hu_ae t).symm, hu₀_inL1.2.congr hae_w.symm⟩,
          integral_congr_ae hae_w⟩
      exact ⟨hcongr.1, hcongr.2.le⟩
    · rw [truncGenMoment_def, intervalIntegral.integral_of_le hr.le,
        intervalIntegral.integral_of_le hr.le]
      have h_int_eq : (∫ x in Ioc 0 r, b x * u x t) = ∫ x in Ioc 0 r, b x * u₀ x :=
        integral_congr_ae
          ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hu_ae t)).mono
            fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      have h_zero : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) = 0 := by
        simp [hcoag_zero]
      rw [h_int_eq, h_zero, add_zero]
  · intro hcl
    have h0 := hcl.init_eq 1 zero_le_one
    simp [u, u₀] at h0

/-- **Second counterexample to Proposition 3.4 (necessity of `(C3)`)**: Even when $u$ is a weak
solution on $[0, 1]$ satisfying `(C1)` ($u$ and $\partial_t u$ continuous on
$\overline{\mathbb{R}}_+ \times [0, 1]$), `(C2)` ($u(x, 0) = u_0(x)$), and `(C4)`
($\partial_t u = Q[u]$), condition `(C3)` can still fail. With $T = 1$,
$K(x, y) = \max(0, 1 - x)^2 y^2 + \max(0, 1 - y)^2 x^2$, and
$u(x, t) = u_0(x) = \max(0, x - 1)^2 / (1 + x)^5$, we have $Q[u] \equiv 0$, so $u$ is a
stationary weak solution that is $C^1$ in time with $u(\cdot, 0) = u_0$, yet
$\int_0^\infty K(0, y) u(y, 0)\,dy = \infty$, so $u$ is not a classical solution. -/
theorem weakSolution_C1_not_imp_classicalSolution_counterexample :
    ∃ (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ IsCoagulationKernel K ∧
      ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      ContinuousOn u₀ (Ici (0 : ℝ)) ∧ InL1Weighted u₀ ∧
      IsWeakSolution K u₀ T u ∧
      ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (u x) 0 (Icc (0 : ℝ) T) t ∧ coagOp K u x t = 0) ∧
      (∀ x ≥ 0, u x 0 = u₀ x) ∧
      ¬ IntegrableOn (fun y ↦ K 0 y * u y 0) (Ioi (0 : ℝ)) ∧
      ¬ IsClassicalSolution K u₀ T u := by
  let K : ℝ → ℝ → ℝ := fun x y ↦ (max 0 (1 - x)) ^ 2 * y ^ 2 + (max 0 (1 - y)) ^ 2 * x ^ 2
  let u₀ : ℝ → ℝ := fun x ↦ (max 0 (x - 1)) ^ 2 / (1 + x) ^ 5
  let u : ℝ → ℝ → ℝ := fun x _ ↦ u₀ x
  have hK_cont : ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    have hc : Continuous (Function.uncurry K) :=
      (((continuous_const.max (continuous_const.sub continuous_fst)).pow 2).mul
        (continuous_snd.pow 2)).add
        (((continuous_const.max (continuous_const.sub continuous_snd)).pow 2).mul
          (continuous_fst.pow 2))
    exact hc.continuousOn
  have hK_kernel : IsCoagulationKernel K :=
    { locallyIntegrable := hK_cont.locallyIntegrableOn (measurableSet_Ici.prod measurableSet_Ici)
      symm := fun x _ y _ ↦ by dsimp only [K]; ring
      nonneg := fun x _ y _ ↦ by dsimp only [K]; positivity }
  have hu₀_cont : ContinuousOn u₀ (Ici (0 : ℝ)) :=
    ((continuous_const.max (continuous_id.sub continuous_const)).pow 2).continuousOn.div
      ((continuous_const.add continuous_id).pow 5).continuousOn
      fun x hx ↦ pow_ne_zero 5 (by linarith [mem_Ici.mp hx])
  have hu_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    hu₀_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hu₀_inL1 : InL1Weighted u₀ := by
    refine ⟨(hu₀_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi, ?_⟩
    have hdom : IntegrableOn (fun x ↦ (x + 1) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
        ext x
        simp
      rw [← hpre]
      exact ((measurePreserving_add_right volume 1).integrableOn_comp_preimage
        (measurableEmbedding_addRight 1)).mpr h1
    refine hdom.mono'
      (((aestronglyMeasurable_const.add aestronglyMeasurable_id).mul
        ((hu₀_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).norm)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hx1 : 0 < 1 + x := by linarith
    have hu0_nn : 0 ≤ u₀ x := by dsimp only [u₀]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hx1.le (abs_nonneg _)), abs_of_nonneg hu0_nn]
    have hmax_le : max 0 (x - 1) ≤ 1 + x := max_le hx1.le (by linarith)
    have hsq : (max 0 (x - 1)) ^ 2 ≤ (1 + x) ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 (x - 1)) hmax_le 2
    have hpow5 : (1 + x) ^ 5 = (1 + x) ^ 3 * (1 + x) ^ 2 := by ring
    have hstep : (1 + x) * u₀ x ≤ ((1 + x) ^ (2 : ℕ))⁻¹ := by
      dsimp only [u₀]
      rw [hpow5]
      calc (1 + x) * ((max 0 (x - 1)) ^ 2 / ((1 + x) ^ 3 * (1 + x) ^ 2))
          ≤ (1 + x) * ((1 + x) ^ 2 / ((1 + x) ^ 3 * (1 + x) ^ 2)) := by
            gcongr
        _ = ((1 + x) ^ (2 : ℕ))⁻¹ := by
            field_simp [hx1.ne']
    calc (1 + x) * u₀ x ≤ ((1 + x) ^ (2 : ℕ))⁻¹ := hstep
      _ = ((x + 1) ^ (2 : ℕ))⁻¹ := by ring
      _ = ((x + 1) ^ (2 : ℝ))⁻¹ := by norm_cast
      _ = (x + 1) ^ (-2 : ℝ) := (Real.rpow_neg (by linarith) 2).symm
  have hprod_zero : ∀ x ≥ 0, ∀ y ≥ 0, ∀ t : ℝ, K x y * u x t * u y t = 0 := by
    intro x _ y _ t
    rcases le_or_gt x 1 with hx1 | hx1
    · have hux : u x t = 0 := by simp [u, u₀, max_eq_left (sub_nonpos.mpr hx1)]
      simp [hux]
    · rcases le_or_gt y 1 with hy1 | hy1
      · have huy : u y t = 0 := by simp [u, u₀, max_eq_left (sub_nonpos.mpr hy1)]
        simp [huy]
      · have hK0 : K x y = 0 := by
          simp [K, max_eq_left (sub_nonpos.mpr hx1.le), max_eq_left (sub_nonpos.mpr hy1.le)]
        simp [hK0]
  have hgain_prod_zero : ∀ x ≥ 0, ∀ y ∈ Icc (0 : ℝ) x, ∀ t : ℝ,
      K (x - y) y * u y t * u (x - y) t = 0 := by
    intro x _ y hy t
    calc K (x - y) y * u y t * u (x - y) t
        = K (x - y) y * u (x - y) t * u y t := by ring
      _ = 0 := hprod_zero (x - y) (sub_nonneg.mpr hy.2) y hy.1 t
  have hgain_zero : ∀ x ≥ 0, ∀ t : ℝ, gainOp K u x t = 0 := by
    intro x hx t
    rw [gainOp_def, intervalIntegral.integral_of_le hx]
    have h0 : (∫ y in Ioc 0 x, K (x - y) y * u y t * u (x - y) t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
        hgain_prod_zero x hx y (Ioc_subset_Icc_self hy) t
    rw [h0, mul_zero]
  have hloss_zero : ∀ x ≥ 0, ∀ t : ℝ, lossOp K u x t = 0 := by
    intro x hx t
    rw [lossOp_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      hprod_zero x hx y (mem_Ioi.mp hy).le t
  have hcoag_zero : ∀ x ≥ 0, ∀ t : ℝ, coagOp K u x t = 0 := by
    intro x hx t
    rw [coagOp_def, hgain_zero x hx t, hloss_zero x hx t, sub_self]
  have hnot_c3 : ¬ IntegrableOn (fun y ↦ K 0 y * u y 0) (Ioi (0 : ℝ)) := by
    intro hint
    have hint2 : IntegrableOn (fun y ↦ K 0 y * u y 0) (Ioi (2 : ℝ)) :=
      hint.mono_set (Ioi_subset_Ioi (by norm_num))
    have hlower : ∀ y ∈ Ioi (2 : ℝ), (4 / 81 : ℝ) * (1 + y)⁻¹ ≤ K 0 y * u y 0 := by
      intro y hy
      have hy2 : 2 < y := mem_Ioi.mp hy
      have hy1 : 0 < 1 + y := by linarith
      have hK0 : K 0 y = y ^ 2 := by
        dsimp only [K]
        rw [sub_zero, max_eq_right zero_le_one, one_pow, one_mul, zero_pow two_ne_zero,
          mul_zero, add_zero]
      have hu0 : u y 0 = (y - 1) ^ 2 / (1 + y) ^ 5 := by
        dsimp only [u, u₀]
        rw [max_eq_right (by linarith)]
      rw [hK0, hu0]
      have hy_lin : (2 / 3 : ℝ) * (1 + y) ≤ y := by linarith
      have hym1_lin : (1 / 3 : ℝ) * (1 + y) ≤ y - 1 := by linarith
      have hy_sq : ((2 / 3 : ℝ) * (1 + y)) ^ 2 ≤ y ^ 2 :=
        pow_le_pow_left₀ (by positivity) hy_lin 2
      have hym1_sq : ((1 / 3 : ℝ) * (1 + y)) ^ 2 ≤ (y - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hym1_lin 2
      have hnum : (4 / 81 : ℝ) * (1 + y) ^ 4 ≤ y ^ 2 * (y - 1) ^ 2 := by
        calc (4 / 81 : ℝ) * (1 + y) ^ 4
            = ((2 / 3 : ℝ) * (1 + y)) ^ 2 * ((1 / 3 : ℝ) * (1 + y)) ^ 2 := by ring
          _ ≤ y ^ 2 * (y - 1) ^ 2 :=
            mul_le_mul hy_sq hym1_sq (by positivity) (by positivity)
      calc (4 / 81 : ℝ) * (1 + y)⁻¹
          = ((4 / 81 : ℝ) * (1 + y) ^ 4) / (1 + y) ^ 5 := by field_simp [hy1.ne']
        _ ≤ y ^ 2 * ((y - 1) ^ 2 / (1 + y) ^ 5) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hnum (by positivity)
    have hint_inv : IntegrableOn (fun y ↦ (1 + y)⁻¹) (Ioi (2 : ℝ)) := by
      have hcont_inv : ContinuousOn (fun y : ℝ ↦ (4 / 81 : ℝ) * (1 + y)⁻¹) (Ioi (2 : ℝ)) :=
        continuousOn_const.mul
          ((continuous_const.add continuous_id).continuousOn.inv₀
            fun y hy ↦ by dsimp; linarith [mem_Ioi.mp hy])
      have h4 : IntegrableOn (fun y ↦ (4 / 81 : ℝ) * (1 + y)⁻¹) (Ioi (2 : ℝ)) := by
        refine hint2.mono' (hcont_inv.aestronglyMeasurable measurableSet_Ioi) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
        have hy1 : 0 < 1 + y := by linarith [mem_Ioi.mp hy]
        rw [Real.norm_of_nonneg (by positivity)]
        exact hlower y hy
      exact IntegrableOn.congr_fun (h4.const_mul (81 / 4 : ℝ))
        (fun y _ ↦ by ring) measurableSet_Ioi
    set M : ℝ := ∫ y in Ioi (2 : ℝ), (1 + y)⁻¹
    set R : ℝ := max 3 (Real.exp (M + Real.log 3 + 1))
    have hR2 : 2 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hftc : (∫ y in (2 : ℝ)..R, (1 + y)⁻¹) = Real.log (1 + R) - Real.log 3 := by
      have hd : ∀ y ∈ uIcc (2 : ℝ) R,
          HasDerivAt (fun z ↦ Real.log (1 + z)) (1 + y)⁻¹ y := by
        intro y hy
        rw [uIcc_of_le hR2.le] at hy
        have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
        simpa using ((hasDerivAt_id y).const_add (1 : ℝ)).log hy1
      have hci : IntervalIntegrable (fun y ↦ (1 + y)⁻¹) volume 2 R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR2.le]
        exact (continuous_const.add continuous_id).continuousOn.inv₀
          fun y hy ↦ by dsimp; linarith [hy.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
      norm_num
    have hbound : (∫ y in (2 : ℝ)..R, (1 + y)⁻¹) ≤ M := by
      rw [intervalIntegral.integral_of_le hR2.le]
      refine setIntegral_mono_set hint_inv ?_ Ioc_subset_Ioi_self.eventuallySubset
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
      have hy1 : 0 < 1 + y := by linarith [mem_Ioi.mp hy]
      positivity
    have hexp_le : Real.exp (M + Real.log 3 + 1) ≤ 1 + R := by
      linarith [le_max_right (3 : ℝ) (Real.exp (M + Real.log 3 + 1))]
    have hlog_ge : M + Real.log 3 + 1 ≤ Real.log (1 + R) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr hexp_le
    linarith
  refine ⟨K, u₀, 1, u, zero_lt_one, hK_kernel, hK_cont, hu₀_cont, hu₀_inL1, ?_, hu_cont,
    fun x hx t _ ↦ ⟨hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (u₀ x), hcoag_zero x hx t⟩,
    fun _ _ ↦ rfl, hnot_c3,
    fun hcl ↦ hnot_c3 (hcl.loss_integrable 0 le_rfl 0 ⟨le_rfl, zero_le_one⟩)⟩
  refine
    { u_meas := (hu_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Icc)
      u_locInt_t := fun _ _ r _ ↦
        (ContinuousOn.integrableOn_Icc (hu₀_cont.mono Icc_subset_Ici_self)).mono_set
          Ioc_subset_Icc_self
      u_linfty := ⟨l1WeightedNorm u₀, ae_of_all _ fun _ ↦ ⟨hu₀_inL1, le_rfl⟩⟩
      u_nonneg := ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc)
        fun p hp ↦ by
          dsimp only [u, u₀]
          have : 0 < 1 + p.1 := by linarith [mem_Ioi.mp hp.1]
          positivity
      gain_integrable := ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc)
        fun p hp ↦ by
          have hx : 0 ≤ p.1 := (mem_Ioi.mp hp.1).le
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
          exact integrableOn_zero.congr_fun
            (fun y hy ↦ (hgain_prod_zero p.1 hx y (Ioc_subset_Icc_self hy) p.2).symm)
            measurableSet_Ioc
      loss_integrable := ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc)
        fun p hp ↦ integrableOn_zero.congr_fun
          (fun y hy ↦ (hprod_zero p.1 (mem_Ioi.mp hp.1).le y (mem_Ioi.mp hy).le p.2).symm)
          measurableSet_Ioi
      gain_locInt := fun _ _ ↦
        ⟨Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, self_mem_nhdsWithin,
          integrableOn_zero.congr_fun (fun q hq ↦ (hgain_zero q.1 hq.1 q.2).symm)
            (measurableSet_Ici.prod measurableSet_Icc)⟩
      loss_locInt := fun _ _ ↦
        ⟨Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, self_mem_nhdsWithin,
          integrableOn_zero.congr_fun (fun q hq ↦ (hloss_zero q.1 hq.1 q.2).symm)
            (measurableSet_Ici.prod measurableSet_Icc)⟩
      weak_eq := fun b _ r hr t _ ↦ ?_ }
  have h0 : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) = 0 := by
    have hcongr : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) =
        ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [intervalIntegral.integral_of_le hr.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hcoag_zero x hx.1.le s, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h0, add_zero]
  rfl

/-- **Proposition 3.4 (repaired equivalence)**: Under the standing hypotheses of Proposition 3.4
together with `(C1)` and `(C3)` (which are explicitly assumed in the reverse direction of the
paper's proof), a function $u$ is a classical solution on $[0, T]$ if and only if it is a weak
solution on $[0, T]$. -/
theorem classicalSolution_iff_weakSolution_of_C1_C3 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K)
    (hK_cont : ContinuousOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (hu₀_cont : ContinuousOn u₀ (Ici (0 : ℝ))) (hu₀_inL1 : InL1Weighted u₀)
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T))
    (hloss_int : ∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun y ↦ K x y * u y t) (Ioi (0 : ℝ)))
    (hloss_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in Ioi (0 : ℝ), K p.1 y * u y p.2)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)) :
    IsClassicalSolution K u₀ T u ↔ IsWeakSolution K u₀ T u := by
  refine ⟨classicalSolution_imp_weakSolution hT hK hK_cont hu₀_inL1, fun hu_weak ↦ ?_⟩
  have hu_nonneg : ∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ u x t := by
    intro x₀ hx₀ t₀ ht₀
    by_contra hlt
    push Not at hlt
    have hopen : {p : ℝ × ℝ | Function.uncurry u p < 0} ∈
        𝓝[Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T] (x₀, t₀) :=
      (hu_cont (x₀, t₀) ⟨hx₀, ht₀⟩).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen
    set r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    have hr_def : r = δ / 2 := rfl
    set a₁ : ℝ := max 0 (x₀ - r)
    set b₁ : ℝ := x₀ + r
    set a₂ : ℝ := max 0 (t₀ - r)
    set b₂ : ℝ := min T (t₀ + r)
    have hab₁ : a₁ < b₁ := by
      simp only [a₁, b₁, max_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hab₂ : a₂ < b₂ := by
      simp only [a₂, b₂, lt_min_iff, max_lt_iff]
      exact ⟨⟨hT, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
    have hbox_sub : Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ ⊆ Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine ⟨lt_of_le_of_lt (le_max_left 0 (x₀ - r)) hx.1,
        (le_max_left 0 (t₀ - r)).trans ht.1.le,
        ht.2.le.trans (min_le_left T (t₀ + r))⟩
    have hbox_ball : Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ ⊆
        Metric.ball (x₀, t₀) δ ∩ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hmem := hbox_sub ⟨hx, ht⟩
      refine ⟨?_, Ioi_subset_Ici_self hmem.1, hmem.2⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      have hx_lo : x₀ - r < x := (le_max_right 0 (x₀ - r)).trans_lt hx.1
      have ht_lo : t₀ - r < t := (le_max_right 0 (t₀ - r)).trans_lt ht.1
      have ht_hi : t < t₀ + r := ht.2.trans_le (min_le_right T (t₀ + r))
      dsimp only at hx ht ⊢
      exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
    have hbox_null : (volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T))
        (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hu_weak.u_nonneg)
      have hneg : u p.1 p.2 < 0 := hball (hbox_ball hp)
      exact not_le.mpr hneg
    rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_left.mpr hbox_sub, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo] at hbox_null
    have hne_zero : ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab₁)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab₂)).ne'
    exact hne_zero hbox_null
  have hgain_cont := gainOp_continuousOn_of_C1 hK_cont hu_cont
  have hloss_op_cont := lossOp_continuousOn_of_C1_C3 hu_cont hloss_cont
  have hcoag_cont : ContinuousOn (Function.uncurry (coagOp K u))
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) :=
    hgain_cont.sub hloss_op_cont
  have h_int_form : ∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
      u x t = u₀ x + ∫ s in (0 : ℝ)..t, coagOp K u x s := by
    intro x hx t ht
    let g : ℝ → ℝ := fun y ↦ u₀ y + ∫ s in (0 : ℝ)..t, coagOp K u y s
    have hg_cont : ContinuousOn g (Ici (0 : ℝ)) := by
      refine hu₀_cont.add ?_
      intro x₀ hx₀
      have hcomp : IsCompact (Icc (0 : ℝ) (x₀ + 1) ×ˢ Icc (0 : ℝ) t) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
        (hcoag_cont.mono (prod_mono Icc_subset_Ici_self (Icc_subset_Icc le_rfl ht.2)))
      have hmem_nhds : Icc (0 : ℝ) (x₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] x₀ := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (x₀ + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hmem_nhds] with y hy
        have hcs : ContinuousOn (fun s ↦ coagOp K u y s) (uIoc 0 t) := by
          rw [uIoc_of_le ht.1]
          exact hcoag_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun s hs ↦ ⟨hy.1, ⟨hs.1.le, hs.2.trans ht.2⟩⟩
        exact hcs.aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hmem_nhds] with y hy
        refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        exact (hM (y, s) ⟨hy, Ioc_subset_Icc_self hs⟩).trans (le_max_left M 0)
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        exact hcoag_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun y hy ↦ ⟨hy, ⟨hs.1.le, hs.2.trans ht.2⟩⟩) x₀ hx₀
    have h_prim_eq : ∀ r > 0,
        (∫ y in (0 : ℝ)..r, u y t) = ∫ y in (0 : ℝ)..r, g y := by
      intro r hr
      have hw := hu_weak.weak_eq (fun _ ↦ 1) continuousOn_const r hr t ht
      simp only [truncGenMoment_def, one_mul] at hw
      have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ coagOp K u p.1 p.2)
          (Ioc 0 r ×ˢ Ioc 0 t) := by
        have hcomp : IsCompact (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) t) := isCompact_Icc.prod isCompact_Icc
        have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ coagOp K u p.1 p.2)
            (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) t) :=
          hcoag_cont.mono (prod_mono Icc_subset_Ici_self (Icc_subset_Icc le_rfl ht.2))
        exact ((hcp.locallyIntegrableOn
          (measurableSet_Icc.prod measurableSet_Icc)).integrableOn_isCompact hcomp).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hswap : (∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..r, coagOp K u y s) =
          ∫ y in (0 : ℝ)..r, ∫ s in (0 : ℝ)..t, coagOp K u y s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hr.le]
        simp_rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le ht.1]
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_int
        exact (integral_integral_swap hprod_int).symm
      have hi1 : IntegrableOn u₀ (Ioc 0 r) :=
        (ContinuousOn.integrableOn_Icc (hu₀_cont.mono Icc_subset_Ici_self)).mono_set
          Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun y ↦ ∫ s in (0 : ℝ)..t, coagOp K u y s) (Ioc 0 r) := by
        have hg_sub : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..t, coagOp K u y s) (Icc (0 : ℝ) r) := by
          refine (hg_cont.sub hu₀_cont).mono Icc_subset_Ici_self |>.congr fun y _ ↦ ?_
          simp [g]
        exact (ContinuousOn.integrableOn_Icc hg_sub).mono_set Ioc_subset_Icc_self
      rw [hw, hswap, intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
        intervalIntegral.integral_of_le hr.le, ← integral_add hi1 hi2]
    have h_pos_eq : ∀ r > 0, u r t = g r := by
      intro r hr
      let uExt : ℝ → ℝ := fun y ↦ u (max y 0) t
      let gExt : ℝ → ℝ := fun y ↦ g (max y 0)
      have huExt_cont : Continuous uExt :=
        (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨hy, ht⟩).comp_continuous (continuous_id.max continuous_const)
          fun _ ↦ le_max_right _ _
      have hgExt_cont : Continuous gExt :=
        hg_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
      have hd1 : HasDerivAt (fun R ↦ ∫ y in (0 : ℝ)..R, uExt y) (uExt r) r :=
        intervalIntegral.integral_hasDerivAt_right (huExt_cont.intervalIntegrable 0 r)
          (huExt_cont.stronglyMeasurableAtFilter volume (𝓝 r)) huExt_cont.continuousAt
      have hd2 : HasDerivAt (fun R ↦ ∫ y in (0 : ℝ)..R, gExt y) (gExt r) r :=
        intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 r)
          (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hgExt_cont.continuousAt
      have hev : (fun R ↦ ∫ y in (0 : ℝ)..R, uExt y) =ᶠ[𝓝 r]
          fun R ↦ ∫ y in (0 : ℝ)..R, gExt y := by
        filter_upwards [Ioi_mem_nhds hr] with R hR
        have eq1 : (∫ y in (0 : ℝ)..R, uExt y) = ∫ y in (0 : ℝ)..R, u y t := by
          rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
          simp [uExt, max_eq_left hy.1.le]
        have eq2 : (∫ y in (0 : ℝ)..R, gExt y) = ∫ y in (0 : ℝ)..R, g y := by
          rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
          simp [gExt, max_eq_left hy.1.le]
        rw [eq1, eq2, h_prim_eq R hR]
      have huniq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      simpa [uExt, gExt, max_eq_left hr.le] using huniq
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hu0_c : ContinuousWithinAt (fun y ↦ u y t) (Ioi (0 : ℝ)) 0 :=
        ((hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨hy, ht⟩) 0 le_rfl).mono Ioi_subset_Ici_self
      have hg0_c : ContinuousWithinAt g (Ioi (0 : ℝ)) 0 :=
        (hg_cont 0 le_rfl).mono Ioi_subset_Ici_self
      have hev0 : (fun y ↦ u y t) =ᶠ[𝓝[Ioi (0 : ℝ)] 0] g :=
        eventually_of_mem self_mem_nhdsWithin fun y hy ↦ h_pos_eq y hy
      exact tendsto_nhds_unique (hu0_c.tendsto.congr' hev0) hg0_c.tendsto
    · exact h_pos_eq x hx_pos
  refine
    { u_cont := hu_cont
      u_nonneg := hu_nonneg
      hasDeriv_t := ⟨coagOp K u, hcoag_cont, fun x hx t ht ↦ ?_, fun _ _ _ _ ↦ rfl⟩
      init_eq := fun x hx ↦ by
        have h0 := h_int_form x hx 0 (left_mem_Icc.mpr hT.le)
        simpa using h0
      loss_integrable := hloss_int
      loss_cont := hloss_cont }
  let cExt : ℝ → ℝ := fun s ↦ coagOp K u x (max 0 (min s T))
  have hcExt_cont : Continuous cExt :=
    (hcoag_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hx, hs⟩).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hd_full : HasDerivAt (fun τ ↦ u₀ x + ∫ s in (0 : ℝ)..τ, cExt s) (cExt t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hcExt_cont.intervalIntegrable 0 t)
      (hcExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hcExt_cont.continuousAt).const_add (u₀ x)
  have hd_within : HasDerivWithinAt (fun τ ↦ u₀ x + ∫ s in (0 : ℝ)..τ, cExt s)
      (coagOp K u x t) (Icc (0 : ℝ) T) t := by
    have hct : cExt t = coagOp K u x t := by
      simp [cExt, min_eq_left ht.2, max_eq_right ht.1]
    rw [← hct]
    exact hd_full.hasDerivWithinAt
  refine hd_within.congr (fun τ hτ ↦ ?_) ?_
  · rw [h_int_form x hx τ hτ]
    congr 1
    rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp [cExt, min_eq_left (hs.2.trans hτ.2), max_eq_right hs.1.le]
  · rw [h_int_form x hx t ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp [cExt, min_eq_left (hs.2.trans ht.2), max_eq_right hs.1.le]

end ClassicalWeakEquivalence

end Papers.arxiv_2506_08017
