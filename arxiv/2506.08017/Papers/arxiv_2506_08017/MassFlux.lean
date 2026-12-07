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

public import Papers.arxiv_2506_08017.EquivalenceAndFlux
public import Papers.arxiv_2506_08017.MomentIdentities

import Mathlib.MeasureTheory.Integral.Prod

/-!
# ELMP Weak Solution Equivalence, Mass Flux, and Exact Exponential Witness

This module formalizes the remaining results of Section 3 of Kimura and Miyata
(`arXiv:2506.08017v1`): the equivalence between global weak solutions and the
Escobedo--Lauren\c{c}ot--Mischler--Perthame formulation (Proposition 3.5), the mass flux
$J[u](x, t)$ and its finiteness and moment-transport identities (Equation 3.4 and
Proposition 3.6), and the explicit self-similar exponential solution for $K \equiv 1$,
$u_0(x) = e^{-x}$ establishing joint non-vacuity of the classical and weak solution classes.

## Main declarations

* `Papers.«arxiv-2506.08017».weakSolution_iff_elmpWeakSolution`: Proposition 3.5 (`\label{wsprop}`).
* `Papers.«arxiv-2506.08017».massFlux_bound`: Proposition 3.6(1) (`\label{weaksolprop}`).
* `Papers.«arxiv-2506.08017».massFlux_eq_neg_integral_coagOp`: Proposition 3.6(2).
* `Papers.«arxiv-2506.08017».integral_massFlux_eq_sub_truncMoment` and
  `Papers.«arxiv-2506.08017».integral_massFlux_eq_integral_sub`: Proposition 3.6(3).
* `Papers.«arxiv-2506.08017».constKernel`, `Papers.«arxiv-2506.08017».expInit`,
  `Papers.«arxiv-2506.08017».expSolution`,
  `Papers.«arxiv-2506.08017».expSolution_isClassicalSolution`,
  `Papers.«arxiv-2506.08017».expSolution_isClassicalSolution_on`,
  `Papers.«arxiv-2506.08017».expSolution_isGlobalWeakSolution`, and
  `Papers.«arxiv-2506.08017».expSolution_isGlobalWeakSolution_on`: exact non-vacuity witness.

## Source correspondence

* Proposition `\ref{wsprop}` (`Kimura-Miyata-SCE-v2.tex`, lines 380--423):
  `weakSolution_iff_elmpWeakSolution`.
* Proposition `\ref{weaksolprop}` (`Kimura-Miyata-SCE-v2.tex`, lines 433--498): `massFlux_bound`,
  `massFlux_eq_neg_integral_coagOp`, `integral_massFlux_eq_sub_truncMoment`,
  `integral_massFlux_eq_integral_sub`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval ContDiff Polynomial

section ELMPEquivalence

private theorem polynomial_eval_contDiff (p : ℝ[X]) : ContDiff ℝ ∞ (fun x ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (contDiff_const.mul (contDiff_id.pow n) : ContDiff ℝ ∞ fun x : ℝ ↦ a * x ^ n)

/-- **Proposition 3.5 (`\label{wsprop}`)**: For $u_0 \in L^1_1(\mathbb{R}_+)$, a function $u$ is a
global weak solution to the SCE on $\overline{\mathbb{R}}_+$ if and only if $u$ satisfies the
Escobedo--Lauren\c{c}ot--Mischler--Perthame conditions `(E1)`--`(E4)`. -/
theorem weakSolution_iff_elmpWeakSolution {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu₀_inL1 : InL1Weighted u₀) :
    IsGlobalWeakSolution K u₀ u ↔ IsELMPWeakSolution K u₀ u := by
  have h0_u₀ : IntegrableOn u₀ (Ioi (0 : ℝ)) := by
    refine hu₀_inL1.2.mono' hu₀_inL1.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    nlinarith [mem_Ioi.mp hx, abs_nonneg (u₀ x)]
  constructor
  · intro hu
    have hunion : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) =
        ⋃ n : ℕ, Ioi (0 : ℝ) ×ˢ Ioc (0 : ℝ) ((n : ℝ) + 1) := by
      ext ⟨x, s⟩
      simp only [mem_prod, mem_Ioi, mem_iUnion, mem_Ioc]
      refine ⟨fun ⟨hx, hs⟩ ↦ ?_, fun ⟨n, hx, hs0, _⟩ ↦ ⟨hx, hs0⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt s
      exact ⟨n, hx, hs, by linarith⟩
    refine
      { u_meas := fun T hT ↦ (hu T hT).u_meas
        u_locInt_t := fun t ht r hr ↦ (hu (t + 1) (by linarith)).u_locInt_t t
          ⟨ht, by linarith⟩ r hr
        E1 := fun T hT ↦ (hu T hT).u_linfty
        E2 := by
          rw [hunion, ae_restrict_iUnion_iff]
          exact fun n ↦ ae_restrict_of_ae_restrict_of_subset
            (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
            (hu ((n : ℝ) + 1) (by positivity)).u_nonneg
        E3_gain_integrable := by
          rw [hunion, ae_restrict_iUnion_iff]
          exact fun n ↦ ae_restrict_of_ae_restrict_of_subset
            (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
            (hu ((n : ℝ) + 1) (by positivity)).gain_integrable
        E3_loss_integrable := by
          rw [hunion, ae_restrict_iUnion_iff]
          exact fun n ↦ ae_restrict_of_ae_restrict_of_subset
            (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
            (hu ((n : ℝ) + 1) (by positivity)).loss_integrable
        E3_gain := ?_
        E3_loss := ?_
        E4 := fun φ hφ_smooth hφ_supp t ht ↦ ?_ }
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      let T : ℝ := t + 1
      have hT : 0 < T := by dsimp [T]; linarith
      have hnhds : Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x, t) := by
        rw [mem_nhdsWithin]
        refine ⟨{q : ℝ × ℝ | q.2 < T}, isOpen_lt continuous_snd continuous_const,
          mem_ofPred_eq.mpr (by dsimp [T]; linarith), fun q hq ↦ ⟨hq.2.1, ⟨hq.2.2, hq.1.le⟩⟩⟩
      exact ((hu T hT).gain_locInt (x, t) ⟨hx, ⟨ht0, by dsimp [T]; linarith⟩⟩).filter_mono
        (nhdsWithin_le_of_mem hnhds)
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      let T : ℝ := t + 1
      have hT : 0 < T := by dsimp [T]; linarith
      have hnhds : Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x, t) := by
        rw [mem_nhdsWithin]
        refine ⟨{q : ℝ × ℝ | q.2 < T}, isOpen_lt continuous_snd continuous_const,
          mem_ofPred_eq.mpr (by dsimp [T]; linarith), fun q hq ↦ ⟨hq.2.1, ⟨hq.2.2, hq.1.le⟩⟩⟩
      exact ((hu T hT).loss_locInt (x, t) ⟨hx, ⟨ht0, by dsimp [T]; linarith⟩⟩).filter_mono
        (nhdsWithin_le_of_mem hnhds)
    · obtain ⟨B, hB⟩ := hφ_supp.bddAbove
      let r : ℝ := max B 1 + 1
      have hr : 0 < r := by dsimp [r]; linarith [le_max_right B 1]
      have hφ_zero : ∀ x ≥ r, φ x = 0 := by
        intro x hx
        by_contra hne
        have hmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
        have hle : x ≤ B := hB hmem
        have hBr : B + 1 ≤ max B 1 + 1 := by linarith [le_max_left B 1]
        have hrx : max B 1 + 1 ≤ x := hx
        linarith
      let T : ℝ := t + 1
      have hT : 0 < T := by dsimp [T]; linarith
      have hw := (hu T hT).weak_eq φ hφ_smooth.continuous.continuousOn r hr t
        ⟨ht, by dsimp [T]; linarith⟩
      rw [truncGenMoment_def, intervalIntegral.integral_of_le hr.le,
        intervalIntegral.integral_of_le hr.le] at hw
      have h_split_Ioi : ∀ (g : ℝ → ℝ), (∀ x ≥ r, g x = 0) →
          (∫ x in Ioi (0 : ℝ), g x) = ∫ x in Ioc 0 r, g x := by
        intro g hg
        have hind : (Ioc 0 r).indicator g =ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))] g := by
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
          by_cases hxr : x ≤ r
          · exact indicator_of_mem (mem_Ioc.mpr ⟨hx, hxr⟩) g
          · push Not at hxr
            rw [indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 hxr), hg x hxr.le]
        rw [← integral_congr_ae hind, setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr Ioc_subset_Ioi_self]
      rw [h_split_Ioi (fun x ↦ φ x * u x t) (fun x hx ↦ by rw [hφ_zero x hx, zero_mul]),
        h_split_Ioi (fun x ↦ φ x * u₀ x) (fun x hx ↦ by rw [hφ_zero x hx, zero_mul]),
        hw]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [intervalIntegral.integral_of_le hr.le]
      exact (h_split_Ioi (fun x ↦ φ x * coagOp K u x s)
        (fun x hx ↦ by rw [hφ_zero x hx, zero_mul])).symm
  · intro hE T hT
    refine
      { u_meas := hE.u_meas T hT
        u_locInt_t := fun t ht r hr ↦ hE.u_locInt_t t ht.1 r hr
        u_linfty := hE.E1 T hT
        u_nonneg := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.prod_restrict]
          exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl Ioo_subset_Ioi_self)
            hE.E2
        gain_integrable := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.prod_restrict]
          exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl Ioo_subset_Ioi_self)
            hE.E3_gain_integrable
        loss_integrable := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.prod_restrict]
          exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl Ioo_subset_Ioi_self)
            hE.E3_loss_integrable
        gain_locInt := LocallyIntegrableOn.mono_set hE.E3_gain
          (Set.prod_mono Subset.rfl Icc_subset_Ici_self)
        loss_locInt := LocallyIntegrableOn.mono_set hE.E3_loss
          (Set.prod_mono Subset.rfl Icc_subset_Ici_self)
        weak_eq := fun b hb r hr t ht ↦ ?_ }
    · let bExt : ℝ → ℝ := fun x ↦ b (max x 0)
      have hbExt : Continuous bExt :=
        hb.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
      obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hbExt.continuousOn : ContinuousOn bExt (Icc (-1) (r + 1)))
      let M : ℝ := max Mb 0 + 1
      have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right Mb 0]
      let pSeq : ℕ → ℝ[X] := fun n ↦
        (exists_polynomial_near_of_continuousOn (-1) (r + 1) bExt hbExt.continuousOn
          (1 / ((n : ℝ) + 1)) (by positivity)).choose
      have hpSeq_spec : ∀ (n : ℕ) (x : ℝ), x ∈ Icc (-1) (r + 1) →
          |(pSeq n).eval x - bExt x| < 1 / ((n : ℝ) + 1) := fun n x hx ↦
        (exists_polynomial_near_of_continuousOn (-1) (r + 1) bExt hbExt.continuousOn
          (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec x hx
      let χSeq : ℕ → ContDiffBump (r / 2) := fun n ↦
        { rIn := r / 2 + 1 / ((n : ℝ) + 2)
          rOut := r / 2 + 2 / ((n : ℝ) + 2)
          rIn_pos := by positivity
          rIn_lt_rOut := by
            have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 2 / ((n : ℝ) + 2) :=
              div_lt_div_of_pos_right one_lt_two (by positivity)
            linarith }
      let φSeq : ℕ → ℝ → ℝ := fun n x ↦ (pSeq n).eval x * χSeq n x
      have hφ_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (φSeq n) := fun n ↦
        (polynomial_eval_contDiff (pSeq n)).mul (χSeq n).contDiff
      have hφ_supp : ∀ n : ℕ, HasCompactSupport (φSeq n) := fun n ↦
        (χSeq n).hasCompactSupport.mul_left
      have hφ_supp_sub : ∀ (n : ℕ) (x : ℝ), r + 1 < x → φSeq n x = 0 := by
        intro n x hx
        have hdist : (χSeq n).rOut ≤ dist x (r / 2) := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have h2 : 2 / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          dsimp [χSeq]
          linarith
        simp [φSeq, (χSeq n).zero_of_le_dist hdist]
      have hφ_bound : ∀ (n : ℕ) (x : ℝ), 0 < x → |φSeq n x| ≤ M := by
        intro n x hx
        by_cases hxr : x ≤ r + 1
        · have hx_mem : x ∈ Icc (-1) (r + 1) := ⟨by linarith, hxr⟩
          have hp_lt := hpSeq_spec n x hx_mem
          have hb_le : |bExt x| ≤ Mb := hMb x hx_mem
          have hp_le : |(pSeq n).eval x| ≤ M := by
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) n]
            have habs : |(pSeq n).eval x| ≤ |(pSeq n).eval x - bExt x| + |bExt x| := by
              simpa using abs_add_le ((pSeq n).eval x - bExt x) (bExt x)
            dsimp [M]
            linarith [le_max_left Mb 0]
          have hχ_le : |χSeq n x| ≤ 1 := by
            rw [abs_of_nonneg (χSeq n).nonneg]
            exact (χSeq n).le_one
          dsimp [φSeq]
          rw [abs_mul]
          nlinarith [abs_nonneg ((pSeq n).eval x), abs_nonneg (χSeq n x)]
        · push Not at hxr
          rw [hφ_supp_sub n x hxr, abs_zero]
          exact hM_pos.le
      have hφ_lim : ∀ x ∈ Ioi (0 : ℝ),
          Tendsto (fun n ↦ φSeq n x) atTop (nhds ((Ioc 0 r).indicator b x)) := by
        intro x hx
        by_cases hxr : x ≤ r
        · have h_one : ∀ n : ℕ, χSeq n x = 1 := by
            intro n
            refine (χSeq n).one_of_mem_closedBall ?_
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            dsimp [χSeq]
            constructor <;> linarith [mem_Ioi.mp hx, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
          have h_eq : (fun n ↦ φSeq n x) = fun n ↦ (pSeq n).eval x := by
            ext n
            simp [φSeq, h_one n]
          rw [h_eq, indicator_of_mem (mem_Ioc.mpr ⟨hx, hxr⟩), tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat)
          rw [Real.norm_eq_abs]
          have hb_eq : bExt x = b x := by simp [bExt, max_eq_left (mem_Ioi.mp hx).le]
          rw [← hb_eq]
          exact (hpSeq_spec n x ⟨by linarith [mem_Ioi.mp hx], by linarith⟩).le
        · push Not at hxr
          rw [indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 hxr)]
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (2 / (x - r))) fun n hn ↦ ?_
          have hdist : (χSeq n).rOut ≤ dist x (r / 2) := by
            rw [Real.dist_eq, abs_of_pos (by linarith [mem_Ioi.mp hx])]
            have h2 : 2 / ((n : ℝ) + 2) ≤ x - r := by
              rw [div_le_iff₀ (by positivity)]
              have hceil : 2 / (x - r) ≤ (n : ℝ) := (Nat.ceil_le).mp hn
              rw [div_le_iff₀ (sub_pos.mpr hxr)] at hceil
              nlinarith [sub_pos.mpr hxr]
            dsimp [χSeq]
            linarith
          simp [φSeq, (χSeq n).zero_of_le_dist hdist]
      have h_restrict_Ioi : ∀ (n : ℕ) (g : ℝ → ℝ),
          (∫ x in Ioi (0 : ℝ), φSeq n x * g x) = ∫ x in Ioc 0 (r + 1), φSeq n x * g x := by
        intro n g
        have hind : (Ioc 0 (r + 1)).indicator (fun x ↦ φSeq n x * g x)
            =ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))] fun x ↦ φSeq n x * g x := by
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
          by_cases hxr1 : x ≤ r + 1
          · exact indicator_of_mem (mem_Ioc.mpr ⟨hx, hxr1⟩) _
          · push Not at hxr1
            dsimp only
            rw [indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 hxr1),
              hφ_supp_sub n x hxr1, zero_mul]
        rw [← integral_congr_ae hind, setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr Ioc_subset_Ioi_self]
      have h_lim_on_Ioi : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioc 0 (r + 1)) →
          Tendsto (fun n ↦ ∫ x in Ioi (0 : ℝ), φSeq n x * g x) atTop
            (nhds (∫ x in (0 : ℝ)..r, b x * g x)) := by
        intro g hg
        have h_lim_rhs : (∫ x in (0 : ℝ)..r, b x * g x) =
            ∫ x in Ioc 0 (r + 1), (Ioc 0 r).indicator b x * g x := by
          rw [intervalIntegral.integral_of_le hr.le]
          have hsub : Ioc 0 r ⊆ Ioc 0 (r + 1) := Ioc_subset_Ioc_right (by linarith)
          rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc,
            inter_eq_right.mpr hsub]
          exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp [indicator_apply]
        simp_rw [h_restrict_Ioi]
        rw [h_lim_rhs]
        refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ M * ‖g x‖)
          (Eventually.of_forall fun n ↦ ((hφ_smooth n).continuous.aestronglyMeasurable.mul
            hg.aestronglyMeasurable))
          (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
          (hg.norm.const_mul M)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            (hφ_lim x hx.1).mul_const (g x))
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφ_bound n x hx.1) (norm_nonneg _)
      have h_ut_int : IntegrableOn (fun x ↦ u x t) (Ioc 0 (r + 1)) :=
        hE.u_locInt_t t ht.1 (r + 1) (by linarith)
      have h_u0_int : IntegrableOn u₀ (Ioc 0 (r + 1)) :=
        h0_u₀.mono_set Ioc_subset_Ioi_self
      have h_coag_prod : IntegrableOn (Function.uncurry (coagOp K u))
          (Ioc 0 (r + 1) ×ˢ Ioc 0 t) := by
        have hcomp : IsCompact (Icc (0 : ℝ) (r + 1) ×ˢ Icc (0 : ℝ) t) :=
          isCompact_Icc.prod isCompact_Icc
        have hsub : Icc (0 : ℝ) (r + 1) ×ˢ Icc (0 : ℝ) t ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
          Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self
        have hg := (hE.E3_gain.mono_set hsub).integrableOn_isCompact hcomp
        have hl := (hE.E3_loss.mono_set hsub).integrableOn_isCompact hcomp
        exact (hg.sub hl).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have h_coag_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
          IntegrableOn (fun x ↦ coagOp K u x s) (Ioc 0 (r + 1)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_coag_prod
        exact Integrable.prod_left_ae h_coag_prod
      have h_time_lim : Tendsto
          (fun n ↦ ∫ s in (0 : ℝ)..t, ∫ x in Ioi (0 : ℝ), φSeq n x * coagOp K u x s) atTop
          (nhds (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s)) := by
        simp_rw [intervalIntegral.integral_of_le ht.1, h_restrict_Ioi]
        have h_dom_s : IntegrableOn
            (fun s ↦ M * ∫ x in Ioc 0 (r + 1), ‖coagOp K u x s‖) (Ioc 0 t) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_coag_prod
          exact h_coag_prod.integral_norm_prod_right.const_mul M
        refine tendsto_integral_filter_of_dominated_convergence
          (fun s ↦ M * ∫ x in Ioc 0 (r + 1), ‖coagOp K u x s‖)
          (Eventually.of_forall fun n ↦ ?_)
          (Eventually.of_forall fun n ↦ ?_)
          h_dom_s
          ?_
        · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_coag_prod
          have hprod_n : Integrable (fun p : ℝ × ℝ ↦ φSeq n p.1 * coagOp K u p.1 p.2)
              ((volume.restrict (Ioc 0 (r + 1))).prod (volume.restrict (Ioc 0 t))) := by
            refine h_coag_prod.bdd_mul (c := M)
              ((hφ_smooth n).continuous.comp continuous_fst).aestronglyMeasurable ?_
            rw [Measure.prod_restrict]
            refine ae_restrict_of_forall_mem
              (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
            rw [Real.norm_eq_abs]
            exact hφ_bound n p.1 hp.1.1
          exact hprod_n.integral_prod_right.aestronglyMeasurable
        · filter_upwards [h_coag_ae] with s hs
          calc ‖∫ x in Ioc 0 (r + 1), φSeq n x * coagOp K u x s‖
              ≤ ∫ x in Ioc 0 (r + 1), ‖φSeq n x * coagOp K u x s‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x in Ioc 0 (r + 1), M * ‖coagOp K u x s‖ := by
                refine setIntegral_mono_on (hs.norm.const_mul M |>.mono'
                  (((hφ_smooth n).continuous.aestronglyMeasurable.mul
                    hs.aestronglyMeasurable).norm)
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_))
                  (hs.norm.const_mul M) measurableSet_Ioc fun x hx ↦ ?_
                · rw [norm_norm, norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (hφ_bound n x hx.1) (norm_nonneg _)
                · rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (hφ_bound n x hx.1) (norm_nonneg _)
            _ = M * ∫ x in Ioc 0 (r + 1), ‖coagOp K u x s‖ := integral_const_mul M _
        · filter_upwards [h_coag_ae] with s hs
          have h1 := h_lim_on_Ioi (fun x ↦ coagOp K u x s) hs
          simp_rw [h_restrict_Ioi] at h1
          exact h1
      have h_eq_seq : (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), φSeq n x * u x t) =
          fun n : ℕ ↦ (∫ x in Ioi (0 : ℝ), φSeq n x * u₀ x) +
            ∫ s in (0 : ℝ)..t, ∫ x in Ioi (0 : ℝ), φSeq n x * coagOp K u x s := by
        ext n
        exact hE.E4 (φSeq n) (hφ_smooth n) (hφ_supp n) t ht.1
      have h_lhs := h_lim_on_Ioi (fun x ↦ u x t) h_ut_int
      have h_rhs := (h_lim_on_Ioi u₀ h_u0_int).add h_time_lim
      rw [h_eq_seq] at h_lhs
      exact tendsto_nhds_unique h_lhs h_rhs

end ELMPEquivalence

section MassFluxProperties

theorem massFlux_zero_of_nonpos {K : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    massFlux K u x t = 0 := by
  rw [massFlux_def]
  split_ifs
  rfl

/-- **Proposition 3.6(1) (`\label{weaksolprop}`)**: For a weak solution $u$ on $[0, T]$, for every
$x \ge 0$ and a.e. $t \in (0, T)$, the inner and outer integrals defining $J[u](x, t)$ are
integrable and the mass flux satisfies
$$0 \le J[u](x, t) \le x \int_0^x Q_2[u](y, t)\,dy < \infty.$$ -/
theorem massFlux_bound {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (∀ᵐ y ∂volume.restrict (Ioc 0 x),
        IntegrableOn (fun z ↦ y * K y z * u y t * u z t) (Ioi (x - y))) ∧
      IntegrableOn (fun y ↦ ∫ z in Ioi (x - y), y * K y z * u y t * u z t) (Ioc 0 x) ∧
      0 ≤ massFlux K u x t ∧ massFlux K u x t ≤ x * ∫ y in (0 : ℝ)..x, lossOp K u y t := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · filter_upwards with t
    refine ⟨?_, ?_, ?_⟩
    · simp
    · rw [Ioc_self]
      exact integrableOn_empty
    · simp [massFlux_zero_of_nonpos le_rfl]
  · have hloss_ae := weakSolution_loss_integrable_ae hu
    have hbridge := weakSolution_coagOp_integrable_at_ae hK hu
      (continuous_id.continuousOn : ContinuousOn id (Ici (0 : ℝ))) (r := x)
    have hloss_box : IntegrableOn (Function.uncurry (lossOp K u)) (Ioc 0 x ×ˢ Ioc 0 T) := by
      have hcomp : IsCompact (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
      exact ((hu.loss_locInt.mono_set
        (Set.prod_mono Icc_subset_Ici_self Subset.rfl)).integrableOn_isCompact hcomp).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hloss_t : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        IntegrableOn (fun y ↦ lossOp K u y t) (Ioc 0 x) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hloss_box
      exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
        (Integrable.prod_left_ae hloss_box)
    filter_upwards [hbridge, hloss_t, hloss_ae] with t ⟨hunn, _, _, _, _, hloss_id⟩ hlt hloss_y
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hloss_id
    have hloss_id' : Integrable (fun p : ℝ × ℝ ↦ id p.1 * K p.1 p.2 * u p.1 t * u p.2 t)
        ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioi (0 : ℝ)))) := hloss_id
    let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | x - p.1 < p.2}.indicator
      (fun p ↦ p.1 * K p.1 p.2 * u p.1 t * u p.2 t)
    have hG_int : Integrable G
        ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmeas_set : MeasurableSet {p : ℝ × ℝ | x - p.1 < p.2} :=
        measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd
      refine (hloss_id'.indicator hmeas_set).congr ?_
      refine ae_of_all _ fun p ↦ ?_
      simp only [G, indicator_apply, mem_ofPred_eq, id_eq]
    have h_inner_int : ∀ᵐ y ∂volume.restrict (Ioc 0 x),
        IntegrableOn (fun z ↦ y * K y z * u y t * u z t) (Ioi (x - y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        Integrable.prod_right_ae hG_int] with y hy hint_z
      have hsub : Ioi (x - y) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith [hy.2])
      have hint_z' : IntegrableOn (fun z ↦ G (y, z)) (Ioi (0 : ℝ)) := hint_z
      refine (hint_z'.mono_set hsub).congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
      dsimp only [G]
      exact indicator_of_mem
        (mem_ofPred_eq.mpr (mem_Ioi.mp hz) : (y, z) ∈ {p : ℝ × ℝ | x - p.1 < p.2}) _
    have h_inner_nn : ∀ᵐ y ∂volume.restrict (Ioc 0 x),
        0 ≤ ∫ z in Ioi (x - y), y * K y z * u y t * u z t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn] with y hy hy_nn
      refine integral_nonneg_of_ae ?_
      have hsub : Ioi (x - y) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith [hy.2])
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae_restrict_of_subset hsub hunn] with z hz hz_nn
      have hz_pos : 0 < z := lt_of_le_of_lt (sub_nonneg.mpr hy.2) (mem_Ioi.mp hz)
      exact mul_nonneg (mul_nonneg (mul_nonneg hy.1.le (hK.nonneg y hy.1.le z hz_pos.le)) hy_nn)
        hz_nn
    have h_inner_upper : ∀ᵐ y ∂volume.restrict (Ioc 0 x),
        (∫ z in Ioi (x - y), y * K y z * u y t * u z t) ≤ x * lossOp K u y t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hunn,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hloss_y]
        with y hy hy_nn hy_int
      have hsub : Ioi (x - y) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith [hy.2])
      have hy_int_mul : IntegrableOn (fun z ↦ y * (K y z * u y t * u z t)) (Ioi (0 : ℝ)) :=
        hy_int.const_mul y
      have hy_int' : IntegrableOn (fun z ↦ y * K y z * u y t * u z t) (Ioi (0 : ℝ)) := by
        refine hy_int_mul.congr_fun ?_ measurableSet_Ioi
        intro z _
        ring
      have hnn_z : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ y * K y z * u y t * u z t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hunn] with z hz hz_nn
        exact mul_nonneg (mul_nonneg (mul_nonneg hy.1.le (hK.nonneg y hy.1.le z hz.le)) hy_nn) hz_nn
      have h1 : (∫ z in Ioi (x - y), y * K y z * u y t * u z t) ≤
          ∫ z in Ioi (0 : ℝ), y * K y z * u y t * u z t :=
        setIntegral_mono_set hy_int' hnn_z hsub.eventuallySubset
      have h2 : (∫ z in Ioi (0 : ℝ), y * K y z * u y t * u z t) = y * lossOp K u y t := by
        rw [lossOp_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
      have hloss_nn : 0 ≤ lossOp K u y t := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hunn] with z hz hz_nn
        exact mul_nonneg (mul_nonneg (hK.nonneg y hy.1.le z hz.le) hy_nn) hz_nn
      calc (∫ z in Ioi (x - y), y * K y z * u y t * u z t)
          ≤ y * lossOp K u y t := h2 ▸ h1
        _ ≤ x * lossOp K u y t := mul_le_mul_of_nonneg_right hy.2 hloss_nn
    have h_outer_int : IntegrableOn
        (fun y ↦ ∫ z in Ioi (x - y), y * K y z * u y t * u z t) (Ioc 0 x) := by
      have h_upper_int : IntegrableOn (fun y ↦ x * lossOp K u y t) (Ioc 0 x) := hlt.const_mul x
      have h_meas : AEStronglyMeasurable
          (fun y ↦ ∫ z in Ioi (x - y), y * K y z * u y t * u z t) (volume.restrict (Ioc 0 x)) := by
        refine hG_int.integral_prod_left.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hsub : Ioi (x - y) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith [hy.2])
        rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        simp only [G, indicator_apply, mem_ofPred_eq, mem_Ioi]
      refine h_upper_int.mono' h_meas ?_
      filter_upwards [h_inner_nn, h_inner_upper] with y hy1 hy2
      rw [Real.norm_eq_abs, abs_of_nonneg hy1]
      exact hy2
    rw [massFlux_def]
    split_ifs with h
    · exact absurd h (not_le.mpr hx_pos)
    · rw [intervalIntegral.integral_of_le hx_pos.le,
        intervalIntegral.integral_of_le hx_pos.le, ← integral_const_mul]
      exact ⟨h_inner_int, h_outer_int, integral_nonneg_of_ae h_inner_nn,
        integral_mono_ae h_outer_int (hlt.const_mul x) h_inner_upper⟩

/-- **Proposition 3.6(2) (`\label{weaksolprop}`)**: For a weak solution $u$ on $[0, T]$, for every
$x \ge 0$ and a.e. $t \in (0, T)$,
$$J[u](x, t) = -\int_0^x y Q[u](y, t)\,dy.$$ -/
theorem massFlux_eq_neg_integral_coagOp {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      massFlux K u x t = -∫ y in (0 : ℝ)..x, y * coagOp K u y t := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · filter_upwards with t
    simp [massFlux_zero_of_nonpos le_rfl]
  · have hbridge := weakSolution_coagOp_integrable_at_ae hK hu
      (continuous_id.continuousOn : ContinuousOn id (Ici (0 : ℝ))) (r := x)
    filter_upwards [hbridge] with t ⟨_, _, _, hgain_tri, hdiag_tri, hloss_int⟩
    have hid := integral_mul_coagOp_eq hK (b := id) (v := fun y ↦ u y t) hx_pos.le
      hgain_tri hdiag_tri hloss_int
    have hcoag_eq : (∫ y in (0 : ℝ)..x, id y * coagOp K (fun y _ ↦ u y t) y 0) =
        ∫ y in (0 : ℝ)..x, y * coagOp K u y t := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [coagOp_def, gainOp_def, lossOp_def, id_eq]
    have htri_zero : (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..(x - y),
        (id (y + z) - id y - id z) * K y z * u y t * u z t) = 0 := by
      have h1 : ∀ y : ℝ, (∫ z in (0 : ℝ)..(x - y),
          (id (y + z) - id y - id z) * K y z * u y t * u z t) = 0 := by
        intro y
        have hfun : (fun z : ℝ ↦ (id (y + z) - id y - id z) * K y z * u y t * u z t) =
            fun _ ↦ 0 := by
          ext z
          simp only [id_eq]
          ring
        rw [hfun, intervalIntegral.integral_zero]
      simp_rw [h1, intervalIntegral.integral_zero]
    rw [hcoag_eq, htri_zero] at hid
    rw [massFlux_def]
    split_ifs with h
    · exact absurd h (not_le.mpr hx_pos)
    · rw [hid]
      simp only [mul_zero, zero_sub, neg_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [id_eq]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring

/-- **Proposition 3.6(3) (`\label{weaksolprop}`)**: For a weak solution $u$ on $[0, T]$, for every
$x \ge 0$ and $t \in [0, T]$,
$$\int_0^t J[u](x, s)\,ds = \int_0^x y u_0(y)\,dy - m_1(x, t).$$ -/
theorem integral_massFlux_eq_sub_truncMoment {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, massFlux K u x s) =
      truncMoment (fun y _ ↦ u₀ y) 1 x 0 - truncMoment u 1 x t := by
  have hweak := weakSolution_truncGenMoment_sub_eq_integral hT hu
    (continuous_id.continuousOn : ContinuousOn id (Ici (0 : ℝ))) hx
    (left_mem_Icc.mpr hT.le) ht
  have hflux_ae := massFlux_eq_neg_integral_coagOp hK hu hx
  have h_int_eq : (∫ s in (0 : ℝ)..t, massFlux K u x s) =
      -(∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..x, y * coagOp K u y s) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1, ← integral_neg]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
    have h_ioo : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
        massFlux K u x s = -∫ y in (0 : ℝ)..x, y * coagOp K u y s :=
      ae_restrict_of_ae_restrict_of_subset hsub hflux_ae
    have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        massFlux K u x s = -∫ y in (0 : ℝ)..x, y * coagOp K u y s := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rwa [← ae_restrict_iff' measurableSet_Ioc]
  rw [h_int_eq]
  have h_id0 : truncGenMoment u id x 0 = truncMoment (fun y _ ↦ u₀ y) 1 x 0 := by
    rw [truncMoment_one_order, weakSolution_truncGenMoment_zero_time hT hu
      (continuous_id.continuousOn : ContinuousOn id (Ici (0 : ℝ))) hx]
    rfl
  have h_idt : truncGenMoment u id x t = truncMoment u 1 x t :=
    (truncMoment_one_order u x t).symm
  rw [h_id0, h_idt] at hweak
  have h_coag_id : (∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..x, id y * coagOp K u y s) =
      ∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..x, y * coagOp K u y s := by
    refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
    simp [id_eq]
  rw [h_coag_id] at hweak
  linarith

/-- **Proposition 3.6(3) (`\label{weaksolprop}`, full chain)**: For a weak solution $u$ on $[0, T]$
with initial datum $u_0 \in L^1_1(\mathbb{R}_+)$, for every $x \ge 0$ and $t \in [0, T]$,
$$\int_0^t J[u](x, s)\,ds = \int_0^x y (u_0(y) - u(y, t))\,dy = m_1(x, 0) - m_1(x, t).$$ -/
theorem integral_massFlux_eq_integral_sub {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_inL1 : InL1Weighted u₀) {x : ℝ} (hx : 0 ≤ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, massFlux K u x s) = (∫ y in (0 : ℝ)..x, y * (u₀ y - u y t)) ∧
      (∫ y in (0 : ℝ)..x, y * (u₀ y - u y t)) = truncMoment u 1 x 0 - truncMoment u 1 x t := by
  have h1 := integral_massFlux_eq_sub_truncMoment hT hK hu hx ht
  have h0_eq : truncMoment u 1 x 0 = truncMoment (fun y _ ↦ u₀ y) 1 x 0 := by
    rw [truncMoment_def, truncMoment_def, truncGenMoment_def, truncGenMoment_def,
      intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (weakSolution_init_ae_eq hT hu hu₀_inL1)] with y hy
    rw [hy]
  have h_u0_int : IntegrableOn (fun y ↦ y * u₀ y) (Ioc 0 x) := by
    have h_ioi : IntegrableOn (fun y ↦ y * u₀ y) (Ioi (0 : ℝ)) := by
      refine hu₀_inL1.2.mono' (aestronglyMeasurable_id.mul hu₀_inL1.1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
      nlinarith [abs_nonneg (u₀ y)]
    exact h_ioi.mono_set Ioc_subset_Ioi_self
  have h_ut_int : IntegrableOn (fun y ↦ y * u y t) (Ioc 0 x) := by
    refine (hu.u_locInt_t t ht x hx).bdd_mul (c := x) aestronglyMeasurable_id ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1.le]
    exact hy.2
  have h_sub_eq : (∫ y in (0 : ℝ)..x, y * (u₀ y - u y t)) =
      truncMoment (fun y _ ↦ u₀ y) 1 x 0 - truncMoment u 1 x t := by
    rw [truncMoment_def, truncMoment_def, truncGenMoment_def, truncGenMoment_def,
      intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_of_le hx]
    simp only [pow_one]
    rw [← integral_sub h_u0_int h_ut_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    ring
  rw [h0_eq]
  exact ⟨h1.trans h_sub_eq.symm, h_sub_eq⟩

end MassFluxProperties

section ExponentialWitness

/-- The constant coagulation kernel $K(x, y) \equiv 1$. -/
def constKernel (_ _ : ℝ) : ℝ := 1

/-- The standard exponential initial datum $u_0(x) = e^{-x}$. -/
def expInit (x : ℝ) : ℝ := Real.exp (-x)

/-- The classical self-similar exponential solution for $K \equiv 1$ and $u_0(x) = e^{-x}$:
$$u(x, t) = \frac{4}{(t + 2)^2} \exp\!\left(-\frac{2 x}{t + 2}\right).$$ -/
def expSolution (x t : ℝ) : ℝ :=
  (4 / (t + 2) ^ 2) * Real.exp (-(2 * x / (t + 2)))

theorem constKernel_isCoagulationKernel : IsCoagulationKernel constKernel where
  nonneg _ _ _ _ := zero_le_one
  symm _ _ _ _ := rfl
  locallyIntegrable := locallyIntegrableOn_const 1

theorem expInit_inL1Weighted : InL1Weighted expInit := by
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi (0 : ℝ)) := by
    have h1 := integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0
    refine (h1.const_mul 2).mono'
      (aestronglyMeasurable_id.mul
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx_pos (Real.exp_pos _))]
    have hexp_half : x ≤ 2 * Real.exp (x / 2) := by
      have h := Real.add_one_le_exp (x / 2)
      linarith
    calc x * Real.exp (-x)
        ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
      _ = 2 * (Real.exp (x / 2) * Real.exp (-x)) := by ring
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
          rw [← Real.exp_add]
          congr 2
          ring
  refine ⟨(Real.continuous_exp.comp continuous_neg).aestronglyMeasurable, ?_⟩
  refine ((hint0.add hint1).congr_fun
    (g := fun x : ℝ ↦ Real.exp (-x) + x * Real.exp (-x)) (fun _ _ ↦ rfl) measurableSet_Ioi).mono'
    ((aestronglyMeasurable_const.add aestronglyMeasurable_id).mul
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.norm) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.mp hx
  dsimp only [expInit]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
  ring_nf
  exact le_rfl

theorem coagOp_expSolution {x t : ℝ} (ht : 0 ≤ t) :
    coagOp constKernel expSolution x t =
      (8 / (t + 2) ^ 3) * (x / (t + 2) - 1) * Real.exp (-(2 * x / (t + 2))) := by
  have ht2 : 0 < t + 2 := by linarith
  have hgain : gainOp constKernel expSolution x t =
      (8 / (t + 2) ^ 4) * x * Real.exp (-(2 * x / (t + 2))) := by
    rw [gainOp_def]
    dsimp only [constKernel, expSolution]
    have hcongr : (∫ y in (0 : ℝ)..x,
        1 * ((4 / (t + 2) ^ 2) * Real.exp (-(2 * y / (t + 2)))) *
          ((4 / (t + 2) ^ 2) * Real.exp (-(2 * (x - y) / (t + 2))))) =
        ∫ _ in (0 : ℝ)..x, (16 / (t + 2) ^ 4) * Real.exp (-(2 * x / (t + 2))) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hexp : Real.exp (-(2 * y / (t + 2))) * Real.exp (-(2 * (x - y) / (t + 2))) =
          Real.exp (-(2 * x / (t + 2))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [ht2.ne']
        ring
      calc 1 * ((4 / (t + 2) ^ 2) * Real.exp (-(2 * y / (t + 2)))) *
            ((4 / (t + 2) ^ 2) * Real.exp (-(2 * (x - y) / (t + 2))))
          = ((4 / (t + 2) ^ 2) * (4 / (t + 2) ^ 2)) *
              (Real.exp (-(2 * y / (t + 2))) * Real.exp (-(2 * (x - y) / (t + 2)))) := by ring
        _ = (16 / (t + 2) ^ 4) * Real.exp (-(2 * x / (t + 2))) := by
              rw [hexp]
              congr 1
              field_simp [ht2.ne']
              ring
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hloss : lossOp constKernel expSolution x t =
      (8 / (t + 2) ^ 3) * Real.exp (-(2 * x / (t + 2))) := by
    rw [lossOp_def]
    dsimp only [constKernel, expSolution]
    have hcongr : (∫ y in Ioi (0 : ℝ),
        1 * ((4 / (t + 2) ^ 2) * Real.exp (-(2 * x / (t + 2)))) *
          ((4 / (t + 2) ^ 2) * Real.exp (-(2 * y / (t + 2))))) =
        ((16 / (t + 2) ^ 4) * Real.exp (-(2 * x / (t + 2)))) *
          ∫ y in Ioi (0 : ℝ), Real.exp (-(2 / (t + 2)) * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      have harg : -(2 * y / (t + 2)) = -(2 / (t + 2)) * y := by ring
      rw [harg]
      calc 1 * ((4 / (t + 2) ^ 2) * Real.exp (-(2 * x / (t + 2)))) *
            ((4 / (t + 2) ^ 2) * Real.exp (-(2 / (t + 2)) * y))
          = ((4 / (t + 2) ^ 2) * (4 / (t + 2) ^ 2)) *
              Real.exp (-(2 * x / (t + 2))) * Real.exp (-(2 / (t + 2)) * y) := by ring
        _ = (16 / (t + 2) ^ 4) * Real.exp (-(2 * x / (t + 2))) *
              Real.exp (-(2 / (t + 2)) * y) := by
              congr 2
              field_simp [ht2.ne']
              ring
    have ha_neg : -(2 / (t + 2)) < 0 := by
      have : 0 < 2 / (t + 2) := by positivity
      linarith
    rw [hcongr, integral_exp_mul_Ioi (a := -(2 / (t + 2))) ha_neg 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [ht2.ne']
    ring
  rw [coagOp_def, hgain, hloss]
  field_simp [ht2.ne']

theorem expSolution_isClassicalSolution :
    IsGlobalClassicalSolution constKernel expInit expSolution := by
  intro T hT
  let dt_u : ℝ → ℝ → ℝ := fun x t ↦
    (8 / (t + 2) ^ 3) * (x / (t + 2) - 1) * Real.exp (-(2 * x / (t + 2)))
  have h_exp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-(2 * p.1 / (p.2 + 2))))
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ((continuousOn_const.mul continuous_fst.continuousOn).div
      (continuous_snd.add continuous_const).continuousOn fun p hp ↦ ?_).neg
    dsimp only [Pi.add_apply]
    linarith [hp.2.1]
  refine
    { u_cont := ?_
      u_nonneg := fun x _ t ht ↦ by
        dsimp only [expSolution]
        have ht2 : 0 < t + 2 := by linarith [ht.1]
        positivity
      hasDeriv_t := ⟨dt_u, ?_, ?_, fun x _ t ht ↦ (coagOp_expSolution ht.1).symm⟩
      init_eq := fun x _ ↦ by
        dsimp only [expSolution, expInit]
        norm_num
      loss_integrable := fun x _ t ht ↦ ?_
      loss_cont := ?_ }
  · refine (continuousOn_const.div ((continuous_snd.add continuous_const).pow 2).continuousOn
      fun p hp ↦ ?_).mul h_exp_cont
    dsimp only [Pi.pow_apply, Pi.add_apply]
    have : 0 < p.2 + 2 := by linarith [hp.2.1]
    positivity
  · refine ((continuousOn_const.div ((continuous_snd.add continuous_const).pow 3).continuousOn
      fun p hp ↦ ?_).mul
      ((continuous_fst.continuousOn.div (continuous_snd.add continuous_const).continuousOn
        fun p hp ↦ by dsimp only [Pi.add_apply]; linarith [hp.2.1]).sub
        continuousOn_const)).mul h_exp_cont
    dsimp only [Pi.pow_apply, Pi.add_apply]
    have : 0 < p.2 + 2 := by linarith [hp.2.1]
    positivity
  · intro x _ t ht
    have ht2 : 0 < t + 2 := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 4 / (s + 2) ^ 2) (-8 / (t + 2) ^ 3) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const (2 : ℝ)
      have hd_sq : HasDerivAt (fun s : ℝ ↦ (s + 2) ^ 2) (2 * (t + 2) ^ 1 * 1) t :=
        hd.pow 2
      have hd_inv := hd_sq.inv (by positivity)
      refine (hd_inv.const_mul (4 : ℝ)).congr_deriv ?_
      field_simp [ht2.ne']
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * x / (s + 2))))
        ((2 * x / (t + 2) ^ 2) * Real.exp (-(2 * x / (t + 2)))) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ -(2 * x / (s + 2))) (2 * x / (t + 2) ^ 2) t := by
        have hd0 := ((hasDerivAt_id t).add_const (2 : ℝ)).inv ht2.ne'
        refine (hd0.const_mul (2 * x)).neg.congr_deriv ?_
        simp only [id_eq]
        field_simp [ht2.ne']
      simpa [mul_comm] using hd.exp
    refine (h1.mul h2).hasDerivWithinAt.congr_deriv ?_
    dsimp only [dt_u]
    field_simp [ht2.ne']
    ring
  · have ht2 : 0 < t + 2 := by linarith [ht.1]
    have ha_neg : -(2 / (t + 2)) < 0 := by
      have : 0 < 2 / (t + 2) := by positivity
      linarith
    have h1 : IntegrableOn (fun y : ℝ ↦ (4 / (t + 2) ^ 2) * Real.exp (-(2 / (t + 2)) * y))
        (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -(2 / (t + 2))) ha_neg 0).const_mul (4 / (t + 2) ^ 2)
    refine h1.congr_fun ?_ measurableSet_Ioi
    intro y _
    dsimp only [constKernel, expSolution]
    have harg : -(2 * y / (t + 2)) = -(2 / (t + 2)) * y := by ring
    rw [harg, one_mul]
  · have hcongr : EqOn (fun p : ℝ × ℝ ↦ ∫ y in Ioi (0 : ℝ), constKernel p.1 y * expSolution y p.2)
        (fun p : ℝ × ℝ ↦ 2 / (p.2 + 2)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) := by
      rintro ⟨x, t⟩ ⟨_, ht⟩
      have ht2 : 0 < t + 2 := by linarith [ht.1]
      have ha_neg : -(2 / (t + 2)) < 0 := by
        have : 0 < 2 / (t + 2) := by positivity
        linarith
      dsimp only [constKernel, expSolution]
      have h1 : (∫ y in Ioi (0 : ℝ), 1 * ((4 / (t + 2) ^ 2) * Real.exp (-(2 * y / (t + 2))))) =
          (4 / (t + 2) ^ 2) * ∫ y in Ioi (0 : ℝ), Real.exp (-(2 / (t + 2)) * y) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        have harg : -(2 * y / (t + 2)) = -(2 / (t + 2)) * y := by ring
        rw [harg, one_mul]
      rw [h1, integral_exp_mul_Ioi (a := -(2 / (t + 2))) ha_neg 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [ht2.ne']
      ring
    refine ContinuousOn.congr ?_ hcongr
    exact continuousOn_const.div (continuous_snd.add continuous_const).continuousOn
      fun p hp ↦ by linarith [hp.2.1]

theorem expSolution_isGlobalWeakSolution :
    IsGlobalWeakSolution constKernel expInit expSolution :=
  fun T hT ↦ classicalSolution_imp_weakSolution hT constKernel_isCoagulationKernel
    continuousOn_const expInit_inL1Weighted (expSolution_isClassicalSolution T hT)

theorem expSolution_isClassicalSolution_on {T : ℝ} (hT : 0 < T) :
    IsClassicalSolution constKernel expInit T expSolution :=
  expSolution_isClassicalSolution T hT

theorem expSolution_isGlobalWeakSolution_on {T : ℝ} (hT : 0 < T) :
    IsWeakSolution constKernel expInit T expSolution :=
  expSolution_isGlobalWeakSolution T hT

end ExponentialWitness

end Papers.arxiv_2506_08017

