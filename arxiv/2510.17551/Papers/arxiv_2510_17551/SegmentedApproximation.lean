module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Finite Segmented Profile Approximation

Section 3.4 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `IsSegmentedProfile`: finite partition into constant-depth holds and maximum-rate ascents with
  piecewise-constant pure minimum-inert envelope gas (`prop:segmented`).
* `exists_segmented_near_pure`: PWM depth-rate approximation and `O(1 / K)` driving-input/risk
  convergence for any pure profile (`prop:segmented`).
* `exists_segmented_near_scalarInf`, `exists_segmented_near_cappedInf`,
  `exists_segmented_capped_of_slack`: `ε`-optimality of finite segmented profiles for `(P_λ)` and
  `(P_cap)`, with exact cap preservation under risk slack (`prop:segmented`).

## Source correspondence

* `main.tex`: Section 3.4 (`prop:segmented`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*} {m : DecompressionModel G}

private lemma ambientPressure_val (z : ℝ) : m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inspiredInert_val (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-- A pure decompression profile is **segmented** (`prop:segmented`) if `p.g` equals the
minimum-inert envelope selector on `[0, p.horizon]` and `[0, p.horizon]` admits a finite monotone
partition into segments on each of which `p.z` is either a constant-depth hold or a maximum-rate
ascent and `p.g` is constant on the open interior. -/
@[expose] def IsSegmentedProfile [Fintype G] [MeasurableSpace G] (p : PureProfile m) : Prop :=
  (∀ t ∈ Set.Icc 0 p.horizon, p.g t = m.envelopeSelector (p.z t)) ∧
  ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
    ∀ j : Fin M,
      ((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∨
        (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
          p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
      ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g

/-! ## Exit Tail, Envelope Baseline, and Finite Partition Helper -/

private lemma partition_of_finset {T : ℝ} (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (hT : T ∈ S)
    (hsub : (↑S : Set ℝ) ⊆ Set.Icc 0 T) :
    ∃ (M : ℕ) (t : Fin (M + 1) ↪o ℝ), t 0 = 0 ∧ t (Fin.last M) = T ∧
      ∀ j : Fin M, t j.castSucc ∈ Set.Icc 0 T ∧ t j.succ ∈ Set.Icc 0 T ∧
        t j.castSucc < t j.succ ∧ Disjoint (Set.Ioo (t j.castSucc) (t j.succ)) (↑S : Set ℝ) := by
  classical
  let M := S.card - 1
  have hcard : S.card = M + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)).symm
  let t : Fin (M + 1) ↪o ℝ := S.orderEmbOfFin hcard
  refine ⟨M, t, by
    change (S.orderEmbOfFin hcard) ⟨0, Nat.succ_pos M⟩ = 0; rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ _ h0) (hsub (Finset.min'_mem _ _)).1, by
    change (S.orderEmbOfFin hcard) ⟨M, Nat.lt_succ_self M⟩ = T
    rw [show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) =
      ⟨(M + 1) - 1, Nat.sub_lt (Nat.succ_pos M) Nat.zero_lt_one⟩ from Fin.ext (by simp),
      Finset.orderEmbOfFin_last hcard (Nat.succ_pos M)]
    exact le_antisymm (hsub (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ hT), fun j =>
    ⟨hsub (S.orderEmbOfFin_mem hcard j.castSucc), hsub (S.orderEmbOfFin_mem hcard j.succ),
      t.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.1)),
      Set.disjoint_left.mpr fun x hx hxS => by
        obtain ⟨r, rfl⟩ := ((S.range_orderEmbOfFin hcard).symm ▸ hxS : x ∈ Set.range t)
        have h1 := t.lt_iff_lt.mp hx.1; have h2 := t.lt_iff_lt.mp hx.2
        rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega⟩⟩

private noncomputable def envelopeProfileOfTraj [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (traj : DepthTrajectory m 0) : PureProfile m where
  toDepthTrajectory := traj
  g := fun t => m.envelopeSelector (clampedPath traj t)
  hg_meas := m.envelopeSelector_measurable.comp (clampedPath_measurable traj)
  hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
    rw [clampedPath_eq_on traj ht]; exact (m.envelopeSelector_isMinInertGas (traj.hz_range t ht)).1

private lemma envelopeProfile_risk_le [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : PureProfile m) : (envelopeProfileOfTraj p.toDepthTrajectory).totalRisk ≤ p.totalRisk := by
  classical
  have hdom := gasEnvelope_dominance_of_selector p.toRelaxed
    (envelopeProfileOfTraj p.toDepthTrajectory) rfl
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      have hs : (envelopeProfileOfTraj p.toDepthTrajectory).g t = m.envelopeSelector (p.z t) :=
        congrArg m.envelopeSelector (clampedPath_eq_on p.toDepthTrajectory ht)
      rw [hs]; exact m.envelopeSelector_isMinInertGas (p.hz_range t ht))
  simpa only [PureProfile.toRelaxed_totalRisk] using hdom.2.2.1

private lemma depthTrajectory_integral_deriv_eq (q : DepthTrajectory m 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 q.horizon) (ht₂ : t₂ ∈ Set.Icc 0 q.horizon) (ht : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, deriv q.z s = q.z t₂ - q.z t₁ :=
  (q.hz_ac.mono (Set.uIcc_of_le ht ▸ Set.uIcc_of_le q.hhorizon ▸
    Set.Icc_subset_Icc ht₁.1 ht₂.2)).integral_eq_sub_of_ae_hasDerivAt
    (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_rate] with s hs hm
        exact (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)

private lemma depthTrajectory_exit_affine (q : DepthTrajectory m 0) {t : ℝ}
    (ht : t ∈ Set.Icc 0 q.horizon) (hz : q.z t < m.zExit) :
    ∀ s ∈ Set.Icc t q.horizon, q.z s = q.z t - m.zDotMax * (s - t) := by
  have hne : ∀ᵐ u : ℝ, u ≠ q.horizon := by simp [ae_iff, measure_singleton]
  have hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc t q.horizon), deriv q.z u = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_exit, hne] with u hu hne_u hum
    have hu_Icc : u ∈ Set.Icc 0 q.horizon := ⟨ht.1.trans hum.1, hum.2⟩
    exact hu hu_Icc (q.hz_first_hit u ⟨hu_Icc.1, lt_of_le_of_ne hum.2 hne_u⟩)
      ((q.z_antitoneOn ht hu_Icc hum.1).trans_lt hz)
  intro s hs
  have hcon : ∫ u in t..s, deriv q.z u = ∫ _ in t..s, (-m.zDotMax) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdrv] with u hu hu_uoc
      exact hu ((Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
        (Set.uIoc_of_le hs.1 ▸ hu_uoc)))
  rw [depthTrajectory_integral_deriv_eq q ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1,
    intervalIntegral.integral_const, smul_eq_mul] at hcon; linarith

private lemma exitTime_spec (q : DepthTrajectory m 0) (hq : 0 < q.horizon) :
    let tExit := sInf {t ∈ Set.Icc 0 q.horizon | q.z t < m.zExit}
    tExit ∈ Set.Ico 0 q.horizon ∧ (0 < tExit → m.zExit ≤ q.z tExit) ∧
      (∀ s ∈ Set.Icc tExit q.horizon, q.z s = q.z tExit - m.zDotMax * (s - tExit)) := by
  intro tExit; let E : Set ℝ := {t ∈ Set.Icc 0 q.horizon | q.z t < m.zExit}
  have hE_bdd : BddBelow E := ⟨0, fun _ h => h.1.1⟩
  obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_order.1 (q.z_continuousOn q.horizon (Set.right_mem_Icc.mpr q.hhorizon)).tendsto).2
      m.zExit (by rw [q.hz_end]; exact m.hzExit_pos)))
  let u := max 0 (q.horizon - δ / 2); have hu_lt : u < q.horizon := max_lt hq (by linarith)
  have hu_mem : u ∈ E := ⟨⟨le_max_left _ _, hu_lt.le⟩, hδ (by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le), neg_sub]
    linarith [le_max_right (0 : ℝ) (q.horizon - δ / 2)]) ⟨le_max_left _ _, hu_lt.le⟩⟩
  have htE_nn : 0 ≤ tExit := le_csInf ⟨u, hu_mem⟩ fun _ h => h.1.1
  have htE_lt : tExit < q.horizon := (csInf_le hE_bdd hu_mem).trans_lt hu_lt
  refine ⟨⟨htE_nn, htE_lt⟩, fun htpos => ge_of_tendsto ((q.z_continuousOn tExit
      ⟨htE_nn, htE_lt.le⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuousWithinAt_id (Filter.eventually_of_mem (Ioo_mem_nhdsLT htpos) fun y hy =>
          ⟨hy.1.le, hy.2.le.trans htE_lt.le⟩)))
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT htpos) fun y hy => by_contra fun hlt =>
        (not_le_of_gt hy.2) (csInf_le hE_bdd ⟨⟨hy.1.le, hy.2.le.trans htE_lt.le⟩, not_le.mp hlt⟩)),
    fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hlt; · ring
  have hconst_r : ∀ y ∈ Set.Ioo tExit s, q.z y = q.z s + m.zDotMax * (s - y) := fun y hy => by
    obtain ⟨r, hrE, hry⟩ := exists_lt_of_csInf_lt ⟨u, hu_mem⟩ hy.1
    linarith [depthTrajectory_exit_affine q hrE.1 hrE.2 s ⟨hry.le.trans hy.2.le, hs.2⟩,
      depthTrajectory_exit_affine q hrE.1 hrE.2 y ⟨hry.le, hy.2.le.trans hs.2⟩]
  have hz_gt : Tendsto q.z (𝓝[>] tExit) (𝓝 (q.z tExit)) :=
    (q.z_continuousOn tExit ⟨htE_nn, htE_lt.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ continuousWithinAt_id
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) fun y hy =>
          ⟨htE_nn.trans hy.1.le, hy.2.le.trans hs.2⟩))
  linarith [tendsto_nhds_unique
    (hz_gt.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) hconst_r))
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub continuousWithinAt_id)) :
      Tendsto (fun y => q.z s + m.zDotMax * (s - y)) (𝓝[>] tExit)
        (𝓝 (q.z s + m.zDotMax * (s - tExit))))]

/-! ## PWM Vertical-Rate Trajectory Construction -/

private noncomputable def pwmMPt (m : DecompressionModel G) (z : ℝ → ℝ) (Δ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * Δ - (z ((k : ℝ) * Δ) - z (((k : ℝ) + 1) * Δ)) / m.zDotMax

private noncomputable def pwmCellZ (m : DecompressionModel G) (z : ℝ → ℝ) (Δ : ℝ) (k : ℕ)
    (t : ℝ) : ℝ :=
  if t ≤ pwmMPt m z Δ k then z ((k : ℝ) * Δ)
  else z ((k : ℝ) * Δ) - m.zDotMax * (t - pwmMPt m z Δ k)

private lemma pwmCellZ_eq_of_le {z : ℝ → ℝ} {Δ : ℝ} {k : ℕ} {t : ℝ} (ht : t ≤ pwmMPt m z Δ k) :
    pwmCellZ m z Δ k t = z ((k : ℝ) * Δ) := by dsimp only [pwmCellZ]; split_ifs; rfl

private lemma pwmCellZ_eq_of_ge {z : ℝ → ℝ} {Δ : ℝ} {k : ℕ} {t : ℝ} (ht : pwmMPt m z Δ k ≤ t) :
    pwmCellZ m z Δ k t = z ((k : ℝ) * Δ) - m.zDotMax * (t - pwmMPt m z Δ k) := by
  dsimp only [pwmCellZ]; split_ifs with h
  · rw [le_antisymm h ht]; ring
  · rfl

private lemma pwm_grid_mem (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 ≤ tExit)
    (htELe : tExit ≤ p.horizon) {K : ℕ} (hK : 0 < K) {j : ℕ} (hj : j ≤ K) :
    (j : ℝ) * (tExit / (K : ℝ)) ∈ Set.Icc 0 p.horizon :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg htE (Nat.cast_nonneg _)),
   (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ≤ K)
     (div_nonneg htE (Nat.cast_nonneg _))).trans
     ((mul_div_cancel₀ tExit (by exact_mod_cast hK.ne' : (K : ℝ) ≠ 0)).le.trans htELe)⟩

private lemma pwmCellZ_props (p : DepthTrajectory m 0) {tExit : ℝ}
    (htE : tExit ∈ Set.Icc 0 p.horizon) {K : ℕ} (hK : 0 < K) (k : ℕ) (hk : k < K) :
    let Δ := tExit / (K : ℝ); let a := (k : ℝ) * Δ; let b := ((k : ℝ) + 1) * Δ
    let f := pwmCellZ m p.z Δ k
    pwmMPt m p.z Δ k ∈ Set.Icc a b ∧ f a = p.z a ∧ f b = p.z b ∧
      AntitoneOn f (Set.Icc a b) ∧ LipschitzOnWith m.zDotMax.toNNReal f (Set.Icc a b) := by
  intro Δ a b f
  have ha_mem := pwm_grid_mem p htE.1 htE.2 hK hk.le
  have hb_mem : b ∈ Set.Icc 0 p.horizon := by
    simpa only [Nat.cast_succ] using pwm_grid_mem p htE.1 htE.2 hK hk
  have hab : a ≤ b := by dsimp only [a, b]; linarith [div_nonneg htE.1 (Nat.cast_nonneg (α := ℝ) K)]
  have hz_anti : p.z b ≤ p.z a := p.z_antitoneOn ha_mem hb_mem hab
  have hlip := (p.z_lipschitzOnWith m.hzDotMax.le).dist_le_mul a ha_mem b hb_mem
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le,
    abs_of_nonneg (sub_nonneg.mpr hz_anti), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hlip
  have hba : b - a = Δ := by dsimp only [a, b]; ring
  have hdiv : (p.z a - p.z b) / m.zDotMax ≤ Δ :=
    (div_le_iff₀ m.hzDotMax).mpr (by rw [hba] at hlip; linarith [mul_comm m.zDotMax Δ])
  have hmPt : pwmMPt m p.z Δ k ∈ Set.Icc a b :=
    ⟨by dsimp only [pwmMPt]; change a ≤ b - (p.z a - p.z b) / m.zDotMax; linarith,
     sub_le_self _ (div_nonneg (sub_nonneg.mpr hz_anti) m.hzDotMax.le)⟩
  refine ⟨hmPt, pwmCellZ_eq_of_le hmPt.1, ?_, ?_, ?_⟩
  · dsimp only [f]; rw [pwmCellZ_eq_of_ge hmPt.2]; dsimp only [pwmMPt, a, b]
    rw [show ((k : ℝ) + 1) * Δ - (((k : ℝ) + 1) * Δ - (p.z ((k : ℝ) * Δ) -
      p.z (((k : ℝ) + 1) * Δ)) / m.zDotMax) = (p.z a - p.z b) / m.zDotMax by ring,
      mul_div_cancel₀ _ m.hzDotMax.ne']; ring
  · intro t₁ _ t₂ _ h12; dsimp only [f]
    by_cases h1 : t₁ ≤ pwmMPt m p.z Δ k <;> by_cases h2 : t₂ ≤ pwmMPt m p.z Δ k
    · rw [pwmCellZ_eq_of_le h1, pwmCellZ_eq_of_le h2]
    · rw [pwmCellZ_eq_of_le h1, pwmCellZ_eq_of_ge (lt_of_not_ge h2).le]
      linarith [mul_nonneg m.hzDotMax.le (sub_nonneg.mpr (lt_of_not_ge h2).le)]
    · exact absurd (h12.trans h2) h1
    · rw [pwmCellZ_eq_of_ge (lt_of_not_ge h1).le, pwmCellZ_eq_of_ge (lt_of_not_ge h2).le]
      nlinarith [m.hzDotMax]
  · rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ _ t₂ _
    wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ ‹_› t₁ ‹_› (le_of_not_ge h12)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le,
      abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]; dsimp only [f]
    by_cases h1 : t₁ ≤ pwmMPt m p.z Δ k <;> by_cases h2 : t₂ ≤ pwmMPt m p.z Δ k
    · rw [pwmCellZ_eq_of_le h1, pwmCellZ_eq_of_le h2, sub_self, abs_zero]
      exact mul_nonneg m.hzDotMax.le (sub_nonneg.mpr h12)
    · rw [pwmCellZ_eq_of_le h1, pwmCellZ_eq_of_ge (lt_of_not_ge h2).le,
        show p.z a - (p.z a - m.zDotMax * (t₂ - pwmMPt m p.z Δ k)) =
          m.zDotMax * (t₂ - pwmMPt m p.z Δ k) by ring, abs_mul, abs_of_pos m.hzDotMax,
        abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge h2).le)]
      exact mul_le_mul_of_nonneg_left (by linarith) m.hzDotMax.le
    · exact absurd (h12.trans h2) h1
    · rw [pwmCellZ_eq_of_ge (lt_of_not_ge h1).le, pwmCellZ_eq_of_ge (lt_of_not_ge h2).le,
        show p.z a - m.zDotMax * (t₁ - pwmMPt m p.z Δ k) -
          (p.z a - m.zDotMax * (t₂ - pwmMPt m p.z Δ k)) = m.zDotMax * (t₂ - t₁) by ring,
        abs_mul, abs_of_pos m.hzDotMax, abs_of_nonneg (sub_nonneg.mpr h12)]

private lemma glue_antitone_lipschitz {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (ha : AntitoneOn f (Set.Icc a b)) (hb : AntitoneOn f (Set.Icc b c))
    (hla : LipschitzOnWith L.toNNReal f (Set.Icc a b))
    (hlb : LipschitzOnWith L.toNNReal f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) ∧ LipschitzOnWith L.toNNReal f (Set.Icc a c) := by
  refine ⟨fun x hx y hy hxy => ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  · rcases le_total y b with hyb | hby
    · exact ha ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
    · rcases le_total x b with hxb | hbx
      · exact (hb ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (ha ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
      · exact hb ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy
  · rw [lipschitzOnWith_iff_dist_le_mul] at hla hlb
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases le_total y b with hyb | hby
    · exact hla x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
    · rcases le_total x b with hxb | hbx
      · have h1 := hla x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩; have h2 := hlb b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL, abs_sub_comm x b,
          abs_of_nonneg (sub_nonneg.mpr hxb)] at h1
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL, abs_sub_comm b y,
          abs_of_nonneg (sub_nonneg.mpr hby)] at h2
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL, abs_sub_comm x y,
          abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact (abs_sub_le (f x) (f b) (f y)).trans (by linarith)
      · exact hlb x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

private noncomputable def pwmZFun (m : DecompressionModel G) (z : ℝ → ℝ) (tExit : ℝ) (K : ℕ)
    (t : ℝ) : ℝ :=
  if t ≤ tExit then
    pwmCellZ m z (tExit / (K : ℝ)) (min (K - 1) (Nat.floor (t / (tExit / (K : ℝ))))) t
  else z t

private lemma pwmZFun_eq_cell (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit ≤ p.horizon) {K : ℕ} (hK : 0 < K) (k : ℕ) (hk : k < K) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * (tExit / (K : ℝ))) (((k : ℝ) + 1) * (tExit / (K : ℝ)))) :
    pwmZFun m p.z tExit K t = pwmCellZ m p.z (tExit / (K : ℝ)) k t := by
  set Δ := tExit / (K : ℝ); have hΔ : 0 < Δ := div_pos htE (Nat.cast_pos.mpr hK)
  have ht_le : t ≤ tExit := ht.2.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk :
    (k : ℝ) + 1 ≤ K) hΔ.le).trans_eq (mul_div_cancel₀ tExit (Nat.cast_ne_zero.mpr hK.ne')))
  rw [show pwmZFun m p.z tExit K t = pwmCellZ m p.z Δ (min (K - 1) (Nat.floor (t / Δ))) t from by
    dsimp only [pwmZFun]; split_ifs; rfl]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hpr := pwmCellZ_props p ⟨htE.le, htELe⟩ hK k hk
    by_cases hk1 : k + 1 < K
    · rw [show min (K - 1) (Nat.floor (((k : ℝ) + 1) * Δ / Δ)) = k + 1 by
        rw [mul_div_cancel_right₀ _ hΔ.ne', ← Nat.cast_succ, Nat.floor_natCast]; omega]
      have h1 := (pwmCellZ_props p ⟨htE.le, htELe⟩ hK (k + 1) hk1).2.1
      have h0 := hpr.2.2.1; change pwmCellZ m p.z Δ (k + 1) (((k + 1 : ℕ) : ℝ) * Δ) = _ at h1
      change pwmCellZ m p.z Δ k (((k : ℝ) + 1) * Δ) = _ at h0; push_cast at h1; rw [h1, h0]
    · rw [show min (K - 1) (Nat.floor (((k : ℝ) + 1) * Δ / Δ)) = k by
        rw [mul_div_cancel_right₀ _ hΔ.ne', ← Nat.cast_succ, Nat.floor_natCast]; omega]
  · have hfl : Nat.floor (t / Δ) = k := (Nat.floor_eq_iff (div_nonneg (ht.1.trans'
      (mul_nonneg (Nat.cast_nonneg _) hΔ.le)) hΔ.le)).mpr
      ⟨(le_div_iff₀ hΔ).mpr ht.1, (div_lt_iff₀ hΔ).mpr ht_lt⟩
    rw [hfl, min_eq_right (by omega : k ≤ K - 1)]

private lemma pwmZFun_tail_eq (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit ≤ p.horizon) {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc tExit p.horizon) :
    pwmZFun m p.z tExit K t = p.z t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · set Δ := tExit / (K : ℝ); have hs_K : (K : ℝ) * Δ = tExit :=
      mul_div_cancel₀ tExit (Nat.cast_ne_zero.mpr hK.ne')
    have hk_sub : K - 1 < K := Nat.sub_lt hK Nat.zero_lt_one
    have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = K := by rw [Nat.cast_sub hK, Nat.cast_one]; ring
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1))
      (div_pos htE (Nat.cast_pos.mpr hK)).le; rw [hs_K] at h1
    rw [pwmZFun_eq_cell p htE htELe hK (K - 1) hk_sub (by rw [hK1, hs_K]; exact ⟨h1, le_rfl⟩)]
    have h_end := (pwmCellZ_props p ⟨htE.le, htELe⟩ hK (K - 1) hk_sub).2.2.1
    change pwmCellZ m p.z Δ (K - 1) ((((K - 1 : ℕ) : ℝ) + 1) * Δ) =
      p.z ((((K - 1 : ℕ) : ℝ) + 1) * Δ) at h_end; rwa [hK1, hs_K] at h_end
  · dsimp only [pwmZFun]; split_ifs with h
    · exact absurd h (not_le.mpr hgt)
    · rfl

private lemma pwm_anti_lip (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit < p.horizon) {K : ℕ} (hK : 0 < K) :
    AntitoneOn (pwmZFun m p.z tExit K) (Set.Icc 0 p.horizon) ∧
      LipschitzOnWith m.zDotMax.toNNReal (pwmZFun m p.z tExit K) (Set.Icc 0 p.horizon) := by
  set Δ := tExit / (K : ℝ); have hΔ : 0 < Δ := div_pos htE (Nat.cast_pos.mpr hK)
  let s : ℕ → ℝ := fun j => (j : ℝ) * Δ
  have hs_K : s K = tExit := mul_div_cancel₀ tExit (Nat.cast_ne_zero.mpr hK.ne')
  have hseg : ∀ k < K, ∀ t ∈ Set.Icc (s k) (s (k + 1)),
      pwmZFun m p.z tExit K t = pwmCellZ m p.z Δ k t := fun k hk t ht =>
    pwmZFun_eq_cell p htE htELe.le hK k hk (by dsimp only [s] at ht; push_cast at ht; exact ht)
  have hpref : ∀ j ≤ K, AntitoneOn (pwmZFun m p.z tExit K) (Set.Icc 0 (s j)) ∧
      LipschitzOnWith m.zDotMax.toNNReal (pwmZFun m p.z tExit K) (Set.Icc 0 (s j)) := by
    intro j; induction j with
    | zero =>
        intro _; simp only [s, Nat.cast_zero, zero_mul, Set.Icc_self]
        exact ⟨fun _ hx _ hy _ => by rw [hx, hy],
          fun _ hx _ hy => by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp⟩
    | succ j ih =>
        intro hj; obtain ⟨ha1, hl1⟩ := ih (Nat.le_of_lt hj)
        have hpr := pwmCellZ_props p ⟨htE.le, htELe.le⟩ hK j hj
        refine glue_antitone_lipschitz (mul_nonneg (Nat.cast_nonneg _) hΔ.le)
          (by dsimp only [s]; push_cast; linarith) m.hzDotMax.le ha1
          (fun x hx y hy hxy => by
            rw [hseg j hj x hx, hseg j hj y hy]
            dsimp only [s] at hx hy; push_cast at hx hy; exact hpr.2.2.2.1 hx hy hxy) hl1
          (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
            rw [hseg j hj x hx, hseg j hj y hy]
            dsimp only [s] at hx hy; push_cast at hx hy
            exact (lipschitzOnWith_iff_dist_le_mul.mp hpr.2.2.2.2) x hx y hy)
  exact glue_antitone_lipschitz htE.le htELe.le m.hzDotMax.le (hs_K ▸ (hpref K le_rfl).1)
    (fun x hx y hy hxy => by
      rw [pwmZFun_tail_eq p htE htELe.le hK hx, pwmZFun_tail_eq p htE htELe.le hK hy]
      exact p.z_antitoneOn ⟨htE.le.trans hx.1, hx.2⟩ ⟨htE.le.trans hy.1, hy.2⟩ hxy)
    (hs_K ▸ (hpref K le_rfl).2) (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
      rw [pwmZFun_tail_eq p htE htELe.le hK hx, pwmZFun_tail_eq p htE htELe.le hK hy]
      exact (lipschitzOnWith_iff_dist_le_mul.mp (p.z_lipschitzOnWith m.hzDotMax.le))
        x ⟨htE.le.trans hx.1, hx.2⟩ y ⟨htE.le.trans hy.1, hy.2⟩)

private lemma pwm_deriv_ae (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit < p.horizon)
    (haff : ∀ s ∈ Set.Icc tExit p.horizon, p.z s = p.z tExit - m.zDotMax * (s - tExit))
    {K : ℕ} (hK : 0 < K) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      HasDerivAt (pwmZFun m p.z tExit K) (deriv (pwmZFun m p.z tExit K) t) t ∧
        deriv (pwmZFun m p.z tExit K) t ∈ Set.Icc (-m.zDotMax) 0 ∧
        (tExit < t → deriv (pwmZFun m p.z tExit K) t = -m.zDotMax) := by
  set Δ := tExit / (K : ℝ); have hΔ : 0 < Δ := div_pos htE (Nat.cast_pos.mpr hK)
  let s : ℕ → ℝ := fun j => (j : ℝ) * Δ
  have hs_K : s K = tExit := mul_div_cancel₀ tExit (Nat.cast_ne_zero.mpr hK.ne')
  let S_knots : Finset ℝ := insert tExit (insert p.horizon
    ((Finset.range (K + 1)).image s ∪ (Finset.range K).image (pwmMPt m p.z Δ)))
  rw [ae_restrict_iff' measurableSet_Icc]
  have hS_null : ∀ᵐ t : ℝ, t ∉ S_knots := by
    rw [ae_iff]; exact (S_knots.finite_toSet.subset fun _ h => not_not.mp h).measure_zero volume
  filter_upwards [hS_null] with t ht_not ht_mem
  have ht0 : 0 < t := lt_of_le_of_ne ht_mem.1 fun h => ht_not <| Finset.mem_insert_of_mem <|
    Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), by simp [s, ← h]⟩
  have htT : t < p.horizon := lt_of_le_of_ne ht_mem.2 fun h => ht_not <|
    Finset.mem_insert_of_mem <| Finset.mem_insert.mpr (Or.inl h)
  rcases lt_or_gt_of_ne (fun h => ht_not (Finset.mem_insert.mpr (Or.inl h))) with ht_lt | ht_gt
  · set k := Nat.floor (t / Δ)
    have hk_lt : k < K := (Nat.floor_lt (div_nonneg ht0.le hΔ.le)).mpr
      ((div_lt_iff₀ hΔ).mpr (ht_lt.trans_eq hs_K.symm))
    have hsk_lt : s k < t := lt_of_le_of_ne
      ((le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg ht0.le hΔ.le))) fun h => ht_not <|
      Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt), h⟩
    have ht_sk1 : t < s (k + 1) := by
      dsimp only [s]; push_cast; exact (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
    have hmPt := (pwmCellZ_props p ⟨htE.le, htELe.le⟩ hK k hk_lt).1
    have hnm : t ≠ pwmMPt m p.z Δ k := fun h => ht_not <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, h.symm⟩
    rcases lt_or_gt_of_ne hnm with htm | hmt
    · have hd : HasDerivAt (pwmZFun m p.z tExit K) 0 t :=
        (hasDerivAt_const t (p.z (s k))).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hsk_lt htm] with u hu
          rw [pwmZFun_eq_cell p htE htELe.le hK k hk_lt ⟨hu.1.le, hu.2.le.trans hmPt.2⟩,
            pwmCellZ_eq_of_le hu.2.le])
      exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩,
        fun h => absurd h ht_lt.not_gt⟩
    · have hd : HasDerivAt (pwmZFun m p.z tExit K) (-m.zDotMax) t :=
        ((hasDerivAt_const t (p.z (s k))).sub (((hasDerivAt_id' t).sub_const
          (pwmMPt m p.z Δ k)).const_mul m.zDotMax)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hmt ht_sk1] with u hu
          have hu1 : u ≤ ((k : ℝ) + 1) * Δ := by
            have h := hu.2.le; dsimp only [s] at h; push_cast at h; exact h
          rw [pwmZFun_eq_cell p htE htELe.le hK k hk_lt ⟨hmPt.1.trans hu.1.le, hu1⟩,
            pwmCellZ_eq_of_ge hu.1.le]; dsimp only [s]; simp only [Pi.sub_apply]) |>.congr_deriv
          (by ring)
      exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩,
        fun h => absurd h ht_lt.not_gt⟩
  · have hd : HasDerivAt (pwmZFun m p.z tExit K) (-m.zDotMax) t :=
      ((hasDerivAt_const t (p.z tExit)).sub (((hasDerivAt_id' t).sub_const tExit).const_mul
        m.zDotMax)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_gt htT] with u hu
        rw [pwmZFun_tail_eq p htE htELe.le hK ⟨hu.1.le, hu.2.le⟩, haff u ⟨hu.1.le, hu.2.le⟩]
        simp only [Pi.sub_apply]) |>.congr_deriv (by ring)
    exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩,
      fun _ => hd.deriv⟩

private noncomputable def pwmTrajectory (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit < p.horizon) (hge_at : m.zExit ≤ p.z tExit)
    (haff : ∀ s ∈ Set.Icc tExit p.horizon, p.z s = p.z tExit - m.zDotMax * (s - tExit))
    {K : ℕ} (hK : 0 < K) : DepthTrajectory m 0 :=
  let h0_cell : (0 : ℝ) ∈ Set.Icc ((0 : ℕ) * (tExit / (K : ℝ)))
      (((0 : ℕ) + 1) * (tExit / (K : ℝ))) := by
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨le_rfl, div_nonneg htE.le (Nat.cast_nonneg _)⟩
  have hstart : pwmZFun m p.z tExit K 0 = m.zStart := by
    rw [pwmZFun_eq_cell p htE htELe.le hK 0 hK h0_cell]
    have hp0 := (pwmCellZ_props p ⟨htE.le, htELe.le⟩ hK 0 hK).2.1
    simp only [Nat.cast_zero, zero_mul] at hp0; exact hp0.trans p.hz_start
  { horizon := p.horizon, hhorizon := p.hhorizon, z := pwmZFun m p.z tExit K,
    hz_ac :=
      (Set.uIcc_of_le p.hhorizon ▸ (pwm_anti_lip p htE htELe hK).2).absolutelyContinuousOnInterval,
    hz_start := hstart,
    hz_end := by rw [pwmZFun_tail_eq p htE htELe.le hK ⟨htELe.le, le_rfl⟩, p.hz_end],
    hz_range := fun t ht =>
      ⟨le_trans (le_of_eq ((pwmZFun_tail_eq p htE htELe.le hK ⟨htELe.le, le_rfl⟩).trans
          p.hz_end).symm) ((pwm_anti_lip p htE htELe hK).1 ht ⟨p.hhorizon, le_rfl⟩ ht.2),
       ((pwm_anti_lip p htE htELe hK).1 ⟨le_rfl, p.hhorizon⟩ ht ht.1).trans
         (hstart ▸ m.hzStart.2)⟩,
    hz_first_hit := fun t ht => by
      rcases le_or_gt t tExit with hle | hgt
      · have h0 := (pwm_anti_lip p htE htELe hK).1 ⟨ht.1, ht.2.le⟩ ⟨htE.le, htELe.le⟩ hle
        rw [pwmZFun_tail_eq p htE htELe.le hK ⟨le_rfl, htELe.le⟩] at h0
        exact m.hzExit_pos.trans_le (hge_at.trans h0)
      · rw [pwmZFun_tail_eq p htE htELe.le hK ⟨hgt.le, ht.2.le⟩]; exact p.hz_first_hit t ht,
    hz_rate := (pwm_deriv_ae p htE htELe haff hK).mono fun _ h => ⟨h.1, h.2.1⟩,
    hz_exit := by
      filter_upwards [pwm_deriv_ae p htE htELe haff hK, ae_restrict_mem measurableSet_Icc] with
        t hdt ht _ htz
      exact hdt.2.2 (lt_of_not_ge fun hle => by
        have h0 := (pwm_anti_lip p htE htELe hK).1 ht ⟨htE.le, htELe.le⟩ hle
        rw [pwmZFun_tail_eq p htE htELe.le hK ⟨le_rfl, htELe.le⟩] at h0
        exact absurd htz (not_lt.mpr (hge_at.trans h0))) }

private lemma pwmProfile_segmented [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit) (htELe : tExit < p.horizon)
    (hge_at : m.zExit ≤ p.z tExit)
    (haff : ∀ s ∈ Set.Icc tExit p.horizon, p.z s = p.z tExit - m.zDotMax * (s - tExit))
    {K : ℕ} (hK : 0 < K) :
    IsSegmentedProfile (envelopeProfileOfTraj (pwmTrajectory p htE htELe hge_at haff hK)) := by
  classical
  let q := envelopeProfileOfTraj (pwmTrajectory p htE htELe hge_at haff hK)
  have hq_hor : q.horizon = p.horizon := rfl; have hqz_eq : q.z = pwmZFun m p.z tExit K := rfl
  have hsel : ∀ t ∈ Set.Icc 0 q.horizon, q.g t = m.envelopeSelector (q.z t) := fun t ht =>
    congrArg m.envelopeSelector (clampedPath_eq_on q.toDepthTrajectory ht)
  refine ⟨hsel, ?_⟩; set Δ := tExit / (K : ℝ)
  let s : ℕ → ℝ := fun j => (j : ℝ) * Δ
  let S_pwm : Finset ℝ := insert tExit (insert p.horizon
    ((Finset.range (K + 1)).image s ∪ (Finset.range K).image (pwmMPt m p.z Δ)))
  have hS_sub : (↑S_pwm : Set ℝ) ⊆ Set.Icc 0 p.horizon := fun x hx => by
    simp only [S_pwm, Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_range,
      Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Iio] at hx
    rcases hx with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨htE.le, htELe.le⟩
    · exact ⟨p.hhorizon, le_rfl⟩
    · exact pwm_grid_mem p htE.le htELe.le hK (Nat.lt_succ_iff.mp hj)
    · have hm := (pwmCellZ_props p ⟨htE.le, htELe.le⟩ hK k hk).1
      exact ⟨(pwm_grid_mem p htE.le htELe.le hK hk.le).1.trans hm.1,
        hm.2.trans (by simpa only [Nat.cast_succ] using (pwm_grid_mem p htE.le htELe.le hK hk).2)⟩
  obtain ⟨S_sw, hS_sw_sub, hS_sw⟩ := m.envelopeSelector_finite_switch_points q.toDepthTrajectory
  let S := S_pwm ∪ S_sw
  have h0S : (0 : ℝ) ∈ S := Finset.mem_union_left _ <| Finset.mem_insert_of_mem <|
    Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), by simp [s]⟩
  have hTS : p.horizon ∈ S := Finset.mem_union_left _ <| Finset.mem_insert_of_mem <|
    Finset.mem_insert_self _ _
  obtain ⟨M, t, ht0, htM, hpart⟩ := partition_of_finset S h0S hTS (by
    rw [Finset.coe_union]; exact Set.union_subset hS_sub (hq_hor ▸ hS_sw_sub))
  refine ⟨M, t, t.monotone, ht0, hq_hor ▸ htM, fun j => ?_⟩
  let a := t j.castSucc; let b := t j.succ; obtain ⟨ha_mem, hb_mem, hab, hdisj⟩ := hpart j
  obtain ⟨g, hg⟩ := hS_sw a b (hq_hor ▸ ha_mem) (hq_hor ▸ hb_mem) hab
    (hdisj.mono_right (Finset.coe_subset.mpr Finset.subset_union_right))
  refine ⟨?_, g, fun u hu => by
    rw [hsel u ⟨ha_mem.1.trans hu.1.le, hu.2.le.trans (hq_hor ▸ hb_mem.2)⟩]; exact hg u hu⟩
  have hdisj_pwm := hdisj.mono_right (Finset.coe_subset.mpr Finset.subset_union_left)
  have hnot_tE : tExit ∉ Set.Ioo a b := fun h => Set.disjoint_left.mp hdisj_pwm h
    (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  rcases le_or_gt b tExit with hb_le | hlt_b
  · let F := (Finset.range K).filter fun k => s k ≤ a
    have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK,
      by simp only [s, Nat.cast_zero, zero_mul]; exact ha_mem.1⟩
    set k := F.max' ⟨0, h0F⟩; have hk_mem := Finset.mem_filter.mp (F.max'_mem ⟨0, h0F⟩)
    have hk_lt : k < K := Finset.mem_range.mp hk_mem.1; have hsk_le : s k ≤ a := hk_mem.2
    have hb_sk1 : b ≤ s (k + 1) := by
      by_contra hlt
      have hsk1_le : s (k + 1) ≤ a := not_lt.mp fun halt => Set.disjoint_left.mp hdisj_pwm
        ⟨halt, not_le.mp hlt⟩ (Finset.mem_coe.mpr <| Finset.mem_insert_of_mem <|
          Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
          Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt), rfl⟩)
      by_cases hk1 : k + 1 < K
      · exact absurd (Finset.le_max' F (k + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk1, hsk1_le⟩)) (by omega)
      · have hs_eq : s (k + 1) = tExit := by
          dsimp only [s]; rw [show k + 1 = K by omega]
          exact mul_div_cancel₀ tExit (Nat.cast_ne_zero.mpr hK.ne')
        linarith
    have hnot_mPt : pwmMPt m p.z Δ k ∉ Set.Ioo a b := fun h => Set.disjoint_left.mp hdisj_pwm h
      (Finset.mem_coe.mpr <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩)
    have hqz : ∀ u ∈ Set.Icc a b, q.z u = pwmCellZ m p.z Δ k u := fun u hu => by
      rw [hqz_eq]; refine pwmZFun_eq_cell p htE htELe.le hK k hk_lt ⟨hsk_le.trans hu.1, ?_⟩
      have h1 := hu.2.trans hb_sk1; dsimp only [s] at h1; push_cast at h1; exact h1
    rcases le_or_gt b (pwmMPt m p.z Δ k) with hbm | hmb
    · left; intro u hu; rw [hqz u hu, hqz a ⟨le_rfl, hab.le⟩,
        pwmCellZ_eq_of_le (hu.2.trans hbm), pwmCellZ_eq_of_le (hab.le.trans hbm)]
    · have hma : pwmMPt m p.z Δ k ≤ a := not_lt.mp fun h => hnot_mPt ⟨h, hmb⟩
      right; intro u hu; rw [hqz u hu, hqz a ⟨le_rfl, hab.le⟩,
        pwmCellZ_eq_of_ge (hma.trans hu.1), pwmCellZ_eq_of_ge hma]; ring
  · have hta : tExit ≤ a := not_lt.mp fun h => hnot_tE ⟨h, hlt_b⟩
    have hqz_tail : ∀ u ∈ Set.Icc a b, q.z u = p.z tExit - m.zDotMax * (u - tExit) :=
      fun u hu => by
        rw [hqz_eq, pwmZFun_tail_eq p htE htELe.le hK ⟨hta.trans hu.1, hu.2.trans hb_mem.2⟩,
          haff u ⟨hta.trans hu.1, hu.2.trans hb_mem.2⟩]
    right; intro u hu; rw [hqz_tail u hu, hqz_tail a ⟨le_rfl, hab.le⟩]; ring

/-! ## Quantitative `L¹` Driving-Input Bound and Uniform Convergence -/

private lemma pwm_depth_error_le (p : DepthTrajectory m 0) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit < p.horizon) (hge_at : m.zExit ≤ p.z tExit)
    (haff : ∀ s ∈ Set.Icc tExit p.horizon, p.z s = p.z tExit - m.zDotMax * (s - tExit))
    {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    |(pwmTrajectory p htE htELe hge_at haff hK).z t - p.z t| ≤ m.zDotMax * (tExit / (K : ℝ)) := by
  have htz : (pwmTrajectory p htE htELe hge_at haff hK).z = pwmZFun m p.z tExit K := rfl
  set Δ := tExit / (K : ℝ); have hΔ : 0 < Δ := div_pos htE (Nat.cast_pos.mpr hK)
  rcases le_or_gt tExit t with htail | hlt
  · rw [htz, pwmZFun_tail_eq p htE htELe.le hK ⟨htail, ht.2⟩, sub_self, abs_zero]
    exact mul_nonneg m.hzDotMax.le hΔ.le
  · set k := Nat.floor (t / Δ)
    have hk_lt : k < K := (Nat.floor_lt (div_nonneg ht.1 hΔ.le)).mpr
      ((div_lt_iff₀ hΔ).mpr (hlt.trans_eq (mul_div_cancel₀ tExit
        (Nat.cast_ne_zero.mpr hK.ne')).symm))
    have hsk_le : (k : ℝ) * Δ ≤ t := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg ht.1 hΔ.le))
    have ht_sk1 : t ≤ ((k : ℝ) + 1) * Δ := ((div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)).le
    have hsk_mem := pwm_grid_mem p htE.le htELe.le hK hk_lt.le
    have hsk1_mem : ((k : ℝ) + 1) * Δ ∈ Set.Icc 0 p.horizon := by
      simpa only [Nat.cast_succ] using pwm_grid_mem p htE.le htELe.le hK hk_lt
    have hpr := pwmCellZ_props p ⟨htE.le, htELe.le⟩ hK k hk_lt
    have hz_in : p.z t ∈ Set.Icc (p.z (((k : ℝ) + 1) * Δ)) (p.z ((k : ℝ) * Δ)) :=
      ⟨p.z_antitoneOn ht hsk1_mem ht_sk1, p.z_antitoneOn hsk_mem ht hsk_le⟩
    have hq_in : pwmCellZ m p.z Δ k t ∈ Set.Icc (p.z (((k : ℝ) + 1) * Δ)) (p.z ((k : ℝ) * Δ)) :=
      ⟨hpr.2.2.1 ▸ hpr.2.2.2.1 ⟨hsk_le, ht_sk1⟩ ⟨by linarith, le_rfl⟩ ht_sk1,
       hpr.2.1 ▸ hpr.2.2.2.1 ⟨le_rfl, by linarith⟩ ⟨hsk_le, ht_sk1⟩ hsk_le⟩
    rw [htz, pwmZFun_eq_cell p htE htELe.le hK k hk_lt ⟨hsk_le, ht_sk1⟩]
    have hdiff : |pwmCellZ m p.z Δ k t - p.z t| ≤ p.z ((k : ℝ) * Δ) - p.z (((k : ℝ) + 1) * Δ) :=
      abs_le.mpr ⟨by linarith [hq_in.1, hz_in.2], by linarith [hq_in.2, hz_in.1]⟩
    have hlip := (p.z_lipschitzOnWith m.hzDotMax.le).dist_le_mul ((k : ℝ) * Δ) hsk_mem
      (((k : ℝ) + 1) * Δ) hsk1_mem
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le,
      abs_of_nonneg (sub_nonneg.mpr (p.z_antitoneOn hsk_mem hsk1_mem (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr (by linarith)),
      show -((k : ℝ) * Δ - ((k : ℝ) + 1) * Δ) = Δ by ring] at hlip
    exact hdiff.trans hlip

private lemma card_filter_disjoint_witness {K : ℕ} (C_part : Finset ℝ) (Q : Fin K → ℝ → Prop)
    (B : Finset (Fin K)) (hB : ∀ k ∈ B, ∃ c ∈ C_part, Q k c)
    (hdisj : ∀ k₁ k₂ : Fin K, k₁.1 < k₂.1 → ∀ c, Q k₁ c → ¬ Q k₂ c) : B.card ≤ C_part.card := by
  classical
  choose f hfC hfQ using fun k : {k : Fin K // k ∈ B} => hB k.1 k.2
  have hinj : Function.Injective fun k : {k : Fin K // k ∈ B} => (⟨f k, hfC k⟩ : C_part) :=
    fun k₁ k₂ heq => by
      by_contra hne; have hval : f k₁ = f k₂ := congrArg Subtype.val heq
      have hne1 : k₁.1.1 ≠ k₂.1.1 := fun h => hne (Subtype.ext (Fin.ext h))
      wlog hlt : k₁.1.1 < k₂.1.1 generalizing k₁ k₂
      · exact this k₂ k₁ heq.symm (Ne.symm hne) hval.symm (Ne.symm hne1)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne1))
      exact hdisj k₁.1 k₂.1 hlt (f k₁) (hfQ k₁) (hval ▸ hfQ k₂)
  simpa only [Fintype.card_coe] using (Fintype.card_le_of_injective _ hinj)

private lemma cell_of_no_endpoints (P : DecompressionModel.FeasibilityPartition G m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ m.zMax) (hab : a < b)
    (hno : ∀ j : Fin (P.numCells + 1), P.endpoints j ∉ Set.Icc a b) :
    ∃ j : Fin P.numCells, a ∈ Set.Ioo (P.endpoints j.castSucc) (P.endpoints j.succ) ∧
      b ∈ Set.Ioo (P.endpoints j.castSucc) (P.endpoints j.succ) := by
  classical
  have h0 : P.endpoints 0 < a := lt_of_le_of_ne (P.hzero.symm ▸ ha) fun h =>
    hno 0 ⟨h.ge, h.le.trans hab.le⟩
  let U := Finset.univ.filter fun j : Fin (P.numCells + 1) => P.endpoints j < a
  have hU : U.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
  set j₀ := U.max' hU
  have hj₀_mem : P.endpoints j₀ < a := (Finset.mem_filter.mp (U.max'_mem hU)).2
  have hj₀_lt : j₀.1 < P.numCells := by
    by_contra hge
    have hlast : j₀ = Fin.last P.numCells := Fin.ext (by have := j₀.2; rw [Fin.val_last]; omega)
    rw [hlast, P.hzMax] at hj₀_mem; linarith
  let j : Fin P.numCells := ⟨j₀.1, hj₀_lt⟩
  have hj_hi : b < P.endpoints j.succ := by
    by_contra hle
    have hlt_a : P.endpoints j.succ < a := not_le.mp fun h1 => hno j.succ ⟨h1, not_lt.mp hle⟩
    have hmax := Finset.le_max' U j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_a⟩)
    rw [Fin.le_def, Fin.val_succ] at hmax; dsimp only [j] at hmax; omega
  exact ⟨j, ⟨hj₀_mem, hab.trans hj_hi⟩, ⟨hj₀_mem.trans hab, hj_hi⟩⟩

private lemma pwm_drivingInput_L1_bound [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (p : PureProfile m) {tExit : ℝ} (htE : 0 < tExit)
    (htELe : tExit < p.horizon) (hge_at : m.zExit ≤ p.z tExit)
    (haff : ∀ s ∈ Set.Icc tExit p.horizon, p.z s = p.z tExit - m.zDotMax * (s - tExit))
    {K : ℕ} (hK : 0 < K) :
    let q := envelopeProfileOfTraj (pwmTrajectory p.toDepthTrajectory htE htELe hge_at haff hK)
    let pEnv := envelopeProfileOfTraj p.toDepthTrajectory
    let Qmax := m.ambientPressure m.zMax - m.w
    ∫ t in (0 : ℝ)..p.horizon, |q.drivingInput t - pEnv.drivingInput t| ≤
      (tExit * m.gamma * m.zDotMax +
        2 * ((m.feasibilityPartition.numCells + 1 : ℕ) : ℝ) * Qmax) * (tExit / (K : ℝ)) := by
  classical
  intro q pEnv Qmax
  have hq_hor : q.horizon = p.horizon := rfl; have hqz_eq : q.z = pwmZFun m p.z tExit K := rfl
  have hp_hor : pEnv.horizon = p.horizon := rfl; have hpz : pEnv.z = p.z := rfl
  set Δ := tExit / (K : ℝ); have hΔ : 0 < Δ := div_pos htE (Nat.cast_pos.mpr hK)
  let s : ℕ → ℝ := fun j => (j : ℝ) * Δ
  have hs_mem : ∀ j ≤ K, s j ∈ Set.Icc 0 p.horizon := fun j hj =>
    pwm_grid_mem p.toDepthTrajectory htE.le htELe.le hK hj
  let P := m.feasibilityPartition; let C_part : Finset ℝ := Finset.univ.image P.endpoints
  let Q₁ : Fin K → ℝ → Prop := fun k c =>
    p.z (s (k.1 + 1)) < p.z (s k.1) ∧ c ∈ Set.Ioc (p.z (s (k.1 + 1))) (p.z (s k.1))
  let Q₂ : Fin K → ℝ → Prop := fun k c =>
    p.z (s (k.1 + 1)) < p.z (s k.1) ∧ c ∈ Set.Ico (p.z (s (k.1 + 1))) (p.z (s k.1))
  let Bad₁ := Finset.univ.filter fun k : Fin K => ∃ c ∈ C_part, Q₁ k c
  let Bad₂ := Finset.univ.filter fun k : Fin K => ∃ c ∈ C_part, Q₂ k c
  have hanti_k : ∀ (k₁ k₂ : Fin K), k₁.1 < k₂.1 → p.z (s k₂.1) ≤ p.z (s (k₁.1 + 1)) :=
    fun k₁ k₂ hlt => p.z_antitoneOn (hs_mem (k₁.1 + 1) k₁.2) (hs_mem k₂.1 k₂.2.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hΔ.le)
  have hBad₁_card : Bad₁.card ≤ P.numCells + 1 :=
    (card_filter_disjoint_witness C_part Q₁ Bad₁ (fun _ hk => (Finset.mem_filter.mp hk).2)
      fun k₁ k₂ hlt _ h1 h2 => by linarith [hanti_k k₁ k₂ hlt, h1.2.1, h2.2.2]).trans
      (Finset.card_image_le.trans_eq (Finset.card_fin _))
  have hBad₂_card : Bad₂.card ≤ P.numCells + 1 :=
    (card_filter_disjoint_witness C_part Q₂ Bad₂ (fun _ hk => (Finset.mem_filter.mp hk).2)
      fun k₁ k₂ hlt _ h1 h2 => by linarith [hanti_k k₁ k₂ hlt, h1.2.1, h2.1, h2.2.2]).trans
      (Finset.card_image_le.trans_eq (Finset.card_fin _))
  let diff := fun t => |q.drivingInput t - pEnv.drivingInput t|
  have hint_diff : IntervalIntegrable diff volume 0 p.horizon :=
    ((hq_hor ▸ q.drivingInput_intervalIntegrable).sub
      (hp_hor ▸ pEnv.drivingInput_intervalIntegrable)).norm
  have hdiff_bdd : ∀ t ∈ Set.Icc 0 p.horizon, diff t ≤ Qmax := fun t ht => by
    have hq_nn := m.inspiredInert_nonneg (q.g t) (q.hz_range t (hq_hor ▸ ht)).1
    have hq_le := m.inspiredInert_le (g := q.g t) (q.hz_range t (hq_hor ▸ ht)).1
      (q.hz_range t (hq_hor ▸ ht)).2
    have hp_nn := m.inspiredInert_nonneg (pEnv.g t) (pEnv.hz_range t (hp_hor ▸ ht)).1
    have hp_le := m.inspiredInert_le (g := pEnv.g t) (pEnv.hz_range t (hp_hor ▸ ht)).1
      (pEnv.hz_range t (hp_hor ▸ ht)).2
    rw [show diff t = |q.drivingInput t - pEnv.drivingInput t| from rfl, pure_drivingInput_eq,
      pure_drivingInput_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  have hgood_bound : ∀ k : Fin K, k ∉ Bad₁ ∪ Bad₂ →
      ∀ t ∈ Set.Icc (s k.1) (s (k.1 + 1)), diff t ≤ m.gamma * m.zDotMax * Δ := by
    intro k hk_not t ht
    have ht_all : t ∈ Set.Icc 0 p.horizon :=
      ⟨(hs_mem k.1 k.2.le).1.trans ht.1, ht.2.trans (hs_mem (k.1 + 1) k.2).2⟩
    have hz_anti := p.z_antitoneOn (hs_mem k.1 k.2.le) (hs_mem (k.1 + 1) k.2)
      (by dsimp only [s]; push_cast; linarith)
    have hpr := pwmCellZ_props p.toDepthTrajectory ⟨htE.le, htELe.le⟩ hK k.1 k.2
    have hqz_in : q.z t ∈ Set.Icc (p.z (s (k.1 + 1))) (p.z (s k.1)) := by
      have ht' : t ∈ Set.Icc ((k.1 : ℝ) * Δ) (((k.1 : ℝ) + 1) * Δ) := by
        dsimp only [s] at ht; push_cast at ht; exact ht
      rw [hqz_eq, pwmZFun_eq_cell p.toDepthTrajectory htE htELe.le hK k.1 k.2 ht']
      dsimp only [s]; push_cast
      exact ⟨hpr.2.2.1 ▸ hpr.2.2.2.1 ht' ⟨by linarith, le_rfl⟩ ht'.2,
        hpr.2.1 ▸ hpr.2.2.2.1 ⟨le_rfl, by linarith⟩ ht' ht'.1⟩
    have hpz_in : p.z t ∈ Set.Icc (p.z (s (k.1 + 1))) (p.z (s k.1)) :=
      ⟨p.z_antitoneOn ht_all (hs_mem (k.1 + 1) k.2) ht.2,
       p.z_antitoneOn (hs_mem k.1 k.2.le) ht_all ht.1⟩
    have hsel_eq : q.g t = pEnv.g t := by
      dsimp only [q, pEnv, envelopeProfileOfTraj]
      rw [clampedPath_eq_on _ (hq_hor ▸ ht_all), clampedPath_eq_on p.toDepthTrajectory ht_all]
      change m.envelopeSelector (q.z t) = m.envelopeSelector (p.z t)
      rcases eq_or_lt_of_le hz_anti with heq | hlt
      · rw [show q.z t = p.z t by linarith [hqz_in.1, hqz_in.2, hpz_in.1, hpz_in.2]]
      · have hno : ∀ j : Fin (P.numCells + 1),
            P.endpoints j ∉ Set.Icc (p.z (s (k.1 + 1))) (p.z (s k.1)) := fun j hcc =>
          (eq_or_lt_of_le hcc.1).elim
            (fun h => hk_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              _, Finset.mem_image_of_mem _ (Finset.mem_univ j), hlt, h ▸ le_rfl, h ▸ hlt⟩)))
            (fun hgt => hk_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              _, Finset.mem_image_of_mem _ (Finset.mem_univ j), hlt, hgt, hcc.2⟩)))
        obtain ⟨j, hlo, hhi⟩ := cell_of_no_endpoints P
          (p.hz_range _ (hs_mem (k.1 + 1) k.2)).1 (p.hz_range _ (hs_mem k.1 k.2.le)).2 hlt hno
        exact m.envelopeSelector_const_on_cell j ⟨hlo.1.trans_le hqz_in.1, hqz_in.2.trans_lt hhi.2⟩
          ⟨hlo.1.trans_le hpz_in.1, hpz_in.2.trans_lt hhi.2⟩
    dsimp only [diff]; rw [pure_drivingInput_eq, pure_drivingInput_eq, hsel_eq, hpz,
      inspiredInert_val, inspiredInert_val, ← mul_sub, abs_mul,
      abs_of_nonneg (m.inertFrac_nonneg _), ambientPressure_val, ambientPressure_val,
      show m.pSurf + m.gamma * q.z t - m.w - (m.pSurf + m.gamma * p.z t - m.w) =
        m.gamma * (q.z t - p.z t) by ring, abs_mul, abs_of_pos m.hgamma]
    exact (mul_le_of_le_one_left (mul_nonneg m.hgamma.le (abs_nonneg _))
      (m.inertFrac_le_one _)).trans ((mul_le_mul_of_nonneg_left
      (pwm_depth_error_le p.toDepthTrajectory htE htELe hge_at haff hK ht_all) m.hgamma.le).trans_eq
      (by ring))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_diff.mono_set (Set.uIcc_of_le p.hhorizon ▸ Set.uIcc_of_le htE.le ▸
      Set.Icc_subset_Icc_right htELe.le))
    (hint_diff.mono_set (Set.uIcc_of_le p.hhorizon ▸ Set.uIcc_of_le htELe.le ▸
      Set.Icc_subset_Icc_left htE.le))
  have htail_zero : ∫ t in tExit..p.horizon, diff t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    have hm : t ∈ Set.Icc tExit p.horizon := Set.uIcc_of_le htELe.le ▸ ht
    have hqz : q.z t = p.z t := by
      rw [hqz_eq]; exact pwmZFun_tail_eq p.toDepthTrajectory htE htELe.le hK hm
    have hqg : q.g t = pEnv.g t := by
      dsimp only [q, pEnv, envelopeProfileOfTraj]
      rw [clampedPath_eq_on _ (hq_hor ▸ ⟨htE.le.trans hm.1, hm.2⟩),
        clampedPath_eq_on p.toDepthTrajectory ⟨htE.le.trans hm.1, hm.2⟩]
      change m.envelopeSelector (q.z t) = m.envelopeSelector (p.z t); rw [hqz]
    simp [diff, pure_drivingInput_eq, hqg, hqz, hpz]
  have hsK : s K = tExit := mul_div_cancel₀ tExit (Nat.cast_ne_zero.mpr hK.ne')
  have hsk_le_nat : ∀ k : ℕ, s k ≤ s (k + 1) := fun k => by dsimp only [s]; push_cast; linarith
  have hsum_cells : ∫ t in (0 : ℝ)..tExit, diff t =
      ∑ k : Fin K, ∫ t in s k.1..s (k.1 + 1), diff t := by
    rw [← show s 0 = 0 by simp [s], ← hsK, ← intervalIntegral.sum_integral_adjacent_intervals
      fun k hk => hint_diff.mono_set (Set.uIcc_of_le p.hhorizon ▸ Set.uIcc_of_le (hsk_le_nat k) ▸
        Set.Icc_subset_Icc (hs_mem k hk.le).1 (hs_mem (k + 1) hk).2)]
    exact (Fin.sum_univ_eq_sum_range (fun k => ∫ t in s k..s (k + 1), diff t) K).symm
  rw [← hsplit, htail_zero, add_zero, hsum_cells, ← Finset.sum_add_sum_compl (Bad₁ ∪ Bad₂)]
  have hcell_le : ∀ (B : Finset (Fin K)) (M : ℝ),
      (∀ k ∈ B, ∀ t ∈ Set.Icc (s k.1) (s (k.1 + 1)), diff t ≤ M) →
      ∑ k ∈ B, ∫ t in s k.1..s (k.1 + 1), diff t ≤ (B.card : ℝ) * (Δ * M) := fun B M hBM =>
    (Finset.sum_le_sum fun k hk => (intervalIntegral.integral_mono_on (hsk_le_nat k.1)
      (hint_diff.mono_set (Set.uIcc_of_le p.hhorizon ▸ Set.uIcc_of_le (hsk_le_nat k.1) ▸
        Set.Icc_subset_Icc (hs_mem k.1 k.2.le).1 (hs_mem (k.1 + 1) k.2).2))
      intervalIntegrable_const (hBM k hk)).trans_eq (by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show s (k.1 + 1) - s k.1 = Δ by dsimp only [s]; push_cast; ring])).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_u : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ 2 * ((P.numCells + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_union_le Bad₁ Bad₂).trans (by linarith [hBad₁_card, hBad₂_card])
  have hbad_sum : ∑ k ∈ Bad₁ ∪ Bad₂, ∫ t in s k.1..s (k.1 + 1), diff t ≤
      2 * ((m.feasibilityPartition.numCells + 1 : ℕ) : ℝ) * Qmax * Δ :=
    (hcell_le _ Qmax fun k _ t ht => hdiff_bdd t
      ⟨(hs_mem k.1 k.2.le).1.trans ht.1, ht.2.trans (hs_mem (k.1 + 1) k.2).2⟩).trans
      ((mul_le_mul_of_nonneg_right hcard_u
        (mul_nonneg hΔ.le (m.ambientPressure_sub_w_pos m.hzMax).le)).trans_eq (by ring))
  have hgood_sum : ∑ k ∈ (Bad₁ ∪ Bad₂)ᶜ, ∫ t in s k.1..s (k.1 + 1), diff t ≤
      tExit * m.gamma * m.zDotMax * Δ := by
    have hm_nn : 0 ≤ Δ * (m.gamma * m.zDotMax * Δ) :=
      mul_nonneg hΔ.le (mul_nonneg (mul_nonneg m.hgamma.le m.hzDotMax.le) hΔ.le)
    have hcard_le : (((Bad₁ ∪ Bad₂)ᶜ : Finset (Fin K)).card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Finset.card_fin K)
    dsimp only [s] at hsK
    exact (hcell_le _ _ fun k hk => hgood_bound k (Finset.mem_compl.mp hk)).trans
      ((mul_le_mul_of_nonneg_right hcard_le hm_nn).trans_eq
        (by rw [show (K : ℝ) * (Δ * (m.gamma * m.zDotMax * Δ)) =
              ((K : ℝ) * Δ) * m.gamma * m.zDotMax * Δ by ring, hsK]))
  linarith [hbad_sum, hgood_sum]

private lemma tissueState_dist_le_L1 [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (q r : PureProfile m) {T : ℝ} (hqT : q.horizon = T) (hrT : r.horizon = T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖q.tissueState t - r.tissueState t‖ ≤
      (∑ i : Fin m.n, m.rateConst i) *
        ∫ s in (0 : ℝ)..T, |q.drivingInput s - r.drivingInput s| := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hcoord : ∀ i : Fin m.n, |q.tissueState t i - r.tissueState t i| ≤
      m.rateConst i * ∫ s in (0 : ℝ)..T, |q.drivingInput s - r.drivingInput s| := fun i => by
    have hk := m.rateConst_pos i
    have hsub_t := Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2
    have he_c : ContinuousOn (fun s => Real.exp (-m.rateConst i * (t - s))) (Set.uIcc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hdiff_eq : q.tissueState t i - r.tissueState t i = m.rateConst i * ∫ s in (0 : ℝ)..t,
        Real.exp (-m.rateConst i * (t - s)) * (q.drivingInput s - r.drivingInput s) := by
      rw [pure_tissueState_eq, pure_tissueState_eq, m.tissuePath_apply, m.tissuePath_apply,
        tissueCoord_val, tissueCoord_val, ← show (fun s => Real.exp (-m.rateConst i * (t - s)) *
          q.drivingInput s - Real.exp (-m.rateConst i * (t - s)) * r.drivingInput s) = fun s =>
          Real.exp (-m.rateConst i * (t - s)) * (q.drivingInput s - r.drivingInput s) from
          funext fun _ => by ring, intervalIntegral.integral_sub
          (((hqT ▸ q.drivingInput_intervalIntegrable).mono_set hsub_t).continuousOn_mul he_c)
          (((hrT ▸ r.drivingInput_intervalIntegrable).mono_set hsub_t).continuousOn_mul he_c)]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos hk]; refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [← Real.norm_eq_abs]
    have hint_all := ((hqT ▸ q.drivingInput_intervalIntegrable).sub
      (hrT ▸ r.drivingInput_intervalIntegrable)).norm
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (hint_all.mono_set hsub_t)).trans ?_
    · filter_upwards with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hk, hs.2]))
    · have hsum := intervalIntegral.integral_add_adjacent_intervals (hint_all.mono_set hsub_t)
        (hint_all.mono_set
          (Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le ht.2 ▸ Set.Icc_subset_Icc_left ht.1))
      have hnn : 0 ≤ ∫ s in t..T, |q.drivingInput s - r.drivingInput s| :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
      simp_rw [Real.norm_eq_abs] at hsum ⊢; linarith
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine (Real.sqrt_le_sqrt ((Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i =>
    |q.tissueState t i - r.tissueState t i|) fun _ _ => abs_nonneg _).trans_eq'
    (Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply, sq_abs]))).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hcoord i

private lemma tissueState_norm_le [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (r : PureProfile m) {T : ℝ} (hr : r.horizon = T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖r.tissueState t‖ ≤ Real.sqrt (∑ i : Fin m.n,
      (m.pInit i + m.rateConst i * T * (m.ambientPressure m.zMax - m.w)) ^ 2) + 1 := by
  set Qmax := m.ambientPressure m.zMax - m.w
  have hQmax_nn : 0 ≤ Qmax := (m.ambientPressure_sub_w_pos m.hzMax).le
  have hcoord_b : ∀ i : Fin m.n, 0 ≤ r.tissueState t i ∧
      r.tissueState t i ≤ m.pInit i + m.rateConst i * T * Qmax := fun i => by
    have hk := m.rateConst_pos i
    refine ⟨r.tissueState_mem_nonnegOrthant (hr ▸ ht) i, ?_⟩
    rw [pure_tissueState_eq, m.tissuePath_apply, tissueCoord_val]
    have h1 : Real.exp (-m.rateConst i * t) * m.pInit i ≤ m.pInit i := mul_le_of_le_one_left
      (m.hpInit_nonneg i) (Real.exp_le_one_iff.mpr (by nlinarith [hk, ht.1]))
    have h2 : ∫ s in (0 : ℝ)..t, Real.exp (-m.rateConst i * (t - s)) * r.drivingInput s ≤
        ∫ _ in (0 : ℝ)..t, Qmax := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 ?_ intervalIntegrable_const ?_
      · exact ((hr ▸ r.drivingInput_intervalIntegrable).mono_set (Set.uIcc_of_le (ht.1.trans ht.2) ▸
          Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2)).continuousOn_mul
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hsm : s ∈ Set.Icc 0 r.horizon := ⟨hs.1, hs.2.trans (hr ▸ ht.2)⟩
        rw [pure_drivingInput_eq]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hk, hs.2]))
          (m.inspiredInert_le (r.hz_range s hsm).1 (r.hz_range s hsm).2)
          (m.inspiredInert_nonneg _ (r.hz_range s hsm).1) zero_le_one).trans_eq (one_mul _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 hQmax_nn) hk.le]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
    simpa only [pure_tissueState_eq, m.tissuePath_apply] using sq_le_sq'
      (by linarith [(hcoord_b i).1, (hcoord_b i).2]) (hcoord_b i).2)).trans
    (le_add_of_nonneg_right zero_le_one)

/-! ## Finite Segmented Approximation Theorems (`prop:segmented`) -/

/-- Any pure decompression profile can be approximated in horizon (exact) and risk (within `ε`) by
a finite segmented pure minimum-inert envelope profile (`prop:segmented`). -/
theorem exists_segmented_near_pure [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : PureProfile m) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : PureProfile m,
      IsSegmentedProfile q ∧ q.horizon = p.horizon ∧ q.totalRisk ≤ p.totalRisk + ε := by
  classical
  let pEnv := envelopeProfileOfTraj p.toDepthTrajectory
  have hpEnv_hor : pEnv.horizon = p.horizon := rfl; have hpEnv_z : pEnv.z = p.z := rfl
  have hEnv_sel : ∀ t ∈ Set.Icc 0 pEnv.horizon, pEnv.g t = m.envelopeSelector (pEnv.z t) :=
    fun t ht => congrArg m.envelopeSelector (clampedPath_eq_on p.toDepthTrajectory ht)
  rcases m.hzStart.1.eq_or_lt with hz0 | hzS
  · have hT0 : p.horizon = 0 := p.toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm
    refine ⟨pEnv, ⟨hEnv_sel, 0, fun _ => 0, monotone_const, rfl, hT0.symm, fun j => j.elim0⟩,
      rfl, (envelopeProfile_risk_le p).trans (le_add_of_nonneg_right hε.le)⟩
  have hp_pos : 0 < p.horizon := (div_pos hzS m.hzDotMax).trans_le p.horizon_ge_transit
  obtain ⟨htE_mem, hge_at, haff⟩ := exitTime_spec p.toDepthTrajectory hp_pos
  set tExit := sInf {t ∈ Set.Icc 0 p.horizon | p.z t < m.zExit}
  rcases htE_mem.1.eq_or_lt with htE0 | htE_pos
  · obtain ⟨S_sw, hS_sw_sub, hS_sw⟩ :=
      m.envelopeSelector_finite_switch_points pEnv.toDepthTrajectory
    let S := ({0, p.horizon} : Finset ℝ) ∪ S_sw
    obtain ⟨M, t, ht0, htM, hpart⟩ := partition_of_finset S
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (by
        rw [Finset.coe_union]; refine Set.union_subset ?_ hS_sw_sub
        intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl; exacts [⟨le_rfl, p.hhorizon⟩, ⟨p.hhorizon, le_rfl⟩])
    refine ⟨pEnv, ⟨hEnv_sel, M, t, t.monotone, ht0, htM, fun j => ?_⟩, rfl,
      (envelopeProfile_risk_le p).trans (le_add_of_nonneg_right hε.le)⟩
    obtain ⟨ha_mem, hb_mem, hab, hdisj⟩ := hpart j
    obtain ⟨g, hg⟩ := hS_sw (t j.castSucc) (t j.succ) ha_mem hb_mem hab
      (hdisj.mono_right (Finset.coe_subset.mpr Finset.subset_union_right))
    refine ⟨Or.inr fun s hs => ?_, g, fun s hs => by
      rw [hEnv_sel s ⟨ha_mem.1.trans hs.1.le, hs.2.le.trans hb_mem.2⟩]; exact hg s hs⟩
    have h1 := haff s ⟨(htE0 ▸ ha_mem.1).trans hs.1, hs.2.trans hb_mem.2⟩
    have h2 := haff (t j.castSucc) ⟨htE0 ▸ ha_mem.1, ha_mem.2⟩; rw [hpEnv_z, h1, h2]; ring
  set T := p.horizon; set Qmax := m.ambientPressure m.zMax - m.w
  set R_P : ℝ := Real.sqrt (∑ i : Fin m.n, (m.pInit i + m.rateConst i * T * Qmax) ^ 2) + 1
  have huc := ((isCompact_Icc : IsCompact (Set.Icc 0 m.zMax)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m.n)) R_P)).uniformContinuousOn_of_continuous
    (m.runningPenalty_continuousOn.mono fun (x : ℝ × EuclideanSpace ℝ (Fin m.n)) hx =>
      ⟨hx.1.1, Set.mem_univ _⟩)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (2 * (T + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (m.hpsi_cont (pEnv.tissueState T)
    (pEnv.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr pEnv.hhorizon)))
    (ε / 2) (half_pos hε)
  set δ := min δ₁ δ₂; have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  set C_L1 := tExit * m.gamma * m.zDotMax +
    2 * ((m.feasibilityPartition.numCells + 1 : ℕ) : ℝ) * Qmax
  set kSum := ∑ i : Fin m.n, m.rateConst i
  have hkSum_nn : 0 ≤ kSum := Finset.sum_nonneg fun i _ => (m.rateConst_pos i).le
  have hC_L1_nn : 0 ≤ C_L1 := add_nonneg (mul_nonneg (mul_nonneg htE_pos.le m.hgamma.le)
    m.hzDotMax.le) (mul_nonneg (by positivity) (m.ambientPressure_sub_w_pos m.hzMax).le)
  set K : ℕ := Nat.ceil ((m.zDotMax + kSum * C_L1 + 1) * tExit / δ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_bound : (m.zDotMax + kSum * C_L1 + 1) * (tExit / (K : ℝ)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    exact (div_lt_iff₀ hδ_pos).mp ((Nat.le_ceil _).trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)) |>.trans_eq (mul_comm _ _)
  let q := envelopeProfileOfTraj
    (pwmTrajectory p.toDepthTrajectory htE_pos htE_mem.2 (hge_at htE_pos) haff hK_pos)
  have hq_hor : q.horizon = T := rfl
  have hL1 := pwm_drivingInput_L1_bound p htE_pos htE_mem.2 (hge_at htE_pos) haff hK_pos
  have hP_err : ∀ t ∈ Set.Icc 0 T, ‖q.tissueState t - pEnv.tissueState t‖ ≤
      kSum * C_L1 * (tExit / (K : ℝ)) := fun t ht =>
    (tissueState_dist_le_L1 q pEnv hq_hor hpEnv_hor ht).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL1 hkSum_nn)
  have hΔ_nn : 0 ≤ tExit / (K : ℝ) := div_nonneg htE_pos.le (Nat.cast_nonneg _)
  have hrun_diff : (∫ t in (0 : ℝ)..T, m.runningPenalty (q.z t) (q.tissueState t)) -
      (∫ t in (0 : ℝ)..T, m.runningPenalty (pEnv.z t) (pEnv.tissueState t)) ≤ ε / 2 := by
    rw [← intervalIntegral.integral_sub (hq_hor ▸ q.runningPenalty_intervalIntegrable)
      (hpEnv_hor ▸ pEnv.runningPenalty_intervalIntegrable)]
    refine (intervalIntegral.integral_mono_on p.hhorizon
      ((hq_hor ▸ q.runningPenalty_intervalIntegrable).sub
        (hpEnv_hor ▸ pEnv.runningPenalty_intervalIntegrable))
      (intervalIntegrable_const : IntervalIntegrable (fun _ => ε / (2 * (T + 1))) volume 0 T)
      fun t ht => ?_).trans ?_
    · have hdist_z : dist (q.z t) (pEnv.z t) < δ₂ := by
        rw [Real.dist_eq, hpEnv_z]
        have hmul : m.zDotMax * (tExit / (K : ℝ)) ≤
            (m.zDotMax + kSum * C_L1 + 1) * (tExit / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hkSum_nn hC_L1_nn]) hΔ_nn
        exact (pwm_depth_error_le p.toDepthTrajectory htE_pos htE_mem.2 (hge_at htE_pos) haff
          hK_pos ht).trans_lt (hmul.trans_lt (hK_bound.trans_le (min_le_right _ _)))
      have hdist_P : dist (q.tissueState t) (pEnv.tissueState t) < δ₂ := by
        rw [dist_eq_norm]
        exact (hP_err t ht).trans_lt ((mul_le_mul_of_nonneg_right (by linarith [m.hzDotMax])
          hΔ_nn).trans_lt (hK_bound.trans_le (min_le_right _ _)))
      have hlt := hδ₂ (q.z t, q.tissueState t) ⟨q.hz_range t (hq_hor ▸ ht),
          Metric.mem_closedBall.mpr
            (by rw [dist_zero_right]; exact tissueState_norm_le q hq_hor ht)⟩
        (pEnv.z t, pEnv.tissueState t) ⟨pEnv.hz_range t (hpEnv_hor ▸ ht),
          Metric.mem_closedBall.mpr
            (by rw [dist_zero_right]; exact tissueState_norm_le pEnv hpEnv_hor ht)⟩
        (max_lt hdist_z hdist_P)
      rw [Real.dist_eq] at hlt; exact (le_abs_self _).trans hlt.le
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hdpos : 0 < 2 * (T + 1) := by positivity
      calc T * (ε / (2 * (T + 1))) ≤ (T + 1) * (ε / (2 * (T + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hdpos).le
        _ = ε / 2 := by field_simp
  have hterm_diff : m.psi (q.tissueState T) - m.psi (pEnv.tissueState T) ≤ ε / 2 := by
    have hdist_P : dist (q.tissueState T) (pEnv.tissueState T) < δ₁ := by
      rw [dist_eq_norm]
      exact (hP_err T (Set.right_mem_Icc.mpr p.hhorizon)).trans_lt
        ((mul_le_mul_of_nonneg_right (by linarith [m.hzDotMax]) hΔ_nn).trans_lt
          (hK_bound.trans_le (min_le_left _ _)))
    have hlt := hδ₁ (q.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr (hq_hor ▸ p.hhorizon)))
      hdist_P
    rw [Real.dist_eq] at hlt; exact (le_abs_self _).trans hlt.le
  refine ⟨q, pwmProfile_segmented p.toDepthTrajectory htE_pos htE_mem.2 (hge_at htE_pos) haff
    hK_pos, rfl, ?_⟩
  have h1 : q.totalRisk ≤ pEnv.totalRisk + ε := by
    rw [pure_totalRisk_eq, pure_totalRisk_eq, hq_hor, hpEnv_hor]; linarith
  linarith [envelopeProfile_risk_le p]

private noncomputable def noHoldBaseProfile [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) : PureProfile m :=
  have hd_lin : ∀ t, HasDerivAt (fun s => m.zStart - m.zDotMax * s) (-m.zDotMax) t := fun t => by
    convert (hasDerivAt_const t m.zStart).sub ((hasDerivAt_id' t).const_mul m.zDotMax) using 1
    ring
  let baseTraj : DepthTrajectory m 0 :=
    { horizon := m.zStart / m.zDotMax, hhorizon := div_nonneg m.hzStart.1 m.hzDotMax.le,
      z := fun t => m.zStart - m.zDotMax * t,
      hz_ac := (LipschitzWith.of_dist_le_mul (K := m.zDotMax.toNNReal) fun x y => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le]
        simpa only [show m.zStart - m.zDotMax * x - (m.zStart - m.zDotMax * y) =
          -m.zDotMax * (x - y) by ring, abs_mul, abs_neg, abs_of_pos m.hzDotMax] using le_rfl
        ).lipschitzOnWith.absolutelyContinuousOnInterval,
      hz_range := fun t ht => ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2
        m.hzDotMax.le).trans_eq (mul_div_cancel₀ _ m.hzDotMax.ne')),
        (sub_le_self _ (mul_nonneg m.hzDotMax.le ht.1)).trans m.hzStart.2⟩,
      hz_start := by ring, hz_end := by rw [mul_div_cancel₀ _ m.hzDotMax.ne', sub_self],
      hz_first_hit := fun t ht => sub_pos.mpr
        ((mul_lt_mul_of_pos_left ht.2 m.hzDotMax).trans_eq (mul_div_cancel₀ _ m.hzDotMax.ne')),
      hz_rate := Eventually.of_forall fun t => ⟨(hd_lin t).deriv.symm ▸ hd_lin t,
        by rw [(hd_lin t).deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩⟩,
      hz_exit := Eventually.of_forall fun t _ _ => (hd_lin t).deriv }
  let hsel := exists_measurable_gas_selection m (T := baseTraj.horizon)
    (clampedPath_measurable baseTraj) (fun t _ => clampedPath_range baseTraj t)
  { toDepthTrajectory := baseTraj, g := hsel.choose, hg_meas := hsel.choose_spec.1,
    hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      have h := hsel.choose_spec.2 t ht; rwa [clampedPath_eq_on baseTraj ht] at h }

/-- For every `0 ≤ λ` and `ε > 0`, a finite segmented pure minimum-inert envelope profile achieves
cost `J_λ` within `ε` of the infimal scalarized value (`prop:segmented`). -/
theorem exists_segmented_near_scalarInf (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {lam : ℝ} (hlam : 0 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PureProfile m, IsSegmentedProfile p ∧
      p.scalarCost lam ≤ sInf {v : ℝ | ∃ q : PureProfile m, q.scalarCost lam = v} + ε := by
  classical
  let S : Set ℝ := {v : ℝ | ∃ q : PureProfile m, q.scalarCost lam = v}
  have hS_bdd : BddBelow S :=
    ⟨0, fun _ ⟨q, hq⟩ => hq ▸ q.hhorizon.trans (q.horizon_le_scalarCost hlam)⟩
  obtain ⟨_, ⟨p₀, rfl⟩, hp₀⟩ := (csInf_lt_iff hS_bdd ⟨_, noHoldBaseProfile m, rfl⟩).mp
    (lt_add_of_pos_right (sInf S) (half_pos hε))
  obtain ⟨q, hq_seg, hq_hor, hq_risk⟩ :=
    exists_segmented_near_pure p₀ (ε := ε / (2 * (lam + 1))) (div_pos hε (by positivity))
  refine ⟨q, hq_seg, ?_⟩; rw [pure_scalarCost_eq, hq_hor]
  have h1 : lam * q.totalRisk ≤ lam * p₀.totalRisk + ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hq_risk hlam
    have hbound : lam * (ε / (2 * (lam + 1))) ≤ ε / 2 := by
      have hd : 0 < 2 * (lam + 1) := by positivity
      calc lam * (ε / (2 * (lam + 1))) ≤ (lam + 1) * (ε / (2 * (lam + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hd).le
        _ = ε / 2 := by field_simp
    linarith [mul_add lam p₀.totalRisk (ε / (2 * (lam + 1)))]
  rw [pure_scalarCost_eq] at hp₀; linarith

/-- For any feasible capped problem `(P_cap)` and `ε > 0`, a finite segmented pure minimum-inert
envelope profile achieves `T ≤ T^* + ε` and `R ≤ ρ + ε` (`prop:segmented`). -/
theorem exists_segmented_near_cappedInf (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {rho : ℝ} (hfeas : ∃ q : PureProfile m, q.totalRisk ≤ rho) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PureProfile m, IsSegmentedProfile p ∧
      p.horizon ≤ sInf {T : ℝ | ∃ q : PureProfile m, q.totalRisk ≤ rho ∧ q.horizon = T} + ε ∧
      p.totalRisk ≤ rho + ε := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfeas
  let S : Set ℝ := {T : ℝ | ∃ q : PureProfile m, q.totalRisk ≤ rho ∧ q.horizon = T}
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨q, _, hT⟩ => hT ▸ q.hhorizon⟩
  obtain ⟨_, ⟨p₀, hp₀_r, rfl⟩, hp₀_T⟩ := (csInf_lt_iff hS_bdd ⟨q₀.horizon, q₀, hq₀, rfl⟩).mp
    (lt_add_of_pos_right (sInf S) hε)
  obtain ⟨q, hq_seg, hq_hor, hq_risk⟩ := exists_segmented_near_pure p₀ hε
  exact ⟨q, hq_seg, hq_hor ▸ hp₀_T.le, by linarith⟩

/-- If an optimal capped profile `pOpt` has strict risk slack `pOpt.totalRisk < ρ`, then a
finite segmented pure minimum-inert envelope profile preserves optimality and `R ≤ ρ`
(`prop:segmented`). -/
theorem exists_segmented_capped_of_slack (m : DecompressionModel G)
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {rho : ℝ} {pOpt : PureProfile m} (hpOpt : IsCappedOptimal rho pOpt)
    (hslack : pOpt.totalRisk < rho) :
    ∃ p : PureProfile m,
      IsSegmentedProfile p ∧ IsCappedOptimal rho p ∧ p.horizon = pOpt.horizon := by
  obtain ⟨q, hq_seg, hq_hor, hq_risk⟩ := exists_segmented_near_pure pOpt (sub_pos.mpr hslack)
  exact ⟨q, hq_seg, ⟨hq_risk.trans_eq (add_sub_cancel _ _), fun r hr => hq_hor ▸ hpOpt.2 r hr⟩,
    hq_hor⟩

end
end Papers.arxiv_2510_17551
end
