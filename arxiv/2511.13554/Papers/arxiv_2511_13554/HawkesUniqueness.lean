module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.CountingIntensity.Uniqueness
public import PaperLib.Probability.SkorokhodSpace.Cylindrical

import Papers.arxiv_2511_13554.DeterministicLemmas
import PaperLib.Probability.SkorokhodSpace.Tightness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Stopping
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

/-!
# Finite-Horizon Hawkes Processes on `[0, T]` and Uniqueness in Law

Defines counting paths (`IsCountingPathOnIcc`), jump epochs (`pathJumpTime01`), counting measures
on `(0, T]` (`countingMeasureOfPath`), the rescaled natural filtration (`naturalFiltrationOfD01`),
the continuous Volterra map (`volterraMap`), and finite-horizon Hawkes processes
(`IsHawkesProcessOnIcc`), proving uniqueness in law (`hawkesProcessOnIcc_uniqueness_in_law`) for
`g₀, K ∈ L¹([0, T], ℝ₊)` under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2511_13554.IsCountingPathOnIcc`, `pathJumpTime01`, `countingMeasureOfPath`,
  `isOrderlyCountingMeasure_countingMeasureOfPath`, `rescaleI`, `naturalFiltrationOfD01`,
  `volterraMap`, `continuous_volterraMap`, `IsHawkesProcessOnIcc`,
  `hawkesProcessOnIcc_uniqueness_in_law`.

## Source correspondence
* Section 1 (Equation (1.1), Equation (1.2)), Section 3
  (Theorem 3.1 via Lemma 1 of Hawkes–Oakes 1974), Section 5
  (Lemma 5.8 (i)–(iv)).
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators unitInterval
namespace Papers.arxiv_2511_13554

/-! ### 1. Counting Paths on `[0, 1]` and Their Finite Counting Measure on `(0, T]` -/
section CountingPaths

/-- A càdlàg path `f ∈ SkorokhodD01` is a counting path on `[0, 1]` if it starts at `0`, is
monotone, takes values in `ℕ`, and has left-limit jumps bounded by `1` on `(0, 1]`. -/
@[nolint defsWithUnderscore]
def IsCountingPathOnIcc (f : SkorokhodD01) : Prop :=
  f 0 = 0 ∧ Monotone (f : I → ℝ) ∧ (∀ u : I, ∃ m : ℕ, f u = (m : ℝ)) ∧
    (∀ u : I, 0 < u → ∃ L : ℝ, Tendsto (f : I → ℝ) (𝓝[<] u) (𝓝 L) ∧ f u - L ≤ 1)
theorem isCountingPathOnIcc_def (f : SkorokhodD01) : IsCountingPathOnIcc f =
    (f 0 = 0 ∧ Monotone (f : I → ℝ) ∧ (∀ u : I, ∃ m : ℕ, f u = (m : ℝ)) ∧
      (∀ u : I, 0 < u → ∃ L : ℝ, Tendsto (f : I → ℝ) (𝓝[<] u) (𝓝 L) ∧ f u - L ≤ 1)) := by
  unfold IsCountingPathOnIcc; rfl
@[simp]
theorem isCountingPathOnIcc_iff {f : SkorokhodD01} : IsCountingPathOnIcc f ↔
    f 0 = 0 ∧ Monotone (f : I → ℝ) ∧ (∀ u : I, ∃ m : ℕ, f u = (m : ℝ)) ∧
      (∀ u : I, 0 < u → ∃ L : ℝ, Tendsto (f : I → ℝ) (𝓝[<] u) (𝓝 L) ∧ f u - L ≤ 1) := by
  rw [isCountingPathOnIcc_def]
theorem IsCountingPathOnIcc.map_zero {f : SkorokhodD01} (hf : IsCountingPathOnIcc f) :
    f 0 = 0 := hf.1
theorem IsCountingPathOnIcc.mono {f : SkorokhodD01} (hf : IsCountingPathOnIcc f) :
    Monotone (f : I → ℝ) := hf.2.1
theorem IsCountingPathOnIcc.nonneg {f : SkorokhodD01} (hf : IsCountingPathOnIcc f) (u : I) :
    0 ≤ f u := hf.map_zero ▸ hf.mono (unitInterval.nonneg' (t := u))
theorem IsCountingPathOnIcc.exists_natCast {f : SkorokhodD01} (hf : IsCountingPathOnIcc f)
    (u : I) : ∃ m : ℕ, f u = (m : ℝ) := hf.2.2.1 u
theorem IsCountingPathOnIcc.floor_cast {f : SkorokhodD01} (hf : IsCountingPathOnIcc f) (u : I) :
    (⌊f u⌋₊ : ℝ) = f u := by obtain ⟨m, hm⟩ := hf.exists_natCast u; rw [hm, Nat.floor_natCast]
private lemma nat_eq_of_abs_sub_lt_one {m n : ℕ} (h : |(m : ℝ) - (n : ℝ)| < 1) : m = n := by
  by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h1
  · linarith [(show (m : ℝ) + 1 ≤ n by exact_mod_cast h1), (abs_lt.mp h).1]
  · linarith [(show (n : ℝ) + 1 ≤ m by exact_mod_cast h1), (abs_lt.mp h).2]
private lemma exists_left_pt {u : I} (hu : 0 < u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : I, s < u ∧ (u : ℝ) - δ < (s : ℝ) :=
  let η := min ((u : ℝ) / 2) (δ / 2); have hη : 0 < η := lt_min (half_pos hu) (half_pos hδ)
  ⟨⟨(u : ℝ) - η, by linarith [min_le_left ((u : ℝ) / 2) (δ / 2)], by linarith [u.2.2]⟩,
    Subtype.coe_lt_coe.mp (by dsimp; linarith),
    by dsimp [η]; linarith [min_le_right ((u : ℝ) / 2) (δ / 2)]⟩
private lemma neBot_nhdsLT_unitInterval {u : I} (hu : 0 < u) : (𝓝[<] u).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε ↦
    let ⟨s, hsu, hlo⟩ := exists_left_pt hu hε
    ⟨s, hsu, by rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hsu))]; linarith⟩
private lemma IsCountingPathOnIcc.exists_leftLimit_nat {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) {u : I} (hu : 0 < u) :
    ∃ m₀ : ℕ, ∃ δ > 0, (∀ s : I, s < u → (u : ℝ) - δ < (s : ℝ) → f s = (m₀ : ℝ)) ∧
      (f u = (m₀ : ℝ) ∨ f u = (m₀ : ℝ) + 1) := by
  obtain ⟨L, hL_tend, _⟩ := hf.2.2.2 u hu; have := neBot_nhdsLT_unitInterval hu
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL_tend (1 / 3) (by norm_num)
  obtain ⟨s₀, hs₀, hlo₀⟩ := exists_left_pt hu hδ; obtain ⟨m₀, hm₀⟩ := hf.exists_natCast s₀
  have hball {s : I} (hsu : s < u) (hlo : (u : ℝ) - δ < (s : ℝ)) : |f s - L| < 1 / 3 := by
    simpa [Real.dist_eq] using hδ_lt hsu (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hsu))]
      linarith)
  have hconst (s : I) (hsu : s < u) (hlo : (u : ℝ) - δ < (s : ℝ)) : f s = (m₀ : ℝ) := by
    obtain ⟨m, hm⟩ := hf.exists_natCast s
    rw [hm, nat_eq_of_abs_sub_lt_one (m := m) (n := m₀) (by
      rw [← hm, ← hm₀]
      linarith [abs_sub_le (f s) L (f s₀), abs_sub_comm L (f s₀), hball hsu hlo, hball hs₀ hlo₀])]
  have hL_eq : L = (m₀ : ℝ) := tendsto_nhds_unique hL_tend <| tendsto_const_nhds.congr' <|
    eventually_nhdsWithin_iff.mpr <| Filter.mem_of_superset (Ioi_mem_nhds hs₀) fun s hs hsu ↦
      (hconst s hsu (hlo₀.trans (Subtype.coe_lt_coe.mpr hs))).symm
  obtain ⟨mu, hmu⟩ := hf.exists_natCast u
  have : m₀ ≤ mu := by exact_mod_cast hm₀ ▸ hmu ▸ hf.mono hs₀.le
  have : mu ≤ m₀ + 1 := by exact_mod_cast (by linarith [hL_eq, hmu] : (mu : ℝ) ≤ m₀ + 1)
  exact ⟨m₀, δ, hδ, hconst, (by omega : mu = m₀ ∨ mu = m₀ + 1).imp
    (fun h ↦ by simpa [h] using hmu) (fun h ↦ by simpa [h, Nat.cast_add, Nat.cast_one] using hmu)⟩

/-- The `(k + 1)`-th jump epoch of `f ∈ SkorokhodD01` in `[0, 1]`. -/
@[nolint defsWithUnderscore]
def pathJumpTime01 (f : SkorokhodD01) (k : ℕ) : I := sInf {u : I | ((k + 1 : ℕ) : ℝ) ≤ f u}
theorem pathJumpTime01_def (f : SkorokhodD01) (k : ℕ) :
    pathJumpTime01 f k = sInf {u : I | ((k + 1 : ℕ) : ℝ) ≤ f u} := by unfold pathJumpTime01; rfl
private lemma apply_pathJumpTime01_ge {f : SkorokhodD01} (hf : IsCountingPathOnIcc f)
    {k : ℕ} (hk : k < ⌊f 1⌋₊) : ((k + 1 : ℕ) : ℝ) ≤ f (pathJumpTime01 f k) := by
  let S : Set I := {u : I | ((k + 1 : ℕ) : ℝ) ≤ f u}; let u₀ := pathJumpTime01 f k
  have h1S : (1 : I) ∈ S := by
    change ((k + 1 : ℕ) : ℝ) ≤ f 1; rw [← hf.floor_cast 1]; exact_mod_cast hk
  change ((k + 1 : ℕ) : ℝ) ≤ f u₀
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := u₀)) with hu1 | hu1
  · exact hu1 ▸ h1S
  · by_cases hu0 : u₀ ∈ S; · exact hu0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hu1) ε hε
    let b : I := ⟨min 1 ((u₀ : ℝ) + δ), le_min zero_le_one (by linarith [u₀.2.1]), min_le_left _ _⟩
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1S⟩ (Subtype.coe_lt_coe.mp
      (lt_min (Subtype.coe_lt_coe.mpr hu1) (lt_add_of_pos_right (u₀ : ℝ) hδ)) : u₀ < b)
    have hu_gt : u₀ < u := lt_of_le_of_ne (sInf_le huS) fun h ↦ hu0 (h ▸ huS)
    have hfu := (abs_lt.mp (hδ_lt hu_gt (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hu_gt))]
      linarith [(Subtype.coe_lt_coe.mpr hu_lt).trans_le (min_le_right _ _)]))).2
    linarith [show ((k + 1 : ℕ) : ℝ) ≤ f u from huS]
theorem pathJumpTime01_pos {f : SkorokhodD01} (hf : IsCountingPathOnIcc f)
    {k : ℕ} (hk : k < ⌊f 1⌋₊) : 0 < (pathJumpTime01 f k : ℝ) := by
  have hge := apply_pathJumpTime01_ge hf hk; rw [unitInterval.coe_pos]; by_contra hle
  rw [le_antisymm (not_lt.mp hle) unitInterval.nonneg', hf.map_zero] at hge
  linarith [(show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k)]
theorem apply_pathJumpTime01 {f : SkorokhodD01} (hf : IsCountingPathOnIcc f)
    {k : ℕ} (hk : k < ⌊f 1⌋₊) : f (pathJumpTime01 f k) = ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨m₀, δ, hδ, hconst, hval⟩ := hf.exists_leftLimit_nat (pathJumpTime01_pos hf hk)
  have hge := apply_pathJumpTime01_ge hf hk
  have hm₀_lt : m₀ < k + 1 := by
    by_contra! hm₀_ge; obtain ⟨s, hs_lt, hlo⟩ := exists_left_pt (pathJumpTime01_pos hf hk) hδ
    exact hs_lt.not_ge (sInf_le (show ((k + 1 : ℕ) : ℝ) ≤ f s by
      rw [hconst s hs_lt hlo]; exact_mod_cast hm₀_ge))
  rcases hval with heq | heq
  · rw [heq] at hge; exact absurd (by exact_mod_cast hge : k + 1 ≤ m₀) (not_le_of_gt hm₀_lt)
  · rw [heq] at hge ⊢; have : k + 1 ≤ m₀ + 1 := by exact_mod_cast hge
    rw [show m₀ = k by omega]; norm_cast
theorem pathJumpTime01_le_iff {f : SkorokhodD01} (hf : IsCountingPathOnIcc f)
    {k : ℕ} (hk : k < ⌊f 1⌋₊) (u : I) : pathJumpTime01 f k ≤ u ↔ ((k + 1 : ℕ) : ℝ) ≤ f u :=
  ⟨fun hle ↦ (apply_pathJumpTime01 hf hk) ▸ hf.mono hle, fun hfu ↦ sInf_le hfu⟩
theorem strictMonoOn_pathJumpTime01 {f : SkorokhodD01} (hf : IsCountingPathOnIcc f) :
    StrictMonoOn (pathJumpTime01 f) (Set.Iio ⌊f 1⌋₊) := fun j hj k hk hjk ↦
  lt_of_le_of_ne ((pathJumpTime01_le_iff hf hj _).mpr <| by
    rw [apply_pathJumpTime01 hf hk]; exact_mod_cast Nat.succ_le_succ hjk.le) fun heq ↦ by
    have hval := congrArg (fun u ↦ f u) heq
    rw [apply_pathJumpTime01 hf hj, apply_pathJumpTime01 hf hk] at hval
    exact absurd (by exact_mod_cast hval : j + 1 = k + 1) (by omega)

/-- The finite counting measure on `(0, T]` associated with a càdlàg path `f ∈ SkorokhodD01`. -/
@[nolint defsWithUnderscore]
def countingMeasureOfPath (T : ℝ) (f : SkorokhodD01) : Measure ℝ :=
  ∑ k ∈ Finset.range ⌊f 1⌋₊, Measure.dirac ((pathJumpTime01 f k : ℝ) * T)
theorem countingMeasureOfPath_def (T : ℝ) (f : SkorokhodD01) : countingMeasureOfPath T f =
    ∑ k ∈ Finset.range ⌊f 1⌋₊, Measure.dirac ((pathJumpTime01 f k : ℝ) * T) := by
  unfold countingMeasureOfPath; rfl
instance countingMeasureOfPath_isFiniteMeasure (T : ℝ) (f : SkorokhodD01) :
    IsFiniteMeasure (countingMeasureOfPath T f) := by rw [countingMeasureOfPath_def]; infer_instance
theorem countingMeasureOfPath_apply_Ioc {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    countingMeasureOfPath T f (Ioc 0 t) =
      (⌊f ⟨t / T, div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩⌋₊ : ℝ≥0∞) := by
  let u : I := ⟨t / T, div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩
  have hfu_le : ⌊f u⌋₊ ≤ ⌊f 1⌋₊ := by
    have := hf.mono (unitInterval.le_one' (t := u))
    rw [← hf.floor_cast u, ← hf.floor_cast 1] at this; exact_mod_cast this
  rw [countingMeasureOfPath_def, sum_apply]
  trans ∑ k ∈ Finset.range ⌊f 1⌋₊, if k < ⌊f u⌋₊ then (1 : ℝ≥0∞) else 0
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk' := Finset.mem_range.mp hk
    have hmem : (pathJumpTime01 f k : ℝ) * T ∈ Ioc 0 t ↔ k < ⌊f u⌋₊ :=
      ⟨fun h ↦ by have := (pathJumpTime01_le_iff hf hk' u).mp ((le_div_iff₀ hT).mpr h.2)
                  rw [← hf.floor_cast u] at this; exact_mod_cast this,
       fun h ↦ ⟨mul_pos (pathJumpTime01_pos hf hk') hT, (le_div_iff₀ hT).mp
         ((pathJumpTime01_le_iff hf hk' u).mpr (by rw [← hf.floor_cast u]; exact_mod_cast h))⟩⟩
    rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply]
    by_cases hku : k < ⌊f u⌋₊ <;> simp [hku, hmem]
  · rw [← Finset.sum_filter, show (Finset.range ⌊f 1⌋₊).filter (· < ⌊f u⌋₊) =
      Finset.range ⌊f u⌋₊ from by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp [u]
theorem countingMeasureOfPath_real_Ioc {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (countingMeasureOfPath T f).real (Ioc 0 t) =
      f ⟨t / T, div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩ := by
  rw [measureReal_def, countingMeasureOfPath_apply_Ioc hT hf ht0 htT, ENNReal.toReal_natCast,
    hf.floor_cast]
theorem countingMeasureOfPath_real_Ioc_of_le {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) {t : ℝ} (hTt : T ≤ t) :
    (countingMeasureOfPath T f).real (Ioc 0 t) = f 1 := by
  rw [measureReal_def, countingMeasureOfPath_def, sum_apply,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_mem (mem_Ioc.mpr ⟨mul_pos
        (pathJumpTime01_pos hf (Finset.mem_range.mp hk)) hT,
        (mul_le_of_le_one_left hT.le (pathJumpTime01 f k).2.2).trans hTt⟩), Pi.one_apply]]
  simp [hf.floor_cast]
theorem countingMeasureOfPath_restrict_Ioi {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) :
    (countingMeasureOfPath T f).restrict (Ioi 0) = countingMeasureOfPath T f := by
  ext s hs; rw [Measure.restrict_apply hs, countingMeasureOfPath_def, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpos : (pathJumpTime01 f k : ℝ) * T ∈ Ioi 0 :=
    mul_pos (pathJumpTime01_pos hf (Finset.mem_range.mp hk)) hT
  rw [Measure.dirac_apply' _ (hs.inter measurableSet_Ioi), Measure.dirac_apply' _ hs]
  by_cases hmem : (pathJumpTime01 f k : ℝ) * T ∈ s <;> simp [hmem, hpos]
private lemma countingMeasureOfPath_singleton_le_one {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) (x : ℝ) : countingMeasureOfPath T f {x} ≤ 1 := by
  rw [countingMeasureOfPath_def, sum_apply]
  have hinj : Set.InjOn (fun k ↦ (pathJumpTime01 f k : ℝ) * T) (Finset.range ⌊f 1⌋₊) :=
    fun j hj k hk hjk ↦ (strictMonoOn_pathJumpTime01 hf).injOn (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hk) (Subtype.ext (mul_right_cancel₀ hT.ne' hjk))
  by_cases hex : ∃ k ∈ Finset.range ⌊f 1⌋₊, (pathJumpTime01 f k : ℝ) * T = x
  · obtain ⟨k, hk, hkx⟩ := hex
    rw [Finset.sum_eq_single k (fun j hj hjk ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
      exact Set.indicator_of_notMem (fun h ↦ hjk (hinj hj hk ((mem_singleton_iff.mp h).trans
        hkx.symm))) 1) (fun hk' ↦ (hk' hk).elim)]; simp [hkx]
  · push Not at hex; exact le_of_eq_of_le (Finset.sum_eq_zero fun j hj ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
      exact Set.indicator_of_notMem (fun h ↦ hex j hj (mem_singleton_iff.mp h)) 1) zero_le_one
theorem isOrderlyCountingMeasure_countingMeasureOfPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T) {N : Ω → SkorokhodD01}
    (hN : ∀ᵐ ω ∂P, IsCountingPathOnIcc (N ω)) :
    IsOrderlyCountingMeasure (fun ω ↦ countingMeasureOfPath T (N ω)) P := by
  rw [isOrderlyCountingMeasure_iff]; refine hN.mono fun ω hω ↦
    ⟨?_, fun x _ ↦ countingMeasureOfPath_singleton_le_one hT hω x, fun _ _ ↦ measure_lt_top _ _⟩
  rw [countingMeasureOfPath_restrict_Ioi hT hω, countingMeasureOfPath_def]
  exact Finset.isIntegerValued_sum _ fun _ _ ↦ Measure.isIntegerValued_dirac _
private abbrev RatI := {q : ℚ // (q : ℝ) ∈ I}
private abbrev ratI (q : RatI) : I := ⟨q.1, q.2⟩
private def gridPt (m k : ℕ) (hk : k ≤ m) : I := ⟨(k : ℝ) / (m : ℝ),
  unitInterval.div_mem (Nat.cast_nonneg k) (Nat.cast_nonneg m) (Nat.cast_le.mpr hk)⟩
private lemma exists_rat_right_near (f : SkorokhodD01) {u : I} (hu : u < 1) {b ε : ℝ}
    (hub : (u : ℝ) < b) (hε : 0 < ε) :
    ∃ q : RatI, (u : ℝ) < (q.1 : ℝ) ∧ (q.1 : ℝ) < b ∧ |f (ratI q) - f u| < ε := by
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hu) ε hε
  obtain ⟨q, hqu, hqb⟩ := exists_rat_btwn (lt_min hub (lt_min hu (lt_add_of_pos_right _ hδ)))
  exact ⟨⟨q, ⟨u.2.1.trans hqu.le, hqb.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩⟩,
    hqu, hqb.trans_le (min_le_left _ _), by
      simpa [Real.dist_eq] using hδ_lt (Subtype.coe_lt_coe.mp hqu) (by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hqu)]
        linarith [hqb.trans_le ((min_le_right _ _).trans (min_le_right _ _))])⟩
private lemma isCountingPathOnIcc_iff_rat (f : SkorokhodD01) : IsCountingPathOnIcc f ↔
    f 0 = 0 ∧ (∀ q₁ q₂ : RatI, (q₁.1 : ℝ) ≤ q₂.1 → f (ratI q₁) ≤ f (ratI q₂)) ∧
      (∀ q : RatI, ∃ k : ℕ, f (ratI q) = (k : ℝ)) ∧ (∃ m : ℕ, 0 < m ∧ ∀ j : Fin m,
        f (gridPt m (j.1 + 1) j.isLt) - f (gridPt m j.1 j.isLt.le) ≤ 1) := by
  constructor
  · intro hf; refine ⟨hf.map_zero, fun _ _ hq ↦ hf.mono hq, fun q ↦ hf.exists_natCast _, ?_⟩
    let K := ⌊f 1⌋₊; rcases le_or_gt K 1 with hK1 | hK2
    · refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
      linarith [hf.nonneg (gridPt 1 j.1 j.isLt.le), (show (⌊f 1⌋₊ : ℝ) ≤ 1 by exact_mod_cast hK1),
        (hf.mono (gridPt 1 (j.1 + 1) j.isLt).2.2).trans_eq (hf.floor_cast 1).symm]
    · have hne : (Finset.univ : Finset (Fin (K - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt ((Finset.lt_inf'_iff hne).mpr fun k _ ↦
        sub_pos.mpr (Subtype.coe_lt_coe.mpr (strictMonoOn_pathJumpTime01 hf
          (by simp; omega : k.1 ∈ Set.Iio K) (by simp; omega : k.1 + 1 ∈ Set.Iio K)
          (Nat.lt_succ_self k.1))))
      refine ⟨m₀ + 1, Nat.succ_pos m₀, fun j ↦ ?_⟩; by_contra! hgt
      let u := gridPt (m₀ + 1) j.1 j.isLt.le; let v := gridPt (m₀ + 1) (j.1 + 1) j.isLt
      obtain ⟨mu, hmu⟩ := hf.exists_natCast u; obtain ⟨mv, hmv⟩ := hf.exists_natCast v
      have hmu_add : mu + 2 ≤ mv := by
        by_contra! hle
        linarith [(show (mv : ℝ) ≤ (mu : ℝ) + 1 by exact_mod_cast (by omega : mv ≤ mu + 1)),
          show (mv : ℝ) - (mu : ℝ) > 1 from by simpa [u, v, hmu, hmv] using hgt]
      have hmv_le : mv ≤ K := by
        exact_mod_cast hmv ▸ (hf.mono v.2.2).trans_eq (hf.floor_cast 1).symm
      have hu_lt : u < pathJumpTime01 f mu := by
        by_contra! hge; rw [pathJumpTime01_le_iff hf (by omega : mu < K) u, hmu] at hge
        exact absurd (by exact_mod_cast hge : mu + 1 ≤ mu) (by omega)
      have hv_ge : pathJumpTime01 f (mu + 1) ≤ v := by
        rw [pathJumpTime01_le_iff hf (by omega : mu + 1 < K) v, hmv]; exact_mod_cast hmu_add
      have hgap := Finset.inf'_le (fun k : Fin (K - 1) ↦
        (pathJumpTime01 f (k.1 + 1) : ℝ) - (pathJumpTime01 f k.1 : ℝ))
        (Finset.mem_univ (⟨mu, by omega⟩ : Fin (K - 1)))
      have hvu : (v : ℝ) - (u : ℝ) = 1 / ((m₀ : ℝ) + 1) := by dsimp [u, v, gridPt]; push_cast; ring
      linarith [Subtype.coe_lt_coe.mpr hu_lt, Subtype.coe_le_coe.mpr hv_ge]
  · rintro ⟨h0, hmono_q, hnat_q, ⟨m, hm_pos, hgrid⟩⟩
    have hmono : Monotone (f : I → ℝ) := fun u v huv ↦ by
      rcases eq_or_lt_of_le huv with rfl | huv_lt; · exact le_rfl
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q₁, _, hq₁v, hfq₁⟩ := exists_rat_right_near f (huv_lt.trans_le v.2.2)
        (Subtype.coe_lt_coe.mpr huv_lt) (half_pos hε)
      rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
      · rw [show v = ratI ⟨1, by norm_num⟩ from Subtype.ext (by simpa using hv1)]
        linarith [hmono_q q₁ ⟨1, by norm_num⟩ (by exact_mod_cast q₁.2.2), (abs_lt.mp hfq₁).1]
      · obtain ⟨q₂, hq₂v, _, hfq₂⟩ := exists_rat_right_near f hv1 hv1 (half_pos hε)
        linarith [hmono_q q₁ q₂ (hq₁v.trans hq₂v).le, (abs_lt.mp hfq₁).1, (abs_lt.mp hfq₂).2]
    have hnat : ∀ u : I, ∃ k : ℕ, f u = (k : ℝ) := fun u ↦ by
      rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
      · obtain ⟨k, hk⟩ := hnat_q ⟨1, by norm_num⟩
        exact ⟨k, by simpa [show u = ratI ⟨1, by norm_num⟩ from Subtype.ext (by simpa using hu1)]
          using hk⟩
      · obtain ⟨q₀, _, _, hfq₀⟩ := exists_rat_right_near f hu1 hu1 (by norm_num : (0 : ℝ) < 1 / 4)
        obtain ⟨k₀, hk₀⟩ := hnat_q q₀
        refine ⟨k₀, eq_of_forall_dist_le fun ε hε ↦ ?_⟩; rw [Real.dist_eq]
        obtain ⟨q₁, _, _, hfq₁⟩ :=
          exists_rat_right_near f hu1 hu1 (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
        obtain ⟨k₁, hk₁⟩ := hnat_q q₁
        have hk_eq := nat_eq_of_abs_sub_lt_one (m := k₁) (n := k₀) (by
          rw [← hk₁, ← hk₀]; linarith [abs_sub_le (f (ratI q₁)) (f u) (f (ratI q₀)),
            abs_sub_comm (f u) (f (ratI q₀)), min_le_right ε (1 / 4)])
        rw [hk₁, hk_eq, abs_sub_comm] at hfq₁; exact hfq₁.le.trans (min_le_left _ _)
    refine ⟨h0, hmono, hnat, fun u hu ↦ ?_⟩
    obtain ⟨L, hL⟩ := f.isCadlag.exists_tendsto_nhdsLT hu
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let c := ⌈(m : ℝ) * (u : ℝ)⌉₊; have hc : 0 < c := Nat.ceil_pos.mpr (mul_pos hm' hu)
    let j : Fin m :=
      ⟨c - 1, by have := Nat.ceil_le.mpr (mul_le_of_le_one_right hm'.le u.2.2); omega⟩
    have hju : gridPt m j.1 j.isLt.le < u := by
      change (j.1 : ℝ) / (m : ℝ) < (u : ℝ)
      rw [div_lt_iff₀ hm', mul_comm]; exact Nat.lt_ceil.mp (by dsimp [j]; omega)
    have huj : u ≤ gridPt m (j.1 + 1) j.isLt := by
      change (u : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)
      rw [le_div_iff₀ hm', mul_comm, show j.1 + 1 = c by dsimp [j]; omega]; exact Nat.le_ceil _
    have := neBot_nhdsLT_unitInterval hu
    have hfl : f (gridPt m j.1 j.isLt.le) ≤ L := ge_of_tendsto hL <| Filter.mem_of_superset
      (nhdsWithin_le_nhds (Ioi_mem_nhds hju)) fun _ hs ↦ hmono (le_of_lt (mem_Ioi.mp hs))
    exact ⟨L, hL, by linarith [hmono huj, hgrid j]⟩
theorem measurableSet_isCountingPathOnIcc :
    MeasurableSet {f : SkorokhodD01 | IsCountingPathOnIcc f} := by
  rw [show {f : SkorokhodD01 | IsCountingPathOnIcc f} = {f | f 0 = 0} ∩
      (⋂ (q₁ : RatI) (q₂ : RatI) (_ : (q₁.1 : ℝ) ≤ q₂.1), {f | f (ratI q₁) ≤ f (ratI q₂)}) ∩
      (⋂ q : RatI, ⋃ k : ℕ, {f | f (ratI q) = (k : ℝ)}) ∩ (⋃ (m : ℕ) (_ : 0 < m), ⋂ j : Fin m,
        {f | f (gridPt m (j.1 + 1) j.isLt) - f (gridPt m j.1 j.isLt.le) ≤ 1}) from by
    ext f; simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [isCountingPathOnIcc_iff_rat]; simp [and_assoc]]
  exact ((((SkorokhodD01.measurable_eval 0) (measurableSet_singleton 0)).inter
    (.iInter fun _ ↦ .iInter fun _ ↦ .iInter fun _ ↦
      measurableSet_le (SkorokhodD01.measurable_eval _) (SkorokhodD01.measurable_eval _))).inter
    (.iInter fun q ↦ .iUnion fun k : ℕ ↦
      (SkorokhodD01.measurable_eval (ratI q)) (measurableSet_singleton (k : ℝ)))).inter
    (.iUnion fun m ↦ .iUnion fun _ : 0 < m ↦ .iInter fun _ : Fin m ↦
      measurableSet_le ((SkorokhodD01.measurable_eval _).sub (SkorokhodD01.measurable_eval _))
        measurable_const)
theorem countingJumpTime_countingMeasureOfPath {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) (k : ℕ) : countingJumpTime (countingMeasureOfPath T f) k =
      if k < ⌊f 1⌋₊ then ENNReal.ofReal ((pathJumpTime01 f k : ℝ) * T) else ∞ := by
  have hfin : ∀ S ≥ 0, countingMeasureOfPath T f (Ioc 0 S) < ∞ := fun _ _ ↦ measure_lt_top _ _
  by_cases hk : k < ⌊f 1⌋₊
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    let t₀ := (pathJumpTime01 f k : ℝ) * T
    have ht₀0 : 0 < t₀ := mul_pos (pathJumpTime01_pos hf hk) hT
    have ht₀T : t₀ ≤ T := mul_le_of_le_one_left hT.le (pathJumpTime01 f k).2.2
    refine le_antisymm ?_ ?_
    · rw [countingJumpTime_le_ofReal_iff hfin k ht₀0.le,
        countingMeasureOfPath_apply_Ioc hT hf ht₀0.le ht₀T,
        show (⟨t₀ / T, div_nonneg ht₀0.le hT.le, (div_le_one hT).mpr ht₀T⟩ : I) =
          pathJumpTime01 f k from Subtype.ext (mul_div_cancel_right₀ _ hT.ne'),
        apply_pathJumpTime01 hf hk, Nat.floor_natCast]; push_cast; rfl
    · by_contra! hlt; have hne := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
      let s := (countingJumpTime (countingMeasureOfPath T f) k).toReal
      have hs_lt : s < t₀ := ((ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr
        hlt).trans_eq (ENNReal.toReal_ofReal ht₀0.le)
      have hle_s := (ENNReal.ofReal_toReal hne).ge
      rw [countingJumpTime_le_ofReal_iff hfin k ENNReal.toReal_nonneg,
        countingMeasureOfPath_apply_Ioc hT hf ENNReal.toReal_nonneg (hs_lt.le.trans ht₀T)] at hle_s
      let u : I := ⟨s / T, div_nonneg ENNReal.toReal_nonneg hT.le,
        (div_le_one hT).mpr (hs_lt.le.trans ht₀T)⟩
      have hfu : ((k + 1 : ℕ) : ℝ) ≤ f u := by
        rw [← hf.floor_cast u]; exact_mod_cast (by exact_mod_cast hle_s : k + 1 ≤ ⌊f u⌋₊)
      have := (le_div_iff₀ hT).mp (Subtype.coe_le_coe.mpr ((pathJumpTime01_le_iff hf hk u).mpr hfu))
      linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; by_contra hne
    have hle_s := (ENNReal.ofReal_toReal hne).ge
    rw [countingJumpTime_le_ofReal_iff hfin k ENNReal.toReal_nonneg] at hle_s
    have huniv : countingMeasureOfPath T f (Ioc 0 (countingJumpTime (countingMeasureOfPath T f)
        k).toReal) ≤ (⌊f 1⌋₊ : ℝ≥0∞) := (measure_mono (subset_univ _)).trans_eq (by
      rw [countingMeasureOfPath_def]; simp [sum_apply])
    exact absurd (by exact_mod_cast hle_s.trans huniv : k + 1 ≤ ⌊f 1⌋₊) (by omega)
theorem measurable_countingMeasureOfPath_on_counting (T : ℝ) (hT : 0 < T) : Measurable
    ({f : SkorokhodD01 | IsCountingPathOnIcc f}.indicator (countingMeasureOfPath T)) := by
  classical
  let jTime (f : SkorokhodD01) (k : ℕ) : ℝ≥0∞ :=
    if IsCountingPathOnIcc f ∧ k < ⌊f 1⌋₊ then ENNReal.ofReal ((pathJumpTime01 f k : ℝ) * T) else ∞
  rw [show {f : SkorokhodD01 | IsCountingPathOnIcc f}.indicator (countingMeasureOfPath T) =
      measureOfJumpTimes ∘ jTime from funext fun f ↦ by
    by_cases hf : IsCountingPathOnIcc f
    · rw [Set.indicator_of_mem hf, Function.comp_apply, ← countingMeasureOfPath_restrict_Ioi hT hf,
        restrict_Ioi_eq_sum_dirac_countingJumpTime
          (by rw [countingMeasureOfPath_restrict_Ioi hT hf, countingMeasureOfPath_def]
              exact Finset.isIntegerValued_sum _ fun _ _ ↦ Measure.isIntegerValued_dirac _)
          (fun _ _ ↦ measure_lt_top _ _), measureOfJumpTimes_def]
      refine congrArg Measure.sum (funext fun k ↦
        congrArg (fun x ↦ if x ≠ ∞ then Measure.dirac x.toReal else 0) ?_)
      rw [countingJumpTime_countingMeasureOfPath hT hf k]; dsimp only [jTime]
      by_cases hk : k < ⌊f 1⌋₊
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hk⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hk]
    · rw [Set.indicator_of_notMem hf, Function.comp_apply, measureOfJumpTimes_def]
      simp_rw [show ∀ k, jTime f k = ∞ from fun k ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hf]
      simp [Measure.sum_zero]]
  refine measurable_measureOfJumpTimes.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_of_Iic fun a ↦ ?_)
  rcases eq_or_ne a ∞ with rfl | ha; · convert MeasurableSet.univ; ext f; simp
  let u : I := ⟨min 1 (a.toReal / T), le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg hT.le),
    min_le_left _ _⟩
  rw [show (fun f ↦ jTime f k) ⁻¹' Iic a =
      {f | IsCountingPathOnIcc f} ∩ {f | ((k + 1 : ℕ) : ℝ) ≤ f u} from by
    ext f; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq, jTime]; constructor
    · intro hle; split_ifs at hle with hcond
      · exact ⟨hcond.1, (pathJumpTime01_le_iff hcond.1 hcond.2 u).mp (Subtype.coe_le_coe.mp <|
          le_min (pathJumpTime01 f k).2.2
            ((le_div_iff₀ hT).mpr ((ENNReal.ofReal_le_iff_le_toReal ha).mp hle)))⟩
      · exact absurd (top_le_iff.mp hle) ha
    · rintro ⟨hf, hfu⟩
      have hk : k < ⌊f 1⌋₊ := by
        exact_mod_cast hf.floor_cast 1 ▸ hfu.trans (hf.mono (unitInterval.le_one' (t := u)))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hk⟩ h, ENNReal.ofReal_le_iff_le_toReal ha]
      exact (le_div_iff₀ hT).mp ((Subtype.coe_le_coe.mpr
        ((pathJumpTime01_le_iff hf hk u).mpr hfu)).trans (min_le_right _ _))]
  exact measurableSet_isCountingPathOnIcc.inter ((SkorokhodD01.measurable_eval u) measurableSet_Ici)
end CountingPaths

/-! ### 2. Rescaled Natural Filtration, Continuous Volterra Map, and `IsHawkesProcessOnIcc` -/
section HawkesProcess

/-- Clamp and rescale `t ∈ [0, T]` into `I = [0, 1]`. -/
@[nolint defsWithUnderscore]
def rescaleI (T : ℝ) (_ : 0 < T) (t : ℝ) : I :=
  ⟨max 0 (min 1 (t / T)), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩
theorem rescaleI_def (T : ℝ) (hT : 0 < T) (t : ℝ) : rescaleI T hT t =
    ⟨max 0 (min 1 (t / T)), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩ := by
  unfold rescaleI; rfl
@[simp]
theorem rescaleI_apply (T : ℝ) (hT : 0 < T) (t : ℝ) :
    (rescaleI T hT t : ℝ) = max 0 (min 1 (t / T)) := by rw [rescaleI_def]
theorem rescaleI_of_nonpos {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ≤ 0) : rescaleI T hT t = 0 :=
  Subtype.ext <| by
    have h := div_nonpos_of_nonpos_of_nonneg ht hT.le
    rw [rescaleI_apply, min_eq_right (h.trans zero_le_one), max_eq_left h]; rfl
theorem rescaleI_of_le {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : T ≤ t) : rescaleI T hT t = 1 :=
  Subtype.ext <| by rw [rescaleI_apply, min_eq_left ((one_le_div hT).mpr ht)]; simp
theorem rescaleI_eq_div {T : ℝ} (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (rescaleI T hT t : ℝ) = t / T := by
  rw [rescaleI_apply, min_eq_right ((div_le_one hT).mpr htT), max_eq_right (div_nonneg ht0 hT.le)]
theorem rescaleI_mul_eq {T : ℝ} (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (rescaleI T hT t : ℝ) * T = t := by
  rw [rescaleI_eq_div hT ht0 htT, div_mul_cancel₀ t hT.ne']
theorem rescaleI_mul_eq_min {T : ℝ} (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) :
    (rescaleI T hT t : ℝ) * T = min t T := by
  rcases le_or_gt t T with h | h
  · rw [rescaleI_mul_eq hT ht0 h, min_eq_left h]
  · rw [rescaleI_of_le hT h.le, show ((1 : I) : ℝ) = 1 from rfl, one_mul, min_eq_right h.le]
theorem rescaleI_mul_self {T : ℝ} (hT : 0 < T) (u : I) : rescaleI T hT ((u : ℝ) * T) = u :=
  Subtype.ext <| by
    rw [rescaleI_eq_div hT (mul_nonneg u.2.1 hT.le) (mul_le_of_le_one_left hT.le u.2.2),
      mul_div_cancel_right₀ _ hT.ne']
@[continuity, fun_prop]
theorem continuous_rescaleI (T : ℝ) (hT : 0 < T) : Continuous (rescaleI T hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_id.div_const T))) _
theorem monotone_rescaleI (T : ℝ) (hT : 0 < T) : Monotone (rescaleI T hT) := fun _ _ hab ↦
  Subtype.coe_le_coe.mp <| by
    simp only [rescaleI_apply]
    exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right hab hT.le))
theorem countingMeasureOfPath_real_Ioc_eq_rescaleI {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) {t : ℝ} (ht0 : 0 ≤ t) :
    (countingMeasureOfPath T f).real (Ioc 0 t) = f (rescaleI T hT t) := by
  rcases le_or_gt t T with h | h
  · rw [countingMeasureOfPath_real_Ioc hT hf ht0 h]
    exact congrArg f (Subtype.ext (rescaleI_eq_div hT ht0 h)).symm
  · rw [countingMeasureOfPath_real_Ioc_of_le hT hf h.le, rescaleI_of_le hT h.le]
theorem countingMeasureOfPath_Ioc_eq_floor_rescaleI {T : ℝ} (hT : 0 < T) {f : SkorokhodD01}
    (hf : IsCountingPathOnIcc f) {t : ℝ} (ht0 : 0 ≤ t) :
    countingMeasureOfPath T f (Ioc 0 t) = (⌊f (rescaleI T hT t)⌋₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    countingMeasureOfPath_real_Ioc_eq_rescaleI hT hf ht0]
  conv_lhs => rw [← hf.floor_cast (rescaleI T hT t)]
  exact ENNReal.ofReal_natCast _

/-- Rescaled natural filtration of `N : Ω → SkorokhodD01` on `[0, ∞)` (frozen at `T` for
`t ≥ T`). -/
@[nolint defsWithUnderscore]
def naturalFiltrationOfD01 {Ω : Type*} [m : MeasurableSpace Ω] (T : ℝ) (_ : 0 < T)
    (N : Ω → SkorokhodD01) (hN : Measurable N) : Filtration ℝ m where
  seq t := ⨆ (u : I) (_ : (u : ℝ) * T ≤ t), MeasurableSpace.comap (fun ω ↦ N ω u) inferInstance
  mono' _ _ hst := iSup_mono fun _ ↦ iSup_le fun hu ↦ le_iSup_of_le (hu.trans hst) le_rfl
  le' _ := iSup_le fun u ↦ iSup_le fun _ ↦ ((SkorokhodD01.measurable_eval u).comp hN).comap_le
theorem naturalFiltrationOfD01_apply {Ω : Type*} [m : MeasurableSpace Ω] (T : ℝ) (hT : 0 < T)
    (N : Ω → SkorokhodD01) (hN : Measurable N) (t : ℝ) : naturalFiltrationOfD01 T hT N hN t =
    ⨆ (u : I) (_ : (u : ℝ) * T ≤ t), MeasurableSpace.comap (fun ω ↦ N ω u) inferInstance := by
  unfold naturalFiltrationOfD01; rfl
theorem measurable_eval_naturalFiltrationOfD01 {Ω : Type*} [m : MeasurableSpace Ω]
    (T : ℝ) (hT : 0 < T) (N : Ω → SkorokhodD01) (hN : Measurable N) {u : I} {t : ℝ}
    (hut : (u : ℝ) * T ≤ t) : Measurable[naturalFiltrationOfD01 T hT N hN t] (fun ω ↦ N ω u) := by
  rw [naturalFiltrationOfD01_apply]
  exact Measurable.of_comap_le (le_iSup_of_le u (le_iSup_of_le hut le_rfl))
theorem measurable_eval_rescaleI_naturalFiltrationOfD01 {Ω : Type*} [m : MeasurableSpace Ω]
    (T : ℝ) (hT : 0 < T) (N : Ω → SkorokhodD01) (hN : Measurable N) {s t : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ t) :
    Measurable[naturalFiltrationOfD01 T hT N hN t] (fun ω ↦ N ω (rescaleI T hT s)) :=
  measurable_eval_naturalFiltrationOfD01 T hT N hN
    ((rescaleI_mul_eq_min hT hs0).symm ▸ (min_le_left s T).trans hst)
private lemma measurable_eval_prod : Measurable (fun p : SkorokhodD01 × I ↦ p.1 p.2) := by
  let g (n k : ℕ) : I := gridPt (2 ^ n) (min (k + 1) (2 ^ n)) (min_le_right _ _)
  let step (n : ℕ) (p : SkorokhodD01 × I) : ℝ :=
    if p.2 = 1 then p.1 1 else p.1 (g n ⌊(2 : ℝ) ^ n * (p.2 : ℝ)⌋₊)
  have hstep (n : ℕ) : Measurable (step n) := Measurable.ite
    (measurable_snd (measurableSet_singleton 1))
    ((SkorokhodD01.measurable_eval 1).comp measurable_fst)
    ((show Measurable (fun p : SkorokhodD01 × ℕ ↦ p.1 (g n p.2)) from fun s hs ↦ by
      rw [show (fun p : SkorokhodD01 × ℕ ↦ p.1 (g n p.2)) ⁻¹' s =
          ⋃ k : ℕ, ((fun f : SkorokhodD01 ↦ f (g n k)) ⁻¹' s) ×ˢ {k} from by ext ⟨_, _⟩; simp]
      exact .iUnion fun k ↦ ((SkorokhodD01.measurable_eval (g n k)) hs).prod
        (measurableSet_singleton k)).comp (measurable_fst.prodMk (Nat.measurable_floor.comp
      (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_snd)))))
  refine measurable_of_tendsto_metrizable hstep (tendsto_pi_nhds.mpr fun ⟨f, u⟩ ↦ ?_)
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := u)) with rfl | hu1; · simp [step]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hu1) ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hδ zero_lt_one) (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun n hn ↦ ?_⟩; have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let k := ⌊(2 : ℝ) ^ n * (u : ℝ)⌋₊
  have hgv : (g n k : ℝ) = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    have hk : k < 2 ^ n := (Nat.floor_lt (mul_nonneg hpow.le u.2.1)).mpr
      (by simpa using mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr hu1) hpow)
    change ((min (k + 1) (2 ^ n) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) = _
    rw [min_eq_left hk]; push_cast; rfl
  have huv : (u : ℝ) < (g n k : ℝ) := by
    rw [hgv, lt_div_iff₀ hpow, mul_comm]; exact Nat.lt_floor_add_one _
  simp only [step, ite_eq_right_iff.mpr fun h ↦ absurd h hu1.ne]
  exact hδ_lt (Subtype.coe_lt_coe.mp huv) (by
    have hvu : (g n k : ℝ) - (u : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by
      have := Nat.floor_le (mul_nonneg hpow.le u.2.1)
      rw [hgv, div_sub' hpow.ne', div_le_iff₀ hpow, one_div_pow, one_div, inv_mul_cancel₀ hpow.ne']
      linarith
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
    exact hvu.trans_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt
      (hN.trans_le (min_le_left _ _))))
private lemma integrable_volterra_prod {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK : IntegrableOn K (Icc 0 T)) (f : SkorokhodD01) (t : ℝ) :
    Integrable (fun s ↦ (Icc 0 T).indicator K (t - s) * f (rescaleI T hT s)) volume := by
  obtain ⟨B, hB⟩ := f.isCadlag.exists_abs_le
  simpa [mul_comm] using
    (((integrable_indicator_iff measurableSet_Icc).mpr hK).comp_sub_left t).bdd_mul
      (((measurable_eval_prod.comp (measurable_const.prodMk measurable_id)).comp
        (continuous_rescaleI T hT).measurable).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hB (rescaleI T hT s))
private def kConv (T : ℝ) (hT : 0 < T) (K : ℝ → ℝ) (f : SkorokhodD01) (u : I) : ℝ :=
  ∫ s in Ioc 0 T, (Icc 0 T).indicator K ((u : ℝ) * T - s) * f (rescaleI T hT s)
private def volterraVal (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ) (f : SkorokhodD01) (u : I) : ℝ :=
  (∫ s in (0 : ℝ)..((u : ℝ) * T), g₀ s) +
    ∫ s in (0 : ℝ)..((u : ℝ) * T), K ((u : ℝ) * T - s) * f (rescaleI T hT s)
private lemma volterraVal_eq_ind {T : ℝ} (hT : 0 < T) (g₀ K : ℝ → ℝ) (f : SkorokhodD01) (u : I) :
    volterraVal T hT g₀ K f u =
      (∫ s in (0 : ℝ)..((u : ℝ) * T), (Icc 0 T).indicator g₀ s) + kConv T hT K f u := by
  have ha0 : 0 ≤ (u : ℝ) * T := mul_nonneg u.2.1 hT.le
  have haT : (u : ℝ) * T ≤ T := mul_le_of_le_one_left hT.le u.2.2
  dsimp only [volterraVal, kConv]; simp_rw [intervalIntegral.integral_of_le ha0]
  refine congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (indicator_of_mem (⟨hs.1.le, hs.2.trans haT⟩ : s ∈ Icc 0 T) g₀).symm) <|
    (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (· * _)
      (indicator_of_mem (⟨sub_nonneg.mpr hs.2, by linarith [hs.1, haT]⟩ :
        (u : ℝ) * T - s ∈ Icc 0 T) K).symm).trans
      (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
        (Ioc_subset_Ioc_right haT) (ae_of_all _ fun s ⟨hsT, hsna⟩ ↦ by
          have : (u : ℝ) * T < s := not_le.mp fun h ↦ hsna ⟨hsT.1, h⟩
          rw [indicator_of_notMem (by rintro ⟨h, _⟩; linarith), zero_mul])).symm
private lemma exists_delta_kConv_equicont {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK : IntegrableOn K (Icc 0 T)) {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : SkorokhodD01), (∀ s : I, |f s| ≤ B) →
      ∀ u v : I, dist u v < δ → |kConv T hT K f u - kConv T hT K f v| < ε := by
  let K₀ := (Icc 0 T).indicator K
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK
  obtain ⟨δ₀, hδ₀, hg_lt⟩ := Metric.continuousAt_iff.mp
    ((hK₀.continuous_integral_norm_translate_sub 0).continuousAt (x := 0))
    (ε / (B + 1)) (by positivity)
  refine ⟨δ₀ / T, div_pos hδ₀ hT, fun f hfB u v huv ↦ ?_⟩
  let a := (u : ℝ) * T; let b := (v : ℝ) * T
  have hKa := (integrable_volterra_prod hT hK f a).integrableOn (s := Ioc 0 T)
  have hKb := (integrable_volterra_prod hT hK f b).integrableOn (s := Ioc 0 T)
  have hint : Integrable (fun s ↦ ‖K₀ (a - s) - K₀ (b - s)‖) volume :=
    ((hK₀.comp_sub_left a).sub (hK₀.comp_sub_left b)).norm
  have h_le : |kConv T hT K f u - kConv T hT K f v| ≤
      B * ∫ r : ℝ, ‖K₀ (r - (a - b)) - K₀ (r - 0)‖ := by
    rw [show kConv T hT K f u - kConv T hT K f v =
        ∫ s in Ioc 0 T, (K₀ (a - s) - K₀ (b - s)) * f (rescaleI T hT s) from by
      dsimp only [kConv]; rw [← integral_sub hKa hKb]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring]
    refine abs_integral_le_integral_abs.trans <| (setIntegral_mono_on
      ((hKa.sub hKb).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc).abs
      (hint.integrableOn.const_mul B) measurableSet_Ioc fun s _ ↦ by
        rw [abs_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hfB _) (abs_nonneg _)).trans ?_
    rw [integral_const_mul]; refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
      (ae_of_all _ fun _ ↦ norm_nonneg _)) hB).trans_eq ?_
    congr 1; rw [← integral_sub_left_eq_self (fun r ↦ ‖K₀ (r - (a - b)) - K₀ (r - 0)‖) volume a]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only; rw [sub_zero, norm_sub_rev, show a - s - (a - b) = b - s by ring])
  have hg_bd : (∫ r : ℝ, ‖K₀ (r - (a - b)) - K₀ (r - 0)‖) < ε / (B + 1) := by
    have h1 := hg_lt (x := a - b) (by
      rw [Real.dist_eq, sub_zero, show a - b = ((u : ℝ) - (v : ℝ)) * T by dsimp [a, b]; ring,
        abs_mul, abs_of_pos hT]
      exact (lt_div_iff₀ hT).mp (by simpa [Subtype.dist_eq, Real.dist_eq] using huv))
    rwa [show (∫ z : ℝ, ‖K₀ (z - 0) - K₀ (z - 0)‖) = 0 by simp, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
  exact h_le.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1)
    (integral_nonneg fun _ ↦ norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hg_bd (by positivity : 0 < B + 1)).trans_eq (by field_simp)))
private lemma continuous_volterraVal {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀ : IntegrableOn g₀ (Icc 0 T)) (hK : IntegrableOn K (Icc 0 T)) (f : SkorokhodD01) :
    Continuous (volterraVal T hT g₀ K f) := by
  rw [show volterraVal T hT g₀ K f = fun u : I ↦
      (∫ s in (0 : ℝ)..((u : ℝ) * T), (Icc 0 T).indicator g₀ s) + kConv T hT K f u from
    funext (volterraVal_eq_ind hT g₀ K f)]
  refine ((intervalIntegral.continuous_primitive (fun _ _ ↦
    ((integrable_indicator_iff measurableSet_Icc).mpr hg₀).intervalIntegrable) 0).comp
    (continuous_subtype_val.mul continuous_const)).add (Metric.continuous_iff.mpr fun u ε hε ↦ ?_)
  obtain ⟨B, hB⟩ := f.isCadlag.exists_abs_le
  obtain ⟨δ, hδ, hlt⟩ := exists_delta_kConv_equicont hT hK (le_max_right B 0) hε
  exact ⟨δ, hδ, fun v hvu ↦ by
    simpa [Real.dist_eq] using hlt f (fun s ↦ (hB s).trans (le_max_left B 0)) v u hvu⟩

/-- Continuous affine Volterra map on `SkorokhodD01` sending `N` to `Λ(N)`. -/
@[nolint defsWithUnderscore]
def volterraMap (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ) (hg₀ : IntegrableOn g₀ (Icc 0 T))
    (hK : IntegrableOn K (Icc 0 T)) (f : SkorokhodD01) : SkorokhodD01 :=
  ⟨volterraVal T hT g₀ K f, (continuous_volterraVal hT hg₀ hK f).isCadlagOnIcc⟩
theorem volterraMap_def (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ)
    (hg₀ : IntegrableOn g₀ (Icc 0 T)) (hK : IntegrableOn K (Icc 0 T)) (f : SkorokhodD01) :
    (volterraMap T hT g₀ K hg₀ hK f : I → ℝ) = fun u : I ↦
      (∫ s in (0 : ℝ)..((u : ℝ) * T), g₀ s) +
        ∫ s in (0 : ℝ)..((u : ℝ) * T), K ((u : ℝ) * T - s) * f (rescaleI T hT s) := by
  unfold volterraMap volterraVal; rfl
@[simp]
theorem volterraMap_apply (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ) (hg₀ : IntegrableOn g₀ (Icc 0 T))
    (hK : IntegrableOn K (Icc 0 T)) (f : SkorokhodD01) (u : I) :
    volterraMap T hT g₀ K hg₀ hK f u = (∫ s in (0 : ℝ)..((u : ℝ) * T), g₀ s) +
      ∫ s in (0 : ℝ)..((u : ℝ) * T), K ((u : ℝ) * T - s) * f (rescaleI T hT s) :=
  congrFun (volterraMap_def T hT g₀ K hg₀ hK f) u
@[continuity, fun_prop]
theorem continuous_volterraMap (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ)
    (hg₀ : IntegrableOn g₀ (Icc 0 T)) (hK : IntegrableOn K (Icc 0 T)) :
    Continuous (volterraMap T hT g₀ K hg₀ hK) := by
  rw [continuous_iff_continuousAt]; intro f₀; obtain ⟨B₀, hB₀⟩ := f₀.isCadlag.exists_abs_le
  let B := max B₀ 0 + 1; have hB : 0 ≤ B := by positivity
  have h_eval_cont (u : I) : ContinuousAt (fun g ↦ kConv T hT K g u) f₀ := by
    rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]; intro g hg_tend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_tend 1 zero_lt_one
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    let K₀ := (Icc 0 T).indicator K; let t := (u : ℝ) * T
    have hD_cnt : {w : I | ¬ ContinuousAt (f₀ : I → ℝ) w}.Countable :=
      (countable_not_ae_continuousAt_eval (Measure.dirac f₀)).mono fun w hw ↦ fun h_ae ↦ hw (by
        have h0 := ae_iff.mp h_ae; rw [Measure.dirac_apply] at h0
        by_contra hnot; simp [hnot] at h0)
    exact tendsto_integral_of_dominated_convergence (fun s ↦ |K₀ (t - s)| * B)
      (fun n ↦ (integrable_volterra_prod hT hK (g (n + N)) t).aestronglyMeasurable.restrict)
      ((((integrable_indicator_iff measurableSet_Icc).mpr hK).comp_sub_left t).abs.integrableOn
        |>.mul_const B)
      (fun n ↦ ae_of_all _ fun s ↦ by
        have : dist f₀ (g (n + N)) < 1 := dist_comm (g (n + N)) f₀ ▸ hN (n + N) (by omega)
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left
          (by linarith [abs_apply_le_of_dist hB₀ (rescaleI T hT s) (g := g (n + N)),
            le_max_left B₀ 0]) (abs_nonneg _))
      (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr
          ((hD_cnt.image (fun w : I ↦ (w : ℝ) * T)).measure_zero volume)] with s hsD hsI
        have hcont : ContinuousAt f₀ (rescaleI T hT s) := by_contra fun hnot ↦
          hsD ⟨rescaleI T hT s, hnot, rescaleI_mul_eq hT hsI.1.le hsI.2⟩
        exact tendsto_const_nhds.mul ((continuousAt_eval_of_continuousAt hcont).tendsto.comp
          (hg_tend.comp (tendsto_add_atTop_nat N))))
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hequi⟩ := exists_delta_kConv_equicont hT hK hB (by linarith : 0 < ε / 4)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  let m := M + 1; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let grid : Fin (m + 1) → I := fun k ↦ gridPt m k.1 (Nat.lt_succ_iff.mp k.2)
  choose η hη_pos hη_lt using fun k : Fin (m + 1) ↦
    Metric.continuousAt_iff.mp (h_eval_cont (grid k)) (ε / 4) (by linarith)
  refine ⟨min 1 (Finset.univ.inf' Finset.univ_nonempty η), lt_min zero_lt_one
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hη_pos k), fun g hgf₀ ↦ ?_⟩
  have hgB : ∀ s : I, |g s| ≤ B := fun s ↦ by
    have : dist f₀ g < 1 := dist_comm g f₀ ▸ hgf₀.trans_le (min_le_left _ _)
    linarith [abs_apply_le_of_dist hB₀ s (g := g), le_max_left B₀ 0]
  refine (dist_le_sup_abs _ _ (by linarith : 0 ≤ 3 * ε / 4) fun u ↦ ?_).trans_lt (by linarith)
  let kn := ⌊(m : ℝ) * (u : ℝ)⌋₊; let k : Fin (m + 1) := ⟨kn, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by simpa using mul_le_of_le_one_right hm_pos.le u.2.2))⟩
  have hdist_uk : dist u (grid k) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [grid, gridPt]
    rw [abs_of_nonneg (sub_nonneg.mpr <| by
      rw [div_le_iff₀ hm_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hm_pos.le u.2.1))]
    exact (show (u : ℝ) - (kn : ℝ) / (m : ℝ) < 1 / (m : ℝ) by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm_pos, mul_comm]
      linarith [Nat.lt_floor_add_one ((m : ℝ) * (u : ℝ))]).trans
      (by simpa [m, Nat.cast_add, Nat.cast_one] using hM)
  have h1 := hequi g hgB u (grid k) hdist_uk
  have h2 := hη_lt k
    (hgf₀.trans_le ((min_le_right _ _).trans (Finset.inf'_le η (Finset.mem_univ k))))
  have h3 := hequi f₀ (fun s ↦ (hB₀ s).trans (by linarith [le_max_left B₀ 0])) (grid k) u
    (dist_comm u (grid k) ▸ hdist_uk)
  rw [Real.dist_eq] at h2; simp only [volterraMap_apply]
  change |volterraVal T hT g₀ K g u - volterraVal T hT g₀ K f₀ u| ≤ 3 * ε / 4
  rw [volterraVal_eq_ind hT g₀ K g u, volterraVal_eq_ind hT g₀ K f₀ u, add_sub_add_left_eq_sub]
  linarith [abs_sub_le (kConv T hT K g u) (kConv T hT K g (grid k)) (kConv T hT K f₀ u),
    abs_sub_le (kConv T hT K g (grid k)) (kConv T hT K f₀ (grid k)) (kConv T hT K f₀ u)]
theorem measurable_volterraMap (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ)
    (hg₀ : IntegrableOn g₀ (Icc 0 T)) (hK : IntegrableOn K (Icc 0 T)) :
    Measurable (volterraMap T hT g₀ K hg₀ hK) :=
  (continuous_volterraMap T hT g₀ K hg₀ hK).measurable

/-- Finite-horizon Hawkes process specification on `[0, T]` (`main.tex` §1, §3,
Lemma 5.8 (i)–(iv)). -/
structure IsHawkesProcessOnIcc {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (hT : 0 < T) (g₀ K : ℝ → ℝ) (Λ N : Ω → SkorokhodD01) : Prop where
  measurable_Lambda : Measurable Λ
  measurable_N : Measurable N
  ae_Lambda_props : ∀ᵐ ω ∂P,
    Continuous (Λ ω : I → ℝ) ∧ Monotone (Λ ω : I → ℝ) ∧ (∀ u : I, 0 ≤ Λ ω u) ∧ Λ ω 0 = 0
  ae_N_counting : ∀ᵐ ω ∂P, IsCountingPathOnIcc (N ω)
  ae_volterra : ∀ᵐ ω ∂P, ∀ u : I, Λ ω u = (∫ s in (0 : ℝ)..((u : ℝ) * T), g₀ s) +
    ∫ s in (0 : ℝ)..((u : ℝ) * T), K ((u : ℝ) * T - s) * N ω (rescaleI T hT s)
  martingale_compensated :
    Martingale
      (fun t : Icc (0 : ℝ) T ↦ fun ω ↦ N ω (rescaleI T hT t.1) - Λ ω (rescaleI T hT t.1))
      ⟨fun t ↦ naturalFiltrationOfD01 T hT N measurable_N t.1,
        fun _ _ h ↦ (naturalFiltrationOfD01 T hT N measurable_N).mono h,
        fun t ↦ (naturalFiltrationOfD01 T hT N measurable_N).le t.1⟩ P
theorem ae_volterra_iff_setIntegral_hawkes_intensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀ : IntegrableOn g₀ (Icc 0 T)) (hK : IntegrableOn K (Icc 0 T))
    {Λ N : Ω → SkorokhodD01} (hN_count : ∀ᵐ ω ∂P, IsCountingPathOnIcc (N ω)) :
    (∀ᵐ ω ∂P, ∀ u : I, Λ ω u = (∫ s in (0 : ℝ)..((u : ℝ) * T), g₀ s) +
      ∫ s in (0 : ℝ)..((u : ℝ) * T), K ((u : ℝ) * T - s) * N ω (rescaleI T hT s)) ↔
    (∀ᵐ ω ∂P, ∀ u : I, Λ ω u = ∫ s in (0 : ℝ)..((u : ℝ) * T),
      (g₀ s + ∫ r in Ioo 0 s, K (s - r) ∂(countingMeasureOfPath T (N ω)))) := by
  have hrewrite {f : SkorokhodD01} (hf : IsCountingPathOnIcc f) (u : I) :
      (∫ s in (0 : ℝ)..((u : ℝ) * T),
          (g₀ s + ∫ r in Ioo 0 s, K (s - r) ∂(countingMeasureOfPath T f))) =
        (∫ s in (0 : ℝ)..((u : ℝ) * T), g₀ s) +
          ∫ s in (0 : ℝ)..((u : ℝ) * T), K ((u : ℝ) * T - s) * f (rescaleI T hT s) := by
    rw [setIntegral_hawkes_intensity_Ioc_eq_volterra hg₀ hK (countingMeasureOfPath T f)
      (mul_nonneg u.2.1 hT.le) (mul_le_of_le_one_left hT.le u.2.2)]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (mul_nonneg u.2.1 hT.le)] at hs
    rw [countingMeasureOfPath_real_Ioc_eq_rescaleI hT hf hs.1]
  exact ⟨fun h ↦ hN_count.and h |>.mono fun ω ⟨hω, hv⟩ u ↦ (hv u).trans (hrewrite hω u).symm,
    fun h ↦ hN_count.and h |>.mono fun ω ⟨hω, hi⟩ u ↦ (hi u).trans (hrewrite hω u)⟩
end HawkesProcess

/-! ### 3. Uniqueness in Law on `[0, T]` (`hawkes1974cluster` Lemma 1) -/
section HawkesUniqueness
private lemma condExp_ambientNullAugmentation {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Preorder ι] (ℱ : Filtration ι m) (P : Measure Ω) [IsFiniteMeasure P] (i : ι)
    {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | ℱ.ambientNullAugmentation P i] =ᵐ[P] P[f | ℱ i] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((ℱ.ambientNullAugmentation P).le i) hf
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_condExp.mono
      (ℱ.le_ambientNullAugmentation P i)).aestronglyMeasurable)).symm
  obtain ⟨_, t, ht, hst⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P i s).mp hs
  rw [setIntegral_congr_set hst, setIntegral_condExp (ℱ.le i) hf ht, ← setIntegral_congr_set hst]
private lemma martingale_ambientNullAugmentation {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Preorder ι] {ℱ : Filtration ι m} {P : Measure Ω} [IsFiniteMeasure P] {Z : ι → Ω → ℝ}
    (hZ : Martingale Z ℱ P) : Martingale Z (ℱ.ambientNullAugmentation P) P :=
  ⟨fun i ↦ (hZ.stronglyAdapted i).mono (ℱ.le_ambientNullAugmentation P i), fun i j hij ↦
    (condExp_ambientNullAugmentation ℱ P i (hZ.integrable j)).trans (hZ.condExp_ae_eq hij)⟩
private lemma measurable_ambientNullAugmentation_of_ae_eq {Ω α ι : Type*}
    {m : MeasurableSpace Ω} [MeasurableSpace α] [Preorder ι] {ℱ : Filtration ι m}
    {P : Measure Ω} {i : ι} {f g : Ω → α} (hf : Measurable f) (hg : Measurable[ℱ i] g)
    (hfg : f =ᵐ[P] g) : Measurable[ℱ.ambientNullAugmentation P i] f := fun s hs ↦
  (ℱ.measurableSet_ambientNullAugmentation_iff P i _).mpr
    ⟨hf hs, g ⁻¹' s, hg hs, hfg.mono fun _ h ↦ by simp [h]⟩
private lemma exists_measurable_nonneg_ae_eq {T : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ s ∈ Icc 0 T, 0 ≤ f s) (hf_int : IntegrableOn f (Icc 0 T)) :
    ∃ fm : ℝ → ℝ, Measurable fm ∧ (∀ s, 0 ≤ fm s) ∧ (∀ s ∉ Icc 0 T, fm s = 0) ∧
      Integrable fm volume ∧ fm =ᵐ[volume.restrict (Icc 0 T)] f := by
  let fm : ℝ → ℝ := fun s ↦ max ((Icc 0 T).indicator (hf_int.aestronglyMeasurable.mk f) s) 0
  have hae : fm =ᵐ[volume.restrict (Icc 0 T)] f :=
    (ae_restrict_mem measurableSet_Icc).and hf_int.aestronglyMeasurable.ae_eq_mk |>.mono fun s
      ⟨hs, hmk⟩ ↦ by simp only [fm, indicator_of_mem hs, ← hmk, max_eq_left (hf_nn s hs)]
  have hfm_out : ∀ s ∉ Icc 0 T, fm s = 0 := fun s hs ↦ by simp [fm, indicator_of_notMem hs]
  refine ⟨fm, (hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
    measurableSet_Icc).max measurable_const, fun _ ↦ le_max_right _ _, hfm_out, ?_, hae⟩
  rw [← Set.indicator_eq_self.mpr fun s hs ↦ by_contra fun hnot ↦ hs (hfm_out s hnot)]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (hf_int.congr_fun_ae hae.symm)
private lemma volterraVal_congr_ae {T : ℝ} (hT : 0 < T) {g₀ g₀' K K' : ℝ → ℝ}
    (hg₀ : g₀' =ᵐ[volume.restrict (Icc 0 T)] g₀)
    (hK : K' =ᵐ[volume.restrict (Icc 0 T)] K) (f : SkorokhodD01) (u : I) :
    volterraVal T hT g₀ K f u = volterraVal T hT g₀' K' f u := by
  have hind {φ φ' : ℝ → ℝ} (h : φ' =ᵐ[volume.restrict (Icc 0 T)] φ) :
      (Icc 0 T).indicator φ' =ᵐ[volume] (Icc 0 T).indicator φ :=
    ((ae_restrict_iff' measurableSet_Icc).mp h).mono fun x hx ↦ by
      by_cases hxI : x ∈ Icc 0 T <;> simp [hxI, hx]
  have hK_ae : (fun s ↦ (Icc 0 T).indicator K ((u : ℝ) * T - s) * f (rescaleI T hT s)) =ᵐ[volume]
      fun s ↦ (Icc 0 T).indicator K' ((u : ℝ) * T - s) * f (rescaleI T hT s) :=
    ((Measure.measurePreserving_sub_left volume ((u : ℝ) * T)).quasiMeasurePreserving.ae_eq_comp
      (hind hK).symm).mono fun _ hs ↦ congrArg (· * _) hs
  simp only [volterraVal_eq_ind, kConv, intervalIntegral.integral_of_le (mul_nonneg u.2.1 hT.le)]
  rw [integral_congr_ae (hind hg₀).symm.restrict, integral_congr_ae hK_ae.restrict]
private lemma setIntegral_sum_dirac (U : Set ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (φ : ℝ → ℝ) :
    ∫ x in U, φ x ∂(∑ k ∈ s, Measure.dirac (a k)) = ∑ k ∈ s, U.indicator φ (a k) := by
  classical
  exact (show Integrable φ ((∑ k ∈ s, Measure.dirac (a k)).restrict U) ∧
      ∫ x in U, φ x ∂(∑ k ∈ s, Measure.dirac (a k)) = ∑ k ∈ s, U.indicator φ (a k) from by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Measure.restrict_add, integrable_add_measure,
        Finset.sum_insert hks]
      exact ⟨⟨(integrable_dirac eNorm_lt_top).restrict, ih.1⟩, by
        rw [integral_add_measure (integrable_dirac eNorm_lt_top).restrict ih.1,
          setIntegral_dirac, ih.2, Set.indicator_apply]⟩).2
private lemma setIntegral_Ioo_countingMeasureOfPath (T : ℝ) {f : SkorokhodD01}
    (φ : ℝ → ℝ) (s : ℝ) : ∫ r in Ioo 0 s, φ r ∂(countingMeasureOfPath T f) =
      ∑ k ∈ Finset.range ⌊f 1⌋₊, (Ioo 0 s).indicator φ ((pathJumpTime01 f k : ℝ) * T) := by
  rw [countingMeasureOfPath_def]; exact setIntegral_sum_dirac (Ioo 0 s) _ _ _
private lemma integrableOn_Ioo_countingMeasureOfPath (T : ℝ) {K : ℝ → ℝ}
    (hK : Integrable K volume) (f : SkorokhodD01) (t : ℝ) :
    IntegrableOn (fun s ↦ ∫ r in Ioo 0 s, K (s - r) ∂(countingMeasureOfPath T f)) (Ioc 0 t) := by
  classical
  rw [show (fun s ↦ ∫ r in Ioo 0 s, K (s - r) ∂(countingMeasureOfPath T f)) = fun s ↦
      ∑ k ∈ Finset.range ⌊f 1⌋₊, if 0 < (pathJumpTime01 f k : ℝ) * T then
        (Ioi ((pathJumpTime01 f k : ℝ) * T)).indicator
          (fun y ↦ K (y - (pathJumpTime01 f k : ℝ) * T)) s else 0 from funext fun s ↦ by
    rw [setIntegral_Ioo_countingMeasureOfPath]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h0 : 0 < (pathJumpTime01 f k : ℝ) * T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
      by_cases hlt : (pathJumpTime01 f k : ℝ) * T < s <;> simp [h0, hlt]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      exact indicator_of_notMem (by rintro ⟨h1, _⟩; exact h0 h1) _]
  exact integrable_finsetSum _ fun k _ ↦ by
    split_ifs; · exact ((hK.comp_sub_right _).indicator measurableSet_Ioi).integrableOn
    · exact integrableOn_zero
private abbrev iccFiltration {Ω : Type*} [m : MeasurableSpace Ω] (T : ℝ)
    (ℱ : Filtration ℝ m) : Filtration (Icc (0 : ℝ) T) m :=
  ⟨fun t ↦ ℱ t.1, fun _ _ h ↦ ℱ.mono h, fun t ↦ ℱ.le t.1⟩
private noncomputable def jumpStopTime {Ω : Type*} (T : ℝ) (hT : 0 < T) (N : Ω → SkorokhodD01)
    (M : ℕ) (ω : Ω) : Icc (0 : ℝ) T := by
  classical
  exact if IsCountingPathOnIcc (N ω) ∧ M < ⌊N ω 1⌋₊ then
    ⟨(pathJumpTime01 (N ω) M : ℝ) * T, mul_nonneg (pathJumpTime01 (N ω) M).2.1 hT.le,
      mul_le_of_le_one_left hT.le (pathJumpTime01 (N ω) M).2.2⟩
  else ⟨T, right_mem_Icc.mpr hT.le⟩
private lemma jumpStopTime_of_mem {Ω : Type*} {T : ℝ} (hT : 0 < T) {N : Ω → SkorokhodD01}
    {M : ℕ} {ω : Ω} (hω : IsCountingPathOnIcc (N ω)) (hM : M < ⌊N ω 1⌋₊) :
    (jumpStopTime T hT N M ω).1 = (pathJumpTime01 (N ω) M : ℝ) * T := by
  classical
  unfold jumpStopTime; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hM⟩ h]
private lemma jumpStopTime_of_not {Ω : Type*} {T : ℝ} (hT : 0 < T) {N : Ω → SkorokhodD01}
    {M : ℕ} {ω : Ω} (h : ¬ (IsCountingPathOnIcc (N ω) ∧ M < ⌊N ω 1⌋₊)) :
    jumpStopTime T hT N M ω = ⟨T, right_mem_Icc.mpr hT.le⟩ := by
  classical
  unfold jumpStopTime; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
private lemma jumpStopTime_isStoppingTime {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ} {Λ N : Ω → SkorokhodD01}
    (hH : IsHawkesProcessOnIcc P T hT g₀ K Λ N) (M : ℕ) :
    let ℱ₀_Icc := iccFiltration T (naturalFiltrationOfD01 T hT N hH.measurable_N)
    IsStoppingTime (ℱ₀_Icc.ambientNullAugmentation P)
      (fun ω ↦ (jumpStopTime T hT N M ω : WithTop (Icc (0 : ℝ) T))) := by
  classical
  intro ℱ₀_Icc s; simp only [WithTop.coe_le_coe]
  rcases eq_or_lt_of_le (show s ≤ ⟨T, right_mem_Icc.mpr hT.le⟩ from s.2.2) with rfl | hs_lt
  · convert MeasurableSet.univ using 1
    exact Set.eq_univ_iff_forall.mpr fun ω ↦ (jumpStopTime T hT N M ω).2.2
  · have hset : {ω | jumpStopTime T hT N M ω ≤ s} =
        {ω | IsCountingPathOnIcc (N ω)} ∩ {ω | ((M + 1 : ℕ) : ℝ) ≤ N ω (rescaleI T hT s.1)} := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff]; constructor
      · intro hle; by_cases hc : IsCountingPathOnIcc (N ω) ∧ M < ⌊N ω 1⌋₊
        · exact ⟨hc.1, (pathJumpTime01_le_iff hc.1 hc.2 _).mp (Subtype.coe_le_coe.mp (by
            rwa [rescaleI_eq_div hT s.2.1 s.2.2, le_div_iff₀ hT,
              ← jumpStopTime_of_mem hT hc.1 hc.2]))⟩
        · rw [jumpStopTime_of_not hT hc] at hle; exact absurd (hs_lt.trans_le hle) (lt_irrefl _)
      · rintro ⟨hω, hge⟩
        have hM_lt : M < ⌊N ω 1⌋₊ := by
          have := hge.trans (hω.mono (unitInterval.le_one' (t := rescaleI T hT s.1)))
          rw [← hω.floor_cast 1] at this; exact_mod_cast this
        change (jumpStopTime T hT N M ω).1 ≤ s.1
        rw [jumpStopTime_of_mem hT hω hM_lt, ← le_div_iff₀ hT, ← rescaleI_eq_div hT s.2.1 s.2.2]
        exact (pathJumpTime01_le_iff hω hM_lt _).mpr hge
    have hm := (measurableSet_Ici (a := ((M + 1 : ℕ) : ℝ))).preimage
      (measurable_eval_rescaleI_naturalFiltrationOfD01 T hT N hH.measurable_N s.2.1 le_rfl)
    rw [hset]; exact (ℱ₀_Icc.measurableSet_ambientNullAugmentation_iff P s _).mpr
      ⟨(measurableSet_isCountingPathOnIcc.preimage hH.measurable_N).inter ((ℱ₀_Icc.le s) _ hm),
        _, hm, hH.ae_N_counting.mono fun _ hω ↦ by
          simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, and_iff_right hω]⟩
private lemma jumpStopTime_measurable {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ} {Λ N : Ω → SkorokhodD01}
    (hH : IsHawkesProcessOnIcc P T hT g₀ K Λ N) (M : ℕ) :
    Measurable (fun ω ↦ (jumpStopTime T hT N M ω).1) := measurable_of_Iic fun r ↦ by
  rcases lt_or_ge r 0 with hr0 | hr0
  · convert MeasurableSet.empty; ext ω; simp [(hr0.trans_le (jumpStopTime T hT N M ω).2.1).not_ge]
  · rcases le_or_gt r T with hrT | hrT
    · convert ((iccFiltration T (naturalFiltrationOfD01 T hT N
        hH.measurable_N)).ambientNullAugmentation P).le _ _
        (jumpStopTime_isStoppingTime hT hH M ⟨r, hr0, hrT⟩) using 1
      ext ω; simp [WithTop.coe_le_coe, ← Subtype.coe_le_coe]
    · convert MeasurableSet.univ; ext ω; simp [(jumpStopTime T hT N M ω).2.2.trans hrT.le]
private lemma stopped_Z_integral_zero {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    {Λ N : Ω → SkorokhodD01} (hH : IsHawkesProcessOnIcc P T hT g₀ K Λ N)
    (M : ℕ) (t : Icc (0 : ℝ) T) :
    let τ := jumpStopTime T hT N M
    ∫ ω, (N ω (rescaleI T hT (min t (τ ω)).1) - Λ ω (rescaleI T hT (min t (τ ω)).1)) ∂P = 0 ∧
      Integrable (fun ω ↦
        N ω (rescaleI T hT (min t (τ ω)).1) - Λ ω (rescaleI T hT (min t (τ ω)).1)) P := by
  classical
  intro τ
  let ℱ_Icc :=
    (iccFiltration T (naturalFiltrationOfD01 T hT N hH.measurable_N)).ambientNullAugmentation P
  let Z : Icc (0 : ℝ) T → Ω → ℝ := fun r ω ↦ N ω (rescaleI T hT r.1) - Λ ω (rescaleI T hT r.1)
  have hZ : Martingale Z ℱ_Icc P := martingale_ambientNullAugmentation hH.martingale_compensated
  let t0 : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩; have : Nonempty (Icc (0 : ℝ) T) := ⟨t0⟩
  let d (k : ℕ) (x : Icc (0 : ℝ) T) : Icc (0 : ℝ) T :=
    ⟨min T ((⌈(2 : ℝ) ^ k * (x.1 / T)⌉₊ : ℝ) / (2 : ℝ) ^ k * T),
      le_min hT.le (by positivity), min_le_left _ _⟩
  have hd_ge (k : ℕ) (x : Icc (0 : ℝ) T) : x ≤ d k x := Subtype.coe_le_coe.mp <| le_min x.2.2 <| by
    rw [← div_le_iff₀ hT, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), mul_comm (x.1 / T)]
    exact Nat.le_ceil _
  have hd_tend (x : Icc (0 : ℝ) T) : Tendsto (fun k ↦ (d k x).1) atTop (𝓝 x.1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add ((tendsto_const_nhds (x := T))
        |>.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2)
          (by norm_num) (by norm_num))))
      (fun k ↦ hd_ge k x) fun k ↦ (min_le_right _ _).trans <| by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlt := Nat.ceil_lt_add_one (mul_nonneg hpow.le (div_nonneg x.2.1 hT.le))
        rw [show x.1 + T * ((1 : ℝ) / 2) ^ k = ((2 : ℝ) ^ k * (x.1 / T) + 1) / (2 : ℝ) ^ k * T by
          rw [one_div_pow]; field_simp]; gcongr
  have hd_stop (k : ℕ) : IsStoppingTime ℱ_Icc (fun ω ↦ (d k (τ ω) : WithTop (Icc (0 : ℝ) T))) := by
    intro s; simp only [WithTop.coe_le_coe]
    rcases eq_or_lt_of_le (show s ≤ ⟨T, right_mem_Icc.mpr hT.le⟩ from s.2.2) with rfl | hs_lt
    · convert MeasurableSet.univ using 1; exact Set.eq_univ_iff_forall.mpr fun ω ↦ (d k (τ ω)).2.2
    · have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      let q := (⌊(2 : ℝ) ^ k * (s.1 / T)⌋₊ : ℝ) / (2 : ℝ) ^ k * T
      have hqs : q ≤ s.1 := by
        dsimp only [q]; rw [← le_div_iff₀ hT, div_le_iff₀ hpow, mul_comm (s.1 / T)]
        exact Nat.floor_le (mul_nonneg hpow.le (div_nonneg s.2.1 hT.le))
      let s' : Icc (0 : ℝ) T := ⟨q, by positivity, hqs.trans s.2.2⟩
      rw [show {ω | d k (τ ω) ≤ s} = {ω | τ ω ≤ s'} from by
        ext ω; simp only [mem_ofPred_eq, ← Subtype.coe_le_coe]
        change min T ((⌈(2 : ℝ) ^ k * ((τ ω).1 / T)⌉₊ : ℝ) / (2 : ℝ) ^ k * T) ≤ s.1 ↔ (τ ω).1 ≤ q
        rw [min_le_iff, or_iff_right (not_le_of_gt (Subtype.coe_lt_coe.mpr hs_lt)),
          ← le_div_iff₀ hT, div_le_iff₀ hpow, mul_comm (s.1 / T) _,
          show (⌈(2 : ℝ) ^ k * ((τ ω).1 / T)⌉₊ : ℝ) ≤ (2 : ℝ) ^ k * (s.1 / T) ↔
            ⌈(2 : ℝ) ^ k * ((τ ω).1 / T)⌉₊ ≤ ⌊(2 : ℝ) ^ k * (s.1 / T)⌋₊ from
            (Nat.le_floor_iff (mul_nonneg hpow.le (div_nonneg s.2.1 hT.le))).symm,
          Nat.ceil_le, mul_comm ((2 : ℝ) ^ k) _, ← le_div_iff₀ hpow, div_le_iff₀ hT]]
      convert ℱ_Icc.mono (Subtype.coe_le_coe.mp hqs : s' ≤ s) _
        (jumpStopTime_isStoppingTime hT hH M s') using 2; ext ω; rw [WithTop.coe_le_coe]
  let st (k : ℕ) (ω : Ω) : WithTop (Icc (0 : ℝ) T) := min (t : WithTop _) (d k (τ ω) : WithTop _)
  have hst_stop (k : ℕ) : IsStoppingTime ℱ_Icc (st k) :=
    (isStoppingTime_const ℱ_Icc t).min (hd_stop k)
  let X (k : ℕ) := stoppedValue Z (st k); let X_lim (ω : Ω) := Z (min t (τ ω)) ω
  have hX_tend : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X k ω) atTop (𝓝 (X_lim ω)) :=
    hH.ae_Lambda_props.mono fun ω ⟨hΛ_cont, _⟩ ↦ by
      simp_rw [show ∀ k, X k ω = Z (min t (d k (τ ω))) ω from fun k ↦ by
        change Z ((min (t : WithTop (Icc (0 : ℝ) T)) (d k (τ ω) : WithTop _)).untopA) ω = _
        rw [← WithTop.coe_min]; rfl]
      have hmin : Tendsto (fun k ↦ (min t (d k (τ ω))).1) atTop (𝓝 (min t (τ ω)).1) :=
        tendsto_const_nhds.min (hd_tend (τ ω))
      refine (?_ : Tendsto (fun k ↦ N ω (rescaleI T hT (min t (d k (τ ω))).1)) atTop _).sub
        (((hΛ_cont.comp (continuous_rescaleI T hT)).continuousAt).tendsto.comp hmin)
      let s0 := min t (τ ω); rcases eq_or_lt_of_le s0.2.2 with hs_eq | hs_lt
      · simp_rw [show ∀ k, (min t (d k (τ ω))).1 = s0.1 from fun k ↦
          le_antisymm (hs_eq.symm ▸ (min t _).2.2) (min_le_min_left t (hd_ge k (τ ω)))]
        exact tendsto_const_nhds
      · have hu_lt : rescaleI T hT s0.1 < 1 := Subtype.coe_lt_coe.mp (by
          rw [rescaleI_eq_div hT s0.2.1 s0.2.2, show ((1 : I) : ℝ) = 1 from rfl, div_lt_one hT]
          exact hs_lt)
        exact (continuousWithinAt_insert_self.mpr
          ((N ω).isCadlag.tendsto_nhdsGT hu_lt)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨((continuous_rescaleI T hT).continuousAt).tendsto.comp hmin,
            Eventually.of_forall fun k ↦ eq_or_lt_of_le (monotone_rescaleI T hT
              (min_le_min_left t (hd_ge k (τ ω)))) |>.imp Eq.symm id⟩)
  have hcond (k : ℕ) : X k =ᵐ[P] P[Z t | (hst_stop k).measurableSpace] :=
    hZ.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hst_stop k)
      (fun _ ↦ min_le_left _ _) ((Set.countable_range fun n : ℕ ↦ min (t : WithTop (Icc (0 : ℝ) T))
        (⟨min T ((n : ℝ) / (2 : ℝ) ^ k * T), le_min hT.le (by positivity), min_le_left _ _⟩ :
          Icc (0 : ℝ) T)).mono (by rintro _ ⟨ω, rfl⟩; exact ⟨⌈(2 : ℝ) ^ k * ((τ ω).1 / T)⌉₊, rfl⟩))
  have hUI : UniformIntegrable X 1 P := ((hZ.integrable t).uniformIntegrable_condExp fun k ↦
    (hst_stop k).measurableSpace_le).ae_eq fun k ↦ (hcond k).symm
  have hXlim_int : Integrable X_lim P := hUI.integrable_of_ae_tendsto hX_tend
  have hZ0 : Z t0 =ᵐ[P] 0 := hH.ae_N_counting.and hH.ae_Lambda_props |>.mono fun ω ⟨hN, hΛ⟩ ↦ by
    simp [Z, t0, rescaleI_of_nonpos hT le_rfl, hN.map_zero, hΛ.2.2.2]
  have hXk_zero (k : ℕ) : ∫ ω, X k ω ∂P = 0 := by
    rw [integral_congr_ae (hcond k), integral_condExp ((hst_stop k).measurableSpace_le),
      ← integral_condExp (ℱ_Icc.le t0), integral_congr_ae (hZ.condExp_ae_eq t.2.1),
      integral_congr_ae hZ0]; simp
  exact ⟨tendsto_nhds_unique (tendsto_integral_of_L1 X_lim hXlim_int.aestronglyMeasurable
    (Eventually.of_forall fun k ↦ integrable_condExp.congr (hcond k).symm)
    ((tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun k ↦ hUI.aestronglyMeasurable k) (memLp_one_iff_integrable.mpr hXlim_int)
      hUI.unifIntegrable hX_tend).congr fun k ↦ eLpNorm_one_eq_lintegral_eNorm
        ((hUI.aestronglyMeasurable k).sub hXlim_int.aestronglyMeasurable)))
    (by simp_rw [hXk_zero]; exact tendsto_const_nhds), hXlim_int⟩
private lemma integrableOn_exp_mul_of_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) {K_m f : ℝ → ℝ}
    (hK_m_meas : Measurable K_m) (hK_m_nn : ∀ s, 0 ≤ K_m s) {t : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ s ∈ Ioc 0 t, 0 ≤ f s)
    (hKf_int : IntegrableOn (K_m ∘ f) (Ioc 0 t)) :
    IntegrableOn (fun s ↦ Real.exp (-θ * f s) * K_m (f s)) (Ioc 0 t) :=
  hKf_int.mono'
    ((measurable_const.mul hf_meas).exp.mul (hK_m_meas.comp hf_meas)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hK_m_nn _))]
      exact mul_le_of_le_one_left (hK_m_nn _) (Real.exp_le_one_iff.mpr (by nlinarith [hf_nn s hs])))
private lemma integrable_N_one_of_isHawkesProcessOnIcc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T) {g₀ K g₀_m K_m : ℝ → ℝ}
    (hg₀_m_nn : ∀ s, 0 ≤ g₀_m s) (hg₀_m_glob : Integrable g₀_m volume)
    (hg₀_m_ae : g₀_m =ᵐ[volume.restrict (Icc 0 T)] g₀)
    (hK_m_meas : Measurable K_m) (hK_m_nn : ∀ s, 0 ≤ K_m s) (hK_m_glob : Integrable K_m volume)
    (hK_m_ae : K_m =ᵐ[volume.restrict (Icc 0 T)] K)
    {Λ N : Ω → SkorokhodD01} (hH : IsHawkesProcessOnIcc P T hT g₀ K Λ N) :
    Integrable (fun ω ↦ N ω 1) P := by
  classical
  let τ := jumpStopTime T hT N
  have h_tend : Tendsto (fun n : ℕ ↦ ∫ u in Ioc 0 T, Real.exp (-(n : ℝ) * u) * K_m u)
      atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) u ↦ Real.exp (-(n : ℝ) * u) * K_m u) (f := fun _ ↦ (0 : ℝ)) K_m
      (fun _ ↦ ((measurable_const.mul measurable_id).exp.mul hK_m_meas).aestronglyMeasurable)
      hK_m_glob.integrableOn (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr <|
        ae_of_all _ fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hK_m_nn u))]
          exact mul_le_of_le_one_left (hK_m_nn u)
            (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n, hu.1])))
      ((ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun u hu ↦ by
        rw [← zero_mul (K_m u)]
        exact ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hu.1))).mul_const (K_m u)).congr
          fun _ ↦ by simp [neg_mul])
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h_tend (1 / 2) (by norm_num)
  let θ : ℝ := N₀; have hθ0 : 0 ≤ θ := Nat.cast_nonneg N₀
  have hθ_half : ∫ u in Ioc 0 T, Real.exp (-θ * u) * K_m u ≤ 1 / 2 := (by
    have := hN₀ N₀ le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (hK_m_nn _))] at this : _ < _).le
  let G₀ := ∫ s in Ioc 0 T, g₀_m s; have hG₀ : 0 ≤ G₀ := integral_nonneg fun _ ↦ hg₀_m_nn _
  let N_M (M : ℕ) (s : ℝ) (ω : Ω) : ℝ := {ω' | IsCountingPathOnIcc (N ω')}.indicator
    (fun ω' ↦ N ω' (rescaleI T hT (min (min (max s 0) T) (τ M ω').1))) ω
  have hNM_meas (M : ℕ) : Measurable (uncurry (N_M M)) := Measurable.indicator
    (measurable_eval_prod.comp ((hH.measurable_N.comp measurable_snd).prodMk
      ((continuous_rescaleI T hT).measurable.comp (((measurable_fst.max measurable_const).min
        measurable_const).min ((jumpStopTime_measurable hT hH M).comp measurable_snd)))))
    (measurableSet_isCountingPathOnIcc.preimage (hH.measurable_N.comp measurable_snd))
  have hNM_bd (M : ℕ) (s : ℝ) (ω : Ω) : N_M M s ω ∈ Icc 0 ((M : ℝ) + 1) := by
    by_cases hω : IsCountingPathOnIcc (N ω)
    · dsimp only [N_M]; rw [indicator_of_mem hω]; refine ⟨hω.nonneg _, ?_⟩
      by_cases hM : M < ⌊N ω 1⌋₊
      · exact (hω.mono ((monotone_rescaleI T hT ((min_le_right _ _).trans_eq
          (jumpStopTime_of_mem hT hω hM))).trans_eq (rescaleI_mul_self hT _))).trans_eq
          (by simpa using apply_pathJumpTime01 hω hM)
      · exact (hω.mono (rescaleI T hT _).2.2).trans (by
          linarith [(show (⌊N ω 1⌋₊ : ℝ) ≤ M by exact_mod_cast not_lt.mp hM), hω.floor_cast 1])
    · dsimp only [N_M]; rw [indicator_of_notMem hω]; exact ⟨le_rfl, by positivity⟩
  have hNM_int (M : ℕ) (s : ℝ) : Integrable (fun ω ↦ N_M M s ω) P :=
    Integrable.of_mem_Icc 0 ((M : ℝ) + 1)
      ((hNM_meas M).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ (hNM_bd M s))
  have hF_int (M : ℕ) (u : ℝ) : Integrable (fun p : ℝ × Ω ↦ K_m (u - p.1) * N_M M p.1 p.2)
      ((volume.restrict (Ioc 0 u)).prod P) :=
    (((hK_m_glob.comp_sub_left u).restrict.comp_fst P).bdd_mul (hNM_meas M).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_of_nonneg (hNM_bd M p.1 p.2).1]
        exact (hNM_bd M p.1 p.2).2)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hM_bound (M : ℕ) : ∫ ω, N_M M T ω ∂P ≤ 2 * Real.exp (θ * T) * G₀ := by
    let φ (s : ℝ) := ∫ ω, N_M M s ω ∂P
    have hφ_bd (s : ℝ) : φ s ∈ Icc 0 ((M : ℝ) + 1) := ⟨integral_nonneg fun ω ↦ (hNM_bd M s ω).1,
      (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ (hNM_bd M s ω).1) (integrable_const _)
        (ae_of_all _ fun ω ↦ (hNM_bd M s ω).2)).trans_eq (by simp)⟩
    have hφ_int (t : Icc (0 : ℝ) T) : φ t.1 ≤ G₀ + ∫ s in Ioc 0 t.1, K_m (t.1 - s) * φ s := by
      have hNM_ae : (fun ω ↦ N_M M t.1 ω) =ᵐ[P] fun ω ↦ N ω (rescaleI T hT (min t (τ M ω)).1) :=
        hH.ae_N_counting.mono fun ω hω ↦ by
          dsimp only [N_M]; rw [indicator_of_mem hω, max_eq_left t.2.1, min_eq_left t.2.2]; rfl
      have hZ_stop := stopped_Z_integral_zero hT hH M t
      have hΛ_int : Integrable (fun ω ↦ Λ ω (rescaleI T hT (min t (τ M ω)).1)) P :=
        ((hNM_int M t.1).sub hZ_stop.2).congr (hNM_ae.mono fun ω h ↦ by
          change N_M M t.1 ω - (N ω _ - Λ ω _) = _; dsimp only at h; rw [h]; ring)
      have h_eq : φ t.1 = ∫ ω, Λ ω (rescaleI T hT (min t (τ M ω)).1) ∂P := sub_eq_zero.mp <| by
        rw [← integral_sub (hNM_int M t.1) hΛ_int, integral_congr_ae
          (hNM_ae.mono fun ω h ↦ congrArg (· - Λ ω _) h), hZ_stop.1]
      have h_pw : ∀ᵐ ω ∂P, Λ ω (rescaleI T hT (min t (τ M ω)).1) ≤
          G₀ + ∫ s in Ioc 0 t.1, K_m (t.1 - s) * N_M M s ω :=
        hH.ae_N_counting.and hH.ae_volterra |>.mono fun ω ⟨hNω, hΛω⟩ ↦ by
          let a := (min t (τ M ω)).1; have ha0 : 0 ≤ a := (min t (τ M ω)).2.1
          have hat : a ≤ t.1 := min_le_left _ _; have haT : a ≤ T := hat.trans t.2.2
          have hint_mul (ψ : ℝ → ℝ) (hψ : Measurable ψ) {c : ℝ} :
              IntegrableOn (fun u ↦ K_m u * N ω (rescaleI T hT (ψ u))) (Ioc 0 c) :=
            (hK_m_glob.integrableOn.bdd_mul (measurable_eval_prod.comp (measurable_const.prodMk
              ((continuous_rescaleI T hT).measurable.comp hψ))).aestronglyMeasurable
              (ae_of_all _ fun _ ↦ by
                rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hNω.nonneg _)]
                exact hNω.mono (unitInterval.le_one' (t := rescaleI T hT _)))).congr
              (ae_of_all _ fun _ ↦ mul_comm _ _)
          have hsub {c : ℝ} (hc : 0 ≤ c) (g : ℝ → ℝ) :
              (∫ s in Ioc 0 c, K_m (c - s) * g s) = ∫ u in Ioc 0 c, K_m u * g (c - u) := by
            simp_rw [← intervalIntegral.integral_of_le hc]
            simpa [sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
              (fun u ↦ K_m u * g (c - u)) c (a := 0) (b := c)
          have hR_eq : (∫ s in Ioc 0 t.1, K_m (t.1 - s) * N_M M s ω) =
              ∫ s in Ioc 0 t.1, K_m (t.1 - s) * N ω (rescaleI T hT (min s a)) :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (K_m (t.1 - s) * ·) <| by
              dsimp only [N_M, a]
              rw [indicator_of_mem hNω, max_eq_left hs.1.le, min_eq_left (hs.2.trans t.2.2)]
              exact congrArg (fun r ↦ N ω (rescaleI T hT r))
                (by change min s (τ M ω).1 = min s (min t.1 _); rw [← min_assoc, min_eq_left hs.2])
          rw [(hΛω _).trans (volterraVal_congr_ae hT hg₀_m_ae hK_m_ae _ _)]
          dsimp only [volterraVal]; rw [rescaleI_mul_eq hT ha0 haT,
            intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le ha0,
            hsub ha0 (fun s ↦ N ω (rescaleI T hT s)), hR_eq,
            hsub t.2.1 (fun s ↦ N ω (rescaleI T hT (min s a)))]
          have hm : Measurable (fun u ↦ min (t.1 - u) a) :=
            (measurable_const.sub measurable_id).min measurable_const
          refine add_le_add (setIntegral_mono_set hg₀_m_glob.integrableOn (ae_of_all _ hg₀_m_nn)
            (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right haT h)) <|
            (setIntegral_mono_on (hint_mul (fun u ↦ a - u) (measurable_const.sub measurable_id))
              (hint_mul _ hm) measurableSet_Ioc fun u hu ↦ mul_le_mul_of_nonneg_left
                (hNω.mono (monotone_rescaleI T hT (le_min (by linarith) (by linarith [hu.1]))))
                (hK_m_nn u)).trans (setIntegral_mono_set (hint_mul _ hm)
              (ae_of_all _ fun _ ↦ mul_nonneg (hK_m_nn _) (hNω.nonneg _))
              (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right hat h))
      refine h_eq.le.trans <| (integral_mono_ae hΛ_int
        ((integrable_const G₀).add (hF_int M t.1).integral_prod_right) h_pw).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add (integrable_const G₀) (hF_int M t.1).integral_prod_right, integral_const,
        smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        ← integral_prod_symm _ (hF_int M t.1), integral_prod _ (hF_int M t.1)]
      exact congrArg (G₀ + ·) (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only; exact integral_const_mul _ _)
    let S := sSup ((fun s ↦ Real.exp (-θ * s) * φ s) '' Icc 0 T)
    have hbdd : BddAbove ((fun s ↦ Real.exp (-θ * s) * φ s) '' Icc 0 T) := ⟨(M : ℝ) + 1, by
      rintro _ ⟨s, hs, rfl⟩; exact (mul_le_of_le_one_left (hφ_bd s).1
        (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans (hφ_bd s).2⟩
    have hS_nn : 0 ≤ S := (mul_nonneg (Real.exp_pos _).le (hφ_bd 0).1).trans
      (le_csSup hbdd ⟨0, left_mem_Icc.mpr hT.le, rfl⟩)
    have hS_le : S ≤ G₀ + 1 / 2 * S := by
      refine csSup_le ⟨_, 0, left_mem_Icc.mpr hT.le, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
      have h_int_bd : Real.exp (-θ * t) * ∫ s in Ioc 0 t, K_m (t - s) * φ s ≤
          (∫ s in Ioc 0 t, Real.exp (-θ * (t - s)) * K_m (t - s)) * S := by
        rw [← integral_const_mul, ← integral_mul_const]
        refine setIntegral_mono_on ((((hF_int M t).integral_prod_left).congr
          (ae_of_all _ fun _ ↦ by dsimp only; exact integral_const_mul _ _)).const_mul _)
          ((integrableOn_exp_mul_of_nonneg hθ0 hK_m_meas hK_m_nn
            (measurable_const.sub measurable_id) (fun _ hs ↦ sub_nonneg.mpr hs.2)
            (hK_m_glob.comp_sub_left t).integrableOn).mul_const S) measurableSet_Ioc fun s hs ↦ ?_
        rw [show Real.exp (-θ * t) * (K_m (t - s) * φ s) =
            (Real.exp (-θ * (t - s)) * K_m (t - s)) * (Real.exp (-θ * s) * φ s) from by
          rw [show Real.exp (-θ * t) = Real.exp (-θ * (t - s)) * Real.exp (-θ * s) from by
            rw [← Real.exp_add]; congr 1; ring]; ring]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, ⟨hs.1.le, hs.2.trans ht.2⟩, rfl⟩)
          (mul_nonneg (Real.exp_pos _).le (hK_m_nn _))
      have h_sub_half : ∫ s in Ioc 0 t, Real.exp (-θ * (t - s)) * K_m (t - s) ≤ 1 / 2 := by
        rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_comp_sub_left
          (fun u ↦ Real.exp (-θ * u) * K_m u) t (a := 0) (b := t), sub_self, sub_zero,
          intervalIntegral.integral_of_le ht.1]
        exact (setIntegral_mono_set (integrableOn_exp_mul_of_nonneg hθ0 hK_m_meas hK_m_nn
            measurable_id (fun _ hu ↦ hu.1.le) hK_m_glob.integrableOn)
          (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (hK_m_nn u))
          (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right ht.2 h)).trans hθ_half
      exact (mul_le_mul_of_nonneg_left (hφ_int ⟨t, ht⟩) (Real.exp_pos _).le).trans <| by
        rw [mul_add]; exact (add_le_add (mul_le_of_le_one_left hG₀
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))) h_int_bd).trans
          (add_le_add_right (mul_le_mul_of_nonneg_right h_sub_half hS_nn) G₀)
    have hφ_T := (le_csSup hbdd ⟨T, right_mem_Icc.mpr hT.le, rfl⟩).trans (by linarith : S ≤ 2 * G₀)
    have hmul := mul_le_mul_of_nonneg_left hφ_T (Real.exp_pos (θ * T)).le
    rw [← mul_assoc, ← Real.exp_add, show θ * T + -θ * T = 0 by ring, Real.exp_zero, one_mul]
      at hmul
    linarith
  have hfM_tend : ∀ᵐ ω ∂P, Tendsto (fun M ↦ N_M M T ω) atTop (𝓝 (N ω 1)) :=
    hH.ae_N_counting.mono fun ω hω ↦ tendsto_atTop_of_eventually_const (i₀ := ⌊N ω 1⌋₊) fun M hM ↦
      by dsimp only [N_M, τ]; rw [indicator_of_mem hω, max_eq_left hT.le, min_eq_left le_rfl,
        jumpStopTime_of_not hT fun h ↦ (not_lt.mpr hM) h.2, min_self, rescaleI_of_le hT le_rfl]
  have hlim_enorm :
      ∫⁻ ω, ENNReal.ofReal (N ω 1) ∂P ≤ ENNReal.ofReal (2 * Real.exp (θ * T) * G₀) := by
    rw [lintegral_congr_ae (hfM_tend.mono fun _ h ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq.symm)]
    refine (lintegral_liminf_le' fun M ↦ (ENNReal.measurable_ofReal.comp
      ((hNM_meas M).comp (measurable_const.prodMk measurable_id))).aemeasurable).trans
      (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_)
    obtain ⟨M, hM⟩ := hb.exists
    exact hM.trans ((ofReal_integral_eq_lintegral_ofReal (hNM_int M T)
      (ae_of_all _ fun ω ↦ (hNM_bd M T ω).1)).symm.le.trans (ENNReal.ofReal_le_ofReal (hM_bound M)))
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((SkorokhodD01.measurable_eval 1).comp hH.measurable_N).aestronglyMeasurable
    (hH.ae_N_counting.mono fun ω hω ↦ hω.nonneg 1)).mp
    (lt_of_le_of_lt hlim_enorm ENNReal.ofReal_lt_top).ne
private noncomputable def countingMeasOn {Ω : Type*} (T : ℝ) (N : Ω → SkorokhodD01) :
    Ω → Measure ℝ :=
  {f : SkorokhodD01 | IsCountingPathOnIcc f}.indicator (countingMeasureOfPath T) ∘ N
private noncomputable def extendedCount {Ω : Type*} (T : ℝ) (hT : 0 < T) (N : Ω → SkorokhodD01)
    (t : ℝ) (ω : Ω) : ℝ := (Ioi (0 : ℝ)).indicator (fun s ↦ N ω (rescaleI T hT s)) t
private noncomputable def hawkesLam {Ω : Type*} (T : ℝ) (g₀_m K_m : ℝ → ℝ)
    (N : Ω → SkorokhodD01) (t : ℝ) (ω : Ω) : ℝ :=
  (Ioc 0 T).indicator (fun s ↦ g₀_m s + ∫ r in Ioo 0 s, K_m (s - r) ∂(countingMeasOn T N ω)) t
private lemma hawkesProcessOnIcc_isStochasticIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T) {g₀ K g₀_m K_m : ℝ → ℝ}
    (hg₀_m_nn : ∀ s, 0 ≤ g₀_m s) (hg₀_m_glob : Integrable g₀_m volume)
    (hg₀_m_ae : g₀_m =ᵐ[volume.restrict (Icc 0 T)] g₀)
    (hK_m_meas : Measurable K_m) (hK_m_nn : ∀ s, 0 ≤ K_m s) (hK_m_glob : Integrable K_m volume)
    (hK_m_ae : K_m =ᵐ[volume.restrict (Icc 0 T)] K)
    {Λ N : Ω → SkorokhodD01} (hH : IsHawkesProcessOnIcc P T hT g₀ K Λ N) :
    IsOrderlyCountingMeasure (countingMeasOn T N) P ∧
      (∀ s ≥ 0, Measurable[(naturalFiltrationOfD01 T hT N
        hH.measurable_N).ambientNullAugmentation P s] (fun ω ↦ countingMeasOn T N ω (Ioc 0 s))) ∧
      (∀ t ≥ 0, ∀ᵐ ω ∂P, extendedCount T hT N t ω = (countingMeasOn T N ω).real (Ioc 0 t)) ∧
      IsStochasticIntensity ((naturalFiltrationOfD01 T hT N
        hH.measurable_N).ambientNullAugmentation P)
        P (extendedCount T hT N) (hawkesLam T g₀_m K_m N) := by
  classical
  let ℱ₀ := naturalFiltrationOfD01 T hT N hH.measurable_N
  let ℱ := ℱ₀.ambientNullAugmentation P; let ℱ₀_Icc := iccFiltration T ℱ₀
  let lam := hawkesLam T g₀_m K_m N; let C := compensatedCount (extendedCount T hT N) lam
  let Z : Icc (0 : ℝ) T → Ω → ℝ := fun r ω ↦ N ω (rescaleI T hT r.1) - Λ ω (rescaleI T hT r.1)
  have hZ : Martingale Z ℱ₀_Icc P := hH.martingale_compensated
  have hM_mem {ω} (hω : IsCountingPathOnIcc (N ω)) :
      countingMeasOn T N ω = countingMeasureOfPath T (N ω) := Set.indicator_of_mem hω _
  have hM_nmem {ω} (hω : ¬ IsCountingPathOnIcc (N ω)) : countingMeasOn T N ω = 0 :=
    Set.indicator_of_notMem hω _
  have hint_zero {r : ℝ} (hr : r ≤ 0) : integratedIntensity lam r = 0 :=
    funext fun ω ↦ integratedIntensity_eq_zero_of_nonpos _ hr ω
  have hord : IsOrderlyCountingMeasure (countingMeasOn T N) P :=
    isOrderlyCountingMeasure_iff.mpr <| hH.ae_N_counting.and (isOrderlyCountingMeasure_iff.mp
      (isOrderlyCountingMeasure_countingMeasureOfPath hT hH.ae_N_counting)) |>.mono fun ω ⟨hω, h0⟩ ↦
        by rwa [hM_mem hω]
  have hM_adap (s : ℝ) (hs : 0 ≤ s) : Measurable[ℱ s] (fun ω ↦ countingMeasOn T N ω (Ioc 0 s)) :=
    measurable_ambientNullAugmentation_of_ae_eq (g := fun ω ↦ (⌊N ω (rescaleI T hT s)⌋₊ : ℝ≥0∞))
      ((Measure.measurable_coe (s := Ioc 0 s) measurableSet_Ioc).comp
        ((measurable_countingMeasureOfPath_on_counting T hT).comp hH.measurable_N))
      (measurable_from_top.comp (Nat.measurable_floor.comp
        (measurable_eval_rescaleI_naturalFiltrationOfD01 T hT N hH.measurable_N hs le_rfl)))
      (hH.ae_N_counting.mono fun ω hω ↦ by
        dsimp only; rw [hM_mem hω, countingMeasureOfPath_Ioc_eq_floor_rescaleI hT hω hs])
  have hH_ae (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ ω ∂P, extendedCount T hT N t ω = (countingMeasOn T N ω).real (Ioc 0 t) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact ae_of_all _ fun _ ↦ by simp [extendedCount]
    · exact hH.ae_N_counting.mono fun ω hω ↦ by
        rw [extendedCount, indicator_of_mem ht_pos, hM_mem hω,
          countingMeasureOfPath_real_Ioc_eq_rescaleI hT hω ht]
  have hint_eq {t : ℝ} (ht : 0 < t) {ω : Ω} (hNω : IsCountingPathOnIcc (N ω)) :
      integratedIntensity lam t ω = volterraVal T hT g₀_m K_m (N ω) (rescaleI T hT (min t T)) := by
    rw [integratedIntensity_apply]; simp_rw [lam, hawkesLam]
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self, hM_mem hNω,
      ← intervalIntegral.integral_of_le (le_min ht.le hT.le),
      setIntegral_hawkes_intensity_Ioc_eq_volterra hg₀_m_glob.integrableOn hK_m_glob.integrableOn
        (countingMeasureOfPath T (N ω)) (le_min ht.le hT.le) (min_le_right _ _)]
    dsimp only [volterraVal]; rw [rescaleI_mul_eq hT (le_min ht.le hT.le) (min_le_right _ _)]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (le_min ht.le hT.le)] at hs
    rw [countingMeasureOfPath_real_Ioc_eq_rescaleI hT hNω hs.1]
  have hint_ae (t : ℝ) (ht : 0 < t) : integratedIntensity lam t =ᵐ[P]
      fun ω ↦ Λ ω (rescaleI T hT (min t T)) :=
    hH.ae_N_counting.and hH.ae_volterra |>.mono fun ω ⟨hNω, hΛω⟩ ↦ by
      rw [hint_eq ht hNω, ← volterraVal_congr_ae hT hg₀_m_ae hK_m_ae]; exact (hΛω _).symm
  have h_adap : Adapted ℱ (integratedIntensity lam) := fun t ↦ by
    by_cases ht : 0 < t
    · let t' : Icc (0 : ℝ) T := ⟨min t T, le_min ht.le hT.le, min_le_right _ _⟩
      refine measurable_ambientNullAugmentation_of_ae_eq ?_
        ((show Measurable[ℱ₀ t'.1] (fun ω ↦ Λ ω (rescaleI T hT t'.1)) from by
          rw [show (fun ω ↦ Λ ω (rescaleI T hT t'.1)) =
            (fun ω ↦ N ω (rescaleI T hT t'.1)) - Z t' from by ext ω; simp [Z]]
          exact (measurable_eval_rescaleI_naturalFiltrationOfD01 T hT N hH.measurable_N
            t'.2.1 le_rfl).sub (hZ.stronglyAdapted t').measurable).mono
          (ℱ₀.mono (min_le_left t T)) le_rfl) (hint_ae t ht)
      rw [show integratedIntensity lam t = fun ω ↦ if IsCountingPathOnIcc (N ω) then
          volterraMap T hT g₀_m K_m hg₀_m_glob.integrableOn hK_m_glob.integrableOn (N ω)
            (rescaleI T hT (min t T)) else ∫ s in Ioc 0 (min t T), g₀_m s from funext fun ω ↦ by
        by_cases hω : IsCountingPathOnIcc (N ω)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, hint_eq ht hω, volterraMap_apply]; rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, integratedIntensity_apply]
          simp_rw [lam, hawkesLam]
          rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self]; simp [hM_nmem hω]]
      exact Measurable.ite (measurableSet_isCountingPathOnIcc.preimage hH.measurable_N)
        ((SkorokhodD01.measurable_eval _).comp ((measurable_volterraMap T hT g₀_m K_m
          hg₀_m_glob.integrableOn hK_m_glob.integrableOn).comp hH.measurable_N)) measurable_const
    · rw [hint_zero (not_lt.mp ht)]; exact measurable_const
  have hN1_int := integrable_N_one_of_isHawkesProcessOnIcc hT
    hg₀_m_nn hg₀_m_glob hg₀_m_ae hK_m_meas hK_m_nn hK_m_glob hK_m_ae hH
  have hC0 {r : ℝ} (hr : r ≤ 0) : C r = 0 := funext fun ω ↦ by
    dsimp only [C]; rw [compensatedCount_apply, extendedCount, indicator_of_notMem (not_lt.mpr hr),
      integratedIntensity_eq_zero_of_nonpos _ hr ω, sub_zero]; rfl
  have hCp {r : ℝ} (hr : 0 < r) : C r =ᵐ[P] Z ⟨min r T, le_min hr.le hT.le, min_le_right _ _⟩ :=
    (hint_ae r hr).mono fun ω hω ↦ by
      dsimp only [C, Z]; rw [compensatedCount_apply, extendedCount, indicator_of_mem hr, hω]
      rcases le_or_gt r T with h | h; · rw [min_eq_left h]
      · rw [min_eq_right h.le, rescaleI_of_le hT le_rfl, rescaleI_of_le hT h.le]
  refine ⟨hord, hM_adap, hH_ae, fun _ _ _ ↦ indicator_nonneg
      (fun _ _ ↦ add_nonneg (hg₀_m_nn _) (integral_nonneg fun _ ↦ hK_m_nn _)) _,
    fun t _ ω ↦ IntegrableOn.indicator (by
      by_cases hω : IsCountingPathOnIcc (N ω)
      · rw [hM_mem hω]; exact hg₀_m_glob.integrableOn.add
          (integrableOn_Ioo_countingMeasureOfPath T hK_m_glob (N ω) t)
      · simp_rw [hM_nmem hω, Measure.restrict_zero, integral_zero_measure, add_zero]
        exact hg₀_m_glob.integrableOn) measurableSet_Ioc, h_adap, fun t ↦ ?_,
    ⟨fun t ↦ Measurable.stronglyMeasurable (Measurable.sub ?_ (h_adap t)), fun s t hst ↦ ?_⟩⟩
  · by_cases ht : 0 < t
    · let t' : Icc (0 : ℝ) T := ⟨min t T, le_min ht.le hT.le, min_le_right _ _⟩
      exact (((hN1_int.mono ((SkorokhodD01.measurable_eval _).comp
          hH.measurable_N).aestronglyMeasurable (hH.ae_N_counting.mono fun ω hω ↦ by
        simp only [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (hω.nonneg _)]
        exact hω.mono (unitInterval.le_one' (t := rescaleI T hT t'.1)))).sub
        (hZ.integrable t')).congr
        (ae_of_all _ fun _ ↦ sub_sub_cancel _ _)).congr (hint_ae t ht).symm
    · rw [hint_zero (not_lt.mp ht)]; exact integrable_zero _ _ _
  · rcases le_or_gt t 0 with ht | ht
    · rw [show extendedCount T hT N t = fun _ ↦ 0 from funext fun _ ↦
        indicator_of_notMem (not_lt.mpr ht) _]; exact measurable_const
    · rw [show extendedCount T hT N t = fun ω ↦ N ω (rescaleI T hT t) from funext fun _ ↦
        indicator_of_mem ht _]
      exact (measurable_eval_rescaleI_naturalFiltrationOfD01 T hT N hH.measurable_N
        ht.le le_rfl).mono (ℱ₀.le_ambientNullAugmentation P t) le_rfl
  · change P[C t | ℱ s] =ᵐ[P] C s
    rcases le_or_gt t 0 with ht0 | ht0; · rw [hC0 ht0, hC0 (hst.trans ht0), condExp_zero]
    let t' : Icc (0 : ℝ) T := ⟨min t T, le_min ht0.le hT.le, min_le_right _ _⟩
    let t0 : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
    let tT : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT.le⟩
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hC0 hs0]
      have hZ0 : Z t0 =ᵐ[P] 0 := hH.ae_N_counting.and hH.ae_Lambda_props |>.mono fun ω ⟨hN, hΛ⟩ ↦ by
        simp [Z, t0, rescaleI_of_nonpos hT le_rfl, hN.map_zero, hΛ.2.2.2]
      calc P[C t | ℱ s] =ᵐ[P] P[P[C t | ℱ 0] | ℱ s] :=
            (condExp_condExp_of_le (ℱ.mono hs0) (ℱ.le 0)).symm
        _ =ᵐ[P] P[P[Z t' | ℱ₀ 0] | ℱ s] := condExp_congr_ae ((condExp_congr_ae (hCp ht0)).trans
            (condExp_ambientNullAugmentation ℱ₀ P 0 (hZ.integrable t')))
        _ =ᵐ[P] P[Z t0 | ℱ s] := condExp_congr_ae
            (by rw [show ℱ₀ 0 = ℱ₀_Icc t0 from rfl]; exact hZ.condExp_ae_eq t'.2.1)
        _ =ᵐ[P] P[0 | ℱ s] := condExp_congr_ae hZ0
        _ = 0 := condExp_zero
    · rcases le_or_gt s T with hsT | hTs
      · let s' : Icc (0 : ℝ) T := ⟨min s T, le_min hs0.le hT.le, min_le_right _ _⟩
        calc P[C t | ℱ s] =ᵐ[P] P[Z t' | ℱ₀ s] := (condExp_congr_ae (hCp ht0)).trans
              (condExp_ambientNullAugmentation ℱ₀ P s (hZ.integrable t'))
          _ =ᵐ[P] Z s' := by
              rw [show ℱ₀ s = ℱ₀_Icc s' from by change ℱ₀ s = ℱ₀ (min s T); rw [min_eq_left hsT]]
              exact hZ.condExp_ae_eq (min_le_min_right T hst)
          _ =ᵐ[P] C s := (hCp hs0).symm
      · have ht' : (⟨min t T, le_min ht0.le hT.le, min_le_right _ _⟩ : Icc (0 : ℝ) T) = tT :=
          Subtype.ext (min_eq_right (hTs.le.trans hst))
        have hs' : (⟨min s T, le_min hs0.le hT.le, min_le_right _ _⟩ : Icc (0 : ℝ) T) = tT :=
          Subtype.ext (min_eq_right hTs.le)
        calc P[C t | ℱ s] =ᵐ[P] P[Z tT | ℱ s] := condExp_congr_ae (by simpa [ht'] using hCp ht0)
          _ = Z tT := condExp_of_stronglyMeasurable (ℱ.le s) ((hZ.stronglyAdapted tT).mono
              ((ℱ₀.mono hTs.le).trans (ℱ₀.le_ambientNullAugmentation P s))) (hZ.integrable tT)
          _ =ᵐ[P] C s := by simpa [hs'] using (hCp hs0).symm
private lemma hawkesLam_eq_hist_on_const_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T) {g₀_m K_m : ℝ → ℝ}
    (hg₀_m_nn : ∀ s, 0 ≤ g₀_m s) (hK_m_nn : ∀ s, 0 ≤ K_m s)
    {N : Ω → SkorokhodD01} (hN_count : ∀ᵐ ω ∂P, IsCountingPathOnIcc (N ω)) :
    let Λ_hist : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ := fun n t v ↦
      if 0 < t ∧ t ≤ T then hawkesHistoryIntensity g₀_m K_m n t v else 0
    ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b →
      (countingMeasOn T N ω).real (Ioc 0 a) = n → (countingMeasOn T N ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, hawkesLam T g₀_m K_m N u ω =
      ∫ u in Ioc a b, Λ_hist n u (fun j ↦ countingJumpTime (countingMeasOn T N ω) j) := by
  intro Λ_hist n; filter_upwards [hN_count] with ω hω a b ha0 hab _ hMb
  have hM_eq : countingMeasOn T N ω = countingMeasureOfPath T (N ω) := Set.indicator_of_mem hω _
  rw [hM_eq] at hMb ⊢; refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  by_cases huT : 0 < u ∧ u ≤ T
  · rw [hawkesLam, indicator_of_mem (show u ∈ Ioc 0 T from huT), hM_eq,
      show Λ_hist n u _ = hawkesHistoryIntensity g₀_m K_m n u _ from
        ite_eq_left_iff.mpr fun h ↦ absurd huT h,
      hawkesHistoryIntensity_def, max_eq_left (hg₀_m_nn u), setIntegral_Ioo_countingMeasureOfPath]
    congr 1
    have hn_le : n ≤ ⌊N ω 1⌋₊ := by
      exact_mod_cast (by
        rw [← hMb, countingMeasureOfPath_real_Ioc_eq_rescaleI hT hω (ha0.trans hab),
          hω.floor_cast 1]; exact hω.mono (rescaleI T hT b).2.2 : (n : ℝ) ≤ (⌊N ω 1⌋₊ : ℝ))
    rw [(Finset.sum_subset (Finset.range_mono hn_le) fun k hk hk_not ↦ by
      by_cases hmem : (pathJumpTime01 (N ω) k : ℝ) * T ∈ Ioo 0 u
      · have hle_b : pathJumpTime01 (N ω) k ≤ rescaleI T hT b := by
          rw [← Subtype.coe_le_coe, ← mul_le_mul_iff_left₀ hT,
            rescaleI_mul_eq_min hT (ha0.trans hab)]; exact hmem.2.le.trans (le_min hu.2 huT.2)
        have hge := (pathJumpTime01_le_iff hω (Finset.mem_range.mp hk) _).mp hle_b
        rw [← countingMeasureOfPath_real_Ioc_eq_rescaleI hT hω (ha0.trans hab), hMb] at hge
        exact absurd (by exact_mod_cast hge : k + 1 ≤ n)
          (by have := not_lt.mp (by simpa [Finset.mem_range] using hk_not); omega)
      · exact indicator_of_notMem hmem _).symm, Fin.sum_univ_eq_sum_range (fun k ↦
      if 0 < (countingJumpTime (countingMeasureOfPath T (N ω)) k).toReal ∧
          (countingJumpTime (countingMeasureOfPath T (N ω)) k).toReal < u then
        max (K_m (u - (countingJumpTime (countingMeasureOfPath T (N ω)) k).toReal)) 0 else 0)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < ⌊N ω 1⌋₊ := (Finset.mem_range.mp hk).trans_le hn_le
    rw [countingJumpTime_countingMeasureOfPath hT hω k, ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h,
      ENNReal.toReal_ofReal (mul_nonneg (pathJumpTime01 (N ω) k).2.1 hT.le),
      max_eq_left (hK_m_nn _), indicator_apply]; rfl
  · rw [hawkesLam, indicator_of_notMem (show u ∉ Ioc 0 T from huT)]; simp [Λ_hist, huT]
private lemma map_eval_eq_map_restrict_countingMeasOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 < T) {N : Ω → SkorokhodD01} (hN_meas : Measurable N)
    (hN_count : ∀ᵐ ω ∂P, IsCountingPathOnIcc (N ω)) {k : ℕ} (u : Fin k → I) :
    (P.map N).map (fun f : SkorokhodD01 ↦ fun i ↦ f (u i)) =
      (P.map (fun ω ↦ (countingMeasOn T N ω).restrict (Ioi 0))).map
        (fun μ : Measure ℝ ↦ fun i ↦ μ.real (Ioc 0 ((u i : ℝ) * T))) := by
  let ev : Measure ℝ → Fin k → ℝ := fun μ i ↦ μ.real (Ioc 0 ((u i : ℝ) * T))
  have hev : Measurable ev :=
    measurable_pi_iff.mpr fun _ ↦ (Measure.measurable_coe measurableSet_Ioc).ennreal_toReal
  rw [Measure.map_map (measurable_pi_iff.mpr fun i ↦ SkorokhodD01.measurable_eval (u i)) hN_meas,
    Measure.map_map hev (Measure.measurable_of_measurable_coe _ fun t ht ↦ by
      simp_rw [Measure.restrict_apply ht]
      exact (Measure.measurable_coe (ht.inter measurableSet_Ioi)).comp
        ((measurable_countingMeasureOfPath_on_counting T hT).comp hN_meas))]
  exact Measure.map_congr (hN_count.mono fun ω hω ↦ funext fun i ↦ by
    simp only [Function.comp_apply, ev]
    rw [show countingMeasOn T N ω = countingMeasureOfPath T (N ω) from Set.indicator_of_mem hω _,
      countingMeasureOfPath_restrict_Ioi hT hω,
      countingMeasureOfPath_real_Ioc_eq_rescaleI hT hω (mul_nonneg (u i).2.1 hT.le),
      rescaleI_mul_self hT (u i)])

/-- **Finite-horizon uniqueness in law on `[0, T]`** (Theorem 3.1 proof using
Lemma 1 of Hawkes and Oakes (1974), `main.tex` §3 & §5 Lemma 5.8):
for `0 < T` and `g₀, K ∈ L¹([0, T], ℝ₊)`, any two finite-horizon Hawkes processes `(Λ₁, N₁)`
and `(Λ₂, N₂)` satisfying `IsHawkesProcessOnIcc` have the same joint law on
`SkorokhodD01 × SkorokhodD01`. -/
theorem hawkesProcessOnIcc_uniqueness_in_law
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {Λ₁ N₁ : Ω₁ → SkorokhodD01} {Λ₂ N₂ : Ω₂ → SkorokhodD01}
    (hH₁ : IsHawkesProcessOnIcc P₁ T hT g₀ K Λ₁ N₁)
    (hH₂ : IsHawkesProcessOnIcc P₂ T hT g₀ K Λ₂ N₂) :
    P₁.map (fun ω ↦ (Λ₁ ω, N₁ ω)) = P₂.map (fun ω ↦ (Λ₂ ω, N₂ ω)) := by
  obtain ⟨g₀_m, hg₀_m_meas, hg₀_m_nn, _, hg₀_m_glob, hg₀_m_ae⟩ :=
    exists_measurable_nonneg_ae_eq hg₀_nn hg₀_int
  obtain ⟨K_m, hK_m_meas, hK_m_nn, _, hK_m_glob, hK_m_ae⟩ :=
    exists_measurable_nonneg_ae_eq hK_nn hK_int
  obtain ⟨hord₁, hM₁_adap, hH₁_ae, hint₁⟩ := hawkesProcessOnIcc_isStochasticIntensity hT
    hg₀_m_nn hg₀_m_glob hg₀_m_ae hK_m_meas hK_m_nn hK_m_glob hK_m_ae hH₁
  obtain ⟨hord₂, hM₂_adap, hH₂_ae, hint₂⟩ := hawkesProcessOnIcc_isStochasticIntensity hT
    hg₀_m_nn hg₀_m_glob hg₀_m_ae hK_m_meas hK_m_nn hK_m_glob hK_m_ae hH₂
  let Λ_hist (n : ℕ) (t : ℝ) (v : Fin n → ℝ≥0∞) : ℝ :=
    if 0 < t ∧ t ≤ T then hawkesHistoryIntensity g₀_m K_m n t v else 0
  have hΛ_meas (n : ℕ) : Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ_hist n p.1 p.2) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
      (((hg₀_m_meas.comp measurable_fst).max measurable_const).add
        (Finset.measurable_sum _ fun j _ ↦ by
          have hj : Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ (p.2 j).toReal) :=
            ((measurable_pi_apply j).comp measurable_snd).ennreal_toReal
          exact Measurable.ite ((measurableSet_lt measurable_const hj).inter
            (measurableSet_lt hj measurable_fst))
            ((hK_m_meas.comp (measurable_fst.sub hj)).max measurable_const) measurable_const))
      measurable_const
  have hΛ_nn (n : ℕ) (t : ℝ) (v : Fin n → ℝ≥0∞) (_ : 0 ≤ t) : 0 ≤ Λ_hist n t v := by
    dsimp only [Λ_hist]; split_ifs
    · rw [hawkesHistoryIntensity_def]
      exact add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    · exact le_rfl
  have hΛ_loc (n : ℕ) (v : Fin n → ℝ≥0∞) (S : ℝ) (_ : 0 ≤ S) :
      IntegrableOn (fun u ↦ Λ_hist n u v) (Ioc 0 S) := by
    rw [show (fun u ↦ Λ_hist n u v) = (Ioc 0 T).indicator (fun u ↦ g₀_m u + ∑ j : Fin n,
        if 0 < (v j).toReal ∧ (v j).toReal < u then max (K_m (u - (v j).toReal)) 0 else 0) from
      funext fun u ↦ by simp only [Λ_hist, hawkesHistoryIntensity_def, indicator, mem_Ioc,
        max_eq_left (hg₀_m_nn u)]]
    refine IntegrableOn.indicator (hg₀_m_glob.integrableOn.add
      (integrable_finsetSum (μ := volume.restrict (Ioc 0 S)) _ fun j _ ↦ ?_)) measurableSet_Ioc
    by_cases hj : 0 < (v j).toReal
    · exact (((hK_m_glob.comp_sub_right (v j).toReal).indicator
        (measurableSet_Ioi (a := (v j).toReal))).integrableOn).congr_fun_ae (ae_of_all _ fun u ↦
          by by_cases hlt : (v j).toReal < u <;> simp [hj, hlt, max_eq_left (hK_m_nn _)])
    · simp [hj]
  have hmap_M := ProbabilityTheory.map_restrict_Ioi_eq_of_history_intensity hord₁ hord₂ hM₁_adap
    hM₂_adap hH₁_ae hH₂_ae hint₁ hint₂ hΛ_meas hΛ_nn hΛ_loc
    (hawkesLam_eq_hist_on_const_interval hT hg₀_m_nn hK_m_nn hH₁.ae_N_counting)
    (hawkesLam_eq_hist_on_const_interval hT hg₀_m_nn hK_m_nn hH₂.ae_N_counting)
  have hmap_N : P₁.map N₁ = P₂.map N₂ := by
    have : IsProbabilityMeasure (P₁.map N₁) :=
      (Measure.isProbabilityMeasure_map_iff hH₁.measurable_N.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P₂.map N₂) :=
      (Measure.isProbabilityMeasure_map_iff hH₂.measurable_N.aemeasurable).mpr inferInstance
    exact SkorokhodD01.measure_eq_of_map_eval fun _ u ↦ by
      rw [map_eval_eq_map_restrict_countingMeasOn hT hH₁.measurable_N hH₁.ae_N_counting u,
        map_eval_eq_map_restrict_countingMeasOn hT hH₂.measurable_N hH₂.ae_N_counting u, hmap_M]
  let Φ (f : SkorokhodD01) := (volterraMap T hT g₀ K hg₀_int hK_int f, f)
  have hΦ : Measurable Φ := (measurable_volterraMap T hT g₀ K hg₀_int hK_int).prodMk measurable_id
  have h1 : (fun ω ↦ (Λ₁ ω, N₁ ω)) =ᵐ[P₁] Φ ∘ N₁ := hH₁.ae_volterra.mono fun ω hω ↦
    Prod.ext (SkorokhodD01.ext fun u ↦ by dsimp only [Φ]; simp [hω u]) rfl
  have h2 : (fun ω ↦ (Λ₂ ω, N₂ ω)) =ᵐ[P₂] Φ ∘ N₂ := hH₂.ae_volterra.mono fun ω hω ↦
    Prod.ext (SkorokhodD01.ext fun u ↦ by dsimp only [Φ]; simp [hω u]) rfl
  rw [Measure.map_congr h1, Measure.map_congr h2, ← Measure.map_map hΦ hH₁.measurable_N,
    ← Measure.map_map hΦ hH₂.measurable_N, hmap_N]
end HawkesUniqueness
end Papers.arxiv_2511_13554
