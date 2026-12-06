module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Complexity.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Reward Scaling and Corner-Case Polynomial-Time Solvability (Section 3)

Defines exact positive integer denominator clearing (`rewardCommonDen`, `scaledRewardNat`) for
fixed rational reward vectors `r : ℕ → ℚ` on `{0, ..., k}`, and proves the polynomial-time
solvability corollary of Theorem `thr:corner` (`main.tex:299–313`) in
`Cslib.Complexity.P encSwampInstance`.

## Main definitions

* `Papers.arxiv_2506_12998.rewardCommonDen`: common positive integer denominator of
  `r(0), ..., r(k)`.
* `Papers.arxiv_2506_12998.scaledRewardNat`: exact integer reward `D · r(i)`.
* `Papers.arxiv_2506_12998.cornerDecider`: polynomial-time decider for `SWAMP(r)` in the
  single-node optimal corner regime (`r(i) / i ≤ r(1)`).

## Main results

* `Papers.arxiv_2506_12998.scaledRewardNat_cast`: `(scaledRewardNat k r i : ℚ) = D · r(i)`.
* `Papers.arxiv_2506_12998.swampDecision_mem_P_of_corner`: polynomial-time corollary of
  Theorem `thr:corner` — if `r(i) / i ≤ r(1)` for all `1 ≤ i ≤ k`, then
  `SwampDecision k r ∈ P encSwampInstance`.
-/

public section

namespace Papers.arxiv_2506_12998

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Exact integer denominator clearing for a fixed rational reward `r` -/

/-- Common positive integer denominator of `r(0), ..., r(k)`. -/
def rewardCommonDen (k : ℕ) (r : ℕ → ℚ) : ℕ :=
  (Finset.range (k + 1)).prod fun i ↦ (r i).den

theorem rewardCommonDen_pos (k : ℕ) (r : ℕ → ℚ) : 0 < rewardCommonDen k r := by
  unfold rewardCommonDen
  exact Finset.prod_pos fun i _ ↦ (r i).pos

/-- Nonnegative integer scaled reward `D · r(i)` where `D = rewardCommonDen k r`. -/
def scaledRewardNat (k : ℕ) (r : ℕ → ℚ) (i : ℕ) : ℕ :=
  ((rewardCommonDen k r : ℚ) * r i).num.toNat

theorem scaledRewardNat_cast {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    {i : ℕ} (hi : i ≤ k) :
    (scaledRewardNat k r i : ℚ) = (rewardCommonDen k r : ℚ) * r i := by
  unfold scaledRewardNat
  set D := rewardCommonDen k r
  have hdvd : (r i).den ∣ D := by
    unfold D rewardCommonDen
    exact Finset.dvd_prod_of_mem (fun j ↦ (r j).den) (Finset.mem_range.mpr (by omega))
  obtain ⟨q, hq⟩ := hdvd
  have hmul : (D : ℚ) * r i = ((q : ℤ) * (r i).num : ℤ) := by
    have hq' : (D : ℚ) = ((r i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
    rw [hq', mul_comm ((r i).den : ℚ), mul_assoc, mul_comm ((r i).den : ℚ), Rat.mul_den_eq_num]
    push_cast
    ring
  have hnn : 0 ≤ (r i).num := Rat.num_nonneg.mpr (hr.nonneg hi)
  have hprod_nn : 0 ≤ (q : ℤ) * (r i).num := mul_nonneg (Int.natCast_nonneg q) hnn
  rw [hmul, Rat.num_intCast]
  have hto : (((q : ℤ) * (r i).num).toNat : ℤ) = (q : ℤ) * (r i).num :=
    Int.toNat_of_nonneg hprod_nn
  exact_mod_cast hto

theorem scaledRewardNat_zero {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r) :
    scaledRewardNat k r 0 = 0 := by
  have h := scaledRewardNat_cast hr (Nat.zero_le k)
  rw [hr.zero, mul_zero] at h
  exact_mod_cast h

theorem scaledRewardNat_mono {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    scaledRewardNat k r a ≤ scaledRewardNat k r b := by
  have ha := scaledRewardNat_cast hr (hab.trans hb)
  have hb' := scaledRewardNat_cast hr hb
  have hD : (0 : ℚ) ≤ (rewardCommonDen k r : ℚ) := Nat.cast_nonneg _
  have hle : (scaledRewardNat k r a : ℚ) ≤ (scaledRewardNat k r b : ℚ) := by
    rw [ha, hb']
    exact mul_le_mul_of_nonneg_left (hr.mono a b hab hb) hD
  exact_mod_cast hle

theorem scaledRewardNat_convex {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    (hconv : IsConvexRewardQ k r) {i : ℕ} (hi1 : 1 ≤ i) (hik : i + 1 ≤ k) :
    scaledRewardNat k r i - scaledRewardNat k r (i - 1) ≤
      scaledRewardNat k r (i + 1) - scaledRewardNat k r i := by
  have h0 := scaledRewardNat_cast hr (by omega : i - 1 ≤ k)
  have h1 := scaledRewardNat_cast hr (by omega : i ≤ k)
  have h2 := scaledRewardNat_cast hr hik
  have hm01 := scaledRewardNat_mono hr (Nat.sub_le i 1) (by omega)
  have hm12 := scaledRewardNat_mono hr (Nat.le_succ i) hik
  have hD : (0 : ℚ) ≤ (rewardCommonDen k r : ℚ) := Nat.cast_nonneg _
  have hq := mul_le_mul_of_nonneg_left (hconv.step_le i hi1 hik) hD
  have hcast : ((scaledRewardNat k r i - scaledRewardNat k r (i - 1) : ℕ) : ℚ) ≤
      ((scaledRewardNat k r (i + 1) - scaledRewardNat k r i : ℕ) : ℚ) := by
    rw [Nat.cast_sub hm01, Nat.cast_sub hm12, h0, h1, h2]
    linarith
  exact_mod_cast hcast

/-! ### Corner-case polynomial-time decider (corollary of Theorem `thr:corner`) -/

/-- Polynomial-time decider for `SWAMP(r)` in the single-node optimal corner regime
(`r(i) / i ≤ r(1)` for all `1 ≤ i ≤ k`). -/
def cornerDecider (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : Bool :=
  let D := rewardCommonDen k r
  let r1 := scaledRewardNat k r 1
  decide (0 < inst.thresholdDen) &&
    inst.maxEdgeSizeCheck k &&
    inst.distinctVertices.any fun v ↦
      let scoreV :=
        ((inst.edges.filter fun e ↦ decide (v ∈ e.2)).map fun e ↦ e.1 * r1).sum
      decide (D * inst.thresholdNum ≤ inst.thresholdDen * scoreV)

/-- Rewriting a filtered mapped list sum as an indicator sum. -/
theorem list_sum_map_filter_eq {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun a ↦ if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih]

/-- Rewriting a mapped list sum over `ℕ` as a `Fin l.length` sum. -/
theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

theorem cornerDecider_eq_true_iff {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    (hcorner : ∀ i, 1 ≤ i → i ≤ k → r i / (i : ℚ) ≤ r 1) (inst : SwampInstance) :
    cornerDecider k r inst = true ↔ inst ∈ SwampDecision k r := by
  unfold cornerDecider
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    SwampInstance.maxEdgeSizeCheck_eq_true_iff, List.any_eq_true]
  simp only [decide_eq_true_eq, SwampInstance.mem_distinctVertices]
  have hDpos : (0 : ℚ) < (rewardCommonDen k r : ℚ) := Nat.cast_pos.mpr (rewardCommonDen_pos k r)
  have hsing : ∀ v ∈ inst.vertices, inst.MaxEdgeSizeLe k →
      (((inst.edges.filter fun e ↦ decide (v ∈ e.2)).map
          fun e ↦ e.1 * scaledRewardNat k r 1).sum : ℚ) =
        (rewardCommonDen k r : ℚ) *
          (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ {v}).card).sum := by
    intro v hv hmax
    rw [list_sum_map_filter_eq, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e he ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases hve : v ∈ e.2
    · have h1k : 1 ≤ k := by
        have hpos : 1 ≤ (e.2.toFinset.filter (· ∈ inst.vertices)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hve, hv⟩⟩
        exact hpos.trans (hmax.card_le e he)
      have hinter : e.2.toFinset ∩ {v} = {v} := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hve, h⟩⟩
      simp only [hve, decide_true, ↓reduceIte, hinter, Finset.card_singleton, Nat.cast_mul,
        scaledRewardNat_cast hr h1k]
      ring
    · have hinter : e.2.toFinset ∩ {v} = ∅ := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        intro hx hxv
        exact hve (hxv ▸ hx)
      simp only [hve, decide_false, Bool.false_eq_true, ↓reduceIte, hinter, Finset.card_empty,
        hr.zero, mul_zero, Nat.cast_zero]
  constructor
  · rintro ⟨⟨hden, hmax⟩, v, hv, hineq⟩
    rw [mem_swampDecision_iff]
    refine ⟨hden, hmax, {v}, Finset.singleton_nonempty v, fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]; exact hv, ?_⟩
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have hq : ((rewardCommonDen k r * inst.thresholdNum : ℕ) : ℚ) ≤
        ((inst.thresholdDen * ((inst.edges.filter fun e ↦ decide (v ∈ e.2)).map
          fun e ↦ e.1 * scaledRewardNat k r 1).sum : ℕ) : ℚ) := by exact_mod_cast hineq
    rw [Nat.cast_mul, Nat.cast_mul, hsing v hv hmax] at hq
    nlinarith
  · intro hmem
    rw [mem_swampDecision_iff_exists_density_ge hr] at hmem
    obtain ⟨hden, hmax, S, hSne, hdens⟩ := hmem
    have hne : Nonempty {v : ℕ // v ∈ inst.vertices} := ⟨hSne.choose⟩
    have hcornerR : ∀ i, 1 ≤ i → i ≤ k → (r i : ℝ) / (i : ℝ) ≤ (r 1 : ℝ) := by
      intro i hi1 hik
      exact_mod_cast hcorner i hi1 hik
    obtain ⟨o, ho⟩ := (inst.toHypergraph k r hr hmax).exists_singleton_isOptimal_of_corner
      (inst.hasMaxEdgeSize_toHypergraph k r hr hmax)
      (inst.hasUniformReward_toHypergraph k r hr hmax) hcornerR
    have hodens : (inst.thresholdNum : ℝ) / (inst.thresholdDen : ℝ) ≤
        (inst.toHypergraph k r hr hmax).density {o} :=
      hdens.trans (ho.le_density S hSne)
    have hden_pos : (0 : ℝ) < (inst.thresholdDen : ℝ) := Nat.cast_pos.mpr hden
    have h1 : (inst.thresholdNum : ℝ) / (inst.thresholdDen : ℝ) ≤
        (inst.toHypergraph k r hr hmax).score {o} := by
      simpa [SwampHypergraph.density_singleton] using hodens
    have hscore : (inst.toHypergraph k r hr hmax).score {o} =
        (((inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ {o.1}).card).sum : ℚ) : ℝ) := by
      simpa [Finset.map_singleton] using inst.score_toHypergraph k r hr hmax {o}
    rw [hscore, div_le_iff₀ hden_pos, mul_comm _ (inst.thresholdDen : ℝ)] at h1
    have hq : (inst.thresholdNum : ℚ) ≤
        (inst.thresholdDen : ℚ) *
          (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ {o.1}).card).sum := by
      exact_mod_cast h1
    refine ⟨⟨hden, hmax⟩, o.1, o.2, ?_⟩
    have hq' : ((rewardCommonDen k r * inst.thresholdNum : ℕ) : ℚ) ≤
        ((inst.thresholdDen * ((inst.edges.filter fun e ↦ decide (o.1 ∈ e.2)).map
          fun e ↦ e.1 * scaledRewardNat k r 1).sum : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, hsing o.1 o.2 hmax]
      nlinarith
    exact_mod_cast hq'

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_cornerDecider (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (cornerDecider k r) encSwampInstance encBool := by
  unfold cornerDecider
  set D := rewardCommonDen k r
  set r1 := scaledRewardNat k r 1
  have hden_pos : ComputableInPolyTime (fun inst : SwampInstance ↦ decide (0 < inst.thresholdDen))
      encSwampInstance encBool :=
    ComputableInPolyTime.binary_pos.comp SwampInstance.computableInPolyTime_thresholdDen
  have hmax : ComputableInPolyTime (SwampInstance.maxEdgeSizeCheck k)
      encSwampInstance encBool := SwampInstance.computableInPolyTime_maxEdgeSizeCheck k
  have htest : ComputableInPolyTime
      (fun p : SwampInstance × ℕ ↦
        decide (D * p.1.thresholdNum ≤
          p.1.thresholdDen *
            ((p.1.edges.filter fun e ↦ decide (p.2 ∈ e.2)).map fun e ↦ e.1 * r1).sum))
      (encPair encSwampInstance encNat) encBool := by
    have hfilt : ComputableInPolyTime
        (fun p : SwampInstance × ℕ ↦ p.1.edges.filter fun e ↦ decide (p.2 ∈ e.2))
        (encPair encSwampInstance encNat) (encList (encPair encNat (encList encNat))) := by
      have hpred : ComputableInPolyTime
          (fun q : ℕ × (ℕ × List ℕ) ↦ decide (q.1 ∈ q.2.2))
          (encPair encNat (encPair encNat (encList encNat))) encBool :=
        ComputableInPolyTime.decide_mem
          ComputableInPolyTime.id'.snd'.snd' ComputableInPolyTime.id'.fst'
      exact ComputableInPolyTime.filterWith hpred ComputableInPolyTime.id'.snd'
        (SwampInstance.computableInPolyTime_edges.comp ComputableInPolyTime.id'.fst')
    have hmap : ComputableInPolyTime
        (fun p : SwampInstance × ℕ ↦
          (p.1.edges.filter fun e ↦ decide (p.2 ∈ e.2)).map fun e ↦ e.1 * r1)
        (encPair encSwampInstance encNat) (encList encNat) := by
      have hfn : ComputableInPolyTime
          (fun q : Unit × (ℕ × List ℕ) ↦ q.2.1 * r1)
          (encPair encUnit (encPair encNat (encList encNat))) encNat := by
        have hq1 : ComputableInPolyTime (fun q : Unit × (ℕ × List ℕ) ↦ q.2.1)
            (encPair encUnit (encPair encNat (encList encNat))) encNat :=
          ComputableInPolyTime.id'.snd'.fst'
        have hr1 : ComputableInPolyTime (fun _ : Unit × (ℕ × List ℕ) ↦ r1)
            (encPair encUnit (encPair encNat (encList encNat))) encNat :=
          ComputableInPolyTime.const r1
        exact ComputableInPolyTime.binary_mul.comp (hq1.pair hr1)
      exact ComputableInPolyTime.mapWith hfn (ComputableInPolyTime.const ()) hfilt
    have hsum : ComputableInPolyTime
        (fun p : SwampInstance × ℕ ↦
          ((p.1.edges.filter fun e ↦ decide (p.2 ∈ e.2)).map fun e ↦ e.1 * r1).sum)
        (encPair encSwampInstance encNat) encNat :=
      ComputableInPolyTime.binary_sum.comp hmap
    have hlhs : ComputableInPolyTime (fun p : SwampInstance × ℕ ↦ D * p.1.thresholdNum)
        (encPair encSwampInstance encNat) encNat := by
      have hD : ComputableInPolyTime (fun _ : SwampInstance × ℕ ↦ D)
          (encPair encSwampInstance encNat) encNat := ComputableInPolyTime.const D
      exact ComputableInPolyTime.binary_mul.comp
        (hD.pair (SwampInstance.computableInPolyTime_thresholdNum.comp
          ComputableInPolyTime.id'.fst'))
    have hrhs : ComputableInPolyTime
        (fun p : SwampInstance × ℕ ↦
          p.1.thresholdDen *
            ((p.1.edges.filter fun e ↦ decide (p.2 ∈ e.2)).map fun e ↦ e.1 * r1).sum + 1)
        (encPair encSwampInstance encNat) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp
          ((SwampInstance.computableInPolyTime_thresholdDen.comp
            ComputableInPolyTime.id'.fst').pair hsum))
        (ComputableInPolyTime.const 1)
    have hlt := ComputableInPolyTime.binary_lt' hlhs hrhs
    convert hlt using 1
    funext p
    simp only [Nat.lt_succ_iff]
  have hany : ComputableInPolyTime
      (fun inst : SwampInstance ↦ inst.distinctVertices.any fun v ↦
        decide (D * inst.thresholdNum ≤
          inst.thresholdDen *
            ((inst.edges.filter fun e ↦ decide (v ∈ e.2)).map fun e ↦ e.1 * r1).sum))
      encSwampInstance encBool :=
    ComputableInPolyTime.anyWith htest ComputableInPolyTime.id'
      SwampInstance.computableInPolyTime_distinctVertices
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hden_pos.pair hmax)).pair hany)

/-- **Corner-case polynomial-time theorem** (complexity corollary of Theorem `thr:corner`,
`main.tex:299–313`): if `r(i) / i ≤ r(1)` for all `1 ≤ i ≤ k`, then
`SwampDecision k r ∈ P encSwampInstance`. -/
theorem swampDecision_mem_P_of_corner {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    (hcorner : ∀ i, 1 ≤ i → i ≤ k → r i / (i : ℚ) ≤ r 1) :
    SwampDecision k r ∈ P encSwampInstance := by
  rw [mem_P]
  exact ⟨cornerDecider k r, computableInPolyTime_cornerDecider k r,
    fun inst ↦ (cornerDecider_eq_true_iff hr hcorner inst).symm⟩

end Papers.arxiv_2506_12998
