module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Shenoy, "The discrete renewal theorem
   with bounded interevent times", arXiv:2510.14020 (v1), https://arxiv.org/abs/2510.14020, DOI:
   https://doi.org/10.1017/mag.2023.73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14020.WindowBounds

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Renewal.Lattice.Blackwell

/-!
# Convergence of Discrete Renewal Sequences

Elementary window-extremum convergence proof, sharp aperiodic convergence characterization via
`TauCeti`'s lattice Blackwell theorem, and intended-domain witnesses (`fairDie` and `{2, 3}`) for
discrete renewal sequences `renewalProb P X` under bounded jump support `HasBoundedJumpSupport`,
building on `Papers.«arxiv-2510.14020».WindowBounds`.

## Main declarations

* `Papers.«arxiv-2510.14020».theorem2_elementary_of_pos_Icc`: genuine elementary real-analysis
  convergence proof `uₙ → 1 / 𝔼[X₀]` under `∀ j ∈ Finset.Icc 1 S, 0 < jumpProb P X j`, without
  invoking `TauCeti`'s lattice Blackwell theorem.
* `Papers.«arxiv-2510.14020».theorem2_repaired`,
  `Papers.«arxiv-2510.14020».theorem2_iff_isAperiodicJump`, and
  exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport:
  sharp repaired convergence theorem and aperiodicity equivalence under bounded jump support.
* `Papers.«arxiv-2510.14020».fairDie_tendsto_two_sevenths`,
  `Papers.«arxiv-2510.14020».fairDie_joint_witness`: fair cubical die convergence (`2 / 7`) and
  unconditional joint-hypothesis non-vacuity witness.
* `Papers.«arxiv-2510.14020».twoThreePMF`, `Papers.«arxiv-2510.14020».twoThreeMeasure`,
  `Papers.«arxiv-2510.14020».twoThreeJump`,
  `Papers.«arxiv-2510.14020».twoThree_tendsto_two_fifths`,
  `Papers.«arxiv-2510.14020».twoThree_renewalProb_zero`,
  `Papers.«arxiv-2510.14020».twoThree_renewalProb_one`,
  `Papers.«arxiv-2510.14020».twoThree_renewalProb_two`,
  `Papers.«arxiv-2510.14020».twoThree_renewalProb_three`,
  `Papers.«arxiv-2510.14020».twoThree_renewalProb_four`,
  `Papers.«arxiv-2510.14020».twoThree_renewalProb_five`,
  `Papers.«arxiv-2510.14020».twoThree_proof_gap_strict_window_lt`,
  `Papers.«arxiv-2510.14020».twoThree_proof_gap_no_common_multiplier`: `{2, 3}` jump law witness
  (`2 / 5`) and proof-gap diagnostics (`u₅ = M₅ = 1 / 2` and `f₁ = 0`).

## Source correspondence

* `1.Probabilistic_Sequence.tex` (Eq. (1), lines 14--17) & `2.Convergence.tex` (Theorem 2,
  lines 2--7): `theorem2_elementary_of_pos_Icc`, `theorem2_repaired`,
  `theorem2_iff_isAperiodicJump`,
  `exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport`.
* `2.Convergence.tex` (lines 11--45): `theorem2_elementary_of_pos_Icc`,
  `fairDie_tendsto_two_sevenths`, `fairDie_joint_witness`, `twoThree_tendsto_two_fifths`,
  `twoThree_proof_gap_strict_window_lt`, `twoThree_proof_gap_no_common_multiplier`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2510_14020

section ElementaryConvergence

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_sub_nat_atTop (r : ℕ) :
    Tendsto (fun n : ℕ ↦ n - r) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b + r, fun n hn ↦ by omega⟩

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (l : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma limit_eq_one_div_integral_of_tendsto {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) {L : ℝ}
    (hL : Tendsto (renewalProb P X) atTop (𝓝 L)) :
    L = 1 / ∫ ω, (X 0 ω : ℝ) ∂P := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hsum_lim :
      Tendsto (fun n ↦ ∑ r ∈ Finset.range S, jumpTailProb P X r * renewalProb P X (n - r))
        atTop (𝓝 (∑ r ∈ Finset.range S, jumpTailProb P X r * L)) :=
    tendsto_finset_sum_nhds _ _ _ fun r _ ↦ (hL.comp (tendsto_sub_nat_atTop r)).const_mul _
  have hconst_lim :
      Tendsto (fun n ↦ ∑ r ∈ Finset.range S, jumpTailProb P X r * renewalProb P X (n - r))
        atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨S, fun n hn ↦ ?_⟩)
    exact (obs3_theorem1_b_range_bounded_support hindep hid hpos hbdd hn).symm
  have hmul : (∑ r ∈ Finset.range S, jumpTailProb P X r) * L = 1 := by
    have heq := tendsto_nhds_unique hsum_lim hconst_lim
    rwa [← Finset.sum_mul] at heq
  rw [← integral_eq_sum_jumpTailProb_of_hasBoundedJumpSupport hX0 hbdd] at hmul
  have hint_ge : 1 ≤ ∫ ω, (X 0 ω : ℝ) ∂P :=
    one_le_integral_of_pos hpos (integrable_of_hasBoundedJumpSupport hX0 hbdd)
  exact eq_one_div_of_mul_eq_one_right (by linarith)

/-- Elementary convergence theorem under bounded jump support `S` and strictly positive jump
probabilities on `Finset.Icc 1 S`: `renewalProb P X` converges to `1 / ∫ ω, (X₀ ω : ℝ) ∂P`. -/
theorem theorem2_elementary_of_pos_Icc {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S)
    (hposIcc : ∀ j ∈ Finset.Icc 1 S, 0 < jumpProb P X j) :
    Tendsto (renewalProb P X) atTop (𝓝 (1 / ∫ ω, (X 0 ω : ℝ) ∂P)) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hS1 : 1 ≤ S := one_le_of_hasBoundedJumpSupport hpos hbdd
  have hsum1 : ∑ j ∈ Finset.Icc 1 S, jumpProb P X j = 1 := sum_jumpProb_Icc_eq_one hX0 hpos hbdd
  rcases Nat.eq_or_lt_of_le hS1 with rfl | hS2
  · have hf1 : jumpProb P X 1 = 1 := by simpa using hsum1
    have hu : ∀ n, renewalProb P X n = 1 := by
      intro n
      induction n with
      | zero => exact renewalProb_zero X
      | succ m ih =>
        rw [obs3_theorem1_a_bounded_support hindep hid hpos hbdd (Nat.succ_pos m),
          min_eq_right (Nat.succ_pos m)]
        simp [hf1, ih]
    have hint : ∫ ω, (X 0 ω : ℝ) ∂P = 1 := by
      rw [integral_eq_sum_mul_jumpProb_of_hasBoundedJumpSupport hX0 hbdd]
      simp [hf1]
    rw [hint, div_one]
    exact tendsto_const_nhds.congr fun n ↦ (hu n).symm
  · obtain ⟨M, hM_tend, hM_ge⟩ := tendsto_windowMax hindep hid hpos hbdd
    obtain ⟨m, hm_tend, hm_le⟩ := tendsto_windowMin hindep hid hpos hbdd
    have hm_le_M : m ≤ M :=
      le_of_tendsto_of_tendsto hm_tend hM_tend (Eventually.of_forall (windowMin_le_windowMax P X S))
    have hm_eq_M : m = M := by
      by_contra hne
      have hmM : m < M := lt_of_le_of_ne hm_le_M hne
      let fMin : ℝ := (Finset.Icc 1 S).inf' (Finset.nonempty_Icc.2 hS1) (jumpProb P X)
      have hfMin_pos : 0 < fMin := by
        obtain ⟨j₀, hj₀, hmin⟩ :=
          Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.2 hS1) (jumpProb P X)
        change fMin = jumpProb P X j₀ at hmin
        rw [hmin]
        exact hposIcc j₀ hj₀
      let k : ℝ := 1 / fMin + 1
      have hk_pos : 0 < k := by positivity
      have hk_gt : ∀ j ∈ Finset.Icc 1 S, 1 < k * jumpProb P X j := fun j hj ↦ by
        have h1 : 1 < k * fMin := by
          dsimp [k]; rw [add_mul, one_div_mul_cancel hfMin_pos.ne', one_mul]; linarith
        exact lt_of_lt_of_le h1
          (mul_le_mul_of_nonneg_left (Finset.inf'_le (jumpProb P X) hj) hk_pos.le)
      let δ : ℝ := (M - m) / k
      have hδ_pos : 0 < δ := div_pos (sub_pos.2 hmM) hk_pos
      have hkδ : M - k * δ = m := by dsimp [δ]; rw [mul_div_cancel₀ _ hk_pos.ne']; ring
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hM_tend (Iio_mem_nhds (by linarith : M < M + δ)))
      set N : ℕ := max N₀ S
      have hlt_M : ∀ t, N < t → renewalProb P X t < M := fun t ht ↦ by
        have htS : S < t := by omega
        have hMt : windowMax P X S t < M + δ := hN₀ t (by omega)
        have hmt : windowMin P X S t ≤ M - k * δ := by rw [hkδ]; exact hm_le t htS.le
        obtain ⟨j₀, hj₀, hmin_eq⟩ := exists_mem_Icc_windowMin_eq P X hS1 t
        set f' : ℝ := jumpProb P X j₀
        have hf'_pos : 0 < f' := hposIcc j₀ hj₀
        have hf'_le : f' ≤ 1 := by
          rw [← hsum1]; exact Finset.single_le_sum (fun j _ ↦ jumpProb_nonneg P X j) hj₀
        have hkf' : 1 < k * f' := hk_gt j₀ hj₀
        have hu_le :
            renewalProb P X t ≤ f' * windowMin P X S t + (1 - f') * windowMax P X S t := by
          rw [obs3_theorem1_a_of_lt hindep hid hpos hbdd htS]
          have hbound :
              ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (t - j) ≤
                ∑ j ∈ Finset.Icc 1 S,
                  jumpProb P X j * (if j = j₀ then windowMin P X S t else windowMax P X S t) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by split_ifs with h <;> [rw [h, hmin_eq]; exact le_windowMax P X hj])
              (jumpProb_nonneg P X j)
          have hsum_erase : ∑ j ∈ (Finset.Icc 1 S).erase j₀, jumpProb P X j = 1 - f' := by
            have hadd := Finset.add_sum_erase (Finset.Icc 1 S) (jumpProb P X) hj₀
            change f' + ∑ j ∈ (Finset.Icc 1 S).erase j₀, jumpProb P X j = _ at hadd
            linarith [hsum1, hadd]
          have hcalc :
              ∑ j ∈ Finset.Icc 1 S,
                  jumpProb P X j * (if j = j₀ then windowMin P X S t else windowMax P X S t) =
                f' * windowMin P X S t + (1 - f') * windowMax P X S t := by
            rw [← Finset.add_sum_erase (Finset.Icc 1 S) _ hj₀]
            simp only [↓reduceIte]
            have herase :
                ∑ j ∈ (Finset.Icc 1 S).erase j₀,
                    jumpProb P X j * (if j = j₀ then windowMin P X S t else windowMax P X S t) =
                  (∑ j ∈ (Finset.Icc 1 S).erase j₀, jumpProb P X j) * windowMax P X S t := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [ite_eq_right_iff.2 fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
            rw [herase, hsum_erase]
          exact hbound.trans_eq hcalc
        have hcomb :
            f' * windowMin P X S t + (1 - f') * windowMax P X S t ≤
              f' * (M - k * δ) + (1 - f') * (M + δ) :=
          add_le_add (mul_le_mul_of_nonneg_left hmt hf'_pos.le)
            (mul_le_mul_of_nonneg_left hMt.le (sub_nonneg.2 hf'_le))
        have hstep : f' * (M - k * δ) + (1 - f') * (M + δ) = M - (k * f' + f' - 1) * δ := by ring
        have hpos_coeff : 0 < (k * f' + f' - 1) * δ := mul_pos (by linarith) hδ_pos
        linarith
      let n := N + 1 + S
      obtain ⟨j₁, hj₁, hmax_eq⟩ := exists_mem_Icc_windowMax_eq P X hS1 n
      have hj₁_mem := Finset.mem_Icc.1 hj₁
      have hmax_lt : windowMax P X S n < M := by rw [hmax_eq]; exact hlt_M (n - j₁) (by omega)
      exact hmax_lt.not_ge (hM_ge n (by omega))
    have hu_tend : Tendsto (renewalProb P X) atTop (𝓝 M) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm_eq_M ▸ hm_tend) hM_tend
        (eventually_atTop.2
          ⟨S, fun n hn ↦ windowMin_le_renewalProb_of_hasBoundedJumpSupport hindep hid hpos hbdd hn⟩)
        (eventually_atTop.2
          ⟨S, fun n hn ↦ renewalProb_le_windowMax_of_hasBoundedJumpSupport hindep hid hpos hbdd hn⟩)
    rwa [limit_eq_one_div_integral_of_tendsto hindep hid hpos hbdd hu_tend] at hu_tend

end ElementaryConvergence

section RepairedAndIFF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sharp repaired convergence theorem under bounded jump support and aperiodicity:
if `IsAperiodicJump P X`, then `renewalProb P X` converges to `1 / ∫ ω, (X₀ ω : ℝ) ∂P`. -/
theorem theorem2_repaired {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) (haper : IsAperiodicJump P X) :
    Tendsto (renewalProb P X) atTop (𝓝 (1 / ∫ ω, (X 0 ω : ℝ) ∂P)) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have : IsProbabilityMeasure (nnrealJumpLaw P X) := isProbabilityMeasure_nnrealJumpLaw hX0
  have hspan : (nnrealJumpLaw P X).IsLatticeSpan 1 := isLatticeSpan_nnrealJumpLaw_one hX0
  have hmax : IsGreatest {b | (nnrealJumpLaw P X).IsLatticeSpan b} 1 :=
    (isGreatest_isLatticeSpan_nnrealJumpLaw_one_iff hX0).2 haper
  have hlim := hspan.tendsto_renewalMeasure_real_mul hmax
  rw [NNReal.coe_one, one_mul, ← jumpMeanENN_eq_lintegral_nnrealJumpLaw hX0,
    ← one_div_integral_eq_toReal_inv_jumpMeanENN hpos
      (integrable_of_hasBoundedJumpSupport hX0 hbdd)] at hlim
  refine hlim.congr fun n ↦ ?_
  simpa [mul_one] using (renewalProb_eq_renewalMeasure_real hindep hid hpos n).symm

private lemma setGcd_pos_of_hasBoundedJumpSupport {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hX0 : AEMeasurable (X 0) P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) :
    0 < Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} := by
  have hsum1 : ∑ j ∈ Finset.Icc 1 S, jumpProb P X j = 1 := sum_jumpProb_Icc_eq_one hX0 hpos hbdd
  have hne : ∑ j ∈ Finset.Icc 1 S, jumpProb P X j ≠ 0 := by linarith
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hj_pos : 0 < j := (Finset.mem_Icc.1 hj).1
  have hj_prob : 0 < jumpProb P X j := lt_of_le_of_ne (jumpProb_nonneg P X j) (Ne.symm hjne)
  exact Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem ⟨hj_pos, hj_prob⟩) hj_pos

private lemma renewalProb_mul_add_one_eq_zero {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0)
    (hd : 2 ≤ Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}) (k : ℕ) :
    renewalProb P X (Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} * k + 1) = 0 := by
  have := hindep.isProbabilityMeasure
  set s := {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}
  set d := Nat.setGcd s
  have hae0 : ∀ᵐ ω ∂P, d ∣ X 0 ω := by
    rw [ae_iff]
    have hsub : {ω | ¬ d ∣ X 0 ω} ⊆
        {ω | X 0 ω = 0} ∪ ⋃ j : ℕ, if 0 < j ∧ ¬ d ∣ j then {ω | X 0 ω = j} else ∅ := by
      intro ω hω
      change ¬ d ∣ X 0 ω at hω
      by_cases h0 : X 0 ω = 0
      · exact Or.inl h0
      · refine Or.inr (Set.mem_iUnion.2 ⟨X 0 ω, ?_⟩)
        have hcond : 0 < X 0 ω ∧ ¬ d ∣ X 0 ω := ⟨Nat.pos_of_ne_zero h0, hω⟩
        simp [hcond]
    refine measure_mono_null hsub (measure_union_null hpos (measure_iUnion_null fun j ↦ ?_))
    by_cases hj : 0 < j ∧ ¬ d ∣ j
    · simp only [hj]
      have hj_not_mem : j ∉ s := fun hmem ↦ hj.2 (Nat.setGcd_dvd_of_mem hmem)
      have hj_prob0 : jumpProb P X j = 0 := by
        by_contra hne
        exact hj_not_mem ⟨hj.1, lt_of_le_of_ne (jumpProb_nonneg P X j) (Ne.symm hne)⟩
      rwa [jumpProb_def, measureReal_eq_zero_iff (measure_ne_top P _)] at hj_prob0
    · simp [hj]
  have hae : ∀ᵐ ω ∂P, ∀ m : ℕ, d ∣ X m ω := by
    refine ae_all_iff.2 fun m ↦ ?_
    rw [ae_iff]
    have hset (n : ℕ) : {ω | ¬ d ∣ X n ω} = X n ⁻¹' {j : ℕ | ¬ d ∣ j} := rfl
    rw [hset m, (hid m).measure_mem_eq (Set.to_countable _).measurableSet]
    exact ae_iff.1 hae0
  have hae_sum : ∀ᵐ ω ∂P, ∀ m : ℕ, d ∣ jumpSum X m ω := by
    filter_upwards [hae] with ω hω m
    induction m with
    | zero => simp
    | succ m ih => rw [jumpSum_succ]; exact ih.add (hω m)
  have hnull : P (hitsSquare X (d * k + 1)) = 0 := by
    refine measure_mono_null (fun ω hw ↦ ?_) (ae_iff.1 hae_sum)
    obtain ⟨m, hm⟩ := (mem_hitsSquare X (d * k + 1) ω).1 hw
    intro hdiv
    have hd1 : d = 1 := Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right d k)).1 (hm ▸ hdiv m))
    omega
  rw [renewalProb_def, measureReal_eq_zero_iff (measure_ne_top P _)]; exact hnull

private lemma tendsto_renewalProb_mul_gcd {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) :
    Tendsto
      (fun k : ℕ ↦ renewalProb P X (Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} * k))
      atTop
      (𝓝 ((Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} : ℝ) *
        (1 / ∫ ω, (X 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have : IsProbabilityMeasure (nnrealJumpLaw P X) := isProbabilityMeasure_nnrealJumpLaw hX0
  have hspan : (nnrealJumpLaw P X).IsLatticeSpan 1 := isLatticeSpan_nnrealJumpLaw_one hX0
  have h0 : nnrealJumpLaw P X {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), nnrealJumpLaw_singleton_zero hX0 hpos,
      tsub_zero]; exact one_ne_zero
  have heq_set : {n : ℕ | 0 < n ∧ 0 < nnrealJumpLaw P X {(n : ℝ≥0) * 1}} =
      {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} := by
    ext j
    simp only [Set.mem_ofPred_eq, mul_one, nnrealJumpLaw_singleton_nat hX0 j, jumpProb_def,
      Measure.real_def, ENNReal.toReal_pos_iff, measure_lt_top P _, and_true]
  have hmax := hspan.isGreatest_setGcd_mul h0
  rw [heq_set, mul_one] at hmax
  have hlim := hmax.1.tendsto_renewalMeasure_real_mul hmax
  rw [NNReal.coe_natCast, ← jumpMeanENN_eq_lintegral_nnrealJumpLaw hX0,
    ← one_div_integral_eq_toReal_inv_jumpMeanENN hpos
      (integrable_of_hasBoundedJumpSupport hX0 hbdd)] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [renewalProb_eq_renewalMeasure_real hindep hid hpos]; congr 2; push_cast; ring

/-- Under bounded jump support `S`, the renewal sequence `renewalProb P X` converges to some finite
limit if and only if the jump distribution is aperiodic (`IsAperiodicJump P X`). -/
theorem exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport
    {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) :
    (∃ L : ℝ, Tendsto (renewalProb P X) atTop (𝓝 L)) ↔ IsAperiodicJump P X := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  constructor
  · rintro ⟨L, hL⟩
    by_contra hnaper
    set d := Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}
    have hd_pos : 0 < d := setGcd_pos_of_hasBoundedJumpSupport hX0 hpos hbdd
    have hd_ne1 : d ≠ 1 := by simpa [isAperiodicJump_iff] using hnaper
    have hd2 : 2 ≤ d := by omega
    have hmul_top : Tendsto (fun k : ℕ ↦ d * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    have hadd_top : Tendsto (fun k : ℕ ↦ d * k + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    have hL_pos_lim : Tendsto (fun k : ℕ ↦ renewalProb P X (d * k)) atTop
        (𝓝 ((d : ℝ) * (1 / ∫ ω, (X 0 ω : ℝ) ∂P))) :=
      tendsto_renewalProb_mul_gcd hindep hid hpos hbdd
    have hL_zero_lim : Tendsto (fun k : ℕ ↦ renewalProb P X (d * k + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (renewalProb_mul_add_one_eq_zero hindep hid hpos hd2 k).symm
    have hL1 : L = (d : ℝ) * (1 / ∫ ω, (X 0 ω : ℝ) ∂P) :=
      tendsto_nhds_unique (hL.comp hmul_top) hL_pos_lim
    have hL2 : L = 0 := tendsto_nhds_unique (hL.comp hadd_top) hL_zero_lim
    have hint_pos : 0 < ∫ ω, (X 0 ω : ℝ) ∂P :=
      lt_of_lt_of_le zero_lt_one
        (one_le_integral_of_pos hpos (integrable_of_hasBoundedJumpSupport hX0 hbdd))
    have hprod_pos : 0 < (d : ℝ) * (1 / ∫ ω, (X 0 ω : ℝ) ∂P) :=
      mul_pos (Nat.cast_pos.2 hd_pos) (one_div_pos.2 hint_pos)
    linarith
  · intro haper
    exact ⟨_, theorem2_repaired hindep hid hpos hbdd haper⟩

/-- Sharp characterization of convergence under bounded jump support:
`renewalProb P X` converges to `1 / ∫ ω, (X₀ ω : ℝ) ∂P` if and only if `IsAperiodicJump P X`. -/
theorem theorem2_iff_isAperiodicJump {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) :
    Tendsto (renewalProb P X) atTop (𝓝 (1 / ∫ ω, (X 0 ω : ℝ) ∂P)) ↔ IsAperiodicJump P X :=
  ⟨fun h ↦
    (exists_tendsto_renewalProb_iff_isAperiodicJump_of_hasBoundedJumpSupport
      hindep hid hpos hbdd).1 ⟨_, h⟩,
   theorem2_repaired hindep hid hpos hbdd⟩

end RepairedAndIFF

section IntendedDomainWitnesses

/-- Convergence of the fair cubical die renewal probabilities to `2 / 7`. -/
theorem fairDie_tendsto_two_sevenths :
    Tendsto (renewalProb fairDieMeasure fairDieJump) atTop (𝓝 (2 / 7)) := by
  have hposIcc : ∀ j ∈ Finset.Icc 1 6, 0 < jumpProb fairDieMeasure fairDieJump j := fun j hj ↦ by
    rw [jumpProb_fairDie, ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hj)]; norm_num
  have hlim := theorem2_elementary_of_pos_Icc iIndepFun_fairDieJump
    (fun k ↦ identDistrib_fairDieJump k 0) fairDie_zero_prob hasBoundedJumpSupport_fairDie hposIcc
  rw [integral_fairDie] at hlim; convert hlim using 2; norm_num

/-- Unconditional joint-hypothesis non-vacuity witness on the fair cubical die process
(`S = 6`, `𝔼[X₀] = 7 / 2`, `u₁ = 1 / 6`, `uₙ → 2 / 7`). -/
theorem fairDie_joint_witness :
    iIndepFun fairDieJump fairDieMeasure ∧
      (∀ k, IdentDistrib (fairDieJump k) (fairDieJump 0) fairDieMeasure fairDieMeasure) ∧
      fairDieMeasure {w : ℕ → ℕ | fairDieJump 0 w = 0} = 0 ∧
      HasBoundedJumpSupport fairDieMeasure fairDieJump 6 ∧
      (∀ j ∈ Finset.Icc 1 6, 0 < jumpProb fairDieMeasure fairDieJump j) ∧
      IsAperiodicJump fairDieMeasure fairDieJump ∧
      Integrable (fun w : ℕ → ℕ ↦ (fairDieJump 0 w : ℝ)) fairDieMeasure ∧
      ∫ w : ℕ → ℕ, (fairDieJump 0 w : ℝ) ∂fairDieMeasure = 7 / 2 ∧
      renewalProb fairDieMeasure fairDieJump 1 = 1 / 6 ∧
      Tendsto (renewalProb fairDieMeasure fairDieJump) atTop (𝓝 (2 / 7)) := by
  have hposIcc : ∀ j ∈ Finset.Icc 1 6, 0 < jumpProb fairDieMeasure fairDieJump j := fun j hj ↦ by
    rw [jumpProb_fairDie, ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hj)]; norm_num
  have hint : Integrable (fun w : ℕ → ℕ ↦ (fairDieJump 0 w : ℝ)) fairDieMeasure :=
    integrable_of_hasBoundedJumpSupport (measurable_fairDieJump 0).aemeasurable
      hasBoundedJumpSupport_fairDie
  have hu1 : renewalProb fairDieMeasure fairDieJump 1 = 1 / 6 := by
    rw [theorem1_a iIndepFun_fairDieJump (fun k ↦ identDistrib_fairDieJump k 0)
      fairDie_zero_prob le_rfl]
    simp [jumpProb_fairDie, renewalProb_zero]
  exact ⟨iIndepFun_fairDieJump, fun k ↦ identDistrib_fairDieJump k 0, fairDie_zero_prob,
    hasBoundedJumpSupport_fairDie, hposIcc, isAperiodicJump_fairDie, hint, integral_fairDie, hu1,
    fairDie_tendsto_two_sevenths⟩

/-- Uniform probability mass function on `{2, 3}`. -/
@[nolint defsWithUnderscore]
def twoThreePMF : PMF ℕ :=
  PMF.ofFinset (fun j ↦ if j = 2 ∨ j = 3 then (2 : ℝ≥0∞)⁻¹ else 0) ({2, 3} : Finset ℕ)
    (by
      have h23 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
      rw [Finset.sum_insert h23, Finset.sum_singleton]
      simp only [true_or, or_true, ↓reduceIte]
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2])

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».twoThreePMF`. -/
theorem twoThreePMF_apply (j : ℕ) :
    twoThreePMF j = if j = 2 ∨ j = 3 then (2 : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- Canonical product probability measure for i.i.d. jumps equally distributed on `{2, 3}`. -/
@[nolint defsWithUnderscore]
def twoThreeMeasure : Measure (ℕ → ℕ) := pmfProductMeasure twoThreePMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».twoThreeMeasure`. -/
theorem twoThreeMeasure_def : twoThreeMeasure = pmfProductMeasure twoThreePMF := (rfl)

/-- `twoThreeMeasure` is a probability measure. -/
instance isProbabilityMeasure_twoThreeMeasure : IsProbabilityMeasure twoThreeMeasure := by
  rw [twoThreeMeasure_def]; infer_instance

/-- The `n`-th jump of the `{2, 3}`-valued renewal process. -/
@[nolint defsWithUnderscore]
def twoThreeJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».twoThreeJump`. -/
theorem twoThreeJump_def (n : ℕ) (w : ℕ → ℕ) : twoThreeJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».twoThreeJump`. -/
@[simp]
theorem twoThreeJump_apply (n : ℕ) (w : ℕ → ℕ) : twoThreeJump n w = w n := (rfl)

/-- Measurability of the `n`-th `{2, 3}`-valued jump coordinate. -/
@[fun_prop]
theorem measurable_twoThreeJump (n : ℕ) : Measurable (twoThreeJump n) := by
  simpa only [funext (twoThreeJump_def n)] using measurable_pi_apply n

/-- The `{2, 3}`-valued jump lengths are mutually independent under `twoThreeMeasure`. -/
theorem iIndepFun_twoThreeJump : iIndepFun twoThreeJump twoThreeMeasure := by
  simpa only [twoThreeMeasure_def, funext (fun n ↦ funext (twoThreeJump_def n))] using
    iIndepFun_eval_pmfProductMeasure twoThreePMF

/-- Any two `{2, 3}`-valued jump lengths are identically distributed under `twoThreeMeasure`. -/
theorem identDistrib_twoThreeJump (n m : ℕ) :
    IdentDistrib (twoThreeJump n) (twoThreeJump m) twoThreeMeasure twoThreeMeasure := by
  simpa only [twoThreeMeasure_def, funext (twoThreeJump_def n), funext (twoThreeJump_def m)] using
    identDistrib_eval_pmfProductMeasure twoThreePMF n m

/-- The `{2, 3}`-valued jump vanishes with probability `0`. -/
theorem twoThree_zero_prob :
    twoThreeMeasure {w : ℕ → ℕ | twoThreeJump 0 w = 0} = 0 := by
  rw [twoThreeMeasure_def]
  simpa [twoThreeJump_def] using
    pmfProductMeasure_eval_zero_eq_zero (p := twoThreePMF) (by simp [twoThreePMF_apply])

/-- Single-jump probability of the `{2, 3}`-valued process: `1 / 2` on `{2, 3}` and `0` elsewhere.
-/
theorem jumpProb_twoThree (j : ℕ) :
    jumpProb twoThreeMeasure twoThreeJump j = if j = 2 ∨ j = 3 then (1 / 2 : ℝ) else 0 := by
  have heq : jumpProb twoThreeMeasure twoThreeJump j =
      jumpProb (pmfProductMeasure twoThreePMF) (fun n w ↦ w n) j := by
    simp [jumpProb_def, twoThreeMeasure_def]
  rw [heq, jumpProb_pmfProductMeasure, twoThreePMF_apply]; split_ifs <;> norm_num

/-- The `{2, 3}`-valued jump distribution has bounded support at most `3`. -/
theorem hasBoundedJumpSupport_twoThree :
    HasBoundedJumpSupport twoThreeMeasure twoThreeJump 3 := by
  rw [hasBoundedJumpSupport_iff]
  intro j hj; rw [jumpProb_twoThree, ite_eq_right_iff]; intro h23; omega

/-- The `{2, 3}`-valued jump distribution is aperiodic (`gcd(2, 3) = 1`). -/
theorem isAperiodicJump_twoThree : IsAperiodicJump twoThreeMeasure twoThreeJump := by
  refine isAperiodicJump_of_pos_Icc (a := 2) (b := 3) (by decide) (by decide) fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.1 hj
  rw [jumpProb_twoThree, ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot (by omega))]; norm_num

/-- Expected value of a single `{2, 3}`-valued jump: `5 / 2`. -/
theorem integral_twoThree :
    ∫ w : ℕ → ℕ, (twoThreeJump 0 w : ℝ) ∂twoThreeMeasure = 5 / 2 := by
  have hmeas : AEMeasurable (twoThreeJump 0) twoThreeMeasure :=
    (measurable_twoThreeJump 0).aemeasurable
  rw [integral_eq_sum_mul_jumpProb_of_hasBoundedJumpSupport hmeas hasBoundedJumpSupport_twoThree]
  norm_num [Finset.sum_Icc_succ_top, jumpProb_twoThree]

/-- Convergence of the `{2, 3}`-valued renewal probabilities to `2 / 5`. -/
theorem twoThree_tendsto_two_fifths :
    Tendsto (renewalProb twoThreeMeasure twoThreeJump) atTop (𝓝 (2 / 5)) := by
  have hlim := theorem2_repaired iIndepFun_twoThreeJump (fun k ↦ identDistrib_twoThreeJump k 0)
    twoThree_zero_prob hasBoundedJumpSupport_twoThree isAperiodicJump_twoThree
  rw [integral_twoThree] at hlim; convert hlim using 2; norm_num

/-- Initial renewal value `u₀ = 1` for the `{2, 3}`-valued jump process. -/
theorem twoThree_renewalProb_zero : renewalProb twoThreeMeasure twoThreeJump 0 = 1 :=
  renewalProb_zero twoThreeJump

/-- Renewal value `u₁ = 0` for the `{2, 3}`-valued jump process. -/
theorem twoThree_renewalProb_one : renewalProb twoThreeMeasure twoThreeJump 1 = 0 := by
  rw [theorem1_a iIndepFun_twoThreeJump (fun k ↦ identDistrib_twoThreeJump k 0)
    twoThree_zero_prob le_rfl]
  simp [jumpProb_twoThree]

/-- Renewal value `u₂ = 1 / 2` for the `{2, 3}`-valued jump process. -/
theorem twoThree_renewalProb_two : renewalProb twoThreeMeasure twoThreeJump 2 = 1 / 2 := by
  rw [theorem1_a iIndepFun_twoThreeJump (fun k ↦ identDistrib_twoThreeJump k 0)
    twoThree_zero_prob (by decide)]
  norm_num [Finset.sum_Icc_succ_top, jumpProb_twoThree, twoThree_renewalProb_zero,
    twoThree_renewalProb_one]

private lemma twoThree_renewalProb_ge_three {n : ℕ} (hn : 3 ≤ n) :
    renewalProb twoThreeMeasure twoThreeJump n =
      (1 / 2 : ℝ) *
        (renewalProb twoThreeMeasure twoThreeJump (n - 2) +
          renewalProb twoThreeMeasure twoThreeJump (n - 3)) := by
  rw [obs3_theorem1_a_bounded_support iIndepFun_twoThreeJump
    (fun k ↦ identDistrib_twoThreeJump k 0) twoThree_zero_prob hasBoundedJumpSupport_twoThree
    (by omega), min_eq_right hn]
  norm_num [Finset.sum_Icc_succ_top, jumpProb_twoThree]; ring

/-- Renewal value `u₃ = 1 / 2` for the `{2, 3}`-valued jump process. -/
theorem twoThree_renewalProb_three : renewalProb twoThreeMeasure twoThreeJump 3 = 1 / 2 := by
  rw [twoThree_renewalProb_ge_three (by decide), twoThree_renewalProb_one,
    twoThree_renewalProb_zero]; norm_num

/-- Renewal value `u₄ = 1 / 4` for the `{2, 3}`-valued jump process. -/
theorem twoThree_renewalProb_four : renewalProb twoThreeMeasure twoThreeJump 4 = 1 / 4 := by
  rw [twoThree_renewalProb_ge_three (by decide), twoThree_renewalProb_two,
    twoThree_renewalProb_one]; norm_num

/-- Renewal value `u₅ = 1 / 2` for the `{2, 3}`-valued jump process. -/
theorem twoThree_renewalProb_five : renewalProb twoThreeMeasure twoThreeJump 5 = 1 / 2 := by
  rw [twoThree_renewalProb_ge_three (by decide), twoThree_renewalProb_three,
    twoThree_renewalProb_two]; norm_num

/-- Proof-gap witness on the non-constant, aperiodic, bounded-support `{2, 3}`-valued process:
`u₅ = M₅ = 1 / 2` even though `u` is non-constant (`u₀ ≠ u₁`) and even non-constant on the
window `{2, 3, 4}`. -/
theorem twoThree_proof_gap_strict_window_lt :
    renewalProb twoThreeMeasure twoThreeJump 0 ≠
      renewalProb twoThreeMeasure twoThreeJump 1 ∧
      windowMax twoThreeMeasure twoThreeJump 3 5 = 1 / 2 ∧
      renewalProb twoThreeMeasure twoThreeJump 5 = windowMax twoThreeMeasure twoThreeJump 3 5 := by
  have hmax_le : windowMax twoThreeMeasure twoThreeJump 3 5 ≤ 1 / 2 := by
    refine windowMax_le twoThreeMeasure twoThreeJump (by decide) fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.1 hj
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
    · norm_num [twoThree_renewalProb_four]
    · norm_num [twoThree_renewalProb_three]
    · norm_num [twoThree_renewalProb_two]
  have hle_max : 1 / 2 ≤ windowMax twoThreeMeasure twoThreeJump 3 5 := by
    simpa [twoThree_renewalProb_three] using
      le_windowMax twoThreeMeasure twoThreeJump (n := 5) (show 2 ∈ Finset.Icc 1 3 by decide)
  have hmax : windowMax twoThreeMeasure twoThreeJump 3 5 = 1 / 2 := le_antisymm hmax_le hle_max
  refine ⟨?_, hmax, ?_⟩
  · rw [twoThree_renewalProb_zero, twoThree_renewalProb_one]; norm_num
  · rw [twoThree_renewalProb_five, hmax]

/-- Proof-gap witness for the `{2, 3}`-valued process: since `f₁ = 0`, no uniform real multiplier
`k` satisfies `1 < k * fⱼ` for all `j ∈ Finset.Icc 1 3`. -/
theorem twoThree_proof_gap_no_common_multiplier :
    ¬ ∃ k : ℝ, ∀ j ∈ Finset.Icc 1 3, 1 < k * jumpProb twoThreeMeasure twoThreeJump j := by
  rintro ⟨k, hk⟩
  have h1 := hk 1 (by decide)
  rw [jumpProb_twoThree] at h1; norm_num at h1

end IntendedDomainWitnesses

end Papers.arxiv_2510_14020
