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

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.MarkovObstruction
public import Papers.arxiv_2510_17551.ProductGridDP
public import Papers.arxiv_2510_17551.LabelSetting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Exact Tissue Label Frontier

Section 5 (Subsection 5.4, Proposition `prop:exponential-labels`) of Benjamin Marsh, *The
Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `expFrontierModel`, `expStopDepth`, `expStopDepth_range`, `expStopDepth_anti`,
  `expFrontierMenu`: single-compartment pure-oxygen family with binary stop dwell menus.
* `expSubsetSum`, `expSubsetLabel`, `expPlan`, `expPlanSubset`, `expSubsetSum_injective`,
  `expSubsetSum_lt_one`: bijection between subsets `A ⊆ Fin m` and exact terminal labels.
* `expFrontier_pairwise_nondominated`, `expFrontier_encoding_length`,
  `expFrontier_unique_scalar_optimal`: `2^m` pairwise nondominated labels with `Θ(m^2)` binary
  description (`2^Ω(√N)` blowup) and unique strict-convex scalarization optimality.

## Source correspondence

* `main.tex`: Section 5.4 (`prop:exponential-labels`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Exponential Exact Tissue Label Frontier (`prop:exponential-labels`) -/

section ExponentialLabels

/-- One-compartment pure-oxygen `DecompressionModel Unit` (`F_I = 0`, `τ = 1`, `P^0 = 1`,
`z_start = 1`, `z_exit = 1/4`, `ż_max = 1`, `M_0(z) = 2 + z`, `Ψ(P) = P 0`). -/
@[expose, reducible] noncomputable def expFrontierModel : DecompressionModel Unit where
  pSurf := 1
  hpSurf := zero_lt_one
  gamma := 1
  hgamma := zero_lt_one
  w := 1 / 10
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 1
  hzMax := zero_le_one
  fO2 _ := 1
  fN2 _ := 0
  fHe _ := 0
  hfO2_nonneg _ := zero_le_one
  hfN2_nonneg _ := le_rfl
  hfHe_nonneg _ := le_rfl
  hfrac_sum _ := by norm_num
  pMin := 9 / 10
  pMax := 2
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := ⟨le_rfl, zero_le_one⟩
  endMax := 0
  hendMax := ⟨le_rfl, zero_le_one⟩
  hfeasible_nonempty z hz :=
    ⟨(), by simp only [one_mul]; linarith [hz.1, hz.2],
      by simp only [one_mul]; linarith [hz.1, hz.2], by norm_num⟩
  n := 1
  tau _ := 1
  htau_pos _ := zero_lt_one
  a _ := 1
  b _ := 1
  ha_pos _ := zero_lt_one
  hb_pos _ := zero_lt_one
  hb_le _ := le_rfl
  pInit := WithLp.toLp 2 (fun _ => 1)
  hpInit_nonneg _ := zero_le_one
  zStart := 1
  hzStart := ⟨zero_le_one, le_rfl⟩
  zExit := 1 / 4
  hzExit_pos := by norm_num
  hzExit_le := by norm_num
  zDotMax := 1
  hzDotMax := zero_lt_one
  phi _ s := s
  hphi_nonneg _ _ hs := hs
  hphi_convex _ := convexOn_id (convex_Ici 0)
  hphi_mono _ := monotoneOn_id
  hphi_lip _ := LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  hphi_zero _ := rfl
  psi P := P 0
  hpsi_nonneg _ hP := hP 0
  hpsi_cont := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousOn
  hpsi_lip :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).lipschitzWith.locallyLipschitz.locallyLipschitzOn
  hpsi_mono _ _ _ hle := hle 0

/-- Compartment count of `expFrontierModel`. -/
theorem expFrontierModel_n : expFrontierModel.n = 1 := rfl

/-- Stop depth schedule `z_0 = 1`, `z_{k+1} = 1/2 + (m - k)/(2(m+1))`, `z_{m+1} = 0`. -/
@[expose] noncomputable def expStopDepth (m : ℕ) : Fin (m + 2) → ℝ
  | ⟨0, _⟩ => 1
  | ⟨k + 1, _⟩ =>
      if k < m then 1 / 2 + ((m - k : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) else 0

/-- Every depth in `expStopDepth m` lies in `[0, 1]`. -/
theorem expStopDepth_range (m : ℕ) (j : Fin (m + 2)) :
    expStopDepth m j ∈ Set.Icc 0 1 := by
  rcases j with ⟨_ | k, hk⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · dsimp only [expStopDepth]; split_ifs
    · have hle : ((m - k : ℕ) : ℝ) ≤ m + 1 := by
        exact_mod_cast (Nat.sub_le m k).trans (Nat.le_succ m)
      have hdiv : ((m - k : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast at hle ⊢; nlinarith
      exact ⟨by positivity, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- `expStopDepth m` is antitone across successive stop layers. -/
theorem expStopDepth_anti (m : ℕ) (j : Fin (m + 1)) :
    expStopDepth m j.succ ≤ expStopDepth m j.castSucc := by
  rcases j with ⟨_ | k, hk⟩
  · dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, expStopDepth]; split_ifs
    · linarith [show ((m - 0 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 / 2 by
        rw [Nat.sub_zero, div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith]
    · exact zero_le_one
  · dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, expStopDepth]
    have hk_lt : k < m := Nat.lt_of_succ_lt_succ hk
    rw [ite_eq_left_iff.mpr (fun h => absurd hk_lt h)]
    split_ifs
    · refine add_le_add le_rfl (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.le_succ k) m))
        (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ)))
    · positivity

/-- Concrete `m`-stop `MenuInstance expFrontierModel` with menus `{0}` at `z_0 = 1` and
`{0, 2^{-(k+1)}}` at stops `k = 0, ..., m - 1`. -/
@[expose, reducible] noncomputable def expFrontierMenu (m : ℕ) : MenuInstance expFrontierModel where
  mDepths := m + 1
  z := expStopDepth m
  hz_range := expStopDepth_range m
  hz_anti := expStopDepth_anti m
  hz_start := rfl
  hz_end := by simp [expStopDepth]
  gCard _ := 1
  hgCard _ := zero_lt_one
  gasMenu _ _ := ()
  hgas_feas j _ :=
    (expFrontierModel.hfeasible_nonempty _ (expStopDepth_range m j.castSucc)).choose_spec
  mCard j := if j.1 = 0 then 1 else 2
  hmCard j := by split_ifs <;> decide
  dwellMenu j d := if j.1 = 0 then 0 else if d.1 = 0 then 0 else (2 : ℝ) ^ (-(j.1 : ℤ))
  hdwell_nonneg j d := by split_ifs <;> positivity
  transitGas _ := ()
  htransitGas_feas j t ht :=
    (expFrontierModel.hfeasible_nonempty t
      ⟨(expStopDepth_range m j.succ).1.trans ht.1,
        ht.2.trans (expStopDepth_range m j.castSucc).2⟩).choose_spec

/-- Layer count of `expFrontierMenu m`. -/
theorem expFrontierMenu_mDepths (m : ℕ) : (expFrontierMenu m).mDepths = m + 1 := rfl

/-- Subset sum `s_A = ∑ j ∈ A, 2^{-(j+1)}` for `A : Finset (Fin m)`. -/
noncomputable def expSubsetSum (m : ℕ) (A : Finset (Fin m)) : ℝ :=
  ∑ j ∈ A, (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ))

/-- Label `(1 + s_A, (1/2) e^{-(log 2) s_A})` produced by subset `A` at surface layer `m + 1`. -/
noncomputable def expSubsetLabel (m : ℕ) (A : Finset (Fin m)) : Label 1 :=
  (1 + expSubsetSum m A,
    WithLp.toLp 2 (fun _ => (1 / 2 : ℝ) * Real.exp (-(Real.log 2) * expSubsetSum m A)))

/-- Canonical `MenuPlan (expFrontierMenu m)` associated with subset `A : Finset (Fin m)`. -/
def expPlan (m : ℕ) (A : Finset (Fin m)) : MenuPlan (expFrontierMenu m) := fun j =>
  if hj : j.1 = 0 then (⟨0, zero_lt_one⟩, ⟨0, by simp [hj]⟩)
  else
    have hj_lt : j.1 < m + 1 := expFrontierMenu_mDepths m ▸ j.2
    (⟨0, zero_lt_one⟩, ⟨if (⟨j.1 - 1, by omega⟩ : Fin m) ∈ A then 1 else 0, by
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hj)]; split_ifs <;> decide⟩)

/-- Recover the selected subset `A : Finset (Fin m)` from any `MenuPlan (expFrontierMenu m)`. -/
def expPlanSubset (m : ℕ) (π : MenuPlan (expFrontierMenu m)) : Finset (Fin m) :=
  Finset.univ.filter fun k : Fin m =>
    (π ⟨k.1 + 1, expFrontierMenu_mDepths m ▸ Nat.succ_lt_succ k.2⟩).2.1 = 1

private lemma nat_geom_two (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma natPowTwoSum_inj : Function.Injective (fun A : Finset ℕ => ∑ j ∈ A, 2 ^ j) := by
  intro A B hAB; dsimp only at hAB; by_contra hne
  have hsd : (symmDiff A B).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hne (by
    ext x; have := Finset.notMem_empty x; rw [← h, Finset.mem_symmDiff] at this; tauto)
  let k := (symmDiff A B).max' hsd
  have hpart (S : Finset ℕ) : ∑ j ∈ S, 2 ^ j =
      (∑ j ∈ S.filter (· < k), 2 ^ j) + (if k ∈ S then 2 ^ k else 0) +
        (∑ j ∈ S.filter (k < ·), 2 ^ j) := by
    have hs1 : S = S.filter (· ≤ k) ∪ S.filter (k < ·) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, iff_self_and]
      intro _; exact le_or_gt j k
    have hs2 : S.filter (· ≤ k) = S.filter (· < k) ∪ (if k ∈ S then {k} else ∅) := by
      ext j; split_ifs with hk <;> simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, Finset.notMem_empty, or_false] <;>
        rcases eq_or_ne j k with rfl | hne <;> simp [hk, Nat.le_iff_lt_or_eq, hne]
    conv_lhs => rw [hs1, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      Nat.not_lt_of_ge h1 h2), hs2, Finset.sum_union (by split_ifs <;>
        simp [Finset.disjoint_singleton_right])]
    split_ifs <;> simp
  have hbound (S : Finset ℕ) : ∑ j ∈ S.filter (· < k), 2 ^ j < 2 ^ k := by
    have hle : ∑ j ∈ S.filter (· < k), 2 ^ j ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
      Finset.sum_le_sum_of_subset fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    linarith [nat_geom_two k]
  have hhi : A.filter (k < ·) = B.filter (k < ·) := by
    ext j; simp only [Finset.mem_filter]; refine and_congr_left fun hj => ?_
    have hnot : j ∉ symmDiff A B := fun hm => (Nat.not_lt_of_ge (Finset.le_max' _ _ hm)) hj
    simp only [Finset.mem_symmDiff] at hnot; tauto
  have hA := hpart A; have hB := hpart B; rw [hAB, hhi] at hA
  have hmem : k ∈ symmDiff A B := Finset.max'_mem _ hsd
  rcases Finset.mem_symmDiff.mp hmem with ⟨hkA, hkB⟩ | ⟨hkB, hkA⟩
  · simp only [hkA, hkB, ite_true, ite_false, add_zero] at hA hB; have := hbound B; omega
  · simp only [hkA, hkB, ite_true, ite_false, add_zero] at hA hB; have := hbound A; omega

/-- Distinct subsets yield distinct subset sums `s_A ≠ s_{A'}`. -/
theorem expSubsetSum_injective (m : ℕ) : Function.Injective (expSubsetSum m) := by
  intro A B hAB
  have hnat (S : Finset (Fin m)) :
      (2 : ℝ) ^ m * expSubsetSum m S = ((∑ j ∈ S, 2 ^ (m - 1 - j.1) : ℕ) : ℝ) := by
    simp only [expSubsetSum, Finset.mul_sum, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 + 1 ≤ m := j.2
    rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num),
      show (m : ℤ) + (-((j.1 + 1 : ℕ) : ℤ)) = ((m - 1 - j.1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hnat_eq : ∑ j ∈ A, 2 ^ (m - 1 - j.1) = ∑ j ∈ B, 2 ^ (m - 1 - j.1) := by
    exact_mod_cast (show ((∑ j ∈ A, 2 ^ (m - 1 - j.1) : ℕ) : ℝ) =
      ((∑ j ∈ B, 2 ^ (m - 1 - j.1) : ℕ) : ℝ) by rw [← hnat A, ← hnat B, hAB])
  let emb : Fin m ↪ ℕ := ⟨fun j => m - 1 - j.1, fun i j hij => by
    dsimp only at hij; exact Fin.ext (by have := i.2; have := j.2; omega)⟩
  have himage : A.map emb = B.map emb :=
    natPowTwoSum_inj (by dsimp only; rw [Finset.sum_map, Finset.sum_map]; exact hnat_eq)
  ext j; simpa using Finset.ext_iff.mp himage (emb j)

/-- Uniform bounded horizon: `0 ≤ s_A < 1` (so total schedule time `1 + s_A < 2`). -/
theorem expSubsetSum_lt_one (m : ℕ) (A : Finset (Fin m)) :
    0 ≤ expSubsetSum m A ∧ expSubsetSum m A < 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => by positivity, ?_⟩
  have hle : expSubsetSum m A ≤ ∑ j : Fin m, (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hsum : ∀ n : ℕ,
      ∑ j : Fin n, (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℤ)) = 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; rw [ih]
      have h1 : (2 : ℝ) ^ (-((n : ℤ))) = 2 * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ))) := by
        rw [show -((n : ℤ)) = 1 + -((n + 1 : ℕ) : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
      linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  linarith [hsum m]

private lemma expModel_q (z : ℝ) : expFrontierModel.inspiredInert () z = 0 := by
  have hf : expFrontierModel.fN2 () + expFrontierModel.fHe () = 0 := by norm_num
  change (expFrontierModel.fN2 () + expFrontierModel.fHe ()) *
    (expFrontierModel.ambientPressure z - expFrontierModel.w) = 0
  rw [hf, zero_mul]

private lemma expModel_ceil {z : ℝ} (hz : 0 ≤ z) : 1 < expFrontierModel.ceiling 0 z := by
  have ha : expFrontierModel.a 0 = 1 := rfl
  have hb : expFrontierModel.b 0 = 1 := rfl
  have hp : expFrontierModel.pSurf = 1 := rfl
  have hg : expFrontierModel.gamma = 1 := rfl
  change expFrontierModel.a 0 + expFrontierModel.b 0 *
    (expFrontierModel.pSurf + expFrontierModel.gamma * z) > 1
  rw [ha, hb, hp, hg]; linarith

private lemma expModel_k : expFrontierModel.rateConst 0 = Real.log 2 := by
  have ht : expFrontierModel.tau 0 = 1 := rfl
  change Real.log 2 / expFrontierModel.tau 0 = Real.log 2; rw [ht, div_one]

private lemma expPlan_state_and_risk (m : ℕ) (π : MenuPlan (expFrontierMenu m)) (k : ℕ)
    (hk : k ≤ m + 1) :
    (expFrontierMenu m).planTissueSeq π k 0 = Real.exp (-(Real.log 2) *
      (∑ j : Fin (m + 1), if j.1 < k then (expFrontierMenu m).layerDuration j (π j) else 0)) ∧
    (expFrontierMenu m).planTissueSeq π k 0 ∈ Set.Icc 0 1 ∧
    (∀ j : Fin (m + 1), j.1 < k →
      (expFrontierMenu m).layerRunningRisk j (π j)
        ((expFrontierMenu m).planTissueSeq π j.1) = 0) := by
  have hzd (a b : ℝ) : expFrontierModel.transitDuration a b = a - b := by
    change (a - b) / 1 = a - b; ring
  induction k with
  | zero =>
    have h0 : (expFrontierMenu m).planTissueSeq π 0 0 = 1 := rfl
    refine ⟨by simp [h0], ⟨by linarith, by linarith⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have hk_lt : k < m + 1 := hk
    let j0 : Fin (expFrontierMenu m).mDepths := ⟨k, expFrontierMenu_mDepths m ▸ hk_lt⟩
    obtain ⟨ih_exp, ih_rng, ih_risk⟩ := ih hk_lt.le
    have hP0_eq : (expFrontierMenu m).planTissueSeq π (k + 1) 0 =
        (expFrontierMenu m).layerFlow j0 (π j0) ((expFrontierMenu m).planTissueSeq π k) 0 := by
      rw [MenuInstance.planTissueSeq_def, exactSeq_succ _ _ (expFrontierMenu_mDepths m ▸ hk_lt)]
    have hhold_eq (s : ℝ) : expFrontierModel.holdFlow ((expFrontierMenu m).z j0.castSucc)
        () s ((expFrontierMenu m).planTissueSeq π k) 0 =
        (expFrontierMenu m).planTissueSeq π k 0 * Real.exp (-Real.log 2 * s) := by
      rw [DecompressionModel.holdFlow_apply, expModel_q, zero_add, sub_zero, expModel_k]
    have hhold_rng (s : ℝ) (hs : 0 ≤ s) : expFrontierModel.holdFlow
        ((expFrontierMenu m).z j0.castSucc) () s
        ((expFrontierMenu m).planTissueSeq π k) 0 ∈ Set.Icc 0 1 := by
      rw [hhold_eq]
      exact ⟨mul_nonneg ih_rng.1 (Real.exp_pos _).le,
        (mul_le_of_le_one_right ih_rng.1 (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_pos one_lt_two).le) hs))).trans
          ih_rng.2⟩
    have hd0 := (expFrontierMenu m).hdwell_nonneg j0 (π j0).2
    have hdur : 0 ≤ expFrontierModel.transitDuration
        ((expFrontierMenu m).z j0.castSucc) ((expFrontierMenu m).z j0.succ) :=
      div_nonneg (sub_nonneg.mpr ((expFrontierMenu m).hz_anti _)) expFrontierModel.hzDotMax.le
    have hnext_exp : (expFrontierMenu m).planTissueSeq π (k + 1) 0 =
        Real.exp (-(Real.log 2) * (∑ j : Fin (m + 1),
          if j.1 < k + 1 then (expFrontierMenu m).layerDuration j (π j) else 0)) := by
      rw [hP0_eq, MenuInstance.layerFlow_def, DecompressionModel.transitFlow_def,
        DecompressionModel.continuationFlow_apply,
        show (fun u => expFrontierModel.inspiredInert () _) = fun _ => 0 from
          funext fun _ => expModel_q _,
        tissueCoord_const, zero_add, sub_zero, expModel_k, hhold_eq, ih_exp, sum_lt_succ _ hk_lt,
        MenuInstance.layerDuration_def, hzd, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hrun_zero (z0 : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
        (hz0 : ∀ s ∈ Set.Icc 0 T, 0 ≤ z0 s)
        (hq : ∀ u, expFrontierModel.inspiredInert () (z0 u) = 0)
        (P : EuclideanSpace ℝ (Fin 1)) (hP0 : P 0 ∈ Set.Icc 0 1) :
        expFrontierModel.continuationRunningRisk z0
          (fun u => expFrontierModel.inspiredInert () (z0 u)) T P = 0 := by
      rw [DecompressionModel.continuationRunningRisk_def]
      suffices h : (∫ s in (0 : ℝ)..T, expFrontierModel.runningPenalty (z0 s)
          (expFrontierModel.continuationFlow (fun u => expFrontierModel.inspiredInert () (z0 u))
            s P)) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) from h.trans intervalIntegral.integral_zero
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hT] at hs
      have hceil := expModel_ceil (hz0 s hs)
      have hcf : expFrontierModel.continuationFlow
          (fun u => expFrontierModel.inspiredInert () (z0 u)) s P 0 ≤ 1 := by
        rw [DecompressionModel.continuationFlow_apply,
          show (fun u => expFrontierModel.inspiredInert () (z0 u)) = fun _ => 0 from funext hq,
          tissueCoord_const, zero_add, sub_zero, expModel_k]
        exact (mul_le_of_le_one_right hP0.1 (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (Real.log_pos one_lt_two).le) hs.1))).trans hP0.2
      let Qs := expFrontierModel.continuationFlow
        (fun u => expFrontierModel.inspiredInert () (z0 u)) s P
      have hno : expFrontierModel.normOversat 0 (z0 s) (Qs 0) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hrp : expFrontierModel.runningPenalty (z0 s) Qs =
          expFrontierModel.phi 0 (expFrontierModel.normOversat 0 (z0 s) (Qs 0)) :=
        Fin.sum_univ_one _
      rw [hrp, hno, expFrontierModel.hphi_zero 0]
    have hr1 : expFrontierModel.holdRunningRisk ((expFrontierMenu m).z j0.castSucc)
        ((expFrontierMenu m).gasMenu j0 (π j0).1) ((expFrontierMenu m).dwellMenu j0 (π j0).2)
        ((expFrontierMenu m).planTissueSeq π k) = 0 := by
      change expFrontierModel.continuationRunningRisk (fun _ => (expFrontierMenu m).z j0.castSucc)
        (fun u => expFrontierModel.inspiredInert () ((expFrontierMenu m).z j0.castSucc))
        ((expFrontierMenu m).dwellMenu j0 (π j0).2) ((expFrontierMenu m).planTissueSeq π k) = 0
      exact hrun_zero _ _ hd0 (fun _ _ => ((expFrontierMenu m).hz_range j0.castSucc).1)
        (fun _ => expModel_q _) _ ih_rng
    have hr2 : expFrontierModel.transitRunningRisk ((expFrontierMenu m).z j0.castSucc)
        ((expFrontierMenu m).z j0.succ) ()
        (expFrontierModel.holdFlow ((expFrontierMenu m).z j0.castSucc) ()
          ((expFrontierMenu m).dwellMenu j0 (π j0).2) ((expFrontierMenu m).planTissueSeq π k)) =
        0 := by
      change expFrontierModel.continuationRunningRisk
        (fun s => (expFrontierMenu m).z j0.castSucc - expFrontierModel.zDotMax * s)
        (fun u => expFrontierModel.inspiredInert ()
          ((expFrontierMenu m).z j0.castSucc - expFrontierModel.zDotMax * u))
        (expFrontierModel.transitDuration ((expFrontierMenu m).z j0.castSucc)
          ((expFrontierMenu m).z j0.succ))
        (expFrontierModel.holdFlow ((expFrontierMenu m).z j0.castSucc) ()
          ((expFrontierMenu m).dwellMenu j0 (π j0).2) ((expFrontierMenu m).planTissueSeq π k)) = 0
      exact hrun_zero _ _ hdur (fun s hs => by
        have hzd1 : expFrontierModel.zDotMax = 1 := rfl
        have : s ≤ (expFrontierMenu m).z j0.castSucc - (expFrontierMenu m).z j0.succ := by
          simpa [DecompressionModel.transitDuration_def, hzd1] using hs.2
        linarith [((expFrontierMenu m).hz_range j0.succ).1])
        (fun _ => expModel_q _) _ (hhold_rng _ hd0)
    have hrisk0 : (expFrontierMenu m).layerRunningRisk j0 (π j0)
        ((expFrontierMenu m).planTissueSeq π k) = 0 := by
      rw [MenuInstance.layerRunningRisk_def, hr1, hr2, add_zero]
    refine ⟨hnext_exp, ⟨by rw [hnext_exp]; exact (Real.exp_pos _).le, by
      rw [hnext_exp]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.log_pos one_lt_two).le) (Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact add_nonneg ((expFrontierMenu m).hdwell_nonneg _ _) (div_nonneg
              (sub_nonneg.mpr ((expFrontierMenu m).hz_anti _)) expFrontierModel.hzDotMax.le)
          · exact le_rfl))⟩, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · exact ih_risk j hjk
    · exact (Fin.ext rfl : j = j0) ▸ hrisk0

private lemma expPlan_eval_eq (m : ℕ) (π : MenuPlan (expFrontierMenu m)) (lam : ℝ) :
    (expFrontierMenu m).evalLabelsFrom lam π 0 (0, expFrontierModel.pInit) (m + 1) =
      expSubsetLabel m (expPlanSubset m π) := by
  have htr : (∑ j : Fin (m + 1), expFrontierModel.transitDuration
      ((expFrontierMenu m).z j.castSucc) ((expFrontierMenu m).z j.succ)) = 1 := by
    have htel : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
        ∑ j : Fin N, (f j.castSucc - f j.succ) = f 0 - f (Fin.last N) := by
      intro N f; induction N with
      | zero => simp
      | succ N ih =>
        rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
        rw [ih (fun i => f i.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring
    have hzd : ∀ a b, expFrontierModel.transitDuration a b = a - b := fun a b => by
      change (a - b) / 1 = a - b; ring
    have hzend : (expFrontierMenu m).z (Fin.last (m + 1)) = 0 := (expFrontierMenu m).hz_end
    simp_rw [hzd]
    rw [htel (m + 1) (expFrontierMenu m).z, (expFrontierMenu m).hz_start, hzend]
    change (1 : ℝ) - 0 = 1; ring
  have hdw : (∑ j : Fin (m + 1), (expFrontierMenu m).dwellMenu j (π j).2) =
      expSubsetSum m (expPlanSubset m π) := by
    rw [Fin.sum_univ_succ]
    have h0 : (expFrontierMenu m).dwellMenu 0 (π 0).2 = 0 := rfl
    rw [h0, zero_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin m => k ∈ expPlanSubset m π)]
    have hz2 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ∉ expPlanSubset m π),
        (expFrontierMenu m).dwellMenu k.succ (π k.succ).2 = 0 := Finset.sum_eq_zero fun k hk => by
      have hk_lt : k.1 + 1 < (expFrontierMenu m).mDepths :=
        expFrontierMenu_mDepths m ▸ Nat.succ_lt_succ k.2
      have hne : k.1 + 1 ≠ 0 := Nat.succ_ne_zero k.1
      have hlt2 : (π ⟨k.1 + 1, hk_lt⟩).2.1 < 2 := by
        have h2 := (π ⟨k.1 + 1, hk_lt⟩).2.2; dsimp only [expFrontierMenu] at h2
        simpa [hne] using h2
      have hne1 : (π ⟨k.1 + 1, hk_lt⟩).2.1 ≠ 1 := fun h =>
        (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      have h0' : (π k.succ).2.1 = 0 := by change (π ⟨k.1 + 1, hk_lt⟩).2.1 = 0; omega
      dsimp only [expFrontierMenu]; simp [h0']
    rw [hz2, add_zero, expSubsetSum]
    refine Finset.sum_congr (by ext k; simp) fun k hk => ?_
    have hk_lt : k.1 + 1 < (expFrontierMenu m).mDepths :=
      expFrontierMenu_mDepths m ▸ Nat.succ_lt_succ k.2
    have h1 : (π ⟨k.1 + 1, hk_lt⟩).2.1 = 1 := (Finset.mem_filter.mp hk).2
    have hne : (k.succ : Fin (m + 1)).1 ≠ 0 := by simp
    have hne0 : (π k.succ).2.1 ≠ 0 := by change (π ⟨k.1 + 1, hk_lt⟩).2.1 ≠ 0; omega
    dsimp only [expFrontierMenu]
    simp only [ite_eq_right_iff.mpr (fun h => absurd h hne),
      ite_eq_right_iff.mpr (fun h => absurd h hne0)]; rfl
  have hdur_sum : (∑ j : Fin (m + 1), (expFrontierMenu m).layerDuration j (π j)) =
      1 + expSubsetSum m (expPlanSubset m π) := by
    simp only [MenuInstance.layerDuration_def, Finset.sum_add_distrib, htr, hdw, add_comm]
  have ⟨hst_exp, _, hrun⟩ := expPlan_state_and_risk m π (m + 1) le_rfl
  have hsum_all : (∑ j : Fin (m + 1), if j.1 < m + 1 then
      (expFrontierMenu m).layerDuration j (π j) else 0) =
      1 + expSubsetSum m (expPlanSubset m π) := by
    rw [← hdur_sum]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr (fun h => absurd j.2 h)
  have htis_end : (expFrontierMenu m).planTissueSeq π (m + 1) 0 =
      (1 / 2 : ℝ) * Real.exp (-(Real.log 2) * expSubsetSum m (expPlanSubset m π)) := by
    rw [hst_exp, hsum_all, mul_add, Real.exp_add, neg_mul, mul_one, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hev := evalLabelsFrom_zero_plan (expFrontierMenu m) lam π (m + 1) le_rfl
  ext i
  · have h1 := hev.1; rw [hev.2] at h1
    have hzd : (∑ j : Fin (m + 1), if j.1 < m + 1 then (expFrontierMenu m).layerRunningRisk j (π j)
        ((expFrontierMenu m).planTissueSeq π j.1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [ite_eq_left_iff.mpr (fun h => absurd j.2 h), hrun j j.2]
    rw [hzd, zero_add, hsum_all] at h1; exact add_right_cancel h1
  · fin_cases i; rw [hev.2]; exact htis_end

private lemma expPlan_succ_snd (m : ℕ) (A : Finset (Fin m)) (k : Fin m)
    (hk : k.1 + 1 < (expFrontierMenu m).mDepths) :
    (expPlan m A ⟨k.1 + 1, hk⟩).2.1 = if k ∈ A then 1 else 0 := by
  simp only [expPlan]; rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k.1))]
  have hk_eq : (⟨k.1 + 1 - 1, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel k.1 1)
  dsimp only; rw [hk_eq]

private lemma expPlanSubset_expPlan (m : ℕ) (A : Finset (Fin m)) :
    expPlanSubset m (expPlan m A) = A := by
  ext k; simp only [expPlanSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [expPlan_succ_snd]; split_ifs with hA <;> simp [hA]

/-- **Exponential exact tissue label frontier (`prop:exponential-labels`)**: all `2^m` subset
labels are pairwise nondominated (`C_A < C_{A'} ↔ P_{A'} < P_A`), and all `2^m` survive in
`prunedLayerLabels (expFrontierMenu m) lam (m + 1)`. -/
theorem expFrontier_pairwise_nondominated (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ A A' : Finset (Fin m), A ≠ A' →
      ¬ LabelDominates (expSubsetLabel m A) (expSubsetLabel m A')) ∧
    (∀ A A' : Finset (Fin m), expSubsetSum m A < expSubsetSum m A' →
      (expSubsetLabel m A).1 < (expSubsetLabel m A').1 ∧
      (expSubsetLabel m A').2 0 < (expSubsetLabel m A).2 0) ∧
    (∀ A : Finset (Fin m), expSubsetLabel m A ∈ prunedLayerLabels (expFrontierMenu m) lam (m + 1)) ∧
    (prunedLayerLabels (expFrontierMenu m) lam (m + 1)).length = 2 ^ m := by
  have hstrict : ∀ A A' : Finset (Fin m), expSubsetSum m A < expSubsetSum m A' →
      (expSubsetLabel m A).1 < (expSubsetLabel m A').1 ∧
      (expSubsetLabel m A').2 0 < (expSubsetLabel m A).2 0 := fun A A' hlt =>
    ⟨by simp [expSubsetLabel, hlt], mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left hlt (neg_lt_zero.mpr (Real.log_pos one_lt_two)))) (by norm_num)⟩
  have hnondom : ∀ A A' : Finset (Fin m), A ≠ A' →
      ¬ LabelDominates (expSubsetLabel m A) (expSubsetLabel m A') := by
    intro A A' hne hdom
    rcases lt_or_gt_of_ne (fun h => hne (expSubsetSum_injective m h)) with hlt | hgt
    · exact not_le_of_gt (hstrict A A' hlt).2 (hdom.2 0)
    · exact not_le_of_gt (hstrict A' A hgt).1 hdom.1
  have hmem_pr : ∀ A : Finset (Fin m),
      expSubsetLabel m A ∈ prunedLayerLabels (expFrontierMenu m) lam (m + 1) := by
    intro A
    have hmem_ex : expSubsetLabel m A ∈ exactLayerLabels (expFrontierMenu m) lam (m + 1) :=
      (exactLayerLabels_iff_exists_plan _ lam (m + 1) le_rfl _).mpr
        ⟨expPlan m A, by rw [expPlan_eval_eq, expPlanSubset_expPlan]⟩
    obtain ⟨L₁, hL₁_pr, hdom⟩ :=
      (prunedLayerLabels_exact (expFrontierMenu m) hlam).2.1 (m + 1) le_rfl _ hmem_ex
    obtain ⟨π, hπ⟩ := (exactLayerLabels_iff_exists_plan _ lam (m + 1) le_rfl L₁).mp
      ((prunedLayerLabels_exact (expFrontierMenu m) hlam).1 (m + 1) le_rfl L₁ hL₁_pr).1
    rw [expPlan_eval_eq] at hπ; subst hπ
    by_cases heq : expPlanSubset m π = A
    · rw [← heq]; exact hL₁_pr
    · exact absurd hdom (hnondom _ _ heq)
  have hnodup : (prunedLayerLabels (expFrontierMenu m) lam (m + 1)).Nodup := by
    rw [prunedLayerLabels_succ _ _ (Nat.lt_succ_self m)]; exact (pruneLabels_spec _).2.2.2
  have hfin_eq : (prunedLayerLabels (expFrontierMenu m) lam (m + 1)).toFinset =
      (Finset.univ : Finset (Finset (Fin m))).image (expSubsetLabel m) := by
    ext L; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => by
      obtain ⟨π, hπ⟩ := (exactLayerLabels_iff_exists_plan _ lam (m + 1) le_rfl L).mp
        ((prunedLayerLabels_exact (expFrontierMenu m) hlam).1 (m + 1) le_rfl L h).1
      exact ⟨expPlanSubset m π, (expPlan_eval_eq m π lam).symm.trans hπ⟩,
      fun ⟨A, hA⟩ => hA ▸ hmem_pr A⟩
  have hinj_lbl : Function.Injective (expSubsetLabel m) := fun A B h => by
    by_contra hne; exact hnondom A B hne (h ▸ labelDominates_refl _)
  have hlen : (prunedLayerLabels (expFrontierMenu m) lam (m + 1)).length = 2 ^ m := by
    rw [← List.toFinset_card_of_nodup hnodup, hfin_eq,
      Finset.card_image_of_injective _ hinj_lbl, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  exact ⟨hnondom, hstrict, hmem_pr, hlen⟩

/-- Canonical binary encoding bit-length `N(m) = ∑_{j=1}^m (j + 1) = m(m + 3)/2` (`Θ(m^2)`),
giving frontier size `2^m ≥ 2^√(N/2)` (`2^Ω(√N)`). -/
theorem expFrontier_encoding_length (m : ℕ) :
    (∑ j : Fin m, (j.1 + 2)) = m * (m + 3) / 2 ∧
    m ^ 2 ≤ 2 * (m * (m + 3) / 2) ∧
    (1 ≤ m → m * (m + 3) / 2 ≤ 2 * m ^ 2) ∧
    (1 ≤ m → (2 : ℝ) ^ Real.sqrt (((m * (m + 3) / 2 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ m) := by
  have hdiv (n : ℕ) : 2 * (n * (n + 3) / 2) = n * (n + 3) :=
    Nat.mul_div_cancel' <| by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 3), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
  have hsum : (∑ j : Fin m, (j.1 + 2)) = m * (m + 3) / 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      exact Nat.mul_left_cancel (by decide : 0 < 2) (by rw [mul_add, hdiv m, hdiv (m + 1)]; ring)
  refine ⟨hsum, by rw [hdiv m]; nlinarith,
    fun hm => Nat.le_of_mul_le_mul_left (by rw [hdiv m]; nlinarith) (by decide : 0 < 2),
    fun hm => ?_⟩
  have hle : ((m * (m + 3) / 2 : ℕ) : ℝ) / 2 ≤ (m : ℝ) ^ 2 := by
    have hreal : ((m * (m + 3) / 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_of_mul_le_mul_left (by rw [hdiv m]; nlinarith) (by decide : 0 < 2)
    linarith
  have hsqrt := (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg m)])
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le one_le_two hsqrt

/-- **Unique scalarization realization (`prop:exponential-labels`, part 4)**: for every subset
`A : Finset (Fin m)` and `λ_A = e^{k s_A} / (k / 2)` (`k = log 2`), `s ↦ s + λ_A (1/2) e^{-ks}`
is strictly convex with unique global minimum at `s = s_A`, so `expPlan m A` is uniquely optimal in
`expFrontierMenu m` for `λ = λ_A`. -/
theorem expFrontier_unique_scalar_optimal (m : ℕ) (A : Finset (Fin m)) :
    let k := Real.log 2
    let lamA := Real.exp (k * expSubsetSum m A) / (k * (1 / 2 : ℝ))
    let f : ℝ → ℝ := fun s => s + lamA * ((1 / 2 : ℝ) * Real.exp (-k * s))
    0 < lamA ∧ StrictConvexOn ℝ Set.univ f ∧
    (∀ s : ℝ, s ≠ expSubsetSum m A → f (expSubsetSum m A) < f s) ∧
    (∀ π : MenuPlan (expFrontierMenu m), π ≠ expPlan m A →
      (expFrontierMenu m).planScalarCost lamA (expPlan m A) <
        (expFrontierMenu m).planScalarCost lamA π) := by
  intro k lamA f
  have hk_pos : 0 < k := Real.log_pos one_lt_two
  have hlam_pos : 0 < lamA := by positivity
  have hsc : StrictConvexOn ℝ Set.univ f := by
    have hd (s : ℝ) :
        HasDerivAt f (1 + lamA * ((1 / 2 : ℝ) * (-k * Real.exp (-k * s)))) s := by
      convert (hasDerivAt_id' s).fun_add
        (((((hasDerivAt_id' s).const_mul (-k)).exp).const_mul (1 / 2 : ℝ)).const_mul lamA)
        using 1
      ring
    refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) fun s₁ s₂ hlt => ?_
    rw [(hd s₁).deriv, (hd s₂).deriv]
    have hexp := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hlt (neg_lt_zero.mpr hk_pos))
    have hc : 0 < lamA * (1 / 2 : ℝ) * k := by positivity
    nlinarith
  have hmin : ∀ s : ℝ, s ≠ expSubsetSum m A → f (expSubsetSum m A) < f s := by
    intro s hsne
    have hsimp (x : ℝ) : lamA * ((1 / 2 : ℝ) * Real.exp (-k * x)) =
        Real.exp (-k * (x - expSubsetSum m A)) / k := by
      have hexp : Real.exp (k * expSubsetSum m A) * Real.exp (-k * x) =
          Real.exp (-k * (x - expSubsetSum m A)) := by rw [← Real.exp_add]; congr 1; ring
      dsimp only [lamA]; rw [← hexp]; field_simp
    have hsub : f s - f (expSubsetSum m A) =
        (Real.exp (-k * (s - expSubsetSum m A)) - (1 - k * (s - expSubsetSum m A))) / k := by
      dsimp only [f]; rw [hsimp s, hsimp (expSubsetSum m A), sub_self, mul_zero, Real.exp_zero]
      field_simp; ring
    have hnum_pos : 0 < Real.exp (-k * (s - expSubsetSum m A)) - (1 - k * (s - expSubsetSum m A)) :=
      by linarith [Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hk_pos.ne')
        (sub_ne_zero.mpr hsne))]
    linarith [div_pos hnum_pos hk_pos]
  have hplan_cost (π : MenuPlan (expFrontierMenu m)) :
      (expFrontierMenu m).planScalarCost lamA π = 1 + f (expSubsetSum m (expPlanSubset m π)) := by
    have hev := (evalLabelsFrom_zero_plan (expFrontierMenu m) lamA π (m + 1) le_rfl).1
    have hsc' : (expFrontierMenu m).planScalarCost lamA π =
        ((expFrontierMenu m).evalLabelsFrom lamA π 0 (0, expFrontierModel.pInit) (m + 1)).1 +
          lamA * expFrontierModel.psi
            ((expFrontierMenu m).evalLabelsFrom lamA π 0
              (0, expFrontierModel.pInit) (m + 1)).2 := by
      rw [hev]
      simp only [MenuInstance.planScalarCost_def, MenuInstance.planDuration_def,
        MenuInstance.planExactRisk_def, exactPathRisk_def, MenuInstance.planTissueSeq_def]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => (ite_eq_left_iff.mpr fun h => absurd j.2 h).symm
      · congr 2
        exact Finset.sum_congr rfl fun j _ => (ite_eq_left_iff.mpr fun h => absurd j.2 h).symm
    rw [hsc', expPlan_eval_eq m π lamA]; change (1 + expSubsetSum m (expPlanSubset m π)) +
      lamA * ((1 / 2 : ℝ) * Real.exp (-(Real.log 2) * expSubsetSum m (expPlanSubset m π))) = _
    dsimp only [f, k]; ring
  refine ⟨hlam_pos, hsc, hmin, fun π hne => ?_⟩
  have hsub_ne : expPlanSubset m π ≠ A := by
    intro heq; apply hne; funext j
    rcases j with ⟨_ | idx, hj⟩
    · have hg1 : (π ⟨0, hj⟩).1.1 < 1 := (π ⟨0, hj⟩).1.2
      have hg2 : (expPlan m A ⟨0, hj⟩).1.1 < 1 := (expPlan m A ⟨0, hj⟩).1.2
      have hd1 : (π ⟨0, hj⟩).2.1 < 1 := (π ⟨0, hj⟩).2.2
      have hd2 : (expPlan m A ⟨0, hj⟩).2.1 < 1 := (expPlan m A ⟨0, hj⟩).2.2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · have hj' : idx + 1 < m + 1 := expFrontierMenu_mDepths m ▸ hj
      have hne0 : (idx + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero idx
      have hk_in : (⟨idx, by omega⟩ : Fin m) ∈ expPlanSubset m π ↔
          (⟨idx, by omega⟩ : Fin m) ∈ A := by rw [heq]
      simp only [expPlanSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hk_in
      have hg1 : (π ⟨idx + 1, hj⟩).1.1 < 1 := (π ⟨idx + 1, hj⟩).1.2
      have hg2 : (expPlan m A ⟨idx + 1, hj⟩).1.1 < 1 := (expPlan m A ⟨idx + 1, hj⟩).1.2
      have h2 : (expFrontierMenu m).mCard ⟨idx + 1, hj⟩ = 2 := by
        dsimp only [expFrontierMenu]; exact ite_eq_right_iff.mpr fun h0 => absurd h0 hne0
      have hd1 : (π ⟨idx + 1, hj⟩).2.1 < 2 := lt_of_lt_of_eq (π ⟨idx + 1, hj⟩).2.2 h2
      refine Prod.ext (Fin.ext (by omega)) (Fin.ext ?_)
      rw [expPlan_succ_snd m A ⟨idx, by omega⟩ hj]; split_ifs with hA
      · exact hk_in.mpr hA
      · have hnot : (π ⟨idx + 1, hj⟩).2.1 ≠ 1 := fun h => hA (hk_in.mp h); omega
  rw [hplan_cost (expPlan m A), hplan_cost π, expPlanSubset_expPlan]
  linarith [hmin _ fun hs => hsub_ne (expSubsetSum_injective m hs)]

end ExponentialLabels

end Papers.arxiv_2510_17551
end
