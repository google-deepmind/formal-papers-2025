module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2512_16696.LowerAlgorithm
public import Papers.arxiv_2512_16696.UpperAlgorithm

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Matrix

/-!
# Worst-Case Extreme-Point Iteration Examples

This module formalizes the family of three-state parabolic credal Markov sets `worstCaseCredal m`
having `m` extreme points and proves under standard Lean axioms that both the iterative upper
hitting-probability algorithm (for target `{1}`) and the iterative lower hitting-probability
algorithm (for target `{2}`), when initialized at `parabolaMatrix 0`, uniquely cycle through all
`m` extreme points `parabolaMatrix 0, …, parabolaMatrix (m - 1)` before stabilizing at step
`m - 1`. This establishes the sharpness of the finite extreme-point iteration bounds in
`UpperAlgorithm` and `LowerAlgorithm`.

## Main declarations

- `Papers.«arxiv-2512.16696».worstCaseCredal`,
  `Papers.«arxiv-2512.16696».parabolaMatrix_injective`,
  `Papers.«arxiv-2512.16696».isCredalMarkovSet_worstCaseCredal`,
  `Papers.«arxiv-2512.16696».extremePoints_worstCaseCredal`,
  `Papers.«arxiv-2512.16696».ncard_extremePoints_worstCaseCredal`: the `m`-generator parabolic
  credal Markov set on `Fin 3` and the characterization and cardinality `m` of its extreme points.
- `Papers.«arxiv-2512.16696».hitProb_parabolaMatrix_target_one`,
  `Papers.«arxiv-2512.16696».nonUpperReach_worstCaseCredal_target_one`,
  `Papers.«arxiv-2512.16696».mulVec_hitProb_target_one_le_and_eq_iff`,
  `Papers.«arxiv-2512.16696».worstCaseSeqMat`, `Papers.«arxiv-2512.16696».worstCaseUpperProb`,
  `Papers.«arxiv-2512.16696».isUpperExtremeAlgoSeq_worstCaseUpper`,
  `Papers.«arxiv-2512.16696».upperHitProb_worstCaseCredal_target_one`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.eq_worstCaseUpper`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.worstCaseUpper_tightness`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.isLeast_stabilization_worstCaseUpper`: upper
  algorithm worst-case trajectory, uniqueness, exhaustion of all `m` extreme points, and exact
  stabilization at `m - 1`.
- `Papers.«arxiv-2512.16696».hitProb_parabolaMatrix_target_two`,
  `Papers.«arxiv-2512.16696».nonLowerReach_worstCaseCredal_target_two`,
  `Papers.«arxiv-2512.16696».le_mulVec_hitProb_target_two_and_eq_iff`,
  `Papers.«arxiv-2512.16696».worstCaseLowerProb`,
  `Papers.«arxiv-2512.16696».isLowerAlgoSeq_worstCaseLower`,
  `Papers.«arxiv-2512.16696».lowerHitProb_worstCaseCredal_target_two`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.eq_worstCaseLower`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.worstCaseLower_tightness`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.isLeast_stabilization_worstCaseLower`: analogous
  lower algorithm worst-case trajectory, uniqueness, and exact stabilization at `m - 1`.

## Source correspondence

- `main.tex` (`arXiv:2512.16696v2`, Section 5.3, lines 1496–1571):
  - `\label{ex:worstcase}` credal set `𝒯(m)` (lines 1496–1510): `worstCaseCredal`,
    `isCredalMarkovSet_worstCaseCredal`, `extremePoints_worstCaseCredal`,
    `ncard_extremePoints_worstCaseCredal`.
  - Upper algorithm `argmax` derivation and `m`-step cycling (lines 1549–1570):
    `hitProb_parabolaMatrix_target_one`, `mulVec_hitProb_target_one_le_and_eq_iff`,
    `isUpperExtremeAlgoSeq_worstCaseUpper`, `IsUpperAlgoSeq.worstCaseUpper_tightness`.
  - Lower algorithm analogue (line 1571): `hitProb_parabolaMatrix_target_two`,
    `le_mulVec_hitProb_target_two_and_eq_iff`, `isLowerAlgoSeq_worstCaseLower`,
    `IsLowerAlgoSeq.worstCaseLower_tightness`.
-/

public section

namespace Papers.arxiv_2512_16696

open Filter Set
open scoped Matrix Topology Papers.arxiv_2512_16696

/-! ### 1. Finite `m`-Extreme-Point Parabolic Credal Set -/

/-- Finite `m`-generator parabolic credal set on `Fin 3`, defined as the convex hull of
`{parabolaMatrix k | k < m}`. -/
noncomputable def worstCaseCredal (m : ℕ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  convexHull ℝ (parabolaMatrix '' {k : ℕ | k < m})

theorem worstCaseCredal_def (m : ℕ) :
    worstCaseCredal m = convexHull ℝ (parabolaMatrix '' {k : ℕ | k < m}) := by rfl

private lemma eq_of_inv_two_pow_succ_eq {j k : ℕ}
    (h : (2⁻¹ : ℝ) ^ (j + 1) = (2⁻¹ : ℝ) ^ (k + 1)) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_right_of_lt_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (Nat.add_lt_add_right hlt 1)).ne h.symm
  · exact (pow_lt_pow_right_of_lt_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (Nat.add_lt_add_right hgt 1)).ne h

private lemma absorbing_mem_nonReachSet' {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin 3)) {i : Fin 3} {A : Set (Fin 3)} (hiA : i ∉ A)
    (hloop : ∀ j : Fin 3, M i j = if j = i then 1 else 0) : i ∈ nonReachSet M A := by
  rw [mem_nonReachSet_iff_forall_pow_eq_zero hM]
  refine ⟨hiA, fun y hyA n ↦ ?_⟩
  have hpow : ∀ (k : ℕ) (j : Fin 3), (M ^ k) i j = if j = i then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro j; by_cases h : i = j <;> simp [h, eq_comm]
    | succ k ih => intro j; rw [pow_succ, Matrix.mul_apply]; simp [ih, hloop j]
  simp [hpow n y, show y ≠ i from fun h ↦ hiA (h ▸ hyA)]

/-- The sequence `parabolaMatrix : ℕ → Matrix (Fin 3) (Fin 3) ℝ` is injective. -/
theorem parabolaMatrix_injective : Function.Injective parabolaMatrix := fun _ _ hjk ↦ by
  have h01 := congrFun (congrFun hjk 0) 1
  simp only [parabolaMatrix_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h01
  exact eq_of_inv_two_pow_succ_eq h01

private lemma parabolaMatrix_mem_rowStochastic_and_rows (k : ℕ) :
    parabolaMatrix k ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      parabolaMatrix k 1 = ![0, 1, 0] ∧ parabolaMatrix k 2 = ![0, 0, 1] := by
  have ht_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 / 2 := calc
    (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ k * (1 / 2) := by rw [pow_succ]; norm_num
    _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 2 := one_mul _
  refine ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
    by ext j; fin_cases j <;> simp [parabolaMatrix_def],
    by ext j; fin_cases j <;> simp [parabolaMatrix_def]⟩
  · rw [parabolaMatrix_def]; dsimp only [Matrix.of_apply]
    split_ifs <;> [nlinarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) by positivity]; positivity;
      positivity; exact zero_le_one; exact le_rfl]
  · (fin_cases i <;> simp [parabolaMatrix_def, Fin.sum_univ_three]); ring

private lemma worstCaseCredal_rows {m : ℕ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ worstCaseCredal m) :
    M ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ M 1 = ![0, 1, 0] ∧ M 2 = ![0, 0, 1] := by
  rw [worstCaseCredal_def] at hM
  refine convexHull_min
    (t := {N | N ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ N 1 = ![0, 1, 0] ∧ N 2 = ![0, 0, 1]})
    (by rintro _ ⟨k, -, rfl⟩; exact parabolaMatrix_mem_rowStochastic_and_rows k)
    (fun A hA B hB a b ha hb hab ↦ ⟨Matrix.convex_rowStochastic hA.1 hB.1 ha hb hab,
      by ext j; simp [congrFun hA.2.1 j, congrFun hB.2.1 j, ← add_mul, hab],
      by ext j; simp [congrFun hA.2.2 j, congrFun hB.2.2 j, ← add_mul, hab]⟩) hM

/-- For every `m ≥ 1`, `worstCaseCredal m` is a credal Markov set on `Fin 3`. -/
theorem isCredalMarkovSet_worstCaseCredal {m : ℕ} (hm : 1 ≤ m) :
    IsCredalMarkovSet (worstCaseCredal m) := by
  rw [isCredalMarkovSet_iff]
  refine ⟨fun _ hM ↦ (worstCaseCredal_rows hM).1,
    ⟨parabolaMatrix 0, by rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨0, hm, rfl⟩⟩,
    by rw [worstCaseCredal_def]
       exact ((Set.finite_lt_nat m).image parabolaMatrix).isCompact_convexHull ℝ,
    by rw [worstCaseCredal_def]; exact convex_convexHull ℝ _, ?_⟩
  rw [hasSeparatelySpecifiedRows_def]; intro F hF
  have heq : Matrix.of (fun x y ↦ F x x y) = F 0 := by
    ext x y; fin_cases x <;> [rfl;
      simp [(worstCaseCredal_rows (hF 1)).2.1, (worstCaseCredal_rows (hF 0)).2.1];
      simp [(worstCaseCredal_rows (hF 2)).2.2, (worstCaseCredal_rows (hF 0)).2.2]]
  rw [heq]; exact hF 0

private lemma worstCaseCredal_unique_max {m k : ℕ} (hk : k < m) (f : Fin 3 → ℝ)
    (hgen : ∀ j < m, (parabolaMatrix j *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 ∧
      ((parabolaMatrix k *ᵥ f) 0 ≤ (parabolaMatrix j *ᵥ f) 0 → j = k)) :
    (∀ M ∈ worstCaseCredal m, (M *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 ∧
      ((M *ᵥ f) 0 = (parabolaMatrix k *ᵥ f) 0 ↔ M = parabolaMatrix k)) ∧
      parabolaMatrix k ∈ (worstCaseCredal m).extremePoints ℝ := by
  have hmax : ∀ M ∈ worstCaseCredal m, (M *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 ∧
      ((M *ᵥ f) 0 = (parabolaMatrix k *ᵥ f) 0 ↔ M = parabolaMatrix k) := fun M hM ↦ by
    rw [worstCaseCredal_def] at hM
    obtain ⟨ι, hfin_ι, z, w, hzK, -, hw_pos, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hM
    let _ : Fintype ι := hfin_ι
    have hlin : ((∑ i : ι, w i • z i) *ᵥ f) 0 = ∑ i : ι, w i * (z i *ᵥ f) 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    have hle_i : ∀ i : ι, (z i *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 := fun i ↦ by
      obtain ⟨j, hj, hzj⟩ := hzK (mem_range_self i); exact hzj ▸ (hgen j hj).1
    have hle : ∑ i : ι, w i * (z i *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 := calc
      ∑ i : ι, w i * (z i *ᵥ f) 0 ≤ ∑ i : ι, w i * (parabolaMatrix k *ᵥ f) 0 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle_i i) (hw_pos i).le
      _ = (parabolaMatrix k *ᵥ f) 0 := by rw [← Finset.sum_mul, hw1, one_mul]
    rw [hlin]; refine ⟨hle, ⟨fun heq ↦ ?_, fun hEq ↦ by rw [← hlin, hEq]⟩⟩
    have hsum0 : ∑ i : ι, w i * ((parabolaMatrix k *ᵥ f) 0 - (z i *ᵥ f) 0) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]; linarith
    have hzi : ∀ i : ι, z i = parabolaMatrix k := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (hw_pos a).le (sub_nonneg.mpr (hle_i a))).mp hsum0 i (Finset.mem_univ i)
      obtain ⟨j, hj, hzj⟩ := hzK (mem_range_self i)
      have hsub := (mul_eq_zero.mp hi0).resolve_left (hw_pos i).ne'
      rw [← hzj, (hgen j hj).2 (by rw [hzj]; linarith)]
    calc ∑ i : ι, w i • z i = ∑ i : ι, w i • parabolaMatrix k :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hzi i]
      _ = (∑ i : ι, w i) • parabolaMatrix k := Finset.sum_smul.symm
      _ = parabolaMatrix k := by rw [hw1, one_smul]
  refine ⟨hmax, ⟨by rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨k, hk, rfl⟩,
    fun A hA B hB hseg ↦ ?_⟩⟩
  rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hseg
  have hc := congrArg (fun M ↦ (M *ᵥ f) 0) hcomb
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hc
  exact (hmax A hA).2.mp (by nlinarith [(hmax A hA).1, (hmax B hB).1])

private lemma parabolaMatrix_mulVec_inv_zero (n : ℕ) {v : ℝ} (hv : 1 + v ≠ 0) :
    (parabolaMatrix n *ᵥ ![1 / (1 + v), 1, 0]) 0 =
      (1 + (2⁻¹ : ℝ) ^ (n + 1) * v - ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2) / (1 + v) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; dsimp
  simp only [parabolaMatrix_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  field_simp [hv]; ring

private lemma parabolaMatrix_strict_max_gen (j k : ℕ) :
    let f : Fin 3 → ℝ := ![1 / (1 + (2⁻¹ : ℝ) ^ k), 1, 0]
    (parabolaMatrix k *ᵥ f) 0 - (parabolaMatrix j *ᵥ f) 0 =
      ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 / (1 + (2⁻¹ : ℝ) ^ k) := by
  have hv : 1 + (2⁻¹ : ℝ) ^ k ≠ 0 := by positivity
  have htk : (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ k / 2 := by rw [pow_succ]; ring
  dsimp only; rw [parabolaMatrix_mulVec_inv_zero k hv, parabolaMatrix_mulVec_inv_zero j hv, htk]
  field_simp [hv]; ring

/-- The extreme points of `worstCaseCredal m` are precisely `{parabolaMatrix k | k < m}`. -/
theorem extremePoints_worstCaseCredal (m : ℕ) :
    (worstCaseCredal m).extremePoints ℝ = parabolaMatrix '' {k : ℕ | k < m} := by
  refine Subset.antisymm (by rw [worstCaseCredal_def]; exact extremePoints_convexHull_subset) ?_
  rintro _ ⟨k, hk, rfl⟩
  refine (worstCaseCredal_unique_max hk ![1 / (1 + (2⁻¹ : ℝ) ^ k), 1, 0] fun j _ ↦ ?_).2
  have hdiff := parabolaMatrix_strict_max_gen j k
  have hv1_pos : 0 < 1 + (2⁻¹ : ℝ) ^ k := by positivity
  have hnn : 0 ≤ ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 / (1 + (2⁻¹ : ℝ) ^ k) :=
    div_nonneg (sq_nonneg _) hv1_pos.le
  refine ⟨by linarith, fun hge ↦ eq_of_inv_two_pow_succ_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp (le_antisymm (by linarith) hnn)).resolve_right hv1_pos.ne')))⟩

/-- The set of extreme points of `worstCaseCredal m` is finite. -/
theorem finite_extremePoints_worstCaseCredal (m : ℕ) :
    ((worstCaseCredal m).extremePoints ℝ).Finite := by
  rw [extremePoints_worstCaseCredal]; exact (Set.finite_lt_nat m).image parabolaMatrix

/-- The set `worstCaseCredal m` has exactly `m` extreme points. -/
theorem ncard_extremePoints_worstCaseCredal (m : ℕ) :
    ((worstCaseCredal m).extremePoints ℝ).ncard = m := by
  have hset : {k : ℕ | k < m} = (Finset.range m : Set ℕ) := by ext k; simp
  rw [extremePoints_worstCaseCredal, Set.ncard_image_of_injective _ parabolaMatrix_injective,
    hset, Set.ncard_coe_finset, Finset.card_range]

/-! ### 2. Upper Algorithm Worst-Case Tightness on Target `{1}` -/

/-- Under `parabolaMatrix k`, the set of states not reaching target `{1}` is `{2}`. -/
theorem nonReachSet_parabolaMatrix_target_one (k : ℕ) :
    nonReachSet (parabolaMatrix k) {1} = {2} := by
  obtain ⟨hk_stoch, -, hk2⟩ := parabolaMatrix_mem_rowStochastic_and_rows k
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr ?_)
  · fin_cases x
    · have hpos : 0 < (parabolaMatrix k ^ 1) 0 1 := by rw [pow_one, parabolaMatrix_def]; simp
      exact False.elim (hpos.ne'
        (((mem_nonReachSet_iff_forall_pow_eq_zero hk_stoch).mp hx).2 1 (mem_singleton 1) 1))
    · exact absurd (mem_singleton (1 : Fin 3)) hx.1
    · exact mem_singleton 2
  · exact absorbing_mem_nonReachSet' hk_stoch (by simp) fun j ↦ by
      have := congrFun hk2 j; fin_cases j <;> simpa using this

/-- On `worstCaseCredal m` (`1 ≤ m`), the set of states not upper reaching `{1}` is `{2}`. -/
theorem nonUpperReach_worstCaseCredal_target_one {m : ℕ} (hm : 1 ≤ m) :
    nonUpperReach (worstCaseCredal m) {1} = {2} := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have h0_mem : parabolaMatrix 0 ∈ worstCaseCredal m := by
    rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨0, hm, rfl⟩
  refine Subset.antisymm
    ((nonUpperReach_subset_nonReachSet hC.subset_rowStochastic h0_mem {1}).trans_eq
      (nonReachSet_parabolaMatrix_target_one 0))
    (singleton_subset_iff.mpr ?_)
  rw [hC.nonUpperReach_eq_biInter_nonReachSet, mem_iInter₂]; intro M hM
  obtain ⟨hM_stoch, -, hM2⟩ := worstCaseCredal_rows hM
  exact absorbing_mem_nonReachSet' hM_stoch (by simp) fun j ↦ by
    have := congrFun hM2 j; fin_cases j <;> simpa using this

/-- Precise hitting probability vector of target `{1}` under `parabolaMatrix k` in `2⁻¹`-power
form. -/
theorem hitProb_parabolaMatrix_target_one_eq_inv (k : ℕ) :
    hitProb (parabolaMatrix k) {1} = ![1 / (1 + (2⁻¹ : ℝ) ^ (k + 1)), 1, 0] := by
  obtain ⟨hk_stoch, -, -⟩ := parabolaMatrix_mem_rowStochastic_and_rows k
  have h1 : hitProb (parabolaMatrix k) {1} 1 = 1 := hitProb_eq_one_of_mem _ (mem_singleton 1)
  have h2 : hitProb (parabolaMatrix k) {1} 2 = 0 :=
    (hitProb_eq_zero_iff_mem_nonReachSet hk_stoch).mpr
      (by rw [nonReachSet_parabolaMatrix_target_one]; exact mem_singleton 2)
  let q0 := hitProb (parabolaMatrix k) {1} 0
  have hb : q0 = parabolaMatrix k 0 0 * q0 + parabolaMatrix k 0 1 * 1 +
      parabolaMatrix k 0 2 * 0 := by
    have h := hitProb_apply_of_notMem hk_stoch (show (0 : Fin 3) ∉ ({1} : Set (Fin 3)) by simp)
    rwa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2] at h
  simp only [parabolaMatrix_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    mul_one, mul_zero, add_zero] at hb
  let t : ℝ := (2⁻¹ : ℝ) ^ (k + 1)
  have ht_pos : 0 < t := by positivity
  have ht1_ne : 1 + t ≠ 0 := by linarith
  have h0 : q0 = 1 / (1 + t) := by
    apply mul_left_cancel₀ (mul_ne_zero ht_pos.ne' ht1_ne)
    have hlin : t * (1 + t) * q0 = t := by
      change (2⁻¹ : ℝ) ^ (k + 1) * (1 + (2⁻¹ : ℝ) ^ (k + 1)) * q0 = (2⁻¹ : ℝ) ^ (k + 1)
      nlinarith [hb]
    rw [hlin]; field_simp [ht1_ne]
  ext x; fin_cases x <;> [exact h0; exact h1; exact h2]

/-- Precise hitting probability vector of target `{1}` under `parabolaMatrix k`:
`![2^(k + 1) / (2^(k + 1) + 1), 1, 0]`. -/
theorem hitProb_parabolaMatrix_target_one (k : ℕ) :
    hitProb (parabolaMatrix k) {1} =
      ![(2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) + 1), 1, 0] := by
  rw [hitProb_parabolaMatrix_target_one_eq_inv]; ext x; fin_cases x
  · dsimp; have : 0 < (2 : ℝ) ^ (k + 1) := by positivity
    rw [inv_pow]; field_simp
  · rfl
  · rfl

/-- Coordinate-`0` expansion of `parabolaMatrix j *ᵥ hitProb (parabolaMatrix k) {1}`. -/
theorem parabolaMatrix_mulVec_hitProb_target_one_zero (j k : ℕ) :
    (parabolaMatrix j *ᵥ hitProb (parabolaMatrix k) {1}) 0 =
      (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) + 1) +
        (2⁻¹ : ℝ) ^ (j + 1) * (1 / ((2 : ℝ) ^ (k + 1) + 1) -
          (2⁻¹ : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) + 1))) := by
  rw [hitProb_parabolaMatrix_target_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; dsimp
  simp only [parabolaMatrix_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have hden : (2 : ℝ) ^ (k + 1) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

private lemma step_max_gen_target_one {m k : ℕ} (hk : k < m) :
    let k' := min (k + 1) (m - 1)
    let p := hitProb (parabolaMatrix k) {1}
    ∀ j < m, (parabolaMatrix j *ᵥ p) 0 ≤ (parabolaMatrix k' *ᵥ p) 0 ∧
      ((parabolaMatrix k' *ᵥ p) 0 ≤ (parabolaMatrix j *ᵥ p) 0 → j = k') := by
  intro k' p j hj
  have hp_eq : p = ![1 / (1 + (2⁻¹ : ℝ) ^ (k + 1)), 1, 0] :=
    hitProb_parabolaMatrix_target_one_eq_inv k
  have hv1_pos : 0 < 1 + (2⁻¹ : ℝ) ^ (k + 1) := by positivity
  by_cases hlt : k + 1 < m
  · have hk' : k' = k + 1 := Nat.min_eq_left (Nat.le_sub_one_of_lt hlt)
    rw [hk', hp_eq]
    have hdiff := parabolaMatrix_strict_max_gen j (k + 1)
    have hnn : 0 ≤ ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (k + 2)) ^ 2 / (1 + (2⁻¹ : ℝ) ^ (k + 1)) :=
      div_nonneg (sq_nonneg _) hv1_pos.le
    refine ⟨by linarith, fun hge ↦ eq_of_inv_two_pow_succ_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp (le_antisymm (by linarith) hnn)).resolve_right hv1_pos.ne')))⟩
  · have hk' : k' = k := by dsimp only [k']; omega
    rw [hk', hp_eq]
    have htj_pos : 0 < (2⁻¹ : ℝ) ^ (j + 1) := by positivity
    have htk_le_tj : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ (j + 1) := by
      rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hlt_jk
      · exact le_rfl
      · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
          (Nat.add_lt_add_right hlt_jk 1)).le
    have hdiff : (parabolaMatrix k *ᵥ ![1 / (1 + (2⁻¹ : ℝ) ^ (k + 1)), 1, 0]) 0 -
        (parabolaMatrix j *ᵥ ![1 / (1 + (2⁻¹ : ℝ) ^ (k + 1)), 1, 0]) 0 =
        (2⁻¹ : ℝ) ^ (j + 1) * ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (k + 1)) /
          (1 + (2⁻¹ : ℝ) ^ (k + 1)) := by
      rw [parabolaMatrix_mulVec_inv_zero k hv1_pos.ne',
        parabolaMatrix_mulVec_inv_zero j hv1_pos.ne']
      field_simp [hv1_pos.ne']; ring
    have hnn : 0 ≤ (2⁻¹ : ℝ) ^ (j + 1) * ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (k + 1)) /
        (1 + (2⁻¹ : ℝ) ^ (k + 1)) :=
      div_nonneg (mul_nonneg htj_pos.le (sub_nonneg.mpr htk_le_tj)) hv1_pos.le
    refine ⟨by linarith, fun hge ↦ eq_of_inv_two_pow_succ_eq (sub_eq_zero.mp
      ((mul_eq_zero.mp ((div_eq_zero_iff.mp (le_antisymm (by linarith) hnn)).resolve_right
        hv1_pos.ne')).resolve_left htj_pos.ne'))⟩

private lemma worstCaseCredal_step_max_target_one {m k : ℕ} (hk : k < m)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ worstCaseCredal m) :
    let k' := min (k + 1) (m - 1)
    let p := hitProb (parabolaMatrix k) {1}
    (M *ᵥ p) 0 ≤ (parabolaMatrix k' *ᵥ p) 0 ∧
      ((M *ᵥ p) 0 = (parabolaMatrix k' *ᵥ p) 0 ↔ M = parabolaMatrix k') :=
  (worstCaseCredal_unique_max (show min (k + 1) (m - 1) < m by omega)
    (hitProb (parabolaMatrix k) {1}) (step_max_gen_target_one hk)).1 M hM

/-- For `k + 1 < m` and `M ∈ worstCaseCredal m`, `(M *ᵥ hitProb (parabolaMatrix k) {1}) 0` is
uniquely maximized at `M = parabolaMatrix (k + 1)`. -/
theorem mulVec_hitProb_target_one_le_and_eq_iff {m k : ℕ} (hk : k + 1 < m)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ worstCaseCredal m) :
    (M *ᵥ hitProb (parabolaMatrix k) {1}) 0 ≤
      (parabolaMatrix (k + 1) *ᵥ hitProb (parabolaMatrix k) {1}) 0 ∧
    ((M *ᵥ hitProb (parabolaMatrix k) {1}) 0 =
      (parabolaMatrix (k + 1) *ᵥ hitProb (parabolaMatrix k) {1}) 0 ↔
      M = parabolaMatrix (k + 1)) := by
  simpa [Nat.min_eq_left (Nat.le_sub_one_of_lt hk)] using
    worstCaseCredal_step_max_target_one (show k < m by omega) hM

/-- Canonical worst-case matrix trajectory `n ↦ parabolaMatrix (min n (m - 1))` on
`worstCaseCredal m`. -/
noncomputable def worstCaseSeqMat (m n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  parabolaMatrix (min n (m - 1))

theorem worstCaseSeqMat_def (m : ℕ) :
    worstCaseSeqMat m = fun n ↦ parabolaMatrix (min n (m - 1)) := by rfl

@[simp, grind =]
theorem worstCaseSeqMat_apply (m n : ℕ) :
    worstCaseSeqMat m n = parabolaMatrix (min n (m - 1)) := by rfl

/-- Canonical worst-case upper hitting-probability iterate sequence for target `{1}` on
`worstCaseCredal m`. -/
noncomputable def worstCaseUpperProb (m n : ℕ) : Fin 3 → ℝ :=
  hitProb (worstCaseSeqMat m n) {1}

theorem worstCaseUpperProb_def (m : ℕ) :
    worstCaseUpperProb m = fun n ↦ hitProb (worstCaseSeqMat m n) {1} := by rfl

@[simp, grind =]
theorem worstCaseUpperProb_apply (m n : ℕ) :
    worstCaseUpperProb m n = hitProb (worstCaseSeqMat m n) {1} := by rfl

private lemma parabolaMatrix_step_eq_upperTransOp {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    parabolaMatrix (min (k + 1) (m - 1)) *ᵥ hitProb (parabolaMatrix k) {1} =
      upperTransOp (worstCaseCredal m) (hitProb (parabolaMatrix k) {1}) := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  let k' := min (k + 1) (m - 1)
  let p := hitProb (parabolaMatrix k) {1}
  have hk'_mem : parabolaMatrix k' ∈ worstCaseCredal m := by
    rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨k', show k' < m by omega, rfl⟩
  refine le_antisymm (mulVec_le_upperTransOp hC.subset_rowStochastic hk'_mem p) fun x ↦ ?_
  rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_; rintro _ ⟨M, hM, rfl⟩
  fin_cases x
  · exact (worstCaseCredal_step_max_target_one hk hM).1
  · change M 1 ⬝ᵥ p ≤ parabolaMatrix k' 1 ⬝ᵥ p
    rw [(worstCaseCredal_rows hM).2.1, (worstCaseCredal_rows hk'_mem).2.1]
  · change M 2 ⬝ᵥ p ≤ parabolaMatrix k' 2 ⬝ᵥ p
    rw [(worstCaseCredal_rows hM).2.2, (worstCaseCredal_rows hk'_mem).2.2]

/-- For `1 ≤ m`, `(worstCaseSeqMat m, worstCaseUpperProb m)` is a valid extreme-point upper
algorithm trajectory on `worstCaseCredal m` for target `{1}`. -/
theorem isUpperExtremeAlgoSeq_worstCaseUpper {m : ℕ} (hm : 1 ≤ m) :
    IsUpperExtremeAlgoSeq (worstCaseCredal m) {1} (worstCaseSeqMat m) (worstCaseUpperProb m) := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have hmem_ext : ∀ n : ℕ, worstCaseSeqMat m n ∈ (worstCaseCredal m).extremePoints ℝ := fun n ↦ by
    rw [worstCaseSeqMat_apply, extremePoints_worstCaseCredal]
    exact ⟨min n (m - 1), show min n (m - 1) < m by omega, rfl⟩
  have hmem : ∀ n : ℕ, worstCaseSeqMat m n ∈ worstCaseCredal m :=
    fun n ↦ extremePoints_subset (hmem_ext n)
  have hopt : ∀ n : ℕ, worstCaseSeqMat m (n + 1) *ᵥ worstCaseUpperProb m n =
      upperTransOp (worstCaseCredal m) (worstCaseUpperProb m n) := fun n ↦ by
    have hmin_eq : min (n + 1) (m - 1) = min (min n (m - 1) + 1) (m - 1) := by omega
    rw [worstCaseSeqMat_apply, worstCaseUpperProb_apply, worstCaseSeqMat_apply, hmin_eq]
    exact parabolaMatrix_step_eq_upperTransOp hm (by omega)
  rw [isUpperExtremeAlgoSeq_iff, isUpperAlgoSeq_iff]
  refine ⟨⟨hmem 0, ?_, fun n ↦ ?_, fun n ↦ hmem (n + 1), hopt, fun n x hx_eq ↦ ?_⟩,
    fun n ↦ hmem_ext (n + 1)⟩
  · simp [nonReachSet_parabolaMatrix_target_one, nonUpperReach_worstCaseCredal_target_one hm]
  · rw [worstCaseUpperProb_apply]; exact isLeast_hitProb (hC.subset_rowStochastic (hmem n)) {1}
  · rw [← congrFun (hopt n) x] at hx_eq; fin_cases x <;> dsimp only
    · have hmin_eq : min (n + 1) (m - 1) = min (min n (m - 1) + 1) (m - 1) := by omega
      rw [worstCaseUpperProb_apply, worstCaseSeqMat_apply] at hx_eq
      have hEq_mat : worstCaseSeqMat m n = worstCaseSeqMat m (n + 1) := by
        rw [worstCaseSeqMat_apply m (n + 1), hmin_eq]
        exact (worstCaseCredal_step_max_target_one (k := min n (m - 1)) (by omega) (hmem n)).2.mp
          (by simpa [worstCaseSeqMat_apply, hmin_eq] using hx_eq)
      rw [hEq_mat]
    · exact (worstCaseCredal_rows (hmem (n + 1))).2.1.trans
        (worstCaseCredal_rows (hmem n)).2.1.symm
    · exact (worstCaseCredal_rows (hmem (n + 1))).2.2.trans
        (worstCaseCredal_rows (hmem n)).2.2.symm

/-- On `worstCaseCredal m` (`1 ≤ m`), the upper hitting probability vector of `{1}` equals
`![2^m / (2^m + 1), 1, 0]`. -/
theorem upperHitProb_worstCaseCredal_target_one {m : ℕ} (hm : 1 ≤ m) :
    upperHitProb (worstCaseCredal m) {1} = ![(2 : ℝ) ^ m / ((2 : ℝ) ^ m + 1), 1, 0] := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have hconst : ∀ k ≥ m - 1, worstCaseUpperProb m k =
      hitProb (parabolaMatrix (m - 1)) {1} := fun k hk ↦ by
    rw [worstCaseUpperProb_apply, worstCaseSeqMat_apply, Nat.min_eq_right hk]
  have hEq : upperHitProb (worstCaseCredal m) {1} = hitProb (parabolaMatrix (m - 1)) {1} :=
    tendsto_nhds_unique ((isUpperExtremeAlgoSeq_worstCaseUpper hm).1.tendsto_upperHitProb hC)
      (tendsto_atTop_of_eventually_const hconst)
  rw [hEq, hitProb_parabolaMatrix_target_one, Nat.sub_add_cancel hm]

/-- Any valid `IsUpperAlgoSeq` on `worstCaseCredal m` (`1 ≤ m`) for target `{1}` initialized at
`T 0 = parabolaMatrix 0` coincides at every step with `(worstCaseSeqMat m, worstCaseUpperProb m)`.
-/
theorem IsUpperAlgoSeq.eq_worstCaseUpper {m : ℕ} (hm : 1 ≤ m)
    {T : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℕ → Fin 3 → ℝ}
    (hseq : IsUpperAlgoSeq (worstCaseCredal m) {1} T p) (hT0 : T 0 = parabolaMatrix 0) (n : ℕ) :
    T n = worstCaseSeqMat m n ∧ p n = worstCaseUpperProb m n := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have hT_eq : ∀ r : ℕ, T r = worstCaseSeqMat m r := fun r ↦ by
    induction r with
    | zero => simpa using hT0
    | succ r ih =>
      have hp_r : p r = hitProb (parabolaMatrix (min r (m - 1))) {1} := by
        rw [hseq.apply_eq_hitProb hC.subset_rowStochastic r, ih, worstCaseSeqMat_apply]
      have hopt_r : (T (r + 1) *ᵥ p r) 0 = upperTransOp (worstCaseCredal m) (p r) 0 := by
        rw [isUpperAlgoSeq_iff] at hseq; exact congrFun (hseq.2.2.2.2.1 r) 0
      rw [hp_r, ← congrFun (parabolaMatrix_step_eq_upperTransOp hm (k := min r (m - 1))
        (by omega)) 0] at hopt_r
      have hEq := (worstCaseCredal_step_max_target_one (k := min r (m - 1)) (by omega)
        (hseq.mem_credal (r + 1))).2.mp hopt_r
      rw [hEq, show min (min r (m - 1) + 1) (m - 1) = min (r + 1) (m - 1) by omega,
        worstCaseSeqMat_apply]
  exact ⟨hT_eq n, by
    rw [hseq.apply_eq_hitProb hC.subset_rowStochastic n, hT_eq n, worstCaseUpperProb_apply]⟩

/-- Worst-case tightness of the upper hitting-probability algorithm on `worstCaseCredal m`
(`1 ≤ m`): every `IsUpperAlgoSeq` initialized at `parabolaMatrix 0` visits all `m` extreme points
during its first `m` steps, increases strictly at each step `n < m - 1` without reaching
`upperHitProb`, and stabilizes at `upperHitProb (worstCaseCredal m) {1}` from step `m - 1` onward.
-/
theorem IsUpperAlgoSeq.worstCaseUpper_tightness {m : ℕ} (hm : 1 ≤ m)
    {T : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℕ → Fin 3 → ℝ}
    (hseq : IsUpperAlgoSeq (worstCaseCredal m) {1} T p) (hT0 : T 0 = parabolaMatrix 0) :
    (∀ n : ℕ, T n = worstCaseSeqMat m n ∧ p n = worstCaseUpperProb m n) ∧
      T '' {n : ℕ | n < m} = (worstCaseCredal m).extremePoints ℝ ∧
      (∀ n < m - 1, p n < p (n + 1)) ∧
      (∀ n < m - 1, p n ≠ upperHitProb (worstCaseCredal m) {1}) ∧
      ∀ k ≥ m - 1, p k = upperHitProb (worstCaseCredal m) {1} := by
  have heq := hseq.eq_worstCaseUpper hm hT0
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [extremePoints_worstCaseCredal]; refine Set.image_congr fun n hn ↦ ?_
    rw [(heq n).1, worstCaseSeqMat_apply, Nat.min_eq_left (Nat.le_sub_one_of_lt hn)]
  · intro n hn
    rw [(heq n).2, (heq (n + 1)).2, worstCaseUpperProb_apply, worstCaseUpperProb_apply,
      worstCaseSeqMat_apply, worstCaseSeqMat_apply, Nat.min_eq_left hn.le,
      Nat.min_eq_left (Nat.succ_le_of_lt hn), hitProb_parabolaMatrix_target_one_eq_inv,
      hitProb_parabolaMatrix_target_one_eq_inv]
    have hpow : (2⁻¹ : ℝ) ^ (n + 2) < (2⁻¹ : ℝ) ^ (n + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (n + 1))
    have h0_lt : 1 / (1 + (2⁻¹ : ℝ) ^ (n + 1)) < 1 / (1 + (2⁻¹ : ℝ) ^ (n + 2)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    refine lt_of_le_of_ne (fun x ↦ ?_) fun hEq ↦ h0_lt.ne (congrFun hEq 0)
    fin_cases x <;> dsimp; exacts [h0_lt.le, le_rfl, le_rfl]
  · intro n hn hEq
    have h0 := congrFun hEq 0
    rw [(heq n).2, worstCaseUpperProb_apply, worstCaseSeqMat_apply, Nat.min_eq_left hn.le,
      hitProb_parabolaMatrix_target_one, upperHitProb_worstCaseCredal_target_one hm] at h0
    dsimp at h0
    have hpow : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hlt_f : (2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) + 1) <
        (2 : ℝ) ^ m / ((2 : ℝ) ^ m + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hlt_f.ne h0
  · intro k hk
    rw [(heq k).2, worstCaseUpperProb_apply, worstCaseSeqMat_apply, Nat.min_eq_right hk,
      hitProb_parabolaMatrix_target_one, Nat.sub_add_cancel hm,
      upperHitProb_worstCaseCredal_target_one hm]

/-- On `worstCaseCredal m` (`1 ≤ m`), `m - 1` is the least stabilization index of any
`IsUpperAlgoSeq` initialized at `parabolaMatrix 0`. -/
theorem IsUpperAlgoSeq.isLeast_stabilization_worstCaseUpper {m : ℕ} (hm : 1 ≤ m)
    {T : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℕ → Fin 3 → ℝ}
    (hseq : IsUpperAlgoSeq (worstCaseCredal m) {1} T p) (hT0 : T 0 = parabolaMatrix 0) :
    IsLeast {n : ℕ | ∀ k ≥ n, p k = upperHitProb (worstCaseCredal m) {1}} (m - 1) := by
  obtain ⟨-, -, -, hne, hstab⟩ := hseq.worstCaseUpper_tightness hm hT0
  exact ⟨hstab, fun n hn ↦ not_lt.mp fun hlt ↦ hne n hlt (hn n le_rfl)⟩

/-! ### 3. Lower Algorithm Worst-Case Tightness on Target `{2}` -/

/-- Under `parabolaMatrix k`, the set of states not reaching target `{2}` is `{1}`. -/
theorem nonReachSet_parabolaMatrix_target_two (k : ℕ) :
    nonReachSet (parabolaMatrix k) {2} = {1} := by
  obtain ⟨hk_stoch, hk1, -⟩ := parabolaMatrix_mem_rowStochastic_and_rows k
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr ?_)
  · fin_cases x
    · have hpos : 0 < (parabolaMatrix k ^ 1) 0 2 := by rw [pow_one, parabolaMatrix_def]; simp
      exact False.elim (hpos.ne'
        (((mem_nonReachSet_iff_forall_pow_eq_zero hk_stoch).mp hx).2 2 (mem_singleton 2) 1))
    · exact mem_singleton 1
    · exact absurd (mem_singleton (2 : Fin 3)) hx.1
  · exact absorbing_mem_nonReachSet' hk_stoch (by simp) fun j ↦ by
      have := congrFun hk1 j; fin_cases j <;> simpa using this

/-- On `worstCaseCredal m` (`1 ≤ m`), the set of states not lower reaching `{2}` is `{1}`. -/
theorem nonLowerReach_worstCaseCredal_target_two {m : ℕ} (hm : 1 ≤ m) :
    nonLowerReach (worstCaseCredal m) {2} = {1} := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have h0_mem : parabolaMatrix 0 ∈ worstCaseCredal m := by
    rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨0, hm, rfl⟩
  have hM02_pos : ∀ M ∈ worstCaseCredal m, 0 < M 0 2 := fun M hM ↦ by
    rw [worstCaseCredal_def] at hM
    refine convexHull_min (t := {N : Matrix (Fin 3) (Fin 3) ℝ | 0 < N 0 2})
      (by rintro _ ⟨k, -, rfl⟩; change 0 < parabolaMatrix k 0 2; rw [parabolaMatrix_def]; simp)
      (fun A hA B hB a b ha hb hab ↦ ?_) hM
    change 0 < A 0 2 at hA; change 0 < B 0 2 at hB; change 0 < (a • A + b • B) 0 2
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hA) (mul_nonneg hb hB.le)
  rw [nonLowerReach_eq_biUnion_nonReachSet hC.subset_rowStochastic {2}]
  refine Subset.antisymm (iUnion₂_subset fun M hM y hy ↦ ?_) fun _ hx ↦ ?_
  · fin_cases y
    · have hstoch := hC.subset_rowStochastic hM
      have hzero :=
        ((mem_nonReachSet_iff_forall_pow_eq_zero hstoch).mp hy).2 2 (mem_singleton 2) 1
      rw [pow_one] at hzero; exact False.elim ((hM02_pos M hM).ne' hzero)
    · exact mem_singleton 1
    · exact absurd (mem_singleton (2 : Fin 3)) hy.1
  · exact mem_biUnion h0_mem (by rwa [nonReachSet_parabolaMatrix_target_two])

/-- Precise hitting probability vector of target `{2}` under `parabolaMatrix k` in `2⁻¹`-power
form. -/
theorem hitProb_parabolaMatrix_target_two_eq_inv (k : ℕ) :
    hitProb (parabolaMatrix k) {2} =
      ![(2⁻¹ : ℝ) ^ (k + 1) / (1 + (2⁻¹ : ℝ) ^ (k + 1)), 0, 1] := by
  obtain ⟨hk_stoch, -, -⟩ := parabolaMatrix_mem_rowStochastic_and_rows k
  have h2 : hitProb (parabolaMatrix k) {2} 2 = 1 := hitProb_eq_one_of_mem _ (mem_singleton 2)
  have h1 : hitProb (parabolaMatrix k) {2} 1 = 0 :=
    (hitProb_eq_zero_iff_mem_nonReachSet hk_stoch).mpr
      (by rw [nonReachSet_parabolaMatrix_target_two]; exact mem_singleton 1)
  let q0 := hitProb (parabolaMatrix k) {2} 0
  have hb : q0 = parabolaMatrix k 0 0 * q0 + parabolaMatrix k 0 1 * 0 +
      parabolaMatrix k 0 2 * 1 := by
    have h := hitProb_apply_of_notMem hk_stoch (show (0 : Fin 3) ∉ ({2} : Set (Fin 3)) by simp)
    rwa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2] at h
  simp only [parabolaMatrix_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    mul_one, mul_zero, add_zero] at hb
  let t : ℝ := (2⁻¹ : ℝ) ^ (k + 1)
  have ht_pos : 0 < t := by positivity
  have ht1_ne : 1 + t ≠ 0 := by linarith
  have h0 : q0 = t / (1 + t) := by
    apply mul_left_cancel₀ (mul_ne_zero ht_pos.ne' ht1_ne)
    have hlin : t * (1 + t) * q0 = t ^ 2 := by
      change (2⁻¹ : ℝ) ^ (k + 1) * (1 + (2⁻¹ : ℝ) ^ (k + 1)) * q0 = ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2
      nlinarith [hb]
    rw [hlin]; field_simp [ht1_ne]
  ext x; fin_cases x <;> [exact h0; exact h1; exact h2]

/-- Precise hitting probability vector of target `{2}` under `parabolaMatrix k`:
`![1 / (2^(k + 1) + 1), 0, 1]`. -/
theorem hitProb_parabolaMatrix_target_two (k : ℕ) :
    hitProb (parabolaMatrix k) {2} = ![1 / ((2 : ℝ) ^ (k + 1) + 1), 0, 1] := by
  rw [hitProb_parabolaMatrix_target_two_eq_inv]; ext x; fin_cases x
  · dsimp; have : 0 < (2 : ℝ) ^ (k + 1) := by positivity
    rw [inv_pow]; field_simp
  · rfl
  · rfl

/-- Coordinate-`0` quadratic completion of `parabolaMatrix j *ᵥ hitProb (parabolaMatrix k) {2}`.
-/
theorem parabolaMatrix_mulVec_hitProb_target_two_zero (j k : ℕ) :
    (parabolaMatrix j *ᵥ hitProb (parabolaMatrix k) {2}) 0 =
      ((2⁻¹ : ℝ) ^ (k + 1) - ((2⁻¹ : ℝ) ^ (k + 2)) ^ 2 +
        ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (k + 2)) ^ 2) / (1 + (2⁻¹ : ℝ) ^ (k + 1)) := by
  rw [hitProb_parabolaMatrix_target_two_eq_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  dsimp; simp only [parabolaMatrix_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have hstep : (2⁻¹ : ℝ) ^ (k + 2) = (2⁻¹ : ℝ) ^ (k + 1) / 2 := by rw [pow_succ]; ring
  have hden : 1 + (2⁻¹ : ℝ) ^ (k + 1) ≠ 0 := by positivity
  rw [hstep]; field_simp [hden]; ring

private lemma mulVec_hitProb_one_add_two {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin 3)) (k : ℕ) (x : Fin 3) :
    (M *ᵥ hitProb (parabolaMatrix k) {1}) x + (M *ᵥ hitProb (parabolaMatrix k) {2}) x = 1 := by
  have hsum_vec : hitProb (parabolaMatrix k) {1} + hitProb (parabolaMatrix k) {2} = 1 := by
    ext y; fin_cases y <;>
      simp [hitProb_parabolaMatrix_target_one, hitProb_parabolaMatrix_target_two]
    have hden : (2 : ℝ) ^ (k + 1) + 1 ≠ 0 := by positivity
    field_simp [hden]
  have hadd := congrFun (Matrix.mulVec_add M (hitProb (parabolaMatrix k) {1})
    (hitProb (parabolaMatrix k) {2})) x
  rw [hsum_vec, Pi.add_apply] at hadd
  have hone : (M *ᵥ (1 : Fin 3 → ℝ)) x = 1 := by
    simp [Matrix.mulVec, dotProduct, Matrix.sum_row_of_mem_rowStochastic hM x]
  linarith

private lemma worstCaseCredal_step_min_target_two {m k : ℕ} (hk : k < m)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ worstCaseCredal m) :
    let k' := min (k + 1) (m - 1)
    let q := hitProb (parabolaMatrix k) {2}
    (parabolaMatrix k' *ᵥ q) 0 ≤ (M *ᵥ q) 0 ∧
      ((M *ᵥ q) 0 = (parabolaMatrix k' *ᵥ q) 0 ↔ M = parabolaMatrix k') := by
  intro k' q
  obtain ⟨hle, heq_iff⟩ := worstCaseCredal_step_max_target_one hk hM
  have hM_sum := mulVec_hitProb_one_add_two (worstCaseCredal_rows hM).1 k 0
  have hk'_mem : parabolaMatrix k' ∈ worstCaseCredal m := by
    rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨k', show k' < m by omega, rfl⟩
  have hk'_sum := mulVec_hitProb_one_add_two (worstCaseCredal_rows hk'_mem).1 k 0
  dsimp only [k', q] at hle heq_iff hM_sum hk'_sum ⊢
  exact ⟨by linarith, ⟨fun hEq ↦ heq_iff.mp (by linarith), fun hM_eq ↦ by rw [hM_eq]⟩⟩

/-- For `k + 1 < m` and `M ∈ worstCaseCredal m`, `(M *ᵥ hitProb (parabolaMatrix k) {2}) 0` is
uniquely minimized at `M = parabolaMatrix (k + 1)`. -/
theorem le_mulVec_hitProb_target_two_and_eq_iff {m k : ℕ} (hk : k + 1 < m)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ worstCaseCredal m) :
    (parabolaMatrix (k + 1) *ᵥ hitProb (parabolaMatrix k) {2}) 0 ≤
      (M *ᵥ hitProb (parabolaMatrix k) {2}) 0 ∧
    ((M *ᵥ hitProb (parabolaMatrix k) {2}) 0 =
      (parabolaMatrix (k + 1) *ᵥ hitProb (parabolaMatrix k) {2}) 0 ↔
      M = parabolaMatrix (k + 1)) := by
  simpa [Nat.min_eq_left (Nat.le_sub_one_of_lt hk)] using
    worstCaseCredal_step_min_target_two (show k < m by omega) hM

/-- Canonical worst-case lower hitting-probability iterate sequence for target `{2}` on
`worstCaseCredal m`. -/
noncomputable def worstCaseLowerProb (m n : ℕ) : Fin 3 → ℝ :=
  hitProb (worstCaseSeqMat m n) {2}

theorem worstCaseLowerProb_def (m : ℕ) :
    worstCaseLowerProb m = fun n ↦ hitProb (worstCaseSeqMat m n) {2} := by rfl

@[simp, grind =]
theorem worstCaseLowerProb_apply (m n : ℕ) :
    worstCaseLowerProb m n = hitProb (worstCaseSeqMat m n) {2} := by rfl

private lemma parabolaMatrix_step_eq_lowerTransOp {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    parabolaMatrix (min (k + 1) (m - 1)) *ᵥ hitProb (parabolaMatrix k) {2} =
      lowerTransOp (worstCaseCredal m) (hitProb (parabolaMatrix k) {2}) := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  let k' := min (k + 1) (m - 1)
  let q := hitProb (parabolaMatrix k) {2}
  have hk'_mem : parabolaMatrix k' ∈ worstCaseCredal m := by
    rw [worstCaseCredal_def]; exact subset_convexHull ℝ _ ⟨k', show k' < m by omega, rfl⟩
  refine le_antisymm ?_ (lowerTransOp_le_mulVec hC.subset_rowStochastic hk'_mem q)
  intro x; rw [lowerTransOp_apply]; refine le_csInf (hC.nonempty.image _) ?_
  rintro _ ⟨M, hM, rfl⟩; fin_cases x
  · exact (worstCaseCredal_step_min_target_two hk hM).1
  · change parabolaMatrix k' 1 ⬝ᵥ q ≤ M 1 ⬝ᵥ q
    rw [(worstCaseCredal_rows hM).2.1, (worstCaseCredal_rows hk'_mem).2.1]
  · change parabolaMatrix k' 2 ⬝ᵥ q ≤ M 2 ⬝ᵥ q
    rw [(worstCaseCredal_rows hM).2.2, (worstCaseCredal_rows hk'_mem).2.2]

/-- For `1 ≤ m`, `(worstCaseSeqMat m, worstCaseLowerProb m)` is a valid lower algorithm trajectory
on `worstCaseCredal m` for target `{2}`. -/
theorem isLowerAlgoSeq_worstCaseLower {m : ℕ} (hm : 1 ≤ m) :
    IsLowerAlgoSeq (worstCaseCredal m) {2} (worstCaseSeqMat m) (worstCaseLowerProb m) := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have hmem_ext : ∀ n : ℕ, worstCaseSeqMat m n ∈ (worstCaseCredal m).extremePoints ℝ := fun n ↦ by
    rw [worstCaseSeqMat_apply, extremePoints_worstCaseCredal]
    exact ⟨min n (m - 1), show min n (m - 1) < m by omega, rfl⟩
  have hmem : ∀ n : ℕ, worstCaseSeqMat m n ∈ worstCaseCredal m :=
    fun n ↦ extremePoints_subset (hmem_ext n)
  rw [isLowerAlgoSeq_iff]
  refine ⟨hmem 0, ?_, fun n ↦ ?_, fun n ↦ hmem_ext (n + 1), fun n ↦ ?_⟩
  · simp [nonReachSet_parabolaMatrix_target_two, nonLowerReach_worstCaseCredal_target_two hm]
  · rw [worstCaseLowerProb_apply]; exact isLeast_hitProb (hC.subset_rowStochastic (hmem n)) {2}
  · have hmin_eq : min (n + 1) (m - 1) = min (min n (m - 1) + 1) (m - 1) := by omega
    rw [worstCaseSeqMat_apply, worstCaseLowerProb_apply, worstCaseSeqMat_apply, hmin_eq]
    exact parabolaMatrix_step_eq_lowerTransOp hm (by omega)

/-- On `worstCaseCredal m` (`1 ≤ m`), the lower hitting probability vector of `{2}` equals
`![1 / (2^m + 1), 0, 1]`. -/
theorem lowerHitProb_worstCaseCredal_target_two {m : ℕ} (hm : 1 ≤ m) :
    lowerHitProb (worstCaseCredal m) {2} = ![1 / ((2 : ℝ) ^ m + 1), 0, 1] := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have hconst : ∀ k ≥ m - 1, worstCaseLowerProb m k =
      hitProb (parabolaMatrix (m - 1)) {2} := fun k hk ↦ by
    rw [worstCaseLowerProb_apply, worstCaseSeqMat_apply, Nat.min_eq_right hk]
  have hEq : lowerHitProb (worstCaseCredal m) {2} = hitProb (parabolaMatrix (m - 1)) {2} :=
    tendsto_nhds_unique ((isLowerAlgoSeq_worstCaseLower hm).tendsto_lowerHitProb hC)
      (tendsto_atTop_of_eventually_const hconst)
  rw [hEq, hitProb_parabolaMatrix_target_two, Nat.sub_add_cancel hm]

/-- Any valid `IsLowerAlgoSeq` on `worstCaseCredal m` (`1 ≤ m`) for target `{2}` initialized at
`T 0 = parabolaMatrix 0` coincides at every step with `(worstCaseSeqMat m, worstCaseLowerProb m)`.
-/
theorem IsLowerAlgoSeq.eq_worstCaseLower {m : ℕ} (hm : 1 ≤ m)
    {T : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℕ → Fin 3 → ℝ}
    (hseq : IsLowerAlgoSeq (worstCaseCredal m) {2} T p) (hT0 : T 0 = parabolaMatrix 0) (n : ℕ) :
    T n = worstCaseSeqMat m n ∧ p n = worstCaseLowerProb m n := by
  have hC := isCredalMarkovSet_worstCaseCredal hm
  have hT_eq : ∀ r : ℕ, T r = worstCaseSeqMat m r := fun r ↦ by
    induction r with
    | zero => simpa using hT0
    | succ r ih =>
      have hp_r : p r = hitProb (parabolaMatrix (min r (m - 1))) {2} := by
        rw [hseq.apply_eq_hitProb hC.subset_rowStochastic r, ih, worstCaseSeqMat_apply]
      have hopt_r : (T (r + 1) *ᵥ p r) 0 = lowerTransOp (worstCaseCredal m) (p r) 0 := by
        rw [isLowerAlgoSeq_iff] at hseq; exact congrFun (hseq.2.2.2.2 r) 0
      rw [hp_r, ← congrFun (parabolaMatrix_step_eq_lowerTransOp hm (k := min r (m - 1))
        (by omega)) 0] at hopt_r
      have hEq := (worstCaseCredal_step_min_target_two (k := min r (m - 1)) (by omega)
        (hseq.mem_credal (r + 1))).2.mp hopt_r
      rw [hEq, show min (min r (m - 1) + 1) (m - 1) = min (r + 1) (m - 1) by omega,
        worstCaseSeqMat_apply]
  exact ⟨hT_eq n, by
    rw [hseq.apply_eq_hitProb hC.subset_rowStochastic n, hT_eq n, worstCaseLowerProb_apply]⟩

/-- Worst-case tightness of the lower hitting-probability algorithm on `worstCaseCredal m`
(`1 ≤ m`): every `IsLowerAlgoSeq` initialized at `parabolaMatrix 0` visits all `m` extreme points
during its first `m` steps, decreases strictly at each step `n < m - 1` without reaching
`lowerHitProb`, and stabilizes at `lowerHitProb (worstCaseCredal m) {2}` from step `m - 1` onward.
-/
theorem IsLowerAlgoSeq.worstCaseLower_tightness {m : ℕ} (hm : 1 ≤ m)
    {T : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℕ → Fin 3 → ℝ}
    (hseq : IsLowerAlgoSeq (worstCaseCredal m) {2} T p) (hT0 : T 0 = parabolaMatrix 0) :
    (∀ n : ℕ, T n = worstCaseSeqMat m n ∧ p n = worstCaseLowerProb m n) ∧
      T '' {n : ℕ | n < m} = (worstCaseCredal m).extremePoints ℝ ∧
      (∀ n < m - 1, p (n + 1) < p n) ∧
      (∀ n < m - 1, p n ≠ lowerHitProb (worstCaseCredal m) {2}) ∧
      ∀ k ≥ m - 1, p k = lowerHitProb (worstCaseCredal m) {2} := by
  have heq := hseq.eq_worstCaseLower hm hT0
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [extremePoints_worstCaseCredal]; refine Set.image_congr fun n hn ↦ ?_
    rw [(heq n).1, worstCaseSeqMat_apply, Nat.min_eq_left (Nat.le_sub_one_of_lt hn)]
  · intro n hn
    rw [(heq (n + 1)).2, (heq n).2, worstCaseLowerProb_apply, worstCaseLowerProb_apply,
      worstCaseSeqMat_apply, worstCaseSeqMat_apply, Nat.min_eq_left hn.le,
      Nat.min_eq_left (Nat.succ_le_of_lt hn), hitProb_parabolaMatrix_target_two,
      hitProb_parabolaMatrix_target_two]
    have hpow : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ (n + 2) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self (n + 1))
    have h0_lt : 1 / ((2 : ℝ) ^ (n + 2) + 1) < 1 / ((2 : ℝ) ^ (n + 1) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    refine lt_of_le_of_ne (fun x ↦ ?_) fun hEq ↦ h0_lt.ne (congrFun hEq 0)
    fin_cases x <;> dsimp; exacts [h0_lt.le, le_rfl, le_rfl]
  · intro n hn hEq
    have h0 := congrFun hEq 0
    rw [(heq n).2, worstCaseLowerProb_apply, worstCaseSeqMat_apply, Nat.min_eq_left hn.le,
      hitProb_parabolaMatrix_target_two, lowerHitProb_worstCaseCredal_target_two hm] at h0
    dsimp at h0
    have hpow : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
    exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).ne h0.symm
  · intro k hk
    rw [(heq k).2, worstCaseLowerProb_apply, worstCaseSeqMat_apply, Nat.min_eq_right hk,
      hitProb_parabolaMatrix_target_two, Nat.sub_add_cancel hm,
      lowerHitProb_worstCaseCredal_target_two hm]

/-- On `worstCaseCredal m` (`1 ≤ m`), `m - 1` is the least stabilization index of any
`IsLowerAlgoSeq` initialized at `parabolaMatrix 0`. -/
theorem IsLowerAlgoSeq.isLeast_stabilization_worstCaseLower {m : ℕ} (hm : 1 ≤ m)
    {T : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {p : ℕ → Fin 3 → ℝ}
    (hseq : IsLowerAlgoSeq (worstCaseCredal m) {2} T p) (hT0 : T 0 = parabolaMatrix 0) :
    IsLeast {n : ℕ | ∀ k ≥ n, p k = lowerHitProb (worstCaseCredal m) {2}} (m - 1) := by
  obtain ⟨-, -, -, hne, hstab⟩ := hseq.worstCaseLower_tightness hm hT0
  exact ⟨hstab, fun n hn ↦ not_lt.mp fun hlt ↦ hne n hlt (hn n le_rfl)⟩

end Papers.arxiv_2512_16696
