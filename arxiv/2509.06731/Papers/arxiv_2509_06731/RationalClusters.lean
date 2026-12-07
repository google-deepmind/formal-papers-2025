module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty and Arijit Ghosh,
   "No Infinite (p,q)-Theorem for Piercing Compact Convex Sets in R^3 with Lines",
   arXiv:2509.06731 (v2), https://arxiv.org/abs/2509.06731v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06731.IntervalFamily

import Mathlib.Tactic.Positivity

/-!
# Rational Cluster Parameterization and Partition Bijections on $[0, 1]$

This module implements the Step III rational enumeration, first-hit family partition, pairwise
disjoint rational cluster sequences, and parameter-set bijections on $[0, 1]$ for
`arXiv:2509.06731v2` under standard Lean axioms:

1. Enumeration `Papers.arxiv_2509_06731.unitRatSeq` of the rationals
   `Papers.arxiv_2509_06731.unitRatSet` in $[0, 1]$ via
   `Papers.arxiv_2509_06731.unitRatEquiv`, together with the first-hit partition
   `Papers.arxiv_2509_06731.stepThreePart` of
   `Papers.arxiv_2509_06731.stepOneFamily` and the infinite avoidance theorem
   `Papers.arxiv_2509_06731.infinite_stepThreePart_avoiding` (yielding
   `Papers.arxiv_2509_06731.infinite_stepThreePart`).
2. Pairwise disjoint rational cluster sequences
   `Papers.arxiv_2509_06731.unitRatClusterSeq` converging to
   `Papers.arxiv_2509_06731.unitRatSeq`, their cluster sets
   `Papers.arxiv_2509_06731.unitRatClusterSet`, and their dense union
   `Papers.arxiv_2509_06731.paramSet` with
   `Papers.arxiv_2509_06731.closure_paramSet_eq_Icc`.
3. Partition-preserving bijection `Papers.arxiv_2509_06731.paramSetToFamilyEquiv` between
   `Papers.arxiv_2509_06731.paramSet` and `Papers.arxiv_2509_06731.stepOneFamily`, the
   index bijection `Papers.arxiv_2509_06731.paramSetToNatEquiv`, and the tail cluster
   avoidance theorems `Papers.arxiv_2509_06731.exists_nat_forall_ge_infinite_cluster_avoiding`
   and `Papers.arxiv_2509_06731.exists_nat_forall_ge_infinite_cluster_avoiding_and_close`.

## Main declarations

* `Papers.arxiv_2509_06731.unitRatSet`, `Papers.arxiv_2509_06731.unitRatEquiv`,
  `Papers.arxiv_2509_06731.unitRatSeq`: enumeration of $[0, 1] \cap \mathbb{Q}$.
* `Papers.arxiv_2509_06731.stepThreePart`,
  `Papers.arxiv_2509_06731.infinite_stepThreePart_avoiding`,
  `Papers.arxiv_2509_06731.infinite_stepThreePart`: disjoint partition of
  `Papers.arxiv_2509_06731.stepOneFamily` by least-indexed rational member and infinite
  finite-set avoidance within each part.
* `Papers.arxiv_2509_06731.unitRatClusterSeq`,
  `Papers.arxiv_2509_06731.unitRatClusterSet`, `Papers.arxiv_2509_06731.paramSet`,
  `Papers.arxiv_2509_06731.closure_paramSet_eq_Icc`: pairwise disjoint rational sequences in
  $[0, 1]$ converging to `Papers.arxiv_2509_06731.unitRatSeq` and their dense union $T$.
* `Papers.arxiv_2509_06731.paramSetToFamilyEquiv`,
  `Papers.arxiv_2509_06731.paramSetToNatEquiv`: bijections $T \simeq \mathcal{K}$ and
  $T \simeq \mathbb{N}$.
* `Papers.arxiv_2509_06731.exists_nat_forall_ge_infinite_cluster_avoiding`,
  `Papers.arxiv_2509_06731.exists_nat_forall_ge_infinite_cluster_avoiding_and_close`: tail
  cluster infinitude for filtered parameter sets avoiding finite point configurations.

## Source correspondence

All declarations correspond to `arXiv:2509.06731v2` (`our_result.tex`, ,
and Step III in `example.tex`, lines 47--64 and 71).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06731

open scoped ENNReal Topology

/-! ### Rational enumeration, first-hit partition, cluster sets, and parameter bijections -/

private noncomputable def equivNatOfCountableInfinite (α : Type*) [Countable α] [Infinite α] :
    α ≃ ℕ :=
  let h := Countable.exists_injective_nat α
  Classical.choice (Function.Embedding.antisymm ⟨Classical.choose h, Classical.choose_spec h⟩
    (Infinite.natEmbedding α))

/-- The set of rational numbers belonging to $[0, 1]$, viewed as a subset of $\mathbb{R}$. -/
def unitRatSet : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℚ, (q : ℝ) = x}

lemma unitRatSet_def :
    unitRatSet = {x ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℚ, (q : ℝ) = x} := by
  rfl

@[simp, grind =]
lemma mem_unitRatSet_iff {x : ℝ} :
    x ∈ unitRatSet ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x := by
  rfl

/-- Every element of `unitRatSet` belongs to $[0, 1]$. -/
theorem subset_Icc_unitRatSet : unitRatSet ⊆ Set.Icc (0 : ℝ) 1 := by
  exact fun _ hx ↦ hx.1

/-- The set `unitRatSet` of rationals in $[0, 1]$ is countable. -/
theorem countable_unitRatSet : unitRatSet.Countable := by
  exact (Set.countable_range ((↑) : ℚ → ℝ)).mono fun _ hx ↦ hx.2

/-- The set `unitRatSet` of rationals in $[0, 1]$ is infinite. -/
theorem infinite_unitRatSet : unitRatSet.Infinite := by
  let f : ℕ → ℝ := fun n ↦ ((1 / ((n : ℚ) + 2) : ℚ) : ℝ)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hq : (1 / ((m : ℚ) + 2) : ℚ) = 1 / ((n : ℚ) + 2) := Rat.cast_injective hmn
    have heq : (m : ℚ) + 2 = (n : ℚ) + 2 := by
      simpa only [one_div, inv_inj] using hq
    exact_mod_cast add_right_cancel heq
  have hf_mem : ∀ n, f n ∈ unitRatSet := by
    intro n
    rw [mem_unitRatSet_iff]
    refine ⟨⟨?_, ?_⟩, 1 / ((n : ℚ) + 2), rfl⟩
    · dsimp [f]
      positivity
    · dsimp [f]
      push_cast
      exact div_le_one_of_le₀ (by linarith) (by positivity)
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Bijection between $\mathbb{N}$ and `unitRatSet`. -/
noncomputable def unitRatEquiv : ℕ ≃ unitRatSet :=
  have _ : Countable unitRatSet := countable_unitRatSet.to_subtype
  have _ : Infinite unitRatSet := infinite_unitRatSet.to_subtype
  (equivNatOfCountableInfinite unitRatSet).symm

/-- Enumeration of the rational numbers in $[0, 1]$ induced by `unitRatEquiv`. -/
noncomputable def unitRatSeq (n : ℕ) : ℝ :=
  (unitRatEquiv n).1

lemma unitRatSeq_def (n : ℕ) : unitRatSeq n = (unitRatEquiv n).1 := by
  rfl

@[simp, grind =]
lemma coe_unitRatEquiv (n : ℕ) : ((unitRatEquiv n : unitRatSet) : ℝ) = unitRatSeq n := by
  rfl

@[simp, grind =]
lemma unitRatSeq_unitRatEquiv_symm (q : unitRatSet) :
    unitRatSeq (unitRatEquiv.symm q) = q.1 := by
  simp [unitRatSeq_def]

/-- Every term `unitRatSeq n` belongs to `unitRatSet`. -/
theorem unitRatSeq_mem_unitRatSet (n : ℕ) : unitRatSeq n ∈ unitRatSet := by
  exact (unitRatEquiv n).2

/-- Every term `unitRatSeq n` lies in $[0, 1]$. -/
theorem unitRatSeq_mem_Icc (n : ℕ) : unitRatSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  exact (unitRatSeq_mem_unitRatSet n).1

/-- The enumeration `unitRatSeq` is injective. -/
theorem unitRatSeq_injective : Function.Injective unitRatSeq := by
  exact Subtype.val_injective.comp unitRatEquiv.injective

/-- A real number belongs to the range of `unitRatSeq` if and only if it belongs to `unitRatSet`. -/
@[grind =]
lemma mem_range_unitRatSeq_iff {x : ℝ} :
    x ∈ Set.range unitRatSeq ↔ x ∈ unitRatSet := by
  constructor
  · rintro ⟨n, rfl⟩
    exact unitRatSeq_mem_unitRatSet n
  · intro hx
    exact ⟨unitRatEquiv.symm ⟨x, hx⟩, unitRatSeq_unitRatEquiv_symm ⟨x, hx⟩⟩

/-- The $n$-th part of the first-hit partition of `stepOneFamily δ`, consisting of those sets
$K \in \mathcal{K}$ containing `unitRatSeq n` and missing `unitRatSeq k` for all $k < n$. -/
noncomputable def stepThreePart (δ : ℝ) (n : ℕ) : Set (Set ℝ) :=
  {K ∈ stepOneFamily δ | unitRatSeq n ∈ K ∧ ∀ k < n, unitRatSeq k ∉ K}

lemma stepThreePart_def (δ : ℝ) (n : ℕ) :
    stepThreePart δ n = {K ∈ stepOneFamily δ | unitRatSeq n ∈ K ∧ ∀ k < n, unitRatSeq k ∉ K} := by
  rfl

@[simp, grind =]
lemma mem_stepThreePart_iff {δ : ℝ} {n : ℕ} {K : Set ℝ} :
    K ∈ stepThreePart δ n ↔
      K ∈ stepOneFamily δ ∧ unitRatSeq n ∈ K ∧ ∀ k < n, unitRatSeq k ∉ K := by
  rfl

/-- Every part `stepThreePart δ n` is contained in `stepOneFamily δ`. -/
theorem stepThreePart_subset_stepOneFamily (δ : ℝ) (n : ℕ) :
    stepThreePart δ n ⊆ stepOneFamily δ := by
  exact fun _ hK ↦ hK.1

/-- Every part `stepThreePart δ n` is countable. -/
theorem countable_stepThreePart (δ : ℝ) (n : ℕ) : (stepThreePart δ n).Countable := by
  exact (countable_stepOneFamily δ).mono (stepThreePart_subset_stepOneFamily δ n)

/-- Distinct indices yield disjoint parts `stepThreePart δ n₁` and `stepThreePart δ n₂`. -/
theorem disjoint_stepThreePart {δ : ℝ} {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Disjoint (stepThreePart δ n₁) (stepThreePart δ n₂) := by
  rw [Set.disjoint_left]
  intro K h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2.2 n₁ hlt h₁.2.1
  · exact h₁.2.2 n₂ hgt h₂.2.1

/-- For $0 < \delta < 1$, the parts `stepThreePart δ n` cover `stepOneFamily δ`. -/
theorem iUnion_stepThreePart_eq_stepOneFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (⋃ n : ℕ, stepThreePart δ n) = stepOneFamily δ := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n ↦ stepThreePart_subset_stepOneFamily δ n
  · intro K hK
    classical
    rcases exists_rat_mem_of_mem_stepOneFamily hδ0 hδ1 hK with ⟨q, hqK, hqIcc⟩
    have hq_set : (q : ℝ) ∈ unitRatSet := ⟨hqIcc, q, rfl⟩
    rcases mem_range_unitRatSeq_iff.mpr hq_set with ⟨m, hm⟩
    have hex : ∃ n : ℕ, unitRatSeq n ∈ K := ⟨m, hm ▸ hqK⟩
    exact Set.mem_iUnion.mpr ⟨Nat.find hex, hK, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩

private lemma exists_stepThreePart_avoiding_at_scale {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n : ℕ} {F B : Finset ℝ} (hB_Icc : ∀ b ∈ B, b ∈ Set.Icc (0 : ℝ) 1)
    (hB_lt : ∀ k < n, unitRatSeq k ∈ B) (hB_F : ∀ r ∈ F, r ∈ Set.Icc (0 : ℝ) 1 → r ∈ B)
    {i : ℕ} (hi_two : 2 ≤ i) (hs_lt : B.card + 1 < 2 ^ i)
    (hsep : ∀ b ∈ B, (1 - δ) / (2 : ℝ) ^ i ≤ |b - unitRatSeq n|) :
    ∃ K : Set ℝ, (K ∈ stepThreePart δ n ∧ ∀ r ∈ F, r ∉ K) ∧
      ENNReal.ofReal ((1 - δ) / (2 : ℝ) ^ i) ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ∧
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ≤
        ENNReal.ofReal (((B.card + 1 : ℕ) : ℝ) * ((1 - δ) / (2 : ℝ) ^ i)) := by
  classical
  let q : ℝ := unitRatSeq n
  let L : ℝ := (1 - δ) / (2 : ℝ) ^ i
  let s : ℕ := B.card + 1
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ0
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_lt_third : L < 1 / 3 := by
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ i := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ one_le_two hi_two
    have hdiv4 : L ≤ (1 - δ) / 4 := div_le_div_of_nonneg_left h1δ_pos.le (by norm_num) hpow4
    linarith
  have hcard_cover : 4 ≤ stepOneCoverCard δ i := by
    rw [stepOneCoverCard_def]
    have h2_le : (2 : ℝ) ≤ 2 / L := (le_div_iff₀ hL_pos).mpr (by linarith)
    have h2_ceil : 2 ≤ Nat.ceil (2 / L) := by exact_mod_cast h2_le.trans (Nat.le_ceil (2 / L))
    change 4 ≤ Nat.ceil (2 / L) + 2
    omega
  let m₁ : Fin (stepOneCoverCard δ i) := ⟨1, by omega⟩
  let m₃ : Fin (stepOneCoverCard δ i) := ⟨3, by omega⟩
  have hm₁_eq : stepOneInterval δ i m₁ = Set.Ioo 0 L := by
    rw [stepOneInterval_def]
    congr 1 <;> (dsimp [m₁, L]; ring)
  have hm₃_eq : stepOneInterval δ i m₃ = Set.Ioo L (2 * L) := by
    rw [stepOneInterval_def]
    congr 1 <;> (dsimp [m₃, L]; ring)
  let m₀ : Fin (stepOneCoverCard δ i) := if q ∈ stepOneInterval δ i m₁ then m₃ else m₁
  have hm₀_sub : stepOneInterval δ i m₀ ⊆ Set.Icc (0 : ℝ) 1 := by
    dsimp [m₀]
    split_ifs
    · rw [hm₃_eq]
      exact fun x hx ↦ ⟨by linarith [hL_pos, hx.1], by linarith [hL_lt_third, hx.2]⟩
    · rw [hm₁_eq]
      exact fun x hx ↦ ⟨hx.1.le, by linarith [hL_lt_third, hx.2]⟩
  have hm₀_avoid : q ∉ stepOneInterval δ i m₀ := by
    dsimp [m₀]
    split_ifs with hqm₁
    · rw [hm₁_eq] at hqm₁
      rw [hm₃_eq]
      exact fun hqm₃ ↦ by linarith [hqm₁.2, hqm₃.1]
    · exact hqm₁
  have hB_cover : ∀ b : B, ∃ m : Fin (stepOneCoverCard δ i), b.1 ∈ stepOneInterval δ i m :=
    fun b ↦ Set.mem_iUnion.mp (Icc_subset_iUnion_stepOneInterval hδ1 i (hB_Icc b.1 b.2))
  choose mb hmb using hB_cover
  have hmb_avoid : ∀ b : B, q ∉ stepOneInterval δ i (mb b) := fun b hq_in ↦
    (dist_lt_of_mem_stepOneInterval (hmb b) hq_in).not_ge (hsep b.1 b.2)
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let sel : Fin (2 ^ i) → Fin (stepOneCoverCard δ i) :=
    fun j ↦ if hj : j.1 < B.card then mb (eB ⟨j.1, hj⟩) else m₀
  let K : Set ℝ := stepOneSet δ i sel
  have hsel_avoid : ∀ j : Fin (2 ^ i), q ∉ stepOneInterval δ i (sel j) := by
    intro j
    dsimp [sel]
    split_ifs with hj
    · exact hmb_avoid _
    · exact hm₀_avoid
  have hB_hit : ∀ (b : ℝ) (hb : b ∈ B), ∃ j : Fin (2 ^ i), sel j = mb ⟨b, hb⟩ := by
    intro b hb
    let idx : Fin B.card := eB.symm ⟨b, hb⟩
    have hidx_lt : idx.1 < 2 ^ i := idx.2.trans (lt_trans (Nat.lt_succ_self B.card) hs_lt)
    refine ⟨⟨idx.1, hidx_lt⟩, ?_⟩
    dsimp [sel]
    split_ifs with hlt
    · exact congrArg mb (eB.apply_symm_apply ⟨b, hb⟩)
    · exact False.elim (hlt idx.2)
  have hm₀_hit : ∃ j : Fin (2 ^ i), sel j = m₀ := by
    refine ⟨⟨B.card, lt_trans (Nat.lt_succ_self B.card) hs_lt⟩, ?_⟩
    dsimp [sel]
    split_ifs with hlt
    · exact False.elim (lt_irrefl B.card hlt)
    · rfl
  have hK_avoidB : ∀ b ∈ B, b ∉ K := by
    intro b hb hbK
    rcases hB_hit b hb with ⟨j, hj⟩
    have hb_not := (mem_stepOneSet_iff.mp hbK).2 j
    rw [hj] at hb_not
    exact hb_not (hmb ⟨b, hb⟩)
  have hK_part : K ∈ stepThreePart δ n := by
    rw [mem_stepThreePart_iff]
    refine ⟨mem_stepOneFamily_iff.mpr ⟨i, mem_stepOneFamilyAt_iff.mpr ⟨sel, rfl⟩⟩, ?_,
      fun k hk ↦ hK_avoidB _ (hB_lt k hk)⟩
    rw [mem_stepOneSet_iff]
    exact ⟨unitRatSeq_mem_Icc n, hsel_avoid⟩
  have hK_avoidF : ∀ r ∈ F, r ∉ K := fun r hrF hrK ↦
    hK_avoidB r (hB_F r hrF (mem_stepOneSet_iff.mp hrK).1) hrK
  have hlow : ENNReal.ofReal L ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) := by
    rcases hm₀_hit with ⟨j₀, hj₀⟩
    have hsub_m₀ : stepOneInterval δ i m₀ ⊆ Set.Icc (0 : ℝ) 1 \ K := by
      intro x hx
      refine ⟨hm₀_sub hx, fun hxK ↦ ?_⟩
      have hnot := (mem_stepOneSet_iff.mp hxK).2 j₀
      rw [hj₀] at hnot
      exact hnot hx
    rw [← volume_stepOneInterval hδ1 i m₀]
    exact MeasureTheory.measure_mono hsub_m₀
  let S_idx : Finset (Fin (stepOneCoverCard δ i)) := insert m₀ (Finset.univ.image mb)
  have hS_card : S_idx.card ≤ s := by
    calc
      S_idx.card ≤ (Finset.univ.image mb).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset B).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = s := by simp [s]
  have hdiff_sub : Set.Icc (0 : ℝ) 1 \ K ⊆ ⋃ m ∈ S_idx, stepOneInterval δ i m := by
    rintro x ⟨hxIcc, hxNotK⟩
    have hxU : x ∈ ⋃ j : Fin (2 ^ i), stepOneInterval δ i (sel j) := by
      by_contra hnot
      exact hxNotK
        (mem_stepOneSet_iff.mpr ⟨hxIcc, fun j hj ↦ hnot (Set.mem_iUnion.mpr ⟨j, hj⟩)⟩)
    rcases Set.mem_iUnion.mp hxU with ⟨j, hj⟩
    have hsel_mem : sel j ∈ S_idx := by
      dsimp [sel, S_idx]
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_insert_self _ _
    exact Set.mem_biUnion hsel_mem hj
  have hhigh :
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ≤ ENNReal.ofReal ((s : ℝ) * L) := by
    calc
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K)
        ≤ MeasureTheory.volume (⋃ m ∈ S_idx, stepOneInterval δ i m) :=
          MeasureTheory.measure_mono hdiff_sub
      _ ≤ ∑ m ∈ S_idx, MeasureTheory.volume (stepOneInterval δ i m) :=
          MeasureTheory.measure_biUnion_finset_le S_idx _
      _ = ∑ _ ∈ S_idx, ENNReal.ofReal L :=
          Finset.sum_congr rfl fun m _ ↦ volume_stepOneInterval hδ1 i m
      _ = (S_idx.card : ℝ≥0∞) * ENNReal.ofReal L := by simp
      _ ≤ (s : ℝ≥0∞) * ENNReal.ofReal L := by gcongr
      _ = ENNReal.ofReal (s : ℝ) * ENNReal.ofReal L := by rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((s : ℝ) * L) := by rw [← ENNReal.ofReal_mul (Nat.cast_nonneg s)]
  exact ⟨K, ⟨hK_part, hK_avoidF⟩, hlow, hhigh⟩

/-- For $0 < \delta < 1$, $n \in \mathbb{N}$, and any finite set $F \subset \mathbb{R}$ not
containing `unitRatSeq n`, infinitely many sets in `stepThreePart δ n` are disjoint from $F$. -/
theorem infinite_stepThreePart_avoiding {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ)
    (F : Finset ℝ) (hF : unitRatSeq n ∉ (F : Set ℝ)) :
    {K ∈ stepThreePart δ n | ∀ r ∈ F, r ∉ K}.Infinite := by
  classical
  let q : ℝ := unitRatSeq n
  let B : Finset ℝ :=
    F.filter (fun r ↦ r ∈ Set.Icc (0 : ℝ) 1) ∪ (Finset.range n).image unitRatSeq
  have hB_Icc : ∀ b ∈ B, b ∈ Set.Icc (0 : ℝ) 1 := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbF | hbn
    · exact (Finset.mem_filter.mp hbF).2
    · rcases Finset.mem_image.mp hbn with ⟨k, _, rfl⟩
      exact unitRatSeq_mem_Icc k
  have hB_lt : ∀ k < n, unitRatSeq k ∈ B := fun k hk ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))
  have hB_F : ∀ r ∈ F, r ∈ Set.Icc (0 : ℝ) 1 → r ∈ B := fun r hrF hrIcc ↦
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrF, hrIcc⟩)
  have hq_not_B : q ∉ B := by
    intro hqB
    rcases Finset.mem_union.mp hqB with hqF | hqn
    · exact hF (Finset.mem_filter.mp hqF).1
    · rcases Finset.mem_image.mp hqn with ⟨k, hk_range, hkq⟩
      exact (Finset.mem_range.mp hk_range).ne (unitRatSeq_injective hkq)
  let η : ℝ := if hB : B.Nonempty then B.inf' hB (fun b ↦ |b - q|) else 1
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with hB
    · refine (Finset.lt_inf'_iff hB).mpr fun b hb ↦ abs_sub_pos.mpr ?_
      rintro rfl
      exact hq_not_B hb
    · exact zero_lt_one
  have hη_le : ∀ b ∈ B, η ≤ |b - q| := by
    intro b hb
    have hB : B.Nonempty := ⟨b, hb⟩
    dsimp [η]
    simp only [hB, ↓reduceDIte]
    exact Finset.inf'_le _ hb
  let L : ℕ → ℝ := fun i ↦ (1 - δ) / (2 : ℝ) ^ i
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hL_pos : ∀ i, 0 < L i := fun i ↦ by dsimp [L]; positivity
  let i₁ : ℕ := Nat.ceil ((1 - δ) / η) + 1
  have hi₁ : (1 - δ) / η < (2 : ℝ) ^ i₁ := by
    have hceil : (1 - δ) / η ≤ (Nat.ceil ((1 - δ) / η) : ℝ) := Nat.le_ceil _
    have hlt_i₁ : (1 - δ) / η < (i₁ : ℝ) := by dsimp [i₁]; push_cast; linarith
    have hi₁_pow : (i₁ : ℝ) < (2 : ℝ) ^ i₁ := by exact_mod_cast Nat.lt_two_pow_self
    exact hlt_i₁.trans hi₁_pow
  let s : ℕ := B.card + 1
  let i₀ : ℕ := max i₁ (max 2 s)
  have hconstruct :
      ∀ i ≥ i₀, ∃ K : Set ℝ,
        (K ∈ stepThreePart δ n ∧ ∀ r ∈ F, r ∉ K) ∧
          ENNReal.ofReal (L i) ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ∧
          MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ≤ ENNReal.ofReal ((s : ℝ) * L i) := by
    intro i hi
    have hi_i₁ : i₁ ≤ i := le_trans (le_max_left _ _) hi
    have hi_two : 2 ≤ i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
    have hi_s : s ≤ i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
    have hL_lt_η : L i < η := by
      have hdiv_lt : (1 - δ) / η < (2 : ℝ) ^ i :=
        hi₁.trans_le (pow_le_pow_right₀ one_le_two hi_i₁)
      have hmul : 1 - δ < (2 : ℝ) ^ i * η := (div_lt_iff₀ hη_pos).mp hdiv_lt
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact exists_stepThreePart_avoiding_at_scale hδ0 hδ1 hB_Icc hB_lt hB_F hi_two
      (lt_of_le_of_lt hi_s Nat.lt_two_pow_self) fun b hb ↦ hL_lt_η.le.trans (hη_le b hb)
  let idx : ℕ → ℕ := fun k ↦ i₀ + k * s
  have hidx_ge : ∀ k, i₀ ≤ idx k := fun k ↦ Nat.le_add_right i₀ (k * s)
  choose Kseq hKseq using fun k ↦ hconstruct (idx k) (hidx_ge k)
  have hstrict : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ →
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ Kseq k₂) <
        MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ Kseq k₁) := by
    intro k₁ k₂ hlt
    have hs_lt : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    have hidx_step : idx k₁ + s ≤ idx k₂ := by
      dsimp [idx]
      have hk_le : k₁ + 1 ≤ k₂ := hlt
      calc
        i₀ + k₁ * s + s = i₀ + (k₁ + 1) * s := by ring
        _ ≤ i₀ + k₂ * s := Nat.add_le_add_left (Nat.mul_le_mul_right s hk_le) i₀
    have hpow_le : (2 : ℝ) ^ (idx k₁ + s) ≤ (2 : ℝ) ^ idx k₂ :=
      pow_le_pow_right₀ one_le_two hidx_step
    have hreal_lt : (s : ℝ) * L (idx k₂) < L (idx k₁) := by
      dsimp [L]
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ idx k₁ := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ idx k₂ := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hp2 hp1]
      calc
        (s : ℝ) * (1 - δ) * (2 : ℝ) ^ idx k₁
          < (2 : ℝ) ^ s * (1 - δ) * (2 : ℝ) ^ idx k₁ := by gcongr
        _ = (1 - δ) * (2 : ℝ) ^ (idx k₁ + s) := by rw [pow_add]; ring
        _ ≤ (1 - δ) * (2 : ℝ) ^ idx k₂ := mul_le_mul_of_nonneg_left hpow_le h1δ_pos.le
    have henn_lt :
        ENNReal.ofReal ((s : ℝ) * L (idx k₂)) < ENNReal.ofReal (L (idx k₁)) :=
      ENNReal.ofReal_lt_ofReal_iff (hL_pos (idx k₁)) |>.mpr hreal_lt
    exact (hKseq k₂).2.2.trans_lt (henn_lt.trans_le (hKseq k₁).2.1)
  have hKseq_inj : Function.Injective Kseq := by
    intro k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hlt_vol := hstrict hlt
      rw [heq] at hlt_vol
      exact False.elim (lt_irrefl _ hlt_vol)
    · rfl
    · have hgt_vol := hstrict hgt
      rw [heq] at hgt_vol
      exact False.elim (lt_irrefl _ hgt_vol)
  exact Set.infinite_of_injective_forall_mem hKseq_inj fun k ↦ (hKseq k).1

/-- For $0 < \delta < 1$ and every $n \in \mathbb{N}$, the part `stepThreePart δ n` is infinite. -/
theorem infinite_stepThreePart {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    (stepThreePart δ n).Infinite := by
  exact (infinite_stepThreePart_avoiding hδ0 hδ1 n ∅ (by simp)).mono (Set.sep_subset _ _)

/-! ### Pairwise disjoint rational cluster sequences and dense parameter set -/

private lemma exists_pos_sep_of_tendsto_ne {seq : ℕ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (htend : Filter.Tendsto seq Filter.atTop (nhds a)) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, seq k ≠ b → η ≤ |seq k - b| := by
  classical
  have hd : 0 < |a - b| := abs_sub_pos.mpr hab
  rcases Metric.tendsto_atTop.mp htend (|a - b| / 2) (half_pos hd) with ⟨K₀, hK₀⟩
  let S : Finset ℕ := (Finset.range K₀).filter (fun k ↦ seq k ≠ b)
  let η : ℝ :=
    if hS : S.Nonempty then min (|a - b| / 2) (S.inf' hS (fun k ↦ |seq k - b|)) else |a - b| / 2
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with hS
    · refine lt_min (half_pos hd) ((Finset.lt_inf'_iff hS).mpr fun k hk ↦ ?_)
      exact abs_sub_pos.mpr (Finset.mem_filter.mp hk).2
    · exact half_pos hd
  refine ⟨η, hη_pos, fun k hkb ↦ ?_⟩
  by_cases hk : k < K₀
  · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkb⟩
    have hS : S.Nonempty := ⟨k, hkS⟩
    dsimp [η]
    simp only [hS, ↓reduceDIte]
    exact le_trans (min_le_right _ _) (Finset.inf'_le _ hkS)
  · have hk_ge : K₀ ≤ k := not_lt.mp hk
    have hdist : |seq k - a| < |a - b| / 2 := by
      simpa [Real.dist_eq] using hK₀ k hk_ge
    have htri : |a - b| ≤ |a - seq k| + |seq k - b| := abs_sub_le a (seq k) b
    have hsymm : |a - seq k| = |seq k - a| := abs_sub_comm a (seq k)
    have hhalf_le : |a - b| / 2 ≤ |seq k - b| := by linarith
    have hη_le_half : η ≤ |a - b| / 2 := by
      dsimp [η]
      split_ifs <;> simp
    exact hη_le_half.trans hhalf_le

private noncomputable def clusterSeqStep (m : ℕ)
    (prev : ∀ i < m, { s : ℕ → ℝ // Filter.Tendsto s Filter.atTop (nhds (unitRatSeq i)) }) :
    { s : ℕ → ℝ // (∀ k, s k ∈ unitRatSet) ∧ (∀ k, s k ≠ unitRatSeq m) ∧
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds (unitRatSeq m)) ∧
      ∀ (i : ℕ) (hi : i < m), Disjoint (Set.range (prev i hi).1) (Set.range s) } := by
  classical
  have hprev_sep : ∀ i : Fin m, ∃ η : ℝ, 0 < η ∧
      ∀ k : ℕ, (prev i.1 i.2).1 k ≠ unitRatSeq m → η ≤ |(prev i.1 i.2).1 k - unitRatSeq m| := by
    intro i
    exact exists_pos_sep_of_tendsto_ne (unitRatSeq_injective.ne i.2.ne) (prev i.1 i.2).2
  choose ηf hηf_pos hηf_sep using hprev_sep
  let η : ℝ :=
    if hm : (Finset.univ : Finset (Fin m)).Nonempty then
      min (1 / 3 : ℝ) (Finset.univ.inf' hm ηf)
    else
      1 / 3
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with hm
    · exact lt_min (by norm_num) ((Finset.lt_inf'_iff hm).mpr fun i _ ↦ hηf_pos i)
    · norm_num
  have hη_third : η ≤ 1 / 3 := by
    dsimp [η]
    split_ifs <;> simp
  have hη_sep : ∀ (i : ℕ) (hi : i < m) (k : ℕ),
      (prev i hi).1 k ≠ unitRatSeq m → η ≤ |(prev i hi).1 k - unitRatSeq m| := by
    intro i hi k hne
    let idx : Fin m := ⟨i, hi⟩
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨idx, Finset.mem_univ idx⟩
    have hle_ηf : η ≤ ηf idx := by
      dsimp [η]
      simp only [hm_ne, ↓reduceDIte]
      exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ idx))
    exact hle_ηf.trans (hηf_sep idx k hne)
  let N : ℕ := Nat.ceil (1 / η)
  let step : ℕ → ℝ := fun k ↦ 1 / ((N : ℝ) + (k : ℝ) + 2)
  have hstep_pos : ∀ k, 0 < step k := fun k ↦ by
    dsimp [step]
    positivity
  have hstep_lt_η : ∀ k, step k < η := by
    intro k
    have hceil : 1 / η ≤ (N : ℝ) := Nat.le_ceil (1 / η)
    have hlt_denom : 1 / η < (N : ℝ) + (k : ℝ) + 2 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hdiv := one_div_lt_one_div_of_lt (one_div_pos.mpr hη_pos) hlt_denom
    simpa [step, one_div_one_div] using hdiv
  let s : ℕ → ℝ := fun k ↦
    if unitRatSeq m ≤ 1 / 2 then unitRatSeq m + step k else unitRatSeq m - step k
  have hs_rat : ∀ k, s k ∈ unitRatSet := by
    intro k
    rcases unitRatSeq_mem_unitRatSet m with ⟨⟨hq0, hq1⟩, qm, hqm⟩
    have hk_third : step k < 1 / 3 := (hstep_lt_η k).trans_le hη_third
    dsimp [s]
    split_ifs with hle
    · rw [mem_unitRatSet_iff]
      refine ⟨⟨by linarith [hstep_pos k], by linarith⟩, qm + 1 / ((N : ℚ) + (k : ℚ) + 2), ?_⟩
      dsimp [step]
      push_cast
      rw [hqm]
    · rw [mem_unitRatSet_iff]
      refine ⟨⟨by linarith, by linarith [hstep_pos k]⟩, qm - 1 / ((N : ℚ) + (k : ℚ) + 2), ?_⟩
      dsimp [step]
      push_cast
      rw [hqm]
  have hs_abs : ∀ k, |s k - unitRatSeq m| = step k := by
    intro k
    dsimp [s]
    split_ifs
    · rw [add_sub_cancel_left, abs_of_pos (hstep_pos k)]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (hstep_pos k)]
  have hs_ne : ∀ k, s k ≠ unitRatSeq m := by
    intro k heq
    have h0 : |s k - unitRatSeq m| = 0 := by rw [heq, sub_self, abs_zero]
    linarith [hs_abs k, hstep_pos k]
  have hs_inj : Function.Injective s := by
    intro k₁ k₂ heq
    have hstep_eq : step k₁ = step k₂ := by
      dsimp [s] at heq
      split_ifs at heq <;> linarith
    have hden_eq : (N : ℝ) + (k₁ : ℝ) + 2 = (N : ℝ) + (k₂ : ℝ) + 2 := by
      simpa only [step, one_div, inv_inj] using hstep_eq
    have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact_mod_cast hk_eq
  have hstep_tendsto : Filter.Tendsto step Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun k : ℕ ↦ (N : ℝ) + (k : ℝ) + 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_left _ (N : ℝ) tendsto_natCast_atTop_atTop).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))
    exact tendsto_const_nhds.div_atTop hden
  have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds (unitRatSeq m)) := by
    by_cases hle : unitRatSeq m ≤ 1 / 2
    · have hfun : s = fun k ↦ unitRatSeq m + step k := by
        ext k
        dsimp [s]
        simp only [hle, ↓reduceIte]
      simpa [hfun] using tendsto_const_nhds.add hstep_tendsto
    · have hfun : s = fun k ↦ unitRatSeq m - step k := by
        ext k
        dsimp [s]
        simp only [hle, ↓reduceIte]
      simpa [hfun] using tendsto_const_nhds.sub hstep_tendsto
  have hs_disj : ∀ (i : ℕ) (hi : i < m), Disjoint (Set.range (prev i hi).1) (Set.range s) := by
    intro i hi
    rw [Set.disjoint_left]
    rintro x ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
    have hne : (prev i hi).1 k₁ ≠ unitRatSeq m := by
      rw [← hk₂]
      exact hs_ne k₂
    have hge : η ≤ |(prev i hi).1 k₁ - unitRatSeq m| := hη_sep i hi k₁ hne
    rw [← hk₂, hs_abs k₂] at hge
    exact (not_le_of_gt (hstep_lt_η k₂)) hge
  exact ⟨s, hs_rat, hs_ne, hs_inj, hs_tendsto, hs_disj⟩

private noncomputable def unitRatClusterPkg (m : ℕ) :
    { s : ℕ → ℝ // (∀ k, s k ∈ unitRatSet) ∧ (∀ k, s k ≠ unitRatSeq m) ∧
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds (unitRatSeq m)) } :=
  let step := clusterSeqStep m (fun i _hi ↦
    ⟨(unitRatClusterPkg i).1, (unitRatClusterPkg i).2.2.2.2⟩)
  ⟨step.1, step.2.1, step.2.2.1, step.2.2.2.1, step.2.2.2.2.1⟩
termination_by m

private lemma disjoint_unitRatClusterPkg_lt {i m : ℕ} (hi : i < m) :
    Disjoint (Set.range (unitRatClusterPkg i).1) (Set.range (unitRatClusterPkg m).1) := by
  conv_rhs => rw [unitRatClusterPkg]
  exact (clusterSeqStep m (fun j _hj ↦
    ⟨(unitRatClusterPkg j).1, (unitRatClusterPkg j).2.2.2.2⟩)).2.2.2.2.2 i hi

/-- The $m$-th rational cluster sequence in $[0, 1]$, consisting of distinct rationals different
from `unitRatSeq m`, converging to `unitRatSeq m`, and pairwise range-disjoint across $m$. -/
noncomputable def unitRatClusterSeq (m : ℕ) : ℕ → ℝ :=
  (unitRatClusterPkg m).1

/-- Every term `unitRatClusterSeq m k` is a rational number in $[0, 1]$. -/
theorem unitRatClusterSeq_mem_unitRatSet (m k : ℕ) :
    unitRatClusterSeq m k ∈ unitRatSet := by
  exact (unitRatClusterPkg m).2.1 k

/-- Every term `unitRatClusterSeq m k` belongs to $[0, 1]$. -/
theorem unitRatClusterSeq_mem_Icc (m k : ℕ) :
    unitRatClusterSeq m k ∈ Set.Icc (0 : ℝ) 1 := by
  exact (unitRatClusterSeq_mem_unitRatSet m k).1

/-- Every term `unitRatClusterSeq m k` is distinct from its limit `unitRatSeq m`. -/
theorem unitRatClusterSeq_ne_unitRatSeq (m k : ℕ) :
    unitRatClusterSeq m k ≠ unitRatSeq m := by
  exact (unitRatClusterPkg m).2.2.1 k

/-- Each sequence `unitRatClusterSeq m` is injective. -/
theorem unitRatClusterSeq_injective (m : ℕ) :
    Function.Injective (unitRatClusterSeq m) := by
  exact (unitRatClusterPkg m).2.2.2.1

/-- Each sequence `unitRatClusterSeq m` converges to `unitRatSeq m`. -/
theorem tendsto_unitRatClusterSeq (m : ℕ) :
    Filter.Tendsto (unitRatClusterSeq m) Filter.atTop (nhds (unitRatSeq m)) := by
  exact (unitRatClusterPkg m).2.2.2.2

/-- For $m_1 \neq m_2$, the ranges of `unitRatClusterSeq m₁` and `unitRatClusterSeq m₂` are
disjoint. -/
theorem disjoint_range_unitRatClusterSeq {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (Set.range (unitRatClusterSeq m₁)) (Set.range (unitRatClusterSeq m₂)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact disjoint_unitRatClusterPkg_lt hlt
  · exact (disjoint_unitRatClusterPkg_lt hgt).symm

/-- The $m$-th rational cluster set $Q_m \subset [0, 1]$, defined as the range of
`unitRatClusterSeq m`. -/
noncomputable def unitRatClusterSet (m : ℕ) : Set ℝ :=
  Set.range (unitRatClusterSeq m)

lemma unitRatClusterSet_def (m : ℕ) :
    unitRatClusterSet m = Set.range (unitRatClusterSeq m) := by
  rfl

@[simp, grind =]
lemma mem_unitRatClusterSet_iff {m : ℕ} {x : ℝ} :
    x ∈ unitRatClusterSet m ↔ ∃ k : ℕ, unitRatClusterSeq m k = x := by
  rfl

/-- Distinct indices yield disjoint cluster sets `unitRatClusterSet m₁` and
`unitRatClusterSet m₂`. -/
theorem disjoint_unitRatClusterSet {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (unitRatClusterSet m₁) (unitRatClusterSet m₂) := by
  exact disjoint_range_unitRatClusterSeq hne

/-- Every cluster set `unitRatClusterSet m` is contained in `unitRatSet`. -/
theorem subset_unitRatSet_unitRatClusterSet (m : ℕ) :
    unitRatClusterSet m ⊆ unitRatSet := by
  rintro _ ⟨k, rfl⟩
  exact unitRatClusterSeq_mem_unitRatSet m k

/-- Every cluster set `unitRatClusterSet m` is countable. -/
theorem countable_unitRatClusterSet (m : ℕ) : (unitRatClusterSet m).Countable := by
  exact Set.countable_range (unitRatClusterSeq m)

/-- Every cluster set `unitRatClusterSet m` is infinite. -/
theorem infinite_unitRatClusterSet (m : ℕ) : (unitRatClusterSet m).Infinite := by
  exact Set.infinite_range_of_injective (unitRatClusterSeq_injective m)

/-- The parameter set $T = \bigcup_{m \in \mathbb{N}} Q_m \subset [0, 1]$. -/
noncomputable def paramSet : Set ℝ :=
  ⋃ m : ℕ, unitRatClusterSet m

lemma paramSet_def : paramSet = ⋃ m : ℕ, unitRatClusterSet m := by
  rfl

@[simp, grind =]
lemma mem_paramSet_iff {x : ℝ} :
    x ∈ paramSet ↔ ∃ m : ℕ, x ∈ unitRatClusterSet m := by
  exact Set.mem_iUnion

/-- Every point of `paramSet` is a rational number in $[0, 1]$. -/
theorem subset_unitRatSet_paramSet : paramSet ⊆ unitRatSet := by
  exact Set.iUnion_subset subset_unitRatSet_unitRatClusterSet

/-- The parameter set `paramSet` is contained in $[0, 1]$. -/
theorem subset_Icc_paramSet : paramSet ⊆ Set.Icc (0 : ℝ) 1 := by
  exact subset_unitRatSet_paramSet.trans subset_Icc_unitRatSet

/-- The parameter set `paramSet` is countable. -/
theorem countable_paramSet : paramSet.Countable := by
  exact Set.countable_iUnion countable_unitRatClusterSet

/-- The parameter set `paramSet` is infinite. -/
theorem infinite_paramSet : paramSet.Infinite := by
  exact (infinite_unitRatClusterSet 0).mono (Set.subset_iUnion unitRatClusterSet 0)

/-- The closure of `paramSet` in $\mathbb{R}$ is $[0, 1]$. -/
theorem closure_paramSet_eq_Icc : closure paramSet = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact closure_minimal subset_Icc_paramSet isClosed_Icc
  · intro x hx
    rcases hx with ⟨hx0, hx1⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt_interval : max (0 : ℝ) (x - ε / 2) < min 1 (x + ε / 2) := by
      refine max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
    rcases exists_rat_btwn hlt_interval with ⟨q, hq_low, hq_high⟩
    have hq_rat : (q : ℝ) ∈ unitRatSet := by
      rw [mem_unitRatSet_iff]
      exact ⟨⟨(le_max_left _ _).trans hq_low.le, hq_high.le.trans (min_le_left _ _)⟩, q, rfl⟩
    have hq_dist : dist x (q : ℝ) < ε / 2 := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hq_high.trans_le (min_le_right _ _)],
        by linarith [(le_max_right _ _).trans_lt hq_low]⟩
    rcases mem_range_unitRatSeq_iff.mpr hq_rat with ⟨m, hm⟩
    rcases Metric.tendsto_atTop.mp (tendsto_unitRatClusterSeq m) (ε / 2) (half_pos hε) with
      ⟨k, hk⟩
    refine ⟨unitRatClusterSeq m k,
      mem_paramSet_iff.mpr ⟨m, mem_unitRatClusterSet_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
    have hk_dist : dist (unitRatSeq m) (unitRatClusterSeq m k) < ε / 2 := by
      rw [dist_comm]
      exact hk k le_rfl
    rw [← hm] at hq_dist
    linarith [dist_triangle x (unitRatSeq m) (unitRatClusterSeq m k)]

/-! ### Bijections $g : T \simeq \mathcal{K}$ and $f : T \simeq \mathbb{N}$ -/

private noncomputable def sigmaClusterToParamEquiv :
    (Σ m : ℕ, unitRatClusterSet m) ≃ paramSet :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.2.1, mem_paramSet_iff.mpr ⟨p.1, p.2.2⟩⟩)
    ⟨by
      rintro ⟨m₁, x₁, hx₁⟩ ⟨m₂, x₂, hx₂⟩ heq
      have hval : x₁ = x₂ := Subtype.mk.inj heq
      subst hval
      have hm : m₁ = m₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_unitRatClusterSet hne) hx₁ hx₂
      subst hm
      rfl,
    by
      rintro ⟨x, hx⟩
      rcases mem_paramSet_iff.mp hx with ⟨m, hm⟩
      exact ⟨⟨m, x, hm⟩, rfl⟩⟩

private noncomputable def sigmaPartToFamilyEquiv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Σ m : ℕ, stepThreePart δ m) ≃ stepOneFamily δ :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.2.1, stepThreePart_subset_stepOneFamily δ p.1 p.2.2⟩)
    ⟨by
      rintro ⟨m₁, K₁, hK₁⟩ ⟨m₂, K₂, hK₂⟩ heq
      have hval : K₁ = K₂ := Subtype.mk.inj heq
      subst hval
      have hm : m₁ = m₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_stepThreePart hne) hK₁ hK₂
      subst hm
      rfl,
    by
      rintro ⟨K, hK⟩
      rw [← iUnion_stepThreePart_eq_stepOneFamily hδ0 hδ1] at hK
      rcases Set.mem_iUnion.mp hK with ⟨m, hm⟩
      exact ⟨⟨m, K, hm⟩, rfl⟩⟩

private noncomputable def clusterToPartEquiv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    unitRatClusterSet m ≃ stepThreePart δ m :=
  have _ : Countable (unitRatClusterSet m) := (countable_unitRatClusterSet m).to_subtype
  have _ : Infinite (unitRatClusterSet m) := (infinite_unitRatClusterSet m).to_subtype
  have _ : Countable (stepThreePart δ m) := (countable_stepThreePart δ m).to_subtype
  have _ : Infinite (stepThreePart δ m) := (infinite_stepThreePart hδ0 hδ1 m).to_subtype
  (equivNatOfCountableInfinite (unitRatClusterSet m)).trans
    (equivNatOfCountableInfinite (stepThreePart δ m)).symm

/-- Bijection $g : T \simeq \mathcal{K}$ sending each rational cluster set `unitRatClusterSet m`
onto the corresponding first-hit family part `stepThreePart δ m`. -/
noncomputable def paramSetToFamilyEquiv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    paramSet ≃ stepOneFamily δ :=
  sigmaClusterToParamEquiv.symm.trans
    ((Equiv.sigmaCongrRight (clusterToPartEquiv hδ0 hδ1)).trans
      (sigmaPartToFamilyEquiv hδ0 hδ1))

/-- A parameter $q \in T$ lies in the $m$-th cluster set `unitRatClusterSet m` if and only if its
image under `paramSetToFamilyEquiv` lies in `stepThreePart δ m`. -/
@[grind =]
theorem paramSetToFamilyEquiv_mem_stepThreePart {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (m : ℕ) (q : paramSet) :
    (paramSetToFamilyEquiv hδ0 hδ1 q).1 ∈ stepThreePart δ m ↔ q.1 ∈ unitRatClusterSet m := by
  let p := sigmaClusterToParamEquiv.symm q
  have hp_eq : sigmaClusterToParamEquiv p = q := sigmaClusterToParamEquiv.apply_symm_apply q
  have hq_val : q.1 = p.2.1 := by
    rw [← hp_eq]
    rfl
  have hq_mem : q.1 ∈ unitRatClusterSet p.1 := by
    rw [hq_val]
    exact p.2.2
  have hg_mem : (paramSetToFamilyEquiv hδ0 hδ1 q).1 ∈ stepThreePart δ p.1 := by
    change (clusterToPartEquiv hδ0 hδ1 p.1 p.2).1 ∈ stepThreePart δ p.1
    exact (clusterToPartEquiv hδ0 hδ1 p.1 p.2).2
  constructor
  · intro hm
    have heq : m = p.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_stepThreePart hne) hm hg_mem
    rwa [heq]
  · intro hm
    have heq : m = p.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_unitRatClusterSet hne) hm hq_mem
    rwa [heq]

/-- A member $K \in \mathcal{K}$ lies in `stepThreePart δ m` if and only if its preimage under
`paramSetToFamilyEquiv` lies in `unitRatClusterSet m`. -/
@[grind =]
lemma paramSetToFamilyEquiv_symm_mem_unitRatClusterSet {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (m : ℕ) (K : stepOneFamily δ) :
    ((paramSetToFamilyEquiv hδ0 hδ1).symm K).1 ∈ unitRatClusterSet m ↔
      K.1 ∈ stepThreePart δ m := by
  rw [← paramSetToFamilyEquiv_mem_stepThreePart hδ0 hδ1 m,
    Equiv.apply_symm_apply]

/-- Bijection $f : T \simeq \mathbb{N}$ indexing the countable infinite parameter set `paramSet`. -/
noncomputable def paramSetToNatEquiv : paramSet ≃ ℕ :=
  have _ : Countable paramSet := countable_paramSet.to_subtype
  have _ : Infinite paramSet := infinite_paramSet.to_subtype
  equivNatOfCountableInfinite paramSet

/-! ### Tail cluster avoidance theorems for $T_1$ and $T_2$ -/

private lemma exists_nat_forall_ge_unitRatSeq_notMem (R : Finset ℝ) :
    ∃ n' : ℕ, ∀ n ≥ n', unitRatSeq n ∉ (R : Set ℝ) := by
  have hfin : (unitRatSeq ⁻¹' (R : Set ℝ)).Finite :=
    R.finite_toSet.preimage unitRatSeq_injective.injOn
  let I : Finset ℕ := hfin.toFinset
  refine ⟨I.sup id + 1, fun n hn hmem ↦ ?_⟩
  have hnI : n ∈ I := hfin.mem_toFinset.mpr hmem
  have hle : n ≤ I.sup id := Finset.le_sup (f := id) hnI
  omega

/-- For $0 < \delta < 1$ and any finite set $R_1 \subset \mathbb{R}$, there is a threshold $n'$
such that for every $n \ge n'$ infinitely many parameters $q \in T \cap Q_n$ correspond under
`paramSetToFamilyEquiv` to sets disjoint from $R_1$. -/
theorem exists_nat_forall_ge_infinite_cluster_avoiding {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (R₁ : Finset ℝ) :
    ∃ n' : ℕ, ∀ n ≥ n',
      {q : paramSet | q.1 ∈ unitRatClusterSet n ∧
        ∀ r ∈ R₁, r ∉ (paramSetToFamilyEquiv hδ0 hδ1 q).1}.Infinite := by
  rcases exists_nat_forall_ge_unitRatSeq_notMem R₁ with ⟨n', hn'⟩
  refine ⟨n', fun n hn ↦ ?_⟩
  let A : Set (Set ℝ) := {K ∈ stepThreePart δ n | ∀ r ∈ R₁, r ∉ K}
  have hA_inf : A.Infinite := infinite_stepThreePart_avoiding hδ0 hδ1 n R₁ (hn' n hn)
  have _ : Infinite A := hA_inf.to_subtype
  let φ : A → paramSet := fun K ↦
    (paramSetToFamilyEquiv hδ0 hδ1).symm ⟨K.1, stepThreePart_subset_stepOneFamily δ n K.2.1⟩
  have hφ_inj : Function.Injective φ := by
    intro K₁ K₂ heq
    have hsub := (paramSetToFamilyEquiv hδ0 hδ1).symm.injective heq
    exact Subtype.ext (Subtype.mk.inj hsub)
  have hφ_mem : ∀ K : A, φ K ∈ {q : paramSet | q.1 ∈ unitRatClusterSet n ∧
      ∀ r ∈ R₁, r ∉ (paramSetToFamilyEquiv hδ0 hδ1 q).1} := by
    intro K
    refine ⟨?_, ?_⟩
    · rw [paramSetToFamilyEquiv_symm_mem_unitRatClusterSet]
      exact K.2.1
    · rw [Equiv.apply_symm_apply]
      exact K.2.2
  exact Set.infinite_of_injective_forall_mem hφ_inj hφ_mem

/-- For $0 < \delta < 1$, any finite sets $R_1, R_2 \subset \mathbb{R}$, and any sequence
`εSeq : ℕ → ℝ` converging to $0$, there is a threshold $n''$ such that for every $n \ge n''$
infinitely many parameters $q \in T \cap Q_n$ simultaneously avoid $R_1$ in their associated
compact set and satisfy $2 \, \varepsilon_{f(q)} < |b - q|$ for all $b \in R_2$. -/
theorem exists_nat_forall_ge_infinite_cluster_avoiding_and_close {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (R₁ R₂ : Finset ℝ) {εSeq : ℕ → ℝ}
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0)) :
    ∃ n'' : ℕ, ∀ n ≥ n'',
      {q : paramSet |
        ((∀ r ∈ R₁, r ∉ (paramSetToFamilyEquiv hδ0 hδ1 q).1) ∧
          ∀ b ∈ R₂, 2 * εSeq (paramSetToNatEquiv q) < |b - q.1|) ∧
        q.1 ∈ unitRatClusterSet n}.Infinite := by
  classical
  rcases exists_nat_forall_ge_infinite_cluster_avoiding hδ0 hδ1 R₁ with ⟨n', hn'⟩
  rcases exists_nat_forall_ge_unitRatSeq_notMem R₂ with ⟨n₂, hn₂⟩
  refine ⟨max n' n₂, fun n hn ↦ ?_⟩
  have hS₁_inf :
      {q : paramSet | q.1 ∈ unitRatClusterSet n ∧
        ∀ r ∈ R₁, r ∉ (paramSetToFamilyEquiv hδ0 hδ1 q).1}.Infinite :=
    hn' n (le_trans (le_max_left _ _) hn)
  have hqn_not_R₂ : unitRatSeq n ∉ (R₂ : Set ℝ) := hn₂ n (le_trans (le_max_right _ _) hn)
  let ε' : ℝ :=
    if hR₂ : R₂.Nonempty then (R₂.inf' hR₂ (fun b ↦ |b - unitRatSeq n|)) / 2 else 1
  have hε'_pos : 0 < ε' := by
    dsimp [ε']
    split_ifs with hR₂
    · refine half_pos ((Finset.lt_inf'_iff hR₂).mpr fun b hb ↦ abs_sub_pos.mpr ?_)
      rintro rfl
      exact hqn_not_R₂ hb
    · exact zero_lt_one
  have hε'_sep : ∀ b ∈ R₂, 2 * ε' ≤ |b - unitRatSeq n| := by
    intro b hb
    have hR₂ : R₂.Nonempty := ⟨b, hb⟩
    dsimp [ε']
    simp only [hR₂, ↓reduceDIte]
    linarith [Finset.inf'_le (fun c ↦ |c - unitRatSeq n|) hb]
  let B₁ : Set paramSet :=
    {q : paramSet | q.1 ∈ unitRatClusterSet n ∧ ¬ |q.1 - unitRatSeq n| < ε'}
  have hB₁_fin : B₁.Finite := by
    rcases Metric.tendsto_atTop.mp (tendsto_unitRatClusterSeq n) ε' hε'_pos with ⟨K₀, hK₀⟩
    have himg_sub : Subtype.val '' B₁ ⊆ ↑((Finset.range K₀).image (unitRatClusterSeq n)) := by
      rintro _ ⟨q, ⟨⟨k, hk⟩, hnot_lt⟩, rfl⟩
      have hk_lt : k < K₀ := by
        by_contra hk_ge
        have hlt : |unitRatClusterSeq n k - unitRatSeq n| < ε' := by
          simpa [Real.dist_eq] using hK₀ k (not_lt.mp hk_ge)
        rw [hk] at hlt
        exact hnot_lt hlt
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk⟩)
    exact Set.Finite.of_finite_image
      (((Finset.range K₀).image (unitRatClusterSeq n)).finite_toSet.subset himg_sub)
      Subtype.val_injective.injOn
  let B₂ : Set paramSet :=
    {q : paramSet | ¬ 2 * εSeq (paramSetToNatEquiv q) < ε'}
  have hB₂_fin : B₂.Finite := by
    have hev := (tendsto_order.mp hε).2 (ε' / 2) (half_pos hε'_pos)
    rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
    have himg_sub : paramSetToNatEquiv '' B₂ ⊆ ↑(Finset.range M₀) := by
      rintro _ ⟨q, hnot_lt, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      by_contra hge
      have hlt : εSeq (paramSetToNatEquiv q) < ε' / 2 := hM₀ _ (not_lt.mp hge)
      exact hnot_lt (by linarith)
    exact Set.Finite.of_finite_image
      ((Finset.range M₀).finite_toSet.subset himg_sub)
      paramSetToNatEquiv.injective.injOn
  have hdiff_inf := hS₁_inf.sdiff (hB₁_fin.union hB₂_fin)
  refine hdiff_inf.mono ?_
  rintro q ⟨⟨hq_cl, hq_R₁⟩, hq_notB⟩
  have hq_close : |q.1 - unitRatSeq n| < ε' := by
    by_contra hnot
    exact hq_notB (Or.inl ⟨hq_cl, hnot⟩)
  have hq_ε : 2 * εSeq (paramSetToNatEquiv q) < ε' := by
    by_contra hnot
    exact hq_notB (Or.inr hnot)
  refine ⟨⟨hq_R₁, fun b hb ↦ ?_⟩, hq_cl⟩
  have htri : |b - unitRatSeq n| ≤ |b - q.1| + |q.1 - unitRatSeq n| :=
    abs_sub_le b q.1 (unitRatSeq n)
  have hsep := hε'_sep b hb
  linarith


end Papers.arxiv_2509_06731
