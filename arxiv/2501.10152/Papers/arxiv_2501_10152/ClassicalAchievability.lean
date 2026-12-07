module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.ProblemFormulation
public import PaperLib.Combinatorics.BlockDesign.TDesign

import Mathlib.Data.Finset.Max

/-!
# Classical Achievability: Block-Design Mechanisms and Tightness of the Classical PUT

Balanced incomplete block designs (BIBDs), parameter identities and boundary cases, classical
block-design privacy mechanisms, closed-form symmetric (`η = 1`) and asymmetric (`η ∈ (0, 1]`)
error-exponent utilities, and achievability of the classical privacy-utility trade-off (PUT)
bounds, corresponding to Sections VI.2 and VIII.5 of Nam, Park, Lee, and Bae
(`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.IsRegularUniformPairwiseBIBD`,
  `Papers.arxiv_2501_10152.IsRegularUniformPairwiseBIBD.isBIBD`,
  `Papers.arxiv_2501_10152.isRegularUniformPairwiseBIBD_of_isBIBD`,
  `Papers.arxiv_2501_10152.isRegularUniformPairwiseBIBD_iff_isBIBD`,
  `Papers.arxiv_2501_10152.IsRegularUniformPairwiseBIBD.param_identities`,
  `Papers.arxiv_2501_10152.exists_bibd_for_k`:
  regular uniform pairwise-balanced BIBDs, bridges with `Finset.IsBIBD`, necessary parameter
  identities and boundary cases, and existence via complete `k`-uniform hypergraphs.
- `Papers.arxiv_2501_10152.blockDesignMech`,
  `Papers.arxiv_2501_10152.isRowStochastic_blockDesignMech`,
  `Papers.arxiv_2501_10152.isLDP_blockDesignMech`:
  classical `(v, k, λ, ε)`-block design mechanism and its `ε`-LDP guarantee.
- `Papers.arxiv_2501_10152.classicalChernoff_blockDesignMech_one`,
  `Papers.arxiv_2501_10152.classicalSymmUtility_blockDesignMech_one`,
  `Papers.arxiv_2501_10152.classicalSymmUtility_blockDesignMech_one_eq_exp`,
  `Papers.arxiv_2501_10152.classicalOutput_uniformDist_blockDesignMech`,
  `Papers.arxiv_2501_10152.classicalOutput_smoothedPointMass_blockDesignMech`,
  `Papers.arxiv_2501_10152.classicalAsymmUtility_blockDesignMech`:
  exact symmetric (`η = 1`) and asymmetric (`η ∈ (0, 1]`) utilities of block-design mechanisms.
- `Papers.arxiv_2501_10152.exists_isLDP_classicalSymmUtility_eq_upperBound_one`,
  `Papers.arxiv_2501_10152.classicalSymmUpperBound_le_PUT_one`,
  `Papers.arxiv_2501_10152.exists_isLDP_classicalAsymmUtility_eq_formula`,
  `Papers.arxiv_2501_10152.classicalAsymmFormula_le_PUT`:
  achievability of the classical symmetric (`η = 1`) and asymmetric (`η ∈ (0, 1]`) PUT bounds.

## Source correspondence

- `draft.tex`, Section `\label{sec:CPUT}`, Subsection
  `Achievability: Classical PUT`, and Section `\label{sec:CPUT_achieve_pf}` (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped Finset Matrix

namespace Papers.arxiv_2501_10152

section BlockDesigns

/-- A block family `(V, B)` is an `(r, k, l)`-balanced incomplete block design (BIBD) if `B` is
nonempty, every point `p ∈ V` lies in `r` blocks, every block `e ∈ B` has cardinality `k`, and
every pair of distinct points `p₁ ≠ p₂` lies in `l` blocks. -/
def IsRegularUniformPairwiseBIBD {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (r k l : ℕ) : Prop :=
  B.Nonempty ∧ (∀ p : V, #(B.filter (p ∈ ·)) = r) ∧ (∀ e ∈ B, #e = k) ∧
    (∀ p₁ p₂ : V, p₁ ≠ p₂ → #(B.filter ({p₁, p₂} ⊆ ·)) = l)

/-- Definitional unfolding of `IsRegularUniformPairwiseBIBD`. -/
theorem isRegularUniformPairwiseBIBD_def {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (r k l : ℕ) :
    IsRegularUniformPairwiseBIBD B r k l =
      (B.Nonempty ∧ (∀ p : V, #(B.filter (p ∈ ·)) = r) ∧ (∀ e ∈ B, #e = k) ∧
        (∀ p₁ p₂ : V, p₁ ≠ p₂ → #(B.filter ({p₁, p₂} ⊆ ·)) = l)) := rfl

/-- Characterization of `IsRegularUniformPairwiseBIBD`. -/
@[simp, grind =]
theorem isRegularUniformPairwiseBIBD_iff {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (r k l : ℕ) :
    IsRegularUniformPairwiseBIBD B r k l ↔
      B.Nonempty ∧ (∀ p : V, #(B.filter (p ∈ ·)) = r) ∧ (∀ e ∈ B, #e = k) ∧
        (∀ p₁ p₂ : V, p₁ ≠ p₂ → #(B.filter ({p₁, p₂} ⊆ ·)) = l) := Iff.rfl

/-- The block family of an `IsRegularUniformPairwiseBIBD` is nonempty. -/
theorem IsRegularUniformPairwiseBIBD.nonempty {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l) :
    B.Nonempty := hB.1

/-- Every point lies in `r` blocks of an `IsRegularUniformPairwiseBIBD`. -/
theorem IsRegularUniformPairwiseBIBD.card_filter_mem {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l) (p : V) :
    #(B.filter (p ∈ ·)) = r := hB.2.1 p

/-- Every block in an `IsRegularUniformPairwiseBIBD` has cardinality `k`. -/
theorem IsRegularUniformPairwiseBIBD.card_block {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    {e : Finset V} (he : e ∈ B) : #e = k := hB.2.2.1 e he

/-- Every pair of distinct points lies in `l` blocks of an `IsRegularUniformPairwiseBIBD`. -/
theorem IsRegularUniformPairwiseBIBD.card_filter_pair {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    {p₁ p₂ : V} (hne : p₁ ≠ p₂) : #(B.filter ({p₁, p₂} ⊆ ·)) = l := hB.2.2.2 p₁ p₂ hne

/-- The block size `k` of an `IsRegularUniformPairwiseBIBD` is at most `Fintype.card V`. -/
theorem IsRegularUniformPairwiseBIBD.card_block_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l) :
    k ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := hB.1
  calc k = #e := (hB.2.2.1 e he).symm
    _ ≤ #(Finset.univ : Finset V) := Finset.card_le_card (Finset.subset_univ e)
    _ = Fintype.card V := Finset.card_univ

/-- The number of blocks `#B` of an `IsRegularUniformPairwiseBIBD` is at least `1`. -/
theorem IsRegularUniformPairwiseBIBD.one_le_card_blocks {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l) :
    1 ≤ #B := Finset.card_pos.mpr hB.1

/-- When `1 ≤ Fintype.card V`, the regularity `r` is at most `#B`. -/
theorem IsRegularUniformPairwiseBIBD.reg_le_card_blocks {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    (hv : 1 ≤ Fintype.card V) : r ≤ #B := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hv
  rw [← hB.2.1 p]
  exact Finset.card_filter_le B (p ∈ ·)

/-- When `2 ≤ k`, the pairwise index `l` of an `IsRegularUniformPairwiseBIBD` is positive. -/
theorem IsRegularUniformPairwiseBIBD.pos_lambda {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    (hk : 2 ≤ k) : 0 < l := by
  obtain ⟨e, he⟩ := hB.1
  have he2 : 1 < #e := by rw [hB.2.2.1 e he]; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp he2
  have hsub : {p₁, p₂} ⊆ e :=
    Finset.insert_subset_iff.mpr ⟨hp₁, Finset.singleton_subset_iff.mpr hp₂⟩
  rw [← hB.2.2.2 p₁ p₂ hne]
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsub⟩⟩

/-- Every `IsRegularUniformPairwiseBIBD` with `2 ≤ k` is a `Finset.IsBIBD`. -/
theorem IsRegularUniformPairwiseBIBD.isBIBD {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    (hk : 2 ≤ k) : B.IsBIBD (Fintype.card V) k l := by
  rw [Finset.isBIBD_iff]
  refine ⟨rfl, hB.pos_lambda hk, hB.2.2.1, fun T hT ↦ ?_⟩
  obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
  exact hB.2.2.2 p₁ p₂ hne

/-- Every `(v, k, l)`-BIBD `B` (`Finset.IsBIBD`) with `2 ≤ k ≤ v` is an
`IsRegularUniformPairwiseBIBD` with regularity `r = l * (v - 1) / (k - 1)`. -/
theorem isRegularUniformPairwiseBIBD_of_isBIBD {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {v k l : ℕ} (hB : B.IsBIBD v k l) (hk : 2 ≤ k) (hkv : k ≤ v) :
    IsRegularUniformPairwiseBIBD B (l * (v - 1) / (k - 1)) k l := by
  have hk1 : 0 < k - 1 := by omega
  refine ⟨hB.nonempty (by omega), fun p ↦ ?_, fun _ he ↦ hB.card_block he,
    fun p₁ p₂ hne ↦ hB.card_filter_subset_eq (Finset.card_pair hne)⟩
  have hdeg := hB.card_filter_mem_mul_eq (by decide : 1 ≤ 2) p
  rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right, Nat.choose_one_right] at hdeg
  rw [← hdeg, Nat.mul_div_cancel _ hk1]

/-- Equivalence between `IsRegularUniformPairwiseBIBD` and `Finset.IsBIBD` for `2 ≤ k ≤ |V|`. -/
theorem isRegularUniformPairwiseBIBD_iff_isBIBD {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hk : 2 ≤ k) (hkv : k ≤ Fintype.card V) :
    IsRegularUniformPairwiseBIBD B r k l ↔
      B.IsBIBD (Fintype.card V) k l ∧ r * (k - 1) = l * (Fintype.card V - 1) := by
  refine ⟨fun hB ↦ ⟨hB.isBIBD hk, ?_⟩, fun ⟨hbibd, hr⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hdeg := (hB.isBIBD hk).card_filter_mem_mul_eq (by decide : 1 ≤ 2) p
    rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right, Nat.choose_one_right] at hdeg
    rwa [hB.2.1 p] at hdeg
  · have hk1 : 0 < k - 1 := by omega
    have hreg : r = l * (Fintype.card V - 1) / (k - 1) := by
      rw [← hr, Nat.mul_div_cancel _ hk1]
    rw [hreg]
    exact isRegularUniformPairwiseBIBD_of_isBIBD hbibd hk hkv

/-- Replication identity `r * (k - 1) = l * (|V| - 1)` for `2 ≤ k`. -/
theorem IsRegularUniformPairwiseBIBD.mul_pred_eq {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    (hk : 2 ≤ k) : r * (k - 1) = l * (Fintype.card V - 1) :=
  ((isRegularUniformPairwiseBIBD_iff_isBIBD hk hB.card_block_le_card).mp hB).2

/-- Boundary case `k = 0`: when `1 ≤ |V|`, `r = 0` and `#B = 1`. -/
theorem IsRegularUniformPairwiseBIBD.eq_zero_and_one_of_k_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {B : Finset (Finset V)} {r k l : ℕ}
    (hB : IsRegularUniformPairwiseBIBD B r k l) (hv : 1 ≤ Fintype.card V) (hk : k = 0) :
    r = 0 ∧ #B = 1 := by
  subst hk
  have hall_empty : ∀ e ∈ B, e = ∅ := fun e he ↦ Finset.card_eq_zero.mp (hB.2.2.1 e he)
  obtain ⟨e₀, he₀⟩ := hB.1
  have hB_eq : B = {∅} := by
    ext e
    simp only [Finset.mem_singleton]
    exact ⟨hall_empty e, fun h ↦ h ▸ hall_empty e₀ he₀ ▸ he₀⟩
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hv
  have hfilt : B.filter (p ∈ ·) = ∅ := by
    rw [hB_eq]
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    simp
  refine ⟨?_, ?_⟩
  · rw [← hB.2.1 p, hfilt, Finset.card_empty]
  · rw [hB_eq, Finset.card_singleton]

/-- Boundary case `k = 1`: `r = 1` and `#B = |V|`. -/
theorem IsRegularUniformPairwiseBIBD.eq_one_and_card_of_k_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {B : Finset (Finset V)} {r k l : ℕ}
    (hB : IsRegularUniformPairwiseBIBD B r k l) (hk : k = 1) :
    r = 1 ∧ #B = Fintype.card V := by
  subst hk
  obtain ⟨e₀, he₀⟩ := hB.1
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hB.2.2.1 e₀ he₀)
  have hr_ge : 1 ≤ r := by
    rw [← hB.2.1 p₀]
    refine Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, ?_⟩⟩
    rw [hp₀]
    exact Finset.mem_singleton_self p₀
  have hsub_sing : ∀ p : V, B.filter (p ∈ ·) ⊆ ({ {p} } : Finset (Finset V)) := by
    intro p e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_singleton]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hB.2.2.1 e he.1)
    have hpq : p = q := by
      have hp_mem := he.2
      rw [hq, Finset.mem_singleton] at hp_mem
      exact hp_mem
    rw [hq, hpq]
  have hr_le : r ≤ 1 := by
    rw [← hB.2.1 p₀]
    calc #(B.filter (p₀ ∈ ·)) ≤ #({ {p₀} } : Finset (Finset V)) :=
          Finset.card_le_card (hsub_sing p₀)
      _ = 1 := Finset.card_singleton _
  have hr_eq : r = 1 := le_antisymm hr_le hr_ge
  have hB_eq : B = Finset.univ.image singleton := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun he ↦ ?_, ?_⟩
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hB.2.2.1 e he)
      exact ⟨q, hq.symm⟩
    · rintro ⟨p, rfl⟩
      have hne : (B.filter (p ∈ ·)).Nonempty := by
        rw [← Finset.card_pos, hB.2.1 p, hr_eq]
        exact zero_lt_one
      obtain ⟨e, he⟩ := hne
      have he_eq := Finset.mem_singleton.mp (hsub_sing p he)
      exact he_eq ▸ (Finset.mem_filter.mp he).1
  refine ⟨hr_eq, ?_⟩
  rw [hB_eq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- Boundary case `k = |V|`: when `1 ≤ |V|`, `r = 1` and `#B = 1`. -/
theorem IsRegularUniformPairwiseBIBD.eq_one_and_one_of_k_eq_card {V : Type*} [Fintype V]
    [DecidableEq V] {B : Finset (Finset V)} {r k l : ℕ}
    (hB : IsRegularUniformPairwiseBIBD B r k l) (hv : 1 ≤ Fintype.card V)
    (hk : k = Fintype.card V) :
    r = 1 ∧ #B = 1 := by
  subst hk
  have hall_univ : ∀ e ∈ B, e = Finset.univ := fun e he ↦
    Finset.eq_univ_of_card e (hB.2.2.1 e he)
  obtain ⟨e₀, he₀⟩ := hB.1
  have hB_eq : B = {Finset.univ} := by
    ext e
    simp only [Finset.mem_singleton]
    exact ⟨hall_univ e, fun h ↦ h ▸ hall_univ e₀ he₀ ▸ he₀⟩
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hv
  have hfilt : B.filter (p ∈ ·) = {Finset.univ} := by
    rw [hB_eq]
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact Finset.mem_univ p
  refine ⟨?_, ?_⟩
  · rw [← hB.2.1 p, hfilt, Finset.card_singleton]
  · rw [hB_eq, Finset.card_singleton]

private lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ihm]
    cases m with
    | zero => simp
    | succ m => simp; ring

/-- Block-point incidence identity `#B * k = |V| * r` for `1 ≤ |V|`. -/
theorem IsRegularUniformPairwiseBIBD.card_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    (hv : 1 ≤ Fintype.card V) : #B * k = Fintype.card V * r := by
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨hr, hb⟩ := hB.eq_zero_and_one_of_k_eq_zero hv rfl
    simp [hr, hb]
  rcases eq_or_ne k 1 with rfl | hk1
  · obtain ⟨hr, hb⟩ := hB.eq_one_and_card_of_k_eq_one rfl
    simp [hr, hb]
  have hk2 : 2 ≤ k := by omega
  have hbibd := hB.isBIBD hk2
  have h1 : (#B * k) * (k - 1) = (Fintype.card V * r) * (k - 1) := by
    calc (#B * k) * (k - 1)
        = #B * (k * (k - 1)) := by ring
      _ = #B * (k.choose 2 * 2) := by rw [choose_two_mul_two k]
      _ = (#B * k.choose 2) * 2 := by ring
      _ = (l * (Fintype.card V).choose 2) * 2 := by rw [hbibd.card_mul_choose_eq]
      _ = l * ((Fintype.card V).choose 2 * 2) := by ring
      _ = l * (Fintype.card V * (Fintype.card V - 1)) := by rw [choose_two_mul_two]
      _ = Fintype.card V * (l * (Fintype.card V - 1)) := by ring
      _ = Fintype.card V * (r * (k - 1)) := by rw [hB.mul_pred_eq hk2]
      _ = (Fintype.card V * r) * (k - 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) h1

/-- Fisher's inequality `|V| ≤ #B` for `2 ≤ k < |V|`. -/
theorem IsRegularUniformPairwiseBIBD.card_ground_le_card_blocks {V : Type*} [Fintype V]
    [DecidableEq V] {B : Finset (Finset V)} {r k l : ℕ}
    (hB : IsRegularUniformPairwiseBIBD B r k l) (hk : 2 ≤ k) (hkv : k < Fintype.card V) :
    Fintype.card V ≤ #B := by
  have hbibd := hB.isBIBD hk
  have hle := @Configuration.IsBlockDesign.card_points_le_card_lines V B _ _ _ k l
    hbibd.configurationIsBlockDesign (by rw [Nat.card_eq_fintype_card]; omega)
    (by rw [Nat.card_eq_fintype_card]; exact hkv) hbibd.pos
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe] at hle

/-- Combined BIBD parameter identities for `2 ≤ k < |V|`: `r * (k - 1) = l * (|V| - 1)`,
`#B * k = |V| * r`, `0 < l`, and `|V| ≤ #B`. -/
theorem IsRegularUniformPairwiseBIBD.param_identities {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {r k l : ℕ} (hB : IsRegularUniformPairwiseBIBD B r k l)
    (hk : 2 ≤ k) (hkv : k < Fintype.card V) :
    r * (k - 1) = l * (Fintype.card V - 1) ∧ #B * k = Fintype.card V * r ∧ 0 < l ∧
      Fintype.card V ≤ #B :=
  ⟨hB.mul_pred_eq hk, hB.card_mul_eq (by omega), hB.pos_lambda hk,
    hB.card_ground_le_card_blocks hk hkv⟩

/-- The complete `k`-uniform hypergraph `(univ : Finset (Fin v)).powersetCard k` forms an
`IsRegularUniformPairwiseBIBD` for `2 ≤ v` and `1 ≤ k < v`. -/
theorem isRegularUniformPairwiseBIBD_powersetCard_univ {v k : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k)
    (hkv : k < v) :
    IsRegularUniformPairwiseBIBD ((Finset.univ : Finset (Fin v)).powersetCard k)
      ((v - 1).choose (k - 1)) k (if 2 ≤ k then (v - 2).choose (k - 2) else 0) := by
  let B : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powersetCard k
  have hcard : 2 ≤ #B := by
    dsimp only [B]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hv_eq : v = (v - 1) + 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hv_eq, hk_eq, Nat.choose_succ_succ]
    have h1 : 1 ≤ (v - 1).choose (k - 1) := Nat.choose_pos (by omega)
    have h2 : 1 ≤ (v - 1).choose (k - 1).succ := Nat.choose_pos (by omega)
    linarith
  refine ⟨Finset.card_pos.mp (Nat.lt_of_lt_of_le zero_lt_two hcard), fun p ↦ ?_,
    fun _ he ↦ (Finset.mem_powersetCard.mp he).2, fun p₁ p₂ hp ↦ ?_⟩
  · have hfilt : B.filter (p ∈ ·) = B.filter ({p} ⊆ ·) := by ext e; simp
    rw [hfilt, Finset.card_filter_powersetCard_subset {p} Finset.univ k (Finset.subset_univ _)
      (by simp [hk1]), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  · split_ifs with hk2
    · rw [Finset.card_filter_powersetCard_subset {p₁, p₂} Finset.univ k (Finset.subset_univ _)
        (by rw [Finset.card_pair hp]; exact hk2), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hp]
    · have hk_eq : k = 1 := by omega
      have hemp : B.filter ({p₁, p₂} ⊆ ·) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he hsub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hp, (Finset.mem_powersetCard.mp he).2, hk_eq] at hle
        omega
      rw [hemp, Finset.card_empty]

/-- For every `2 ≤ v` and `1 ≤ k < v`, there exists an indexed `(v, k, l)`-BIBD
`blocks : Fin b → Finset (Fin v)` with `2 ≤ b` and `r ≤ b`. -/
theorem exists_bibd_for_k {v k : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k < v) :
    ∃ (b r l : ℕ) (blocks : Fin b → Finset (Fin v)),
      2 ≤ b ∧ r ≤ b ∧ Function.Injective blocks ∧
        IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l := by
  let B : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powersetCard k
  let b : ℕ := #B
  let r : ℕ := (v - 1).choose (k - 1)
  let l : ℕ := if 2 ≤ k then (v - 2).choose (k - 2) else 0
  let blocks : Fin b → Finset (Fin v) := fun y ↦ (B.equivFin.symm y).1
  have hinj : Function.Injective blocks := fun y₁ y₂ h ↦
    B.equivFin.symm.injective (Subtype.ext h)
  have himg : Finset.univ.image blocks = B := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (B.equivFin.symm y).2,
      fun he ↦ ⟨B.equivFin ⟨e, he⟩, by simp [blocks]⟩⟩
  have hB : IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l := by
    rw [himg]
    exact isRegularUniformPairwiseBIBD_powersetCard_univ hv hk1 hkv
  have hb2 : 2 ≤ b := by
    dsimp only [b, B]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hv_eq : v = (v - 1) + 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hv_eq, hk_eq, Nat.choose_succ_succ]
    have h1 : 1 ≤ (v - 1).choose (k - 1) := Nat.choose_pos (by omega)
    have h2 : 1 ≤ (v - 1).choose (k - 1).succ := Nat.choose_pos (by omega)
    linarith
  have hrb : r ≤ b := by
    have hle := hB.reg_le_card_blocks (by simp; omega)
    rwa [himg] at hle
  exact ⟨b, r, l, blocks, hb2, hrb, hinj, hB⟩

end BlockDesigns

section BlockDesignMechanism

/-- Classical `(v, k, λ, ε)`-block design mechanism `q ∈ ℝ^{v × b}` constructed from an indexed
block family `blocks : Fin b → Finset (Fin v)` with regularity `r`. -/
def blockDesignMech {v b : ℕ} (blocks : Fin b → Finset (Fin v)) (r : ℕ) (ε : ℝ) :
    Matrix (Fin v) (Fin b) ℝ :=
  Matrix.of fun x y ↦
    if x ∈ blocks y then Real.exp ε / (r * Real.exp ε + (b - r : ℕ))
    else 1 / (r * Real.exp ε + (b - r : ℕ))

/-- Definitional unfolding of `blockDesignMech`. -/
theorem blockDesignMech_def {v b : ℕ} (blocks : Fin b → Finset (Fin v)) (r : ℕ) (ε : ℝ) :
    blockDesignMech blocks r ε =
      Matrix.of fun x y ↦
        if x ∈ blocks y then Real.exp ε / (r * Real.exp ε + (b - r : ℕ))
        else 1 / (r * Real.exp ε + (b - r : ℕ)) := rfl

/-- Pointwise evaluation of `blockDesignMech`. -/
@[simp, grind =]
theorem blockDesignMech_apply {v b : ℕ} (blocks : Fin b → Finset (Fin v)) (r : ℕ) (ε : ℝ)
    (x : Fin v) (y : Fin b) :
    blockDesignMech blocks r ε x y =
      if x ∈ blocks y then Real.exp ε / (r * Real.exp ε + (b - r : ℕ))
      else 1 / (r * Real.exp ε + (b - r : ℕ)) := rfl

private lemma blockDesignDenom_pos {b r : ℕ} (hb : 1 ≤ b) (hrb : r ≤ b) (ε : ℝ) :
    0 < (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, zero_mul, tsub_zero, zero_add]
    exact Nat.cast_pos.mpr hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hr) (Real.exp_pos ε))
      (Nat.cast_nonneg _)

private lemma sum_univ_ite_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (c₁ c₂ : ℝ) :
    (∑ y : α, if p y then c₁ else c₂) =
      (#(Finset.univ.filter p) : ℝ) * c₁ + (#(Finset.univ.filter fun y ↦ ¬ p y) : ℝ) * c₂ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p (fun y ↦ if p y then c₁ else c₂)]
  congr 1
  · calc (∑ y ∈ Finset.univ.filter p, if p y then c₁ else c₂)
        = ∑ _ ∈ Finset.univ.filter p, c₁ :=
          Finset.sum_congr rfl fun y hy ↦ by
            have hp := (Finset.mem_filter.mp hy).2
            split_ifs
            rfl
      _ = (#(Finset.univ.filter p) : ℝ) * c₁ := by simp
  · calc (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ p y), if p y then c₁ else c₂)
        = ∑ _ ∈ Finset.univ.filter (fun y ↦ ¬ p y), c₂ :=
          Finset.sum_congr rfl fun y hy ↦ by
            have hp := (Finset.mem_filter.mp hy).2
            split_ifs
            rfl
      _ = (#(Finset.univ.filter fun y ↦ ¬ p y) : ℝ) * c₂ := by simp

/-- Every entry of `blockDesignMech blocks r ε` is nonnegative when `1 ≤ b` and `r ≤ b`. -/
theorem blockDesignMech_nonneg {v b r : ℕ} (hb : 1 ≤ b) (hrb : r ≤ b) (ε : ℝ)
    (blocks : Fin b → Finset (Fin v)) (x : Fin v) (y : Fin b) :
    0 ≤ blockDesignMech blocks r ε x y := by
  rw [blockDesignMech_apply]
  have hD := blockDesignDenom_pos hb hrb ε
  split_ifs <;> positivity

/-- Every row of `blockDesignMech blocks r ε` sums to `1` under `r`-regularity. -/
theorem sum_blockDesignMech_row {v b r : ℕ} (hb : 1 ≤ b) (hrb : r ≤ b) (ε : ℝ)
    {blocks : Fin b → Finset (Fin v)} {x : Fin v}
    (hx : #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r) :
    ∑ y : Fin b, blockDesignMech blocks r ε x y = 1 := by
  have hD := blockDesignDenom_pos hb hrb ε
  have hnot : #(Finset.univ.filter fun y ↦ x ∉ blocks y) = b - r := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
      (p := fun y ↦ x ∈ blocks y)
    rw [hx, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  simp_rw [blockDesignMech_apply]
  rw [sum_univ_ite_const, hx, hnot]
  set D : ℝ := (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)
  calc (r : ℝ) * (Real.exp ε / D) + ((b - r : ℕ) : ℝ) * (1 / D)
      = D / D := by dsimp only [D]; ring
    _ = 1 := div_self hD.ne'

/-- `blockDesignMech blocks r ε` is row stochastic under `r`-regularity. -/
theorem isRowStochastic_blockDesignMech {v b r : ℕ} (hb : 1 ≤ b) (hrb : r ≤ b) (ε : ℝ)
    {blocks : Fin b → Finset (Fin v)}
    (hreg : ∀ x : Fin v, #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r) :
    IsRowStochastic (blockDesignMech blocks r ε) :=
  ⟨blockDesignMech_nonneg hb hrb ε blocks, fun x ↦ sum_blockDesignMech_row hb hrb ε (hreg x)⟩

/-- `blockDesignMech blocks r ε` is an `ε`-LDP mechanism for `ε ≥ 0` under `r`-regularity. -/
theorem isLDP_blockDesignMech {v b r : ℕ} (hb : 1 ≤ b) (hrb : r ≤ b) {ε : ℝ} (hε : 0 ≤ ε)
    {blocks : Fin b → Finset (Fin v)}
    (hreg : ∀ x : Fin v, #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r) :
    IsLDP ε (blockDesignMech blocks r ε) := by
  refine ⟨isRowStochastic_blockDesignMech hb hrb ε hreg, fun x x' y ↦ ?_⟩
  have hD := blockDesignDenom_pos hb hrb ε
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  simp only [blockDesignMech_apply]
  split_ifs
  · calc Real.exp ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))
        = 1 * (Real.exp ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))) := (one_mul _).symm
      _ ≤ Real.exp ε * (Real.exp ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp1 (div_nonneg (Real.exp_pos ε).le hD.le)
  · rw [mul_one_div]
  · calc 1 / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))
        = (1 * 1) / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)) := by ring
      _ ≤ (Real.exp ε * Real.exp ε) / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hexp1 hexp1 zero_le_one (Real.exp_pos ε).le) hD.le
      _ = Real.exp ε * (Real.exp ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))) := by ring
  · calc 1 / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))
        = 1 * (1 / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))) := (one_mul _).symm
      _ ≤ Real.exp ε * (1 / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp1 (one_div_nonneg.mpr hD.le)

end BlockDesignMechanism

section BlockDesignUtilities

private lemma card_univ_filter_blocks {v b : ℕ} {blocks : Fin b → Finset (Fin v)}
    (hinj : Function.Injective blocks) (P : Finset (Fin v) → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun y ↦ P (blocks y)) = #((Finset.univ.image blocks).filter P) := by
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨y, hPy, hy⟩ ↦ ⟨⟨y, hy⟩, hy ▸ hPy⟩, fun ⟨⟨y, hy⟩, hPe⟩ ↦ ⟨y, hy.symm ▸ hPe, hy⟩⟩

private lemma indexedBIBD_props {v b r k l : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k < v)
    {blocks : Fin b → Finset (Fin v)} (hinj : Function.Injective blocks)
    (hB : IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l) :
    1 ≤ b ∧ r ≤ b ∧ 0 < r ∧ l ≤ r ∧
      (∀ x : Fin v, #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r) ∧
      (∀ y : Fin b, #(blocks y) = k) ∧
      (∀ x₁ x₂ : Fin v, x₁ ≠ x₂ →
        #(Finset.univ.filter fun y ↦ x₁ ∈ blocks y ∧ x₂ ∈ blocks y) = l) ∧
      r * (k - 1) = l * (v - 1) ∧ b * k = v * r := by
  have hb_card : #(Finset.univ.image blocks) = b := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hreg : ∀ x : Fin v, #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r := fun x ↦ by
    rw [card_univ_filter_blocks hinj (fun e ↦ x ∈ e), hB.2.1 x]
  have hunif : ∀ y : Fin b, #(blocks y) = k := fun y ↦
    hB.2.2.1 (blocks y) (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hpair : ∀ x₁ x₂ : Fin v, x₁ ≠ x₂ →
      #(Finset.univ.filter fun y ↦ x₁ ∈ blocks y ∧ x₂ ∈ blocks y) = l := by
    intro x₁ x₂ hne
    have hfilt : (Finset.univ.filter fun y ↦ x₁ ∈ blocks y ∧ x₂ ∈ blocks y) =
        Finset.univ.filter (fun y ↦ {x₁, x₂} ⊆ blocks y) := by
      ext y
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hfilt, card_univ_filter_blocks hinj (fun e ↦ {x₁, x₂} ⊆ e), hB.2.2.2 x₁ x₂ hne]
  have hb1 : 1 ≤ b := by
    rw [← hb_card]
    exact hB.one_le_card_blocks
  have hrb : r ≤ b := by
    rw [← hb_card]
    exact hB.reg_le_card_blocks (by simp; omega)
  have hbkr : b * k = v * r := by
    have h := hB.card_mul_eq (by simp; omega)
    simpa [hb_card] using h
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, mul_zero] at hbkr
    have : 1 ≤ b * k := Nat.mul_pos hb1 hk1
    omega
  have hlr : l ≤ r := by
    let x₀ : Fin v := ⟨0, by omega⟩
    let x₁ : Fin v := ⟨1, by omega⟩
    have hne : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
    rw [← hpair x₀ x₁ hne, ← hreg x₀]
    exact Finset.card_le_card fun _ h ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
  have hrkl : r * (k - 1) = l * (v - 1) := by
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · have hl0 : l = 0 := by
        let x₀ : Fin v := ⟨0, by omega⟩
        let x₁ : Fin v := ⟨1, by omega⟩
        have hne : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
        rw [← hpair x₀ x₁ hne]
        have hemp : (Finset.univ.filter fun y : Fin b ↦ x₀ ∈ blocks y ∧ x₁ ∈ blocks y) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hx₀ hx₁
          have hsub : {x₀, x₁} ⊆ blocks y :=
            Finset.insert_subset_iff.mpr ⟨hx₀, Finset.singleton_subset_iff.mpr hx₁⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hne, hunif y] at hle
          omega
        rw [hemp, Finset.card_empty]
      simp [hl0]
    · have h := hB.mul_pred_eq (by omega)
      simpa using h
  exact ⟨hb1, hrb, hr_pos, hlr, hreg, hunif, hpair, hrkl, hbkr⟩

private lemma sum_univ_ite_two_const {α : Type*} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (c₁₁ c₁₀ c₀₁ c₀₀ : ℝ) :
    (∑ y : α, if p y then (if q y then c₁₁ else c₁₀) else (if q y then c₀₁ else c₀₀)) =
      (#(Finset.univ.filter fun y ↦ p y ∧ q y) : ℝ) * c₁₁ +
        (#(Finset.univ.filter fun y ↦ p y ∧ ¬ q y) : ℝ) * c₁₀ +
        (#(Finset.univ.filter fun y ↦ ¬ p y ∧ q y) : ℝ) * c₀₁ +
        (#(Finset.univ.filter fun y ↦ ¬ p y ∧ ¬ q y) : ℝ) * c₀₀ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h1 : (∑ y ∈ Finset.univ.filter p,
        if p y then (if q y then c₁₁ else c₁₀) else (if q y then c₀₁ else c₀₀)) =
      (#(Finset.univ.filter fun y ↦ p y ∧ q y) : ℝ) * c₁₁ +
        (#(Finset.univ.filter fun y ↦ p y ∧ ¬ q y) : ℝ) * c₁₀ := by
    have hcongr : (∑ y ∈ Finset.univ.filter p,
          if p y then (if q y then c₁₁ else c₁₀) else (if q y then c₀₁ else c₀₀)) =
        ∑ y ∈ Finset.univ.filter p, if q y then c₁₁ else c₁₀ :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hp := (Finset.mem_filter.mp hy).2
        split_ifs <;> rfl
    rw [hcongr, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter p) q]
    congr 1
    · calc (∑ y ∈ (Finset.univ.filter p).filter q, if q y then c₁₁ else c₁₀)
          = ∑ _ ∈ (Finset.univ.filter p).filter q, c₁₁ :=
            Finset.sum_congr rfl fun y hy ↦ by
              have hq := (Finset.mem_filter.mp hy).2
              split_ifs
              rfl
        _ = (#(Finset.univ.filter fun y ↦ p y ∧ q y) : ℝ) * c₁₁ := by
            rw [Finset.filter_filter]; simp
    · calc (∑ y ∈ (Finset.univ.filter p).filter (fun y ↦ ¬ q y), if q y then c₁₁ else c₁₀)
          = ∑ _ ∈ (Finset.univ.filter p).filter (fun y ↦ ¬ q y), c₁₀ :=
            Finset.sum_congr rfl fun y hy ↦ by
              have hq := (Finset.mem_filter.mp hy).2
              split_ifs
              rfl
        _ = (#(Finset.univ.filter fun y ↦ p y ∧ ¬ q y) : ℝ) * c₁₀ := by
            rw [Finset.filter_filter]; simp
  have h2 : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ p y),
        if p y then (if q y then c₁₁ else c₁₀) else (if q y then c₀₁ else c₀₀)) =
      (#(Finset.univ.filter fun y ↦ ¬ p y ∧ q y) : ℝ) * c₀₁ +
        (#(Finset.univ.filter fun y ↦ ¬ p y ∧ ¬ q y) : ℝ) * c₀₀ := by
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ p y),
          if p y then (if q y then c₁₁ else c₁₀) else (if q y then c₀₁ else c₀₀)) =
        ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ p y), if q y then c₀₁ else c₀₀ :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hp := (Finset.mem_filter.mp hy).2
        split_ifs <;> rfl
    rw [hcongr, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun y ↦ ¬ p y)) q]
    congr 1
    · calc (∑ y ∈ (Finset.univ.filter (fun y ↦ ¬ p y)).filter q, if q y then c₀₁ else c₀₀)
          = ∑ _ ∈ (Finset.univ.filter (fun y ↦ ¬ p y)).filter q, c₀₁ :=
            Finset.sum_congr rfl fun y hy ↦ by
              have hq := (Finset.mem_filter.mp hy).2
              split_ifs
              rfl
        _ = (#(Finset.univ.filter fun y ↦ ¬ p y ∧ q y) : ℝ) * c₀₁ := by
            rw [Finset.filter_filter]; simp
    · calc (∑ y ∈ (Finset.univ.filter (fun y ↦ ¬ p y)).filter (fun y ↦ ¬ q y),
            if q y then c₀₁ else c₀₀)
          = ∑ _ ∈ (Finset.univ.filter (fun y ↦ ¬ p y)).filter (fun y ↦ ¬ q y), c₀₀ :=
            Finset.sum_congr rfl fun y hy ↦ by
              have hq := (Finset.mem_filter.mp hy).2
              split_ifs
              rfl
        _ = (#(Finset.univ.filter fun y ↦ ¬ p y ∧ ¬ q y) : ℝ) * c₀₀ := by
            rw [Finset.filter_filter]; simp
  rw [h1, h2]
  ring

private lemma blockDesignMech_rpow_mul_rpow {D ε s : ℝ} (hD : 0 < D) (p₁ p₂ : Prop)
    [Decidable p₁] [Decidable p₂] :
    (if p₁ then Real.exp ε / D else 1 / D) ^ s *
        (if p₂ then Real.exp ε / D else 1 / D) ^ (1 - s) =
      if p₁ then (if p₂ then Real.exp ε / D else Real.exp (ε * s) / D)
      else (if p₂ then Real.exp (ε * (1 - s)) / D else 1 / D) := by
  have h1D : 0 < 1 / D := one_div_pos.mpr hD
  have heD : 0 < Real.exp ε / D := div_pos (Real.exp_pos ε) hD
  split_ifs
  · rw [← Real.rpow_add heD, add_sub_cancel, Real.rpow_one]
  · rw [div_eq_mul_one_div (Real.exp ε) D,
      Real.mul_rpow (Real.exp_pos ε).le h1D.le, ← Real.exp_mul, mul_assoc,
      ← Real.rpow_add h1D, add_sub_cancel, Real.rpow_one, ← div_eq_mul_one_div]
  · rw [div_eq_mul_one_div (Real.exp ε) D,
      Real.mul_rpow (Real.exp_pos ε).le h1D.le, ← Real.exp_mul, mul_left_comm,
      ← Real.rpow_add h1D, add_sub_cancel, Real.rpow_one, ← div_eq_mul_one_div]
  · rw [← Real.rpow_add h1D, add_sub_cancel, Real.rpow_one]

/-- Pairwise Chernoff information of `blockDesignMech blocks r ε` at `η = 1` for `h ≠ h'`. -/
theorem classicalChernoff_blockDesignMech_one {v b r k l : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k)
    (hkv : k < v) (ε : ℝ) {blocks : Fin b → Finset (Fin v)}
    (hinj : Function.Injective blocks)
    (hB : IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l)
    {h h' : Fin v} (hne : h ≠ h') :
    classicalChernoff (classicalOutput (smoothedPointMass v 1 h) (blockDesignMech blocks r ε))
      (classicalOutput (smoothedPointMass v 1 h') (blockDesignMech blocks r ε)) =
      -Real.log (((l : ℝ) * Real.exp ε + 2 * ((r : ℝ) - l) * Real.exp (ε / 2) +
        ((b : ℝ) - 2 * r + l)) / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))) := by
  obtain ⟨hb1, hrb, _, hlr, hreg, _, hpair, _, _⟩ := indexedBIBD_props hv hk1 hkv hinj hB
  let q := blockDesignMech blocks r ε
  have hrow := isRowStochastic_blockDesignMech hb1 hrb ε hreg
  have hout_h : classicalOutput (smoothedPointMass v 1 h) q = fun y ↦ q h y :=
    funext fun y ↦ classicalOutput_smoothedPointMass_one h q y
  have hout_h' : classicalOutput (smoothedPointMass v 1 h') q = fun y ↦ q h' y :=
    funext fun y ↦ classicalOutput_smoothedPointMass_one h' q y
  rw [hout_h, hout_h']
  have hD := blockDesignDenom_pos hb1 hrb ε
  set D : ℝ := (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)
  have hc11 : #(Finset.univ.filter fun y ↦ h ∈ blocks y ∧ h' ∈ blocks y) = l := hpair h h' hne
  have hc10 : (#(Finset.univ.filter fun y ↦ h ∈ blocks y ∧ h' ∉ blocks y) : ℝ) = (r : ℝ) - l := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun y ↦ h ∈ blocks y)) (p := fun y ↦ h' ∈ blocks y)
    rw [Finset.filter_filter, Finset.filter_filter, hc11, hreg h] at hsum
    have hcast :
        (l : ℝ) + (#(Finset.univ.filter fun y ↦ h ∈ blocks y ∧ h' ∉ blocks y) : ℝ) = r := by
      exact_mod_cast hsum
    linarith
  have hc01 : (#(Finset.univ.filter fun y ↦ h ∉ blocks y ∧ h' ∈ blocks y) : ℝ) = (r : ℝ) - l := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun y ↦ h' ∈ blocks y)) (p := fun y ↦ h ∈ blocks y)
    rw [Finset.filter_filter, Finset.filter_filter] at hsum
    have h1 : (Finset.univ.filter fun y ↦ h' ∈ blocks y ∧ h ∈ blocks y) =
        Finset.univ.filter fun y ↦ h ∈ blocks y ∧ h' ∈ blocks y := by
      ext y; simp [and_comm]
    have h2 : (Finset.univ.filter fun y ↦ h' ∈ blocks y ∧ h ∉ blocks y) =
        Finset.univ.filter fun y ↦ h ∉ blocks y ∧ h' ∈ blocks y := by
      ext y; simp [and_comm]
    rw [h1, h2, hc11, hreg h'] at hsum
    have hcast :
        (l : ℝ) + (#(Finset.univ.filter fun y ↦ h ∉ blocks y ∧ h' ∈ blocks y) : ℝ) = r := by
      exact_mod_cast hsum
    linarith
  have hc00 : (#(Finset.univ.filter fun y ↦ h ∉ blocks y ∧ h' ∉ blocks y) : ℝ) =
      (b : ℝ) - 2 * r + l := by
    have hsum1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
      (p := fun y ↦ h ∈ blocks y)
    rw [hreg h, Finset.card_univ, Fintype.card_fin] at hsum1
    have hsum2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun y ↦ h ∉ blocks y)) (p := fun y ↦ h' ∈ blocks y)
    rw [Finset.filter_filter, Finset.filter_filter] at hsum2
    have hcast1 : (r : ℝ) + (#(Finset.univ.filter fun y ↦ h ∉ blocks y) : ℝ) = b := by
      exact_mod_cast hsum1
    have hcast2 : (#(Finset.univ.filter fun y ↦ h ∉ blocks y ∧ h' ∈ blocks y) : ℝ) +
        (#(Finset.univ.filter fun y ↦ h ∉ blocks y ∧ h' ∉ blocks y) : ℝ) =
        (#(Finset.univ.filter fun y ↦ h ∉ blocks y) : ℝ) := by
      exact_mod_cast hsum2
    linarith
  have hsum_formula : ∀ s : ℝ, ∑ y : Fin b, q h y ^ s * q h' y ^ (1 - s) =
      ((l : ℝ) * Real.exp ε + ((r : ℝ) - l) * (Real.exp (ε * s) + Real.exp (ε * (1 - s))) +
        ((b : ℝ) - 2 * r + l)) / D := by
    intro s
    have hterm : ∀ y : Fin b, q h y ^ s * q h' y ^ (1 - s) =
        if h ∈ blocks y then
          (if h' ∈ blocks y then Real.exp ε / D else Real.exp (ε * s) / D)
        else
          (if h' ∈ blocks y then Real.exp (ε * (1 - s)) / D else 1 / D) := fun y ↦ by
      simp only [q, blockDesignMech_apply]
      exact blockDesignMech_rpow_mul_rpow hD (h ∈ blocks y) (h' ∈ blocks y)
    simp_rw [hterm]
    rw [sum_univ_ite_two_const, hc11, hc10, hc01, hc00]
    ring
  have hmin : ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ y : Fin b, q h y ^ (1 / 2 : ℝ) * q h' y ^ (1 - (1 / 2 : ℝ)) ≤
        ∑ y : Fin b, q h y ^ s * q h' y ^ (1 - s) := by
    intro s _
    rw [hsum_formula (1 / 2), hsum_formula s]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have hexp_half : Real.exp (ε * (1 / 2)) + Real.exp (ε * (1 - 1 / 2)) =
        2 * Real.exp (ε / 2) := by
      have h1 : ε * (1 / 2 : ℝ) = ε / 2 := by ring
      have h2 : ε * (1 - (1 / 2 : ℝ)) = ε / 2 := by ring
      rw [h1, h2]
      ring
    have hamgm : 2 * Real.exp (ε / 2) ≤ Real.exp (ε * s) + Real.exp (ε * (1 - s)) := by
      let a : ℝ := Real.exp (ε * s / 2)
      let c : ℝ := Real.exp (ε * (1 - s) / 2)
      have ha2 : a ^ 2 = Real.exp (ε * s) := by
        dsimp only [a]
        rw [sq, ← Real.exp_add]
        congr 1; ring
      have hc2 : c ^ 2 = Real.exp (ε * (1 - s)) := by
        dsimp only [c]
        rw [sq, ← Real.exp_add]
        congr 1; ring
      have hac : a * c = Real.exp (ε / 2) := by
        dsimp only [a, c]
        rw [← Real.exp_add]
        congr 1; ring
      nlinarith [sq_nonneg (a - c)]
    have hrl_nonneg : (0 : ℝ) ≤ (r : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hlr)
    rw [hexp_half]
    nlinarith
  rw [classicalChernoff_eq_neg_log_of_min (hrow.1 h) (hrow.2 h) (hrow.1 h') (hrow.2 h')
    ⟨by norm_num, by norm_num⟩ hmin, hsum_formula (1 / 2)]
  congr 2
  have h1 : ε * (1 / 2 : ℝ) = ε / 2 := by ring
  have h2 : ε * (1 - (1 / 2 : ℝ)) = ε / 2 := by ring
  rw [h1, h2]
  ring

/-- Symmetric error-exponent utility of `blockDesignMech blocks r ε` at `η = 1`.
Note that `(v : ℝ) * cputDenom v k ε = (k : ℝ) * Real.exp ε + ((v : ℝ) - k)`. -/
theorem classicalSymmUtility_blockDesignMech_one {v b r k l : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k)
    (hkv : k < v) (ε : ℝ) {blocks : Fin b → Finset (Fin v)}
    (hinj : Function.Injective blocks)
    (hB : IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l) :
    classicalSymmUtility v 1 (blockDesignMech blocks r ε) =
      -Real.log (1 - ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) *
        (((k : ℝ) * ((v : ℝ) - k)) / ((v : ℝ) * cputDenom v k ε))) := by
  obtain ⟨hb1, hrb, _, _, _, _, _, hrkl, hbkr⟩ := indexedBIBD_props hv hk1 hkv hinj hB
  have hD := blockDesignDenom_pos hb1 hrb ε
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv1_ne : (v : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : v ≠ 1))
  have hf_pos := cputDenom_pos (by omega : 1 ≤ v) hkv.le ε
  have halg : ((l : ℝ) * Real.exp ε + 2 * ((r : ℝ) - l) * Real.exp (ε / 2) +
        ((b : ℝ) - 2 * r + l)) / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)) =
      1 - ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) *
        (((k : ℝ) * ((v : ℝ) - k)) / ((v : ℝ) * cputDenom v k ε)) := by
    have hvf : (v : ℝ) * cputDenom v k ε = (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
      rw [cputDenom_def, mul_div_cancel₀ _ hv_ne]
    have hvf_pos : 0 < (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
      rw [← hvf]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) hf_pos
    rw [hvf, Nat.cast_sub hrb]
    have hbkr_real : (b : ℝ) * (k : ℝ) = (v : ℝ) * (r : ℝ) := by exact_mod_cast hbkr
    have hrkl_real : (r : ℝ) * ((k : ℝ) - 1) = (l : ℝ) * ((v : ℝ) - 1) := by
      have hcast : ((r * (k - 1) : ℕ) : ℝ) = ((l * (v - 1) : ℕ) : ℝ) := congrArg Nat.cast hrkl
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      have hv_sub : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast [hk_sub, hv_sub] at hcast
      exact hcast
    have hexp_eq : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
      rw [← Real.exp_add, add_halves]
    have hD_eq : (r : ℝ) * Real.exp ε + ((b : ℝ) - r) =
        (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrb]
    have hD_ne : (r : ℝ) * Real.exp ε + ((b : ℝ) - r) ≠ 0 := by
      rw [hD_eq]; exact hD.ne'
    have hden_ne : ((v : ℝ) - 1) * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) ≠ 0 :=
      mul_ne_zero hv1_ne hvf_pos.ne'
    rw [div_mul_div_comm, one_sub_div hden_ne, div_eq_div_iff hD_ne hden_ne, hexp_eq]
    linear_combination
      (Real.exp (ε / 2) - 1) ^ 2 * ((v : ℝ) - k) * hbkr_real -
        (Real.exp (ε / 2) - 1) ^ 2 * ((k : ℝ) * (Real.exp (ε / 2) * Real.exp (ε / 2)) +
          ((v : ℝ) - k)) * hrkl_real
  let val : ℝ := -Real.log (1 - ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) *
    (((k : ℝ) * ((v : ℝ) - k)) / ((v : ℝ) * cputDenom v k ε)))
  rw [classicalSymmUtility_def]
  have himg : ((fun p : Fin v × Fin v ↦
      classicalChernoff (classicalOutput (smoothedPointMass v 1 p.1) (blockDesignMech blocks r ε))
        (classicalOutput (smoothedPointMass v 1 p.2) (blockDesignMech blocks r ε))) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) = {val} := by
    ext u
    simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨⟨h, h'⟩, hne, rfl⟩
      rw [classicalChernoff_blockDesignMech_one hv hk1 hkv ε hinj hB hne, halg]
    · let h₀ : Fin v := ⟨0, by omega⟩
      let h₁ : Fin v := ⟨1, by omega⟩
      have hne : h₀ ≠ h₁ := by simp [h₀, h₁, Fin.ext_iff]
      refine ⟨(h₀, h₁), hne, ?_⟩
      rw [hu, classicalChernoff_blockDesignMech_one hv hk1 hkv ε hinj hB hne, halg]
  rw [himg, csInf_singleton]

/-- Exponential-denominator form of the symmetric utility of `blockDesignMech blocks r ε` at
`η = 1`. -/
theorem classicalSymmUtility_blockDesignMech_one_eq_exp {v b r k l : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k)
    (hkv : k < v) (ε : ℝ) {blocks : Fin b → Finset (Fin v)}
    (hinj : Function.Injective blocks)
    (hB : IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l) :
    classicalSymmUtility v 1 (blockDesignMech blocks r ε) =
      -Real.log (1 - ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) *
        (((k : ℝ) * ((v : ℝ) - k)) / ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)))) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [classicalSymmUtility_blockDesignMech_one hv hk1 hkv ε hinj hB, cputDenom_def,
    mul_div_cancel₀ _ hv_ne]

/-- Output distribution of `blockDesignMech blocks r ε` under the uniform prior `uniformDist v`. -/
theorem classicalOutput_uniformDist_blockDesignMech {v b r k : ℕ} (hv : 1 ≤ v) (ε : ℝ)
    {blocks : Fin b → Finset (Fin v)} (hunif : ∀ y : Fin b, #(blocks y) = k) (y : Fin b) :
    classicalOutput (uniformDist v) (blockDesignMech blocks r ε) y =
      cputDenom v k ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_in : #(Finset.univ.filter fun x : Fin v ↦ x ∈ blocks y) = k := by
    have heq : (Finset.univ.filter fun x : Fin v ↦ x ∈ blocks y) = blocks y := by
      ext x; simp
    rw [heq, hunif y]
  have hcard_out : #(Finset.univ.filter fun x : Fin v ↦ x ∉ blocks y) = v - k := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
      (p := fun x ↦ x ∈ blocks y)
    rw [hcard_in, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hkv : k ≤ v := by
    rw [← hunif y]
    calc #(blocks y) ≤ #(Finset.univ : Finset (Fin v)) := Finset.card_le_card (Finset.subset_univ _)
      _ = v := by simp
  set D : ℝ := (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)
  rw [classicalOutput_apply]
  have hsum : ∑ x : Fin v, uniformDist v x * blockDesignMech blocks r ε x y =
      ((1 : ℝ) / v) * ∑ x : Fin v, if x ∈ blocks y then Real.exp ε / D else 1 / D := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [uniformDist_apply, blockDesignMech_apply]
  rw [hsum, sum_univ_ite_const, hcard_in, hcard_out, cputDenom_def, Nat.cast_sub hkv]
  field_simp [hv_ne]

/-- Output distribution of `blockDesignMech blocks r ε` under `smoothedPointMass v η h`. -/
theorem classicalOutput_smoothedPointMass_blockDesignMech {v b r k : ℕ} (hv : 1 ≤ v)
    (η ε : ℝ) {blocks : Fin b → Finset (Fin v)}
    (hunif : ∀ y : Fin b, #(blocks y) = k) (h : Fin v) (y : Fin b) :
    classicalOutput (smoothedPointMass v η h) (blockDesignMech blocks r ε) y =
      if h ∈ blocks y then
        cputDelta1 v k η ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ))
      else
        cputDelta2 v k η ε / ((r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)) := by
  rw [classicalOutput_smoothedPointMass η h (blockDesignMech blocks r ε) y,
    classicalOutput_uniformDist_blockDesignMech hv ε hunif y,
    blockDesignMech_apply, cputDelta1_def, cputDelta2_def]
  set D : ℝ := (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)
  split_ifs <;> ring

/-- Asymmetric error-exponent utility of `blockDesignMech blocks r ε` for `η ∈ (0, 1]`. -/
theorem classicalAsymmUtility_blockDesignMech {v b r k l : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k)
    (hkv : k < v) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (ε : ℝ)
    {blocks : Fin b → Finset (Fin v)} (hinj : Function.Injective blocks)
    (hB : IsRegularUniformPairwiseBIBD (Finset.univ.image blocks) r k l) :
    classicalAsymmUtility v η (blockDesignMech blocks r ε) =
      cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) := by
  obtain ⟨hb1, hrb, hr_pos, _, hreg, hunif, _, _, hbkr⟩ := indexedBIBD_props hv hk1 hkv hinj hB
  have hD := blockDesignDenom_pos hb1 hrb ε
  set D : ℝ := (r : ℝ) * Real.exp ε + ((b - r : ℕ) : ℝ)
  have hf_pos := cputDenom_pos (by omega : 1 ≤ v) hkv.le ε
  have hΔ1_pos := cputDelta1_pos (by omega : 1 ≤ v) hkv.le hη0 hη1 ε
  have hΔ2_pos := cputDelta2_pos (by omega : 1 ≤ v) hkv.le hη0 hη1 ε
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvf : (v : ℝ) * cputDenom v k ε = (k : ℝ) * Real.exp ε + ((v : ℝ) - k) := by
    rw [cputDenom_def, mul_div_cancel₀ _ hv_ne]
  have hbkr_real : (b : ℝ) * (k : ℝ) = (v : ℝ) * (r : ℝ) := by exact_mod_cast hbkr
  have hD_rel : (k : ℝ) * D = (r : ℝ) * ((v : ℝ) * cputDenom v k ε) := by
    dsimp only [D]
    rw [hvf, Nat.cast_sub hrb]
    calc (k : ℝ) * ((r : ℝ) * Real.exp ε + ((b : ℝ) - r))
        = (r : ℝ) * (k : ℝ) * Real.exp ε + (b : ℝ) * (k : ℝ) - (r : ℝ) * (k : ℝ) := by ring
      _ = (r : ℝ) * (k : ℝ) * Real.exp ε + (v : ℝ) * (r : ℝ) - (r : ℝ) * (k : ℝ) := by
          rw [hbkr_real]
      _ = (r : ℝ) * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) := by ring
  have hbr_rel : ((b - r : ℕ) : ℝ) * ((v : ℝ) * cputDenom v k ε) = ((v : ℝ) - k) * D := by
    apply mul_left_cancel₀ hk_ne
    rw [Nat.cast_sub hrb]
    calc (k : ℝ) * (((b : ℝ) - r) * ((v : ℝ) * cputDenom v k ε))
        = ((b : ℝ) * (k : ℝ)) * ((v : ℝ) * cputDenom v k ε) -
            (k : ℝ) * ((r : ℝ) * ((v : ℝ) * cputDenom v k ε)) := by ring
      _ = ((v : ℝ) * (r : ℝ)) * ((v : ℝ) * cputDenom v k ε) -
            (k : ℝ) * ((k : ℝ) * D) := by rw [hbkr_real, hD_rel]
      _ = (v : ℝ) * ((r : ℝ) * ((v : ℝ) * cputDenom v k ε)) - (k : ℝ) * ((k : ℝ) * D) := by ring
      _ = (v : ℝ) * ((k : ℝ) * D) - (k : ℝ) * ((k : ℝ) * D) := by rw [hD_rel]
      _ = (k : ℝ) * (((v : ℝ) - k) * D) := by ring
  have hcomb : (k : ℝ) * cputDelta1 v k η ε + ((v : ℝ) - k) * cputDelta2 v k η ε =
      (v : ℝ) * cputDenom v k ε := by
    rw [cputDelta1_def, cputDelta2_def]
    calc (k : ℝ) * (η * Real.exp ε + (1 - η) * cputDenom v k ε) +
          ((v : ℝ) - k) * (η + (1 - η) * cputDenom v k ε)
        = η * ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) +
            (1 - η) * ((v : ℝ) * cputDenom v k ε) := by ring
      _ = η * ((v : ℝ) * cputDenom v k ε) + (1 - η) * ((v : ℝ) * cputDenom v k ε) := by
          rw [← hvf]
      _ = (v : ℝ) * cputDenom v k ε := by ring
  have hrel_h : ∀ h : Fin v,
      classicalRelEnt (classicalOutput (smoothedPointMass v η h) (blockDesignMech blocks r ε))
        (classicalOutput (uniformDist v) (blockDesignMech blocks r ε)) =
        cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) := by
    intro h
    have hnot : #(Finset.univ.filter fun y ↦ h ∉ blocks y) = b - r := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
        (p := fun y ↦ h ∈ blocks y)
      rw [hreg h, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [classicalRelEnt_def]
    have hterm : ∀ y : Fin b,
        classicalOutput (smoothedPointMass v η h) (blockDesignMech blocks r ε) y *
          Real.log (classicalOutput (smoothedPointMass v η h) (blockDesignMech blocks r ε) y /
            classicalOutput (uniformDist v) (blockDesignMech blocks r ε) y) =
        if h ∈ blocks y then
          (cputDelta1 v k η ε / D) * Real.log (cputDelta1 v k η ε / cputDenom v k ε)
        else
          (cputDelta2 v k η ε / D) * Real.log (cputDelta2 v k η ε / cputDenom v k ε) := by
      intro y
      rw [classicalOutput_smoothedPointMass_blockDesignMech (by omega) η ε hunif h y,
        classicalOutput_uniformDist_blockDesignMech (by omega) ε hunif y]
      change (if h ∈ blocks y then cputDelta1 v k η ε / D else cputDelta2 v k η ε / D) *
        Real.log ((if h ∈ blocks y then cputDelta1 v k η ε / D else cputDelta2 v k η ε / D) /
          (cputDenom v k ε / D)) = _
      split_ifs
      · rw [div_div_div_cancel_right₀ hD.ne']
      · rw [div_div_div_cancel_right₀ hD.ne']
    simp_rw [hterm]
    rw [sum_univ_ite_const, hreg h, hnot, Real.log_div hΔ1_pos.ne' hf_pos.ne',
      Real.log_div hΔ2_pos.ne' hf_pos.ne', cputNum_def]
    have hvf_pos : 0 < (v : ℝ) * cputDenom v k ε :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hf_pos
    field_simp [hD.ne', hvf_pos.ne']
    calc ((r : ℝ) * cputDelta1 v k η ε *
            (Real.log (cputDelta1 v k η ε) - Real.log (cputDenom v k ε)) +
          ((b - r : ℕ) : ℝ) * cputDelta2 v k η ε *
            (Real.log (cputDelta2 v k η ε) - Real.log (cputDenom v k ε))) *
        (v : ℝ) * cputDenom v k ε
      _ = ((r : ℝ) * ((v : ℝ) * cputDenom v k ε)) * cputDelta1 v k η ε *
            (Real.log (cputDelta1 v k η ε) - Real.log (cputDenom v k ε)) +
          (((b - r : ℕ) : ℝ) * ((v : ℝ) * cputDenom v k ε)) * cputDelta2 v k η ε *
            (Real.log (cputDelta2 v k η ε) - Real.log (cputDenom v k ε)) := by ring
      _ = ((k : ℝ) * D) * cputDelta1 v k η ε *
            (Real.log (cputDelta1 v k η ε) - Real.log (cputDenom v k ε)) +
          (((v : ℝ) - k) * D) * cputDelta2 v k η ε *
            (Real.log (cputDelta2 v k η ε) - Real.log (cputDenom v k ε)) := by
          rw [← hD_rel, hbr_rel]
      _ = D * ((k : ℝ) * (cputDelta1 v k η ε * Real.log (cputDelta1 v k η ε)) +
            ((v : ℝ) - k) * (cputDelta2 v k η ε * Real.log (cputDelta2 v k η ε)) -
            ((k : ℝ) * cputDelta1 v k η ε + ((v : ℝ) - k) * cputDelta2 v k η ε) *
              Real.log (cputDenom v k ε)) := by ring
      _ = D * ((k : ℝ) * (cputDelta1 v k η ε * Real.log (cputDelta1 v k η ε)) +
            ((v : ℝ) - k) * (cputDelta2 v k η ε * Real.log (cputDelta2 v k η ε)) -
            ((v : ℝ) * cputDenom v k ε) * Real.log (cputDenom v k ε)) := by rw [hcomb]
      _ = _ := by ring
  rw [classicalAsymmUtility_def]
  have himg : ((fun h : Fin v ↦
      classicalRelEnt (classicalOutput (smoothedPointMass v η h) (blockDesignMech blocks r ε))
        (classicalOutput (uniformDist v) (blockDesignMech blocks r ε))) '' Set.univ) =
      {cputNum v k η ε / ((v : ℝ) * cputDenom v k ε)} := by
    ext u
    simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ hrel_h h,
      fun hu ↦ ⟨⟨0, by omega⟩, hu ▸ hrel_h ⟨0, by omega⟩⟩⟩
  rw [himg, csInf_singleton]

end BlockDesignUtilities

section Achievability

private lemma exists_mem_eq_sup' {α β : Type*} [LinearOrder β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) : ∃ k ∈ s, f k = s.sup' hs f := by
  classical
  have hmem : s.sup' hs f ∈ s.image f := by
    have heq : s.sup' hs f = (s.image f).sup' (hs.image f) id :=
      Finset.sup'_comp_eq_image hs id
    rw [heq, ← Finset.max'_eq_sup']
    exact Finset.max'_mem _ _
  exact Finset.mem_image.mp hmem

/-- An `ε`-LDP mechanism achieves the symmetric PUT upper bound at `η = 1` for all `v ≥ 2` and
`ε > 0`. -/
theorem exists_isLDP_classicalSymmUtility_eq_upperBound_one {v : ℕ} (hv : 2 ≤ v) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
      IsLDP ε q ∧ classicalSymmUtility v 1 q = classicalSymmUpperBound v 1 ε := by
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε
  let hs : (Finset.range (v + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
  obtain ⟨k, hk_mem, hk_max⟩ := exists_mem_eq_sup' (Finset.range (v + 1)) hs g
  have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpref : ((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
      ((v : ℝ) ^ 2 * ((v : ℝ) - 1)) =
      ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) * (1 / (v : ℝ)) := by
    have hnum : (v : ℝ) + (1 : ℝ) ^ 2 - 1 = v := by ring
    rw [hnum]
    field_simp [hv_ne]
  have hub_eq : classicalSymmUpperBound v 1 ε =
      -Real.log (1 - ((Real.exp (ε / 2) - 1) ^ 2 / ((v : ℝ) - 1)) *
        (((k : ℝ) * ((v : ℝ) - k)) / ((v : ℝ) * cputDenom v k ε))) := by
    rw [classicalSymmUpperBound_def]
    change -Real.log (1 - (((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
      ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) * (Finset.range (v + 1)).sup' hs g) = _
    rw [← hk_max, hpref]
    dsimp only [g]
    congr 2
    ring
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨q, hq, hsymm, _⟩ := exists_trivial_isLDP v 1 hε.le
    refine ⟨2, le_rfl, q, hq, ?_⟩
    rw [hsymm, hub_eq]
    simp
  rcases eq_or_ne k v with hkv_eq | hkv_ne
  · obtain ⟨q, hq, hsymm, _⟩ := exists_trivial_isLDP v 1 hε.le
    refine ⟨2, le_rfl, q, hq, ?_⟩
    rw [hsymm, hub_eq, hkv_eq]
    simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkv : k < v := Nat.lt_of_le_of_ne hk_le hkv_ne
  obtain ⟨b, r, l, blocks, hb2, hrb, hinj, hB⟩ := exists_bibd_for_k hv hk1 hkv
  have hreg : ∀ x : Fin v, #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r :=
    (indexedBIBD_props hv hk1 hkv hinj hB).2.2.2.2.1
  refine ⟨b, hb2, blockDesignMech blocks r ε,
    isLDP_blockDesignMech (by omega) hrb hε.le hreg, ?_⟩
  rw [classicalSymmUtility_blockDesignMech_one hv hk1 hkv ε hinj hB, hub_eq]

/-- Achievability of the symmetric classical PUT bound at `η = 1`:
`\overline{S^1_C}(v, ε) ≤ S^1_C(v, ε)` for all `v ≥ 2` and `ε > 0`. -/
theorem classicalSymmUpperBound_le_PUT_one {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    classicalSymmUpperBound v 1 ε ≤ classicalSymmPUT v 1 ε := by
  obtain ⟨b, hb2, q, hq, heq⟩ := exists_isLDP_classicalSymmUtility_eq_upperBound_one hv hε
  rw [← heq]
  exact classicalSymmUtility_le_PUT hv hb2 zero_le_one le_rfl hε.le hq

/-- An `ε`-LDP mechanism achieves the asymmetric PUT formula `A^η_C(v, ε)` for all `v ≥ 2`,
`ε > 0`, and `η ∈ (0, 1]`. -/
theorem exists_isLDP_classicalAsymmUtility_eq_formula {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
      IsLDP ε q ∧ classicalAsymmUtility v η q = classicalAsymmFormula v η ε := by
  let g : ℕ → ℝ := fun k ↦ cputNum v k η ε / ((v : ℝ) * cputDenom v k ε)
  let hs : (Finset.range (v + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
  obtain ⟨k, hk_mem, hk_max⟩ := exists_mem_eq_sup' (Finset.range (v + 1)) hs g
  have hk_le : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  have hform_eq :
      classicalAsymmFormula v η ε = cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) := by
    rw [classicalAsymmFormula_def]
    exact hk_max.symm
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨q, hq, _, hasymm⟩ := exists_trivial_isLDP v η hε.le
    refine ⟨2, le_rfl, q, hq, ?_⟩
    rw [hasymm, hform_eq, cputNum_zero (by omega), zero_div]
  rcases eq_or_ne k v with hkv_eq | hkv_ne
  · obtain ⟨q, hq, _, hasymm⟩ := exists_trivial_isLDP v η hε.le
    refine ⟨2, le_rfl, q, hq, ?_⟩
    rw [hasymm, hform_eq, hkv_eq, cputNum_self (by omega), zero_div]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkv : k < v := Nat.lt_of_le_of_ne hk_le hkv_ne
  obtain ⟨b, r, l, blocks, hb2, hrb, hinj, hB⟩ := exists_bibd_for_k hv hk1 hkv
  have hreg : ∀ x : Fin v, #(Finset.univ.filter fun y ↦ x ∈ blocks y) = r :=
    (indexedBIBD_props hv hk1 hkv hinj hB).2.2.2.2.1
  refine ⟨b, hb2, blockDesignMech blocks r ε,
    isLDP_blockDesignMech (by omega) hrb hε.le hreg, ?_⟩
  rw [classicalAsymmUtility_blockDesignMech hv hk1 hkv hη0 hη1 ε hinj hB, hform_eq]

/-- Achievability of the asymmetric classical PUT formula:
`max_{k ∈ [0:v]} F(v, k, η, ε) / (v f(v, k, ε)) ≤ A^η_C(v, ε)` for all `v ≥ 2`, `ε > 0`, and
`η ∈ (0, 1]`. -/
theorem classicalAsymmFormula_le_PUT {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) :
    classicalAsymmFormula v η ε ≤ classicalAsymmPUT v η ε := by
  obtain ⟨b, hb2, q, hq, heq⟩ := exists_isLDP_classicalAsymmUtility_eq_formula hv hη0 hη1 hε
  rw [← heq]
  exact classicalAsymmUtility_le_PUT (by omega) hb2 hη0.le hη1 hε.le hq

end Achievability

end Papers.arxiv_2501_10152
