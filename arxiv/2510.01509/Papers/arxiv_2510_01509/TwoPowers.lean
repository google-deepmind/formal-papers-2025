module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_01509.CrossIntersecting
public import Papers.arxiv_2510_01509.TwoPowersLower

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Order of Magnitude of `c(k)` for Binary XOR-Powers of Kneser Graphs (`arXiv:2510.01509v1`)

Formalizes the degree dichotomy lemma (`\label{gyenge}`), the greedy peeling upper bound for
`f_2(n, k)` (`\label{sec_upper}`), the excess constants `c(k)` and `c_∞(k)`, the main asymptotic
bounds (`\label{maintheorem}`, `\label{eq12}`, `\label{eq122}`), and the exact asymptotic clique
conjecture (`\label{conj_exact}`) from Füredi, Imolay, and Schweitzer (`arXiv:2510.01509v1`), under
standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- `degree_le_or_degree_le_of_two_mul_cube_lt`, `twoPowerUpperError`, `twoPowerUpperError_def`,
  `twoPowerUpperError_two`, `twoPowerUpperError_of_ne_two`,
  `crossIntersectingError_le_twoPowerUpperError`, `twoPowerUpperError_nonneg`,
  `twoPowerUpperError_le_exponential`, `tendsto_twoPowerUpperError`,
  `two_mul_cube_le_one_add_twoPowerUpperError`, `card_le_of_isSemiIntersecting_two`,
  `kneserXorCliqueNum_two_le`.
- `kneserXorExcess`, `kneserXorExcess_def`, `kneserXorSupExcess`, `kneserXorSupExcess_def`,
  `kneserXorLimsupExcess`, `kneserXorLimsupExcess_def`, `bddAbove_range_kneserXorExcess`,
  `isBoundedUnder_kneserXorExcess`, `kneserXorExcess_le_supExcess`, `cast_kneserXorSupExcess`,
  `kneserXorExcess_one`, `kneserXorSupExcess_one`, `kneserXorLimsupExcess_one`,
  `kneserXorLimsupExcess_ge`, `kneserXorLimsupExcess_le_supExcess`, `kneserXorSupExcess_le`,
  `kneserXorSupExcess_le_one_add_littleO`, `exists_tendsto_zero_kneserXorSupExcess_le`,
  `isTheta_kneserXorSupExcess`, `isTheta_kneserXorLimsupExcess`, `maintheorem`.
- `ExactTwoPowerCliqueConjecture`, `exactTwoPowerCliqueConjecture_def`,
  `exactTwoPowerCliqueConjecture_iff`, `exactTwoPowerClique_one`,
  `ExactTwoPowerCliqueConjecture.kneserXorLimsupExcess_eq`, `kneserXorExcess_two_witness`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`
(Abstract, Section 1.2 `\label{maintheorem}`, `\label{eq12}`, `\label{eq122}`, `\label{conj_exact}`,
and Section 2.3 `\label{sec_upper}`, `\label{gyenge}`).
-/

public section

namespace Papers.arxiv_2510_01509

open Asymptotics Filter Finset Function

/-! ### 1. Degree Dichotomy for Large Binary Semi-Intersecting Families -/

private lemma odd_filter_fin_two_idx {P : Fin 2 → Prop} [DecidablePred P] (i : Fin 2) :
    Odd (Finset.univ.filter P).card ↔ (P i ↔ ¬ P (1 - i)) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  fin_cases i <;> by_cases h0 : P 0 <;> by_cases h1 : P 1 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private lemma disjoint_iff_not_disjoint_other {α : Type*} [DecidableEq α]
    {A : Fin 2 → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    {S T : Finset α} (hS : S ∈ 𝒮) (hT : T ∈ 𝒮) (hST : S ≠ T) (i : Fin 2) :
    Disjoint (S ∩ A i) (T ∩ A i) ↔ ¬ Disjoint (S ∩ A (1 - i)) (T ∩ A (1 - i)) :=
  (odd_filter_fin_two_idx i).mp (h𝒮.odd_card_disjoint hS hT hST)

private lemma degree_other_le_sq_of_degree_gt {α : Type*} [DecidableEq α]
    {A : Fin 2 → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    (hk : 1 ≤ k) {i : Fin 2} {a : α} (ha : a ∈ A i)
    (hdeg : k < (𝒮.filter fun S ↦ a ∈ S).card) :
    ∀ y ∈ A (1 - i), (𝒮.filter fun T ↦ y ∈ T).card ≤ k ^ 2 := by
  classical
  obtain ⟨ℱ, hℱ_sub, hℱ_card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hdeg)
  have hℱ_mem {S : Finset α} (hS : S ∈ ℱ) : S ∈ 𝒮 ∧ a ∈ S ∩ A i := by
    have hf := mem_filter.mp (hℱ_sub hS); exact ⟨hf.1, mem_inter.mpr ⟨hf.2, ha⟩⟩
  have hℱ_disj : (ℱ : Set (Finset α)).PairwiseDisjoint (fun S ↦ S ∩ A (1 - i)) :=
    fun S₁ hS₁ S₂ hS₂ hne ↦ not_not.mp <| mt
      (disjoint_iff_not_disjoint_other h𝒮 (hℱ_mem (mem_coe.mp hS₁)).1
        (hℱ_mem (mem_coe.mp hS₂)).1 hne i).mpr
      (not_disjoint_iff.mpr ⟨a, (hℱ_mem (mem_coe.mp hS₁)).2, (hℱ_mem (mem_coe.mp hS₂)).2⟩)
  let X : Finset α := ℱ.biUnion fun S ↦ S ∩ A i
  have hX_sub : X ⊆ A i := biUnion_subset.mpr fun _ _ ↦ inter_subset_right
  have hX_card : X.card ≤ k ^ 2 := by
    have hX_ins : X ⊆ insert a (ℱ.biUnion fun S ↦ (S ∩ A i).erase a) := fun x hx ↦ by
      obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
      exact if hxa : x = a then hxa ▸ mem_insert_self _ _
        else mem_insert_of_mem (mem_biUnion.mpr ⟨S, hS, mem_erase.mpr ⟨hxa, hxS⟩⟩)
    have herase {S : Finset α} (hS : S ∈ ℱ) : ((S ∩ A i).erase a).card = k - 1 := by
      rw [card_erase_of_mem (hℱ_mem hS).2, h𝒮.card_inter_eq (hℱ_mem hS).1 i]
    calc X.card ≤ (ℱ.biUnion fun S ↦ (S ∩ A i).erase a).card + 1 :=
          (card_le_card hX_ins).trans (card_insert_le _ _)
      _ ≤ (∑ S ∈ ℱ, ((S ∩ A i).erase a).card) + 1 := Nat.add_le_add_right card_biUnion_le 1
      _ = (k + 1) * (k - 1) + 1 := by rw [sum_congr rfl fun S hS ↦ herase hS]; simp [hℱ_card]
      _ = k ^ 2 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [show 1 + m - 1 = m by omega]; ring
  have hTX (T : Finset α) (hT : T ∈ 𝒮) : ∃ x ∈ X, x ∈ T := by
    have hex : ∃ S ∈ ℱ, Disjoint (T ∩ A (1 - i)) (S ∩ A (1 - i)) := by
      by_contra hnone; push Not at hnone
      have hdisj_inter :
          (ℱ : Set (Finset α)).PairwiseDisjoint (fun S ↦ (S ∩ A (1 - i)) ∩ (T ∩ A (1 - i))) :=
        fun S₁ hS₁ S₂ hS₂ hne ↦
          (hℱ_disj hS₁ hS₂ hne).mono inter_subset_left inter_subset_left
      have hpos {S : Finset α} (hS : S ∈ ℱ) :
          1 ≤ ((S ∩ A (1 - i)) ∩ (T ∩ A (1 - i))).card :=
        Nat.succ_le_of_lt (card_pos.mpr (nonempty_iff_ne_empty.mpr fun hemp ↦
          hnone S hS (disjoint_comm.mpr (disjoint_iff_inter_eq_empty.mpr hemp))))
      have hle : k + 1 ≤ k := calc
        k + 1 = ∑ _S ∈ ℱ, 1 := by simp [hℱ_card]
        _ ≤ ∑ S ∈ ℱ, ((S ∩ A (1 - i)) ∩ (T ∩ A (1 - i))).card := sum_le_sum fun S hS ↦ hpos hS
        _ = (ℱ.biUnion fun S ↦ (S ∩ A (1 - i)) ∩ (T ∩ A (1 - i))).card :=
          (card_biUnion hdisj_inter).symm
        _ ≤ k := (card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)).trans_eq
          (h𝒮.card_inter_eq hT (1 - i))
      omega
    obtain ⟨S, hS, hdisj⟩ := hex
    by_cases hTS : T = S
    · subst hTS; exact ⟨a, mem_biUnion.mpr ⟨T, hS, (hℱ_mem hS).2⟩, (mem_inter.mp (hℱ_mem hS).2).1⟩
    · obtain ⟨x, hxT, hxS⟩ := not_disjoint_iff.mp fun hd ↦
        (disjoint_iff_not_disjoint_other h𝒮 hT (hℱ_mem hS).1 hTS i).mp hd hdisj
      exact ⟨x, mem_biUnion.mpr ⟨S, hS, hxS⟩, (mem_inter.mp hxT).1⟩
  intro y hy
  let 𝒴 := 𝒮.filter fun T ↦ y ∈ T
  let pick (T : {T : Finset α // T ∈ 𝒴}) : α := (hTX T.1 (mem_filter.mp T.2).1).choose
  have hpick_spec (T : {T : Finset α // T ∈ 𝒴}) : pick T ∈ X ∧ pick T ∈ T.1 :=
    (hTX T.1 (mem_filter.mp T.2).1).choose_spec
  have hpick_inj : Injective pick := fun T₁ T₂ heq ↦ Subtype.ext <| by
    by_contra hne
    have hnd_i : ¬ Disjoint (T₁.1 ∩ A i) (T₂.1 ∩ A i) := not_disjoint_iff.mpr
      ⟨pick T₁, mem_inter.mpr ⟨(hpick_spec T₁).2, hX_sub (hpick_spec T₁).1⟩,
        mem_inter.mpr ⟨heq ▸ (hpick_spec T₂).2, hX_sub (hpick_spec T₁).1⟩⟩
    have hnd_o : ¬ Disjoint (T₁.1 ∩ A (1 - i)) (T₂.1 ∩ A (1 - i)) :=
      not_disjoint_iff.mpr ⟨y, mem_inter.mpr ⟨(mem_filter.mp T₁.2).2, hy⟩,
        mem_inter.mpr ⟨(mem_filter.mp T₂.2).2, hy⟩⟩
    exact hnd_i ((disjoint_iff_not_disjoint_other h𝒮 (mem_filter.mp T₁.2).1
      (mem_filter.mp T₂.2).1 hne i).mpr hnd_o)
  calc 𝒴.card = (𝒴.attach.image pick).card := by
        rw [card_image_of_injective _ hpick_inj, card_attach]
    _ ≤ X.card := card_le_card fun z hz ↦ by
        obtain ⟨T, -, rfl⟩ := mem_image.mp hz; exact (hpick_spec T).1
    _ ≤ k ^ 2 := hX_card

/-- If a `2`-semi-intersecting family `𝒮` with parameter `k` has strictly more than `2 * k ^ 3`
members, then either all vertex degrees in `A 0` are at most `k` or all vertex degrees in `A 1`
are at most `k`. -/
theorem degree_le_or_degree_le_of_two_mul_cube_lt {α : Type*} [DecidableEq α]
    {A : Fin 2 → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : IsSemiIntersecting A k 𝒮) (hcard : 2 * k ^ 3 < 𝒮.card) :
    (∀ a ∈ A 0, (𝒮.filter fun S ↦ a ∈ S).card ≤ k) ∨
      (∀ b ∈ A 1, (𝒮.filter fun S ↦ b ∈ S).card ≤ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left; intro a _
    have hempty : (𝒮.filter fun S ↦ a ∈ S) = ∅ := filter_eq_empty_iff.mpr fun S hS ↦ by
      have h0 : S.card = 0 := by simpa using h𝒮.card_eq hS
      rw [card_eq_zero.mp h0]; exact notMem_empty a
    simp [hempty]
  · by_contra hnot; push Not at hnot; obtain ⟨⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩ := hnot
    have hd1 := degree_other_le_sq_of_degree_gt h𝒮 hk ha hda
    have hd0 := degree_other_le_sq_of_degree_gt h𝒮 hk hb hdb
    obtain ⟨T₀, hT₀⟩ := card_pos.mp (Nat.zero_lt_of_lt hcard)
    have hinter := h𝒮.isIntersecting_of_even (by decide) (by decide) hk
    have hcov : 𝒮 ⊆ T₀.biUnion fun z ↦ 𝒮.filter fun S ↦ z ∈ S := fun S hS ↦ by
      obtain ⟨z, hzT, hzS⟩ := not_disjoint_iff.mp (hinter (mem_coe.mpr hT₀) (mem_coe.mpr hS))
      exact mem_biUnion.mpr ⟨z, hzT, mem_filter.mpr ⟨hS, hzS⟩⟩
    have hdeg_le {z : α} (hz : z ∈ T₀) : (𝒮.filter fun S ↦ z ∈ S).card ≤ k ^ 2 := by
      obtain ⟨j, -, hzj⟩ := mem_biUnion.mp (h𝒮.subset_biUnion hT₀ hz)
      fin_cases j
      · exact hd0 z hzj
      · exact hd1 z hzj
    have hcard_T₀ : T₀.card = 2 * k := by simpa using h𝒮.card_eq hT₀
    have hle : 𝒮.card ≤ 2 * k ^ 3 := calc
      𝒮.card ≤ ∑ z ∈ T₀, (𝒮.filter fun S ↦ z ∈ S).card :=
        (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _z ∈ T₀, k ^ 2 := sum_le_sum fun _ hz ↦ hdeg_le hz
      _ = 2 * k ^ 3 := by simp [hcard_T₀]; ring
    omega

/-! ### 2. Upper-Bound Error Sequence `twoPowerUpperError` -/

/-- Explicit error sequence `γ(k)` for the binary XOR-power upper bound: `1 / 3` at `k = 2` and
`crossIntersectingError k` otherwise. -/
noncomputable def twoPowerUpperError (k : ℕ) : ℝ :=
  if k = 2 then 1 / 3 else crossIntersectingError k

/-- Definitional unfolding of `twoPowerUpperError`. -/
theorem twoPowerUpperError_def (k : ℕ) :
    twoPowerUpperError k = if k = 2 then 1 / 3 else crossIntersectingError k := by rfl

/-- Evaluation `twoPowerUpperError 2 = 1 / 3`. -/
@[simp] theorem twoPowerUpperError_two : twoPowerUpperError 2 = 1 / 3 := by
  simp [twoPowerUpperError_def]

/-- Agreement of `twoPowerUpperError` with `crossIntersectingError` away from `k = 2`. -/
theorem twoPowerUpperError_of_ne_two {k : ℕ} (hk : k ≠ 2) :
    twoPowerUpperError k = crossIntersectingError k := by simp [twoPowerUpperError_def, hk]

/-- Pointwise comparison `crossIntersectingError k ≤ twoPowerUpperError k`. -/
theorem crossIntersectingError_le_twoPowerUpperError (k : ℕ) :
    crossIntersectingError k ≤ twoPowerUpperError k := by
  by_cases hk : k = 2
  · subst hk; rw [crossIntersectingError_two, twoPowerUpperError_two]; norm_num
  · rw [twoPowerUpperError_of_ne_two hk]

/-- Nonnegativity of `twoPowerUpperError` for all `k`. -/
theorem twoPowerUpperError_nonneg (k : ℕ) : 0 ≤ twoPowerUpperError k :=
  (crossIntersectingError_nonneg k).trans (crossIntersectingError_le_twoPowerUpperError k)

/-- Exponential decay of `twoPowerUpperError`: there exist `C > 0` and `r ∈ (0, 1)` such that
`|twoPowerUpperError k| ≤ C * r ^ k` for all `k ≥ 2`. -/
theorem twoPowerUpperError_le_exponential :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 2, |twoPowerUpperError k| ≤ C * r ^ k := by
  obtain ⟨C, hC, r, hr, hbound⟩ := crossIntersectingError_le_exponential
  have hr0 : 0 < r := hr.1
  refine ⟨max C (1 / r ^ 2), lt_max_of_lt_left hC, r, hr, fun k hk ↦ ?_⟩
  by_cases hk2 : k = 2
  · subst hk2; rw [twoPowerUpperError_two, abs_of_nonneg (by norm_num)]
    have h1 : (1 / 3 : ℝ) ≤ (1 / r ^ 2) * r ^ 2 := by field_simp [hr0.ne']; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [twoPowerUpperError_of_ne_two hk2]
    exact (hbound k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Convergence `twoPowerUpperError k → 0` as `k → ∞`. -/
theorem tendsto_twoPowerUpperError : Filter.Tendsto twoPowerUpperError Filter.atTop (nhds 0) :=
  tendsto_crossIntersectingError.congr' <| by
    filter_upwards [Filter.eventually_ne_atTop 2] with k hk
    exact (twoPowerUpperError_of_ne_two hk).symm

private lemma two_mul_sq_le_three_pow {k : ℕ} (hk : 5 ≤ k) : 2 * k ^ 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    exact (show 2 * (k + 1) ^ 2 ≤ 2 * k ^ 2 * 3 by nlinarith).trans (Nat.mul_le_mul_right 3 ih)

private lemma two_mul_sq_le_centralBinom {k : ℕ} (hk : 3 ≤ k) : 2 * k ^ 2 ≤ (2 * k).choose k := by
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
  · decide
  · decide
  · exact (two_mul_sq_le_three_pow hk5).trans (three_pow_le_choose_two_mul hk5)

/-- Threshold comparison `2 * k ^ 3 ≤ (1 + twoPowerUpperError k) * k * C(2k, k)` for `2 ≤ k`. -/
theorem two_mul_cube_le_one_add_twoPowerUpperError {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) ^ 3 ≤ (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [twoPowerUpperError_two, show 2 * 2 = 4 from rfl, show (4 : ℕ).choose 2 = 6 by decide]
    norm_num
  · have h2 : 2 * (k : ℝ) ^ 2 ≤ ((2 * k).choose k : ℝ) := by
      exact_mod_cast two_mul_sq_le_centralBinom hk3
    have hnn : 0 ≤ twoPowerUpperError k := twoPowerUpperError_nonneg k
    have hk_mul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
    have herr_mul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + twoPowerUpperError k)
        (Nat.cast_nonneg k)) (Nat.cast_nonneg ((2 * k).choose k))
    linarith

/-! ### 3. Greedy Peeling Upper Bound for Binary Semi-Intersecting Families -/

private lemma exists_peeling_stars {α : Type*} [DecidableEq α] {A : Fin 2 → Finset α} {k : ℕ} :
    ∀ (m : ℕ) {𝒯 : Finset (Finset α)}, 𝒯.card ≤ m → IsSemiIntersecting A k 𝒯 →
      (∀ y ∈ A 1, (𝒯.filter fun S ↦ y ∈ S).card ≤ k) →
      ∃ (q : ℕ) (𝒯_rem : Finset (Finset α)) (𝒵 : Fin q → Finset (Finset α)),
        𝒯_rem ⊆ 𝒯 ∧ (∀ y ∈ A 1, (𝒯_rem.filter fun S ↦ y ∈ S).card ≤ 1) ∧
        (∀ i, 𝒵 i ⊆ 𝒯 ∧ 2 ≤ (𝒵 i).card ∧ (𝒵 i).card ≤ k ∧
          ((𝒵 i : Set (Finset α)).Pairwise fun Z₁ Z₂ ↦ Disjoint (Z₁ ∩ A 0) (Z₂ ∩ A 0))) ∧
        (∀ i j : Fin q, i < j → ∀ Z ∈ 𝒵 i, ∀ Z' ∈ 𝒵 j, ¬ Disjoint (Z ∩ A 0) (Z' ∩ A 0)) ∧
        𝒯.card ≤ 𝒯_rem.card +
          ∑ i : Fin q, ((𝒵 i).card + (k - 1) * (𝒵 i).card * ((𝒵 i).card - 1)) := by
  classical
  intro m; induction m with
  | zero =>
    intro 𝒯 hm _ _; rcases card_eq_zero.mp (Nat.le_zero.mp hm) with rfl
    exact ⟨0, ∅, Fin.elim0, Subset.rfl, fun _ _ ↦ by simp, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp⟩
  | succ m ih =>
    intro 𝒯 hm h𝒯 hdeg
    by_cases hbase : ∀ y ∈ A 1, (𝒯.filter fun S ↦ y ∈ S).card ≤ 1
    · exact ⟨0, 𝒯, Fin.elim0, Subset.rfl, hbase, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
    · push Not at hbase; obtain ⟨y₀, hy₀, hdy₀⟩ := hbase
      obtain ⟨p, hp, hp_max⟩ :=
        exists_max_image (A 1) (fun y ↦ (𝒯.filter fun S ↦ y ∈ S).card) ⟨y₀, hy₀⟩
      let 𝒵₀ := 𝒯.filter fun S ↦ p ∈ S
      let d₀ := 𝒵₀.card
      have hd₀_ge : 2 ≤ d₀ := (Nat.succ_le_of_lt hdy₀).trans (hp_max y₀ hy₀)
      have hd₀_le : d₀ ≤ k := hdeg p hp
      let ℳ₀ := (𝒯 \ 𝒵₀).filter fun S ↦ ∃ Z ∈ 𝒵₀, ¬ Disjoint (S ∩ A 1) (Z ∩ A 1)
      let 𝒯' := 𝒯 \ (𝒵₀ ∪ ℳ₀)
      have h𝒯'_lt : 𝒯'.card < 𝒯.card := by
        obtain ⟨Z_wit, hZ_wit⟩ := card_pos.mp (by omega : 0 < d₀)
        refine card_lt_card ⟨sdiff_subset, fun hsub ↦ ?_⟩
        exact (mem_sdiff.mp (hsub (mem_filter.mp hZ_wit).1)).2 (mem_union_left _ hZ_wit)
      have hℳ₀_le : ℳ₀.card ≤ (k - 1) * d₀ * (d₀ - 1) := by
        let U := 𝒵₀.biUnion fun Z ↦ (Z ∩ A 1).erase p
        have hU_card : U.card ≤ (k - 1) * d₀ := by
          have herase {Z : Finset α} (hZ : Z ∈ 𝒵₀) : ((Z ∩ A 1).erase p).card = k - 1 := by
            rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hZ).2, hp⟩),
              h𝒯.card_inter_eq (mem_filter.mp hZ).1 1]
          calc U.card ≤ ∑ Z ∈ 𝒵₀, ((Z ∩ A 1).erase p).card := card_biUnion_le
            _ = (k - 1) * d₀ := by
              rw [sum_congr rfl fun Z hZ ↦ herase hZ]; simp [d₀, mul_comm]
        have hℳ₀_cov : ℳ₀ ⊆ U.biUnion fun u ↦ ℳ₀.filter fun S ↦ u ∈ S := fun S hS ↦ by
          obtain ⟨hS_diff, Z, hZ, hnd⟩ := mem_filter.mp hS
          obtain ⟨hS𝒯, hS_not_Z⟩ := mem_sdiff.mp hS_diff
          obtain ⟨u, huS, huZ⟩ := not_disjoint_iff.mp hnd
          have hup : u ≠ p := fun heq ↦
            hS_not_Z (mem_filter.mpr ⟨hS𝒯, heq ▸ (mem_inter.mp huS).1⟩)
          exact mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨Z, hZ, mem_erase.mpr ⟨hup, huZ⟩⟩,
            mem_filter.mpr ⟨hS, (mem_inter.mp huS).1⟩⟩
        have hdeg_u {u : α} (hu : u ∈ U) : (ℳ₀.filter fun S ↦ u ∈ S).card ≤ d₀ - 1 := by
          obtain ⟨Z_u, hZ_u, huZ⟩ := mem_biUnion.mp hu
          have hu_pair := mem_inter.mp (mem_erase.mp huZ).2
          have hZ_not_M : Z_u ∉ ℳ₀.filter fun S ↦ u ∈ S := fun hm ↦
            (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hm).1).1).2 hZ_u
          have hins_sub : insert Z_u (ℳ₀.filter fun S ↦ u ∈ S) ⊆ 𝒯.filter fun S ↦ u ∈ S :=
            fun S hS ↦ by
              rcases mem_insert.mp hS with rfl | hSM
              · exact mem_filter.mpr ⟨(mem_filter.mp hZ_u).1, hu_pair.1⟩
              · obtain ⟨hM, huS⟩ := mem_filter.mp hSM
                exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hM).1).1, huS⟩
          have hle : (insert Z_u (ℳ₀.filter fun S ↦ u ∈ S)).card ≤ d₀ :=
            (card_le_card hins_sub).trans (hp_max u hu_pair.2)
          rw [card_insert_of_notMem hZ_not_M] at hle; omega
        calc ℳ₀.card ≤ ∑ u ∈ U, (ℳ₀.filter fun S ↦ u ∈ S).card :=
              (card_le_card hℳ₀_cov).trans card_biUnion_le
          _ ≤ ∑ _u ∈ U, (d₀ - 1) := sum_le_sum fun _ hu ↦ hdeg_u hu
          _ ≤ ((k - 1) * d₀) * (d₀ - 1) := by
              simp only [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hU_card
      have h𝒵₀_pw : (𝒵₀ : Set (Finset α)).Pairwise fun Z₁ Z₂ ↦ Disjoint (Z₁ ∩ A 0) (Z₂ ∩ A 0) :=
        fun Z₁ hZ₁ Z₂ hZ₂ hne ↦
          (disjoint_iff_not_disjoint_other h𝒯 (mem_filter.mp (mem_coe.mp hZ₁)).1
            (mem_filter.mp (mem_coe.mp hZ₂)).1 hne 0).mpr <|
            not_disjoint_iff.mpr ⟨p, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hZ₁)).2, hp⟩,
              mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hZ₂)).2, hp⟩⟩
      have hcross₀ {Z S : Finset α} (hZ : Z ∈ 𝒵₀) (hS : S ∈ 𝒯') :
          ¬ Disjoint (Z ∩ A 0) (S ∩ A 0) := by
        obtain ⟨hS𝒯, hS_not_ZM⟩ := mem_sdiff.mp hS
        have hS_not_Z : S ∉ 𝒵₀ := fun hm ↦ hS_not_ZM (mem_union_left _ hm)
        have hS_not_M : S ∉ ℳ₀ := fun hm ↦ hS_not_ZM (mem_union_right _ hm)
        have hSZ : Z ≠ S := fun heq ↦ hS_not_Z (heq ▸ hZ)
        have hd1 : Disjoint (S ∩ A 1) (Z ∩ A 1) := by
          by_contra hnd
          exact hS_not_M (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hS𝒯, hS_not_Z⟩, Z, hZ, hnd⟩)
        exact fun hd0 ↦
          (disjoint_iff_not_disjoint_other h𝒯 (mem_filter.mp hZ).1 hS𝒯 hSZ 0).mp hd0 hd1.symm
      have hdeg' : ∀ y ∈ A 1, (𝒯'.filter fun S ↦ y ∈ S).card ≤ k := fun y hy ↦
        (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg y hy)
      obtain ⟨q', 𝒯_rem, 𝒵', hrem_sub, hrem_deg, h𝒵'_spec, h𝒵'_cross, h𝒯'_card⟩ :=
        ih (Nat.lt_succ_iff.mp (h𝒯'_lt.trans_le hm)) (h𝒯.mono sdiff_subset) hdeg'
      refine ⟨q' + 1, 𝒯_rem, Fin.cons 𝒵₀ 𝒵', hrem_sub.trans sdiff_subset, hrem_deg, ?_, ?_, ?_⟩
      · refine Fin.cases ⟨filter_subset _ _, hd₀_ge, hd₀_le, h𝒵₀_pw⟩ fun j ↦ ?_
        obtain ⟨hs, hge, hle, hpw⟩ := h𝒵'_spec j
        exact ⟨hs.trans sdiff_subset, hge, hle, hpw⟩
      · intro i j; refine Fin.cases ?_ ?_ i
        · exact Fin.cases (fun h ↦ nomatch h)
            (fun j' _ Z hZ Z' hZ' ↦ hcross₀ hZ ((h𝒵'_spec j').1 hZ')) j
        · exact fun i' ↦ Fin.cases (fun h ↦ nomatch h)
            (fun j' hlt Z hZ Z' hZ' ↦
              h𝒵'_cross i' j' (Fin.succ_lt_succ_iff.mp hlt) Z hZ Z' hZ') j
      · have hsplit : 𝒯.card ≤ 𝒯'.card + (𝒵₀ ∪ ℳ₀).card := by
          have hsub : 𝒯 ⊆ 𝒯' ∪ (𝒵₀ ∪ ℳ₀) := fun S hS ↦ by
            by_cases hSM : S ∈ 𝒵₀ ∪ ℳ₀
            · exact mem_union_right _ hSM
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hSM⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hunion_le : (𝒵₀ ∪ ℳ₀).card ≤ 𝒵₀.card + (k - 1) * 𝒵₀.card * (𝒵₀.card - 1) :=
          (card_union_le _ _).trans (Nat.add_le_add_left hℳ₀_le 𝒵₀.card)
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega

private lemma card_le_div_of_degree_le_one {α : Type*} [DecidableEq α] {A : Fin 2 → Finset α}
    {n k : ℕ} {𝒯 : Finset (Finset α)} (h𝒯 : IsSemiIntersecting A k 𝒯) (hA1 : (A 1).card ≤ n)
    (hk : 1 ≤ k) (hdeg1 : ∀ y ∈ A 1, (𝒯.filter fun S ↦ y ∈ S).card ≤ 1) :
    𝒯.card ≤ n / k := by
  classical
  have hpw : (𝒯 : Set (Finset α)).PairwiseDisjoint (fun S ↦ S ∩ A 1) := by
    intro S₁ hS₁ S₂ hS₂ hne; refine disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    have hsub : ({S₁, S₂} : Finset (Finset α)) ⊆ 𝒯.filter fun S ↦ y ∈ S := fun S hS ↦ by
      rcases mem_insert.mp hS with rfl | hS2
      · exact mem_filter.mpr ⟨mem_coe.mp hS₁, (mem_inter.mp hy1).1⟩
      · rw [mem_singleton.mp hS2]; exact mem_filter.mpr ⟨mem_coe.mp hS₂, (mem_inter.mp hy2).1⟩
    have hle := (card_le_card hsub).trans (hdeg1 y (mem_inter.mp hy1).2)
    rw [card_pair hne] at hle; omega
  have hmul : 𝒯.card * k ≤ n := calc
    𝒯.card * k = ∑ S ∈ 𝒯, (S ∩ A 1).card := by
      rw [sum_congr rfl fun S hS ↦ h𝒯.card_inter_eq hS 1]; simp
    _ = (𝒯.biUnion fun S ↦ S ∩ A 1).card := (card_biUnion hpw).symm
    _ ≤ n := (card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)).trans hA1
  exact (Nat.le_div_iff_mul_le hk).mpr hmul

private lemma card_le_of_degree_right_le {α : Type*} [DecidableEq α] {A : Fin 2 → Finset α}
    {n k : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮) (hA1 : (A 1).card ≤ n)
    (hk : 2 ≤ k) (hdeg : ∀ y ∈ A 1, (𝒮.filter fun S ↦ y ∈ S).card ≤ k) :
    (𝒮.card : ℝ) ≤
      ((n / k : ℕ) : ℝ) + (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
  classical
  obtain ⟨q, 𝒮_rem, 𝒵, hrem_sub, hrem_deg, h𝒵_spec, h𝒵_cross, hcard_le⟩ :=
    exists_peeling_stars 𝒮.card le_rfl h𝒮 hdeg
  have hrem_le : 𝒮_rem.card ≤ n / k :=
    card_le_div_of_degree_le_one (h𝒮.mono hrem_sub) hA1 (by omega) hrem_deg
  have hterm_le (i : Fin q) :
      (𝒵 i).card + (k - 1) * (𝒵 i).card * ((𝒵 i).card - 1) ≤
        k * ((𝒵 i).card * ((𝒵 i).card - 1)) := by
    have hd2 : 2 ≤ (𝒵 i).card := (h𝒵_spec i).2.1
    have hd_le : (𝒵 i).card ≤ (𝒵 i).card * ((𝒵 i).card - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc (𝒵 i).card + (k - 1) * (𝒵 i).card * ((𝒵 i).card - 1)
          ≤ (𝒵 i).card * ((𝒵 i).card - 1) + (k - 1) * ((𝒵 i).card * ((𝒵 i).card - 1)) := by
            rw [mul_assoc]; exact Nat.add_le_add_right hd_le _
      _ = k * ((𝒵 i).card * ((𝒵 i).card - 1)) := by
            rw [← one_add_mul (k - 1), show 1 + (k - 1) = k by omega]
  have hnat_bound : 𝒮.card ≤ n / k + k * ∑ i : Fin q, (𝒵 i).card * ((𝒵 i).card - 1) := calc
    𝒮.card ≤ 𝒮_rem.card + ∑ i : Fin q, ((𝒵 i).card + (k - 1) * (𝒵 i).card * ((𝒵 i).card - 1)) :=
      hcard_le
    _ ≤ n / k + ∑ i : Fin q, (k * ((𝒵 i).card * ((𝒵 i).card - 1))) :=
      Nat.add_le_add hrem_le (sum_le_sum fun i _ ↦ hterm_le i)
    _ = n / k + k * ∑ i : Fin q, (𝒵 i).card * ((𝒵 i).card - 1) := by rw [Finset.mul_sum]
  rcases (show q ≤ 1 ∨ 2 ≤ q by omega) with hq1 | hq2
  · have hsum_le : ∑ i : Fin q, (𝒵 i).card * ((𝒵 i).card - 1) ≤ 2 * k ^ 2 := by
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
      · simp
      · rw [Fin.sum_univ_one]; have hd_le : (𝒵 0).card ≤ k := (h𝒵_spec 0).2.2.1
        exact (Nat.mul_le_mul hd_le (by omega : (𝒵 0).card - 1 ≤ k)).trans (by nlinarith)
    have hnat_cube : 𝒮.card ≤ n / k + 2 * k ^ 3 :=
      hnat_bound.trans <| Nat.add_le_add_left
        ((Nat.mul_le_mul_left k hsum_le).trans_eq (by ring)) _
    have hreal_cube : (𝒮.card : ℝ) ≤ ((n / k : ℕ) : ℝ) + 2 * (k : ℝ) ^ 3 := by
      exact_mod_cast hnat_cube
    linarith [two_mul_cube_le_one_add_twoPowerUpperError hk]
  · let 𝒜 : Fin q → Finset (Finset α) := fun i ↦ (𝒵 i).image (· ∩ A 0)
    have hinj_i (i : Fin q) : Set.InjOn (· ∩ A 0) (𝒵 i : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq; by_contra hne
      have hd : Disjoint (Z₁ ∩ A 0) (Z₂ ∩ A 0) := (h𝒵_spec i).2.2.2 hZ₁ hZ₂ hne
      dsimp only at heq; rw [heq] at hd
      have hcard_Z₂ : (Z₂ ∩ A 0).card = k :=
        h𝒮.card_inter_eq ((h𝒵_spec i).1 (mem_coe.mp hZ₂)) 0
      rw [Disjoint.eq_bot_of_self hd] at hcard_Z₂; simp at hcard_Z₂; omega
    have h𝒜_card (i : Fin q) : (𝒜 i).card = (𝒵 i).card := card_image_of_injOn (hinj_i i)
    have h𝒜 : IsCrossIntersectingMatching k 𝒜 := by
      rw [isCrossIntersectingMatching_iff]
      refine ⟨hq2, hk, fun i ↦ h𝒜_card i ▸ (h𝒵_spec i).2.1, ?_, ?_, ?_⟩
      · intro i X hX; obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hX
        exact h𝒮.card_inter_eq ((h𝒵_spec i).1 hZ) 0
      · intro i X hX Y hY hne
        obtain ⟨Z₁, hZ₁, rfl⟩ := mem_image.mp (mem_coe.mp hX)
        obtain ⟨Z₂, hZ₂, rfl⟩ := mem_image.mp (mem_coe.mp hY)
        exact (h𝒵_spec i).2.2.2 (mem_coe.mpr hZ₁) (mem_coe.mpr hZ₂)
          fun heq ↦ hne (congrArg (· ∩ A 0) heq)
      · intro i j hij X hX Y hY
        obtain ⟨Z₁, hZ₁, rfl⟩ := mem_image.mp hX; obtain ⟨Z₂, hZ₂, rfl⟩ := mem_image.mp hY
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact h𝒵_cross i j hlt Z₁ hZ₁ Z₂ hZ₂
        · exact fun hd ↦ h𝒵_cross j i hgt Z₂ hZ₂ Z₁ hZ₁ hd.symm
    have hcross_sum := sum_card_mul_pred_le_of_isCrossIntersectingMatching h𝒜
    have hsum_cast : (((∑ i : Fin q, (𝒵 i).card * ((𝒵 i).card - 1)) : ℕ) : ℝ) =
        ∑ i : Fin q, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) := by
      push_cast; refine sum_congr rfl fun i _ ↦ ?_
      have hd1 : 1 ≤ (𝒵 i).card := by have := (h𝒵_spec i).2.1; omega
      rw [h𝒜_card i, Nat.cast_sub hd1, Nat.cast_one]
    have hsum_upper : (((∑ i : Fin q, (𝒵 i).card * ((𝒵 i).card - 1)) : ℕ) : ℝ) ≤
        (1 + twoPowerUpperError k) * ((2 * k).choose k : ℝ) := by
      rw [hsum_cast]
      have h12 : 1 + crossIntersectingError k ≤ 1 + twoPowerUpperError k := by
        linarith [crossIntersectingError_le_twoPowerUpperError k]
      exact hcross_sum.trans (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _))
    have hreal_bound : (𝒮.card : ℝ) ≤ ((n / k : ℕ) : ℝ) +
        (k : ℝ) * (((∑ i : Fin q, (𝒵 i).card * ((𝒵 i).card - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    linarith [mul_le_mul_of_nonneg_left hsum_upper (Nat.cast_nonneg k)]

/-- Quantitative upper bound on the cardinality of any `2`-semi-intersecting family `𝒮` with
parameter `2 ≤ k` on disjoint `n`-element base sets:
`|𝒮| ≤ ⌊n / k⌋ + (1 + twoPowerUpperError k) * k * C(2k, k)`. -/
theorem card_le_of_isSemiIntersecting_two {α : Type*} [DecidableEq α] {A : Fin 2 → Finset α}
    {n k : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    (hcard : ∀ i, (A i).card = n) (hk : 2 ≤ k) :
    (𝒮.card : ℝ) ≤
      ((n / k : ℕ) : ℝ) + (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
  by_cases hcube : 𝒮.card ≤ 2 * k ^ 3
  · have hreal : (𝒮.card : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by exact_mod_cast hcube
    have hnn : (0 : ℝ) ≤ ((n / k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [two_mul_cube_le_one_add_twoPowerUpperError hk]
  · rcases degree_le_or_degree_le_of_two_mul_cube_lt h𝒮 (not_le.mp hcube) with hdeg0 | hdeg1
    · have h𝒮' := h𝒮.reindex (Equiv.swap (0 : Fin 2) 1)
      have hswap1 : (A ∘ Equiv.swap (0 : Fin 2) 1) 1 = A 0 := by rfl
      exact card_le_of_degree_right_le h𝒮' (by rw [hswap1, hcard 0]) hk (by rwa [hswap1])
    · exact card_le_of_degree_right_le h𝒮 (hcard 1).le hk hdeg1

/-- Quantitative upper bound for binary XOR powers of Kneser graphs (`2 ≤ k`):
`f_2(n, k) ≤ ⌊n / k⌋ + (1 + twoPowerUpperError k) * k * C(2k, k)`. -/
theorem kneserXorCliqueNum_two_le {n k : ℕ} (hk : 2 ≤ k) :
    (kneserXorCliqueNum 2 n k : ℝ) ≤
      ((n / k : ℕ) : ℝ) + (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
  obtain ⟨𝒮, h𝒮, hcard⟩ := exists_isSemiIntersecting_card_eq_kneserXorCliqueNum 2 n k
  rw [← hcard]; exact card_le_of_isSemiIntersecting_two h𝒮 (fun _ ↦ by simp) hk

/-! ### 4. Excess Constants `c(k)` and `c_∞(k)`, Main Theorem, and Exact Conjecture -/

/-- The additive excess `f_2(n, k) - ⌊n / k⌋` above the trivial clique lower bound. -/
noncomputable def kneserXorExcess (n k : ℕ) : ℕ := kneserXorCliqueNum 2 n k - n / k

/-- Definitional unfolding of `kneserXorExcess`. -/
theorem kneserXorExcess_def (n k : ℕ) :
    kneserXorExcess n k = kneserXorCliqueNum 2 n k - n / k := by rfl

/-- The supremum excess constant `c(k) = sup_n (f_2(n, k) - ⌊n / k⌋)`. -/
noncomputable def kneserXorSupExcess (k : ℕ) : ℕ := sSup (Set.range fun n : ℕ ↦ kneserXorExcess n k)

/-- Definitional unfolding of `kneserXorSupExcess`. -/
theorem kneserXorSupExcess_def (k : ℕ) :
    kneserXorSupExcess k = sSup (Set.range fun n : ℕ ↦ kneserXorExcess n k) := by rfl

/-- The asymptotic limsup excess constant `c_∞(k) = limsup_{n → ∞} (f_2(n, k) - ⌊n / k⌋)`. -/
noncomputable def kneserXorLimsupExcess (k : ℕ) : ℕ :=
  Filter.limsup (fun n : ℕ ↦ kneserXorExcess n k) Filter.atTop

/-- Definitional unfolding of `kneserXorLimsupExcess`. -/
theorem kneserXorLimsupExcess_def (k : ℕ) :
    kneserXorLimsupExcess k = Filter.limsup (fun n : ℕ ↦ kneserXorExcess n k) Filter.atTop := by rfl

/-- At `k = 1`, `f_2(n, 1) - ⌊n / 1⌋ = 0` for all `n`. -/
@[simp] theorem kneserXorExcess_one (n : ℕ) : kneserXorExcess n 1 = 0 := by
  rw [kneserXorExcess_def, kneserXorCliqueNum_two_one, Nat.div_one, Nat.sub_self]

private lemma cast_kneserXorExcess {n k : ℕ} (hk : 1 ≤ k) :
    (kneserXorExcess n k : ℝ) = (kneserXorCliqueNum 2 n k : ℝ) - ((n / k : ℕ) : ℝ) := by
  rw [kneserXorExcess_def, Nat.cast_sub (div_le_kneserXorCliqueNum_two hk)]

private lemma kneserXorExcess_real_le {n k : ℕ} (hk : 1 ≤ k) :
    (kneserXorExcess n k : ℝ) ≤
      (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [kneserXorExcess_one, Nat.cast_zero]
    have := twoPowerUpperError_nonneg 1; positivity
  · rw [cast_kneserXorExcess hk]; linarith [kneserXorCliqueNum_two_le (n := n) hk2]

/-- Guard for `sSup` on `ℕ`: for every `k`, the range of `n ↦ kneserXorExcess n k` is bounded
above. -/
theorem bddAbove_range_kneserXorExcess (k : ℕ) :
    BddAbove (Set.range fun n : ℕ ↦ kneserXorExcess n k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; simp [kneserXorExcess_def]
  · refine ⟨⌊(1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ)⌋₊, ?_⟩; rintro _ ⟨n, rfl⟩
    have hnn : 0 ≤ (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
      have := twoPowerUpperError_nonneg k; positivity
    exact (Nat.le_floor_iff hnn).mpr (kneserXorExcess_real_le hk)

/-- Guard for `Filter.limsup`: `n ↦ kneserXorExcess n k` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_kneserXorExcess (k : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ kneserXorExcess n k) := by
  obtain ⟨M, hM⟩ := bddAbove_range_kneserXorExcess k
  exact ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ hM ⟨n, rfl⟩)⟩

/-- Pointwise bound `kneserXorExcess n k ≤ kneserXorSupExcess k`. -/
theorem kneserXorExcess_le_supExcess (n k : ℕ) : kneserXorExcess n k ≤ kneserXorSupExcess k := by
  rw [kneserXorSupExcess_def]; exact le_csSup (bddAbove_range_kneserXorExcess k) ⟨n, rfl⟩

/-- Exact real-valued supremum characterization of `kneserXorSupExcess` (`1 ≤ k`). -/
theorem cast_kneserXorSupExcess {k : ℕ} (hk : 1 ≤ k) :
    (kneserXorSupExcess k : ℝ) =
      sSup (Set.range fun n : ℕ ↦ (kneserXorCliqueNum 2 n k : ℝ) - ((n / k : ℕ) : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := kneserXorSupExcess_def k ▸ Nat.sSup_mem
    (Set.range_nonempty fun n : ℕ ↦ kneserXorExcess n k) (bddAbove_range_kneserXorExcess k)
  dsimp only at hn₀
  have hbddR : BddAbove (Set.range fun n : ℕ ↦
      (kneserXorCliqueNum 2 n k : ℝ) - ((n / k : ℕ) : ℝ)) := ⟨(kneserXorSupExcess k : ℝ), by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [← cast_kneserXorExcess hk]
    exact_mod_cast kneserXorExcess_le_supExcess n k⟩
  refine le_antisymm (by rw [← hn₀, cast_kneserXorExcess hk]; exact le_csSup hbddR ⟨n₀, rfl⟩) ?_
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨n, rfl⟩; dsimp only
  rw [← cast_kneserXorExcess hk]; exact_mod_cast kneserXorExcess_le_supExcess n k

/-- Evaluation `c(1) = 0`. -/
@[simp] theorem kneserXorSupExcess_one : kneserXorSupExcess 1 = 0 := by
  obtain ⟨n, hn⟩ := kneserXorSupExcess_def 1 ▸ Nat.sSup_mem
    (Set.range_nonempty fun n : ℕ ↦ kneserXorExcess n 1) (bddAbove_range_kneserXorExcess 1)
  dsimp only at hn; rw [← hn, kneserXorExcess_one]

/-- Evaluation `c_∞(1) = 0`. -/
@[simp] theorem kneserXorLimsupExcess_one : kneserXorLimsupExcess 1 = 0 := by
  simp [kneserXorLimsupExcess_def]

/-- Lower bound `(2 * k).choose k * k / 2 - k ≤ c_∞(k)` for all `1 ≤ k`. -/
theorem kneserXorLimsupExcess_ge {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k * k / 2 - k ≤ kneserXorLimsupExcess k := by
  rw [kneserXorLimsupExcess_def]
  have hev : ∀ᶠ n in Filter.atTop, (2 * k).choose k * k / 2 - k ≤ kneserXorExcess n k := by
    filter_upwards [Filter.eventually_ge_atTop (((2 * k).choose k - 2) * k ^ 2 / 2)] with n hn
    have hge := kneserXorCliqueNum_two_ge hk hn; rw [kneserXorExcess_def]; omega
  exact Filter.le_limsup_of_frequently_le hev.frequently (isBoundedUnder_kneserXorExcess k)

/-- Comparison `c_∞(k) ≤ c(k)` for all `k`. -/
theorem kneserXorLimsupExcess_le_supExcess (k : ℕ) :
    kneserXorLimsupExcess k ≤ kneserXorSupExcess k := by
  rw [kneserXorLimsupExcess_def]
  exact Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n ↦
    kneserXorExcess_le_supExcess n k)

/-- Quantitative upper bound `c(k) ≤ (1 + twoPowerUpperError k) * k * C(2k, k)` for all `1 ≤ k`. -/
theorem kneserXorSupExcess_le {k : ℕ} (hk : 1 ≤ k) :
    (kneserXorSupExcess k : ℝ) ≤
      (1 + twoPowerUpperError k) * (k : ℝ) * ((2 * k).choose k : ℝ) := by
  have hmem := Nat.sSup_mem (Set.range_nonempty fun n : ℕ ↦ kneserXorExcess n k)
    (bddAbove_range_kneserXorExcess k)
  rw [← kneserXorSupExcess_def] at hmem; obtain ⟨n₀, hn₀⟩ := hmem
  dsimp only at hn₀; rw [← hn₀]; exact kneserXorExcess_real_le hk

/-- Little-`o` asymptotic upper bound `c(k) ≤ (1 + o(1)) * k * C(2k, k)` expressed via
`Asymptotics.IsLittleO` on the positive part of `c(k) - k * C(2k, k)`. -/
theorem kneserXorSupExcess_le_one_add_littleO :
    (fun k : ℕ ↦ max (0 : ℝ) ((kneserXorSupExcess k : ℝ) - (k : ℝ) * ((2 * k).choose k : ℝ)))
      =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) * ((2 * k).choose k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Filter.eventually_ge_atTop 1,
    ((tendsto_order.mp tendsto_twoPowerUpperError).2 c hc).mono fun _ h ↦ h.le] with k hk herr
  have hsup := kneserXorSupExcess_le hk
  have hg_nn : 0 ≤ (k : ℝ) * ((2 * k).choose k : ℝ) := by positivity
  have hmax_le : max (0 : ℝ) ((kneserXorSupExcess k : ℝ) - (k : ℝ) * ((2 * k).choose k : ℝ)) ≤
      twoPowerUpperError k * ((k : ℝ) * ((2 * k).choose k : ℝ)) :=
    max_le (by have := twoPowerUpperError_nonneg k; positivity) (by linarith)
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg hg_nn]
  exact hmax_le.trans (mul_le_mul_of_nonneg_right herr hg_nn)

/-- Existential `(1 + o(1))` formulation of the upper bound on `c(k)`. -/
theorem exists_tendsto_zero_kneserXorSupExcess_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ k ≥ 1, (kneserXorSupExcess k : ℝ) ≤ (1 + ε k) * (k : ℝ) * ((2 * k).choose k : ℝ) :=
  ⟨twoPowerUpperError, tendsto_twoPowerUpperError, fun _ hk ↦ kneserXorSupExcess_le hk⟩

private lemma one_third_mul_le_centralBinom_lower {k : ℕ} (hk : 2 ≤ k) :
    (1 / 3 : ℝ) * ((k : ℝ) * ((2 * k).choose k : ℝ)) ≤
      (((2 * k).choose k * k / 2 - k : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := even_centralBinom_of_pos (by omega : 1 ≤ k)
  have h2m : (2 * k).choose k = 2 * m := by omega
  have hm3 : 3 ≤ m := by
    have h6 : 6 ≤ (2 * k).choose k := by
      rcases eq_or_lt_of_le hk with rfl | hk3
      · decide
      · have hsq := two_mul_sq_le_centralBinom hk3; nlinarith
    omega
  have hdiv : (2 * k).choose k * k / 2 = m * k := by
    rw [h2m, show 2 * m * k = 2 * (m * k) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hkm : k ≤ m * k := le_mul_of_one_le_left (Nat.zero_le k) (by omega)
  rw [hdiv, Nat.cast_sub hkm, h2m]; push_cast
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Exact order of magnitude `c(k) = Θ(k * C(2k, k))` as `k → ∞`. -/
theorem isTheta_kneserXorSupExcess :
    (fun k : ℕ ↦ (kneserXorSupExcess k : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * ((2 * k).choose k : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 3 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_order.mp tendsto_twoPowerUpperError).2 1 zero_lt_one] with k hk herr
    have hsup := kneserXorSupExcess_le hk
    have hg_nn : 0 ≤ (k : ℝ) * ((2 * k).choose k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nn]; nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hlow : (((2 * k).choose k * k / 2 - k : ℕ) : ℝ) ≤ (kneserXorSupExcess k : ℝ) := by
      exact_mod_cast (kneserXorLimsupExcess_ge (by omega)).trans
        (kneserXorLimsupExcess_le_supExcess k)
    have hthird := one_third_mul_le_centralBinom_lower hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]; linarith

/-- Exact order of magnitude `c_∞(k) = Θ(k * C(2k, k))` as `k → ∞`. -/
theorem isTheta_kneserXorLimsupExcess :
    (fun k : ℕ ↦ (kneserXorLimsupExcess k : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * ((2 * k).choose k : ℝ)) := by
  refine ⟨(Asymptotics.IsBigO.of_bound 1 ?_).trans isTheta_kneserXorSupExcess.isBigO,
    Asymptotics.IsBigO.of_bound 3 ?_⟩
  · filter_upwards with k
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast kneserXorLimsupExcess_le_supExcess k
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hlow : (((2 * k).choose k * k / 2 - k : ℕ) : ℝ) ≤ (kneserXorLimsupExcess k : ℝ) := by
      exact_mod_cast kneserXorLimsupExcess_ge (by omega)
    have hthird := one_third_mul_le_centralBinom_lower hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]; linarith

/-- Combined main theorem on binary XOR powers of Kneser graphs: explicit lower bound for all
`k ≥ 1` and `n ≥ (C(2k, k) - 2) * k ^ 2 / 2`, together with the asymptotic upper bound
`c(k) ≤ (1 + o(1)) * k * C(2k, k)`. -/
theorem maintheorem :
    (∀ k ≥ 1, ∀ n : ℕ, ((2 * k).choose k - 2) * k ^ 2 / 2 ≤ n →
      n / k + ((2 * k).choose k * k / 2 - k) ≤ kneserXorCliqueNum 2 n k) ∧
    (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ k ≥ 1, (kneserXorSupExcess k : ℝ) ≤ (1 + ε k) * (k : ℝ) * ((2 * k).choose k : ℝ)) :=
  ⟨fun _ hk _ hn ↦ kneserXorCliqueNum_two_ge hk hn, exists_tendsto_zero_kneserXorSupExcess_le⟩

/-- Open conjecture on the exact eventual clique number of `KG(n, k) · KG(n, k)`: for every
`k ≥ 1`, eventually as `n → ∞`, `f_2(n, k) = ⌊n / k⌋ + C(2k, k) * k / 2 - k`. -/
def ExactTwoPowerCliqueConjecture : Prop :=
  ∀ k ≥ 1, ∀ᶠ n in Filter.atTop, kneserXorCliqueNum 2 n k = n / k + ((2 * k).choose k * k / 2 - k)

/-- Definitional unfolding of `ExactTwoPowerCliqueConjecture`. -/
theorem exactTwoPowerCliqueConjecture_def : ExactTwoPowerCliqueConjecture =
    (∀ k ≥ 1, ∀ᶠ n in Filter.atTop,
      kneserXorCliqueNum 2 n k = n / k + ((2 * k).choose k * k / 2 - k)) := by rfl

/-- Characterization of `ExactTwoPowerCliqueConjecture`. -/
@[simp, grind =] theorem exactTwoPowerCliqueConjecture_iff : ExactTwoPowerCliqueConjecture ↔
    ∀ k ≥ 1, ∀ᶠ n in Filter.atTop,
      kneserXorCliqueNum 2 n k = n / k + ((2 * k).choose k * k / 2 - k) := by rfl

/-- Unconditional verification of the `k = 1` case of `ExactTwoPowerCliqueConjecture`. -/
theorem exactTwoPowerClique_one :
    ∀ᶠ n in Filter.atTop, kneserXorCliqueNum 2 n 1 = n / 1 + ((2 * 1).choose 1 * 1 / 2 - 1) :=
  Filter.Eventually.of_forall fun n ↦ by
    rw [kneserXorCliqueNum_two_one, show 2 * 1 = 2 from rfl, show (2 : ℕ).choose 1 = 2 by decide]
    simp

/-- Under `ExactTwoPowerCliqueConjecture`, `c_∞(k) = C(2k, k) * k / 2 - k` for all `1 ≤ k`. -/
theorem ExactTwoPowerCliqueConjecture.kneserXorLimsupExcess_eq
    (h : ExactTwoPowerCliqueConjecture) {k : ℕ} (hk : 1 ≤ k) :
    kneserXorLimsupExcess k = (2 * k).choose k * k / 2 - k := by
  rw [kneserXorLimsupExcess_def]
  have heq : ∀ᶠ n in Filter.atTop, kneserXorExcess n k = (2 * k).choose k * k / 2 - k := by
    filter_upwards [(exactTwoPowerCliqueConjecture_iff.mp h) k hk] with n hn
    rw [kneserXorExcess_def, hn, Nat.add_sub_cancel_left]
  rw [Filter.limsup_congr heq, Filter.limsup_const]

/-- Concrete non-vacuity witness at `k = 2`: `4 ≤ c_∞(2) ≤ c(2) ≤ 16`. -/
theorem kneserXorExcess_two_witness :
    4 ≤ kneserXorLimsupExcess 2 ∧ kneserXorLimsupExcess 2 ≤ kneserXorSupExcess 2 ∧
      kneserXorSupExcess 2 ≤ 16 := by
  refine ⟨(by decide : 4 ≤ (2 * 2).choose 2 * 2 / 2 - 2).trans
    (kneserXorLimsupExcess_ge (by decide)), kneserXorLimsupExcess_le_supExcess 2, ?_⟩
  have hle := kneserXorSupExcess_le (k := 2) (by decide)
  rw [twoPowerUpperError_two, show 2 * 2 = 4 from rfl, show (4 : ℕ).choose 2 = 6 by decide] at hle
  have h16 : (kneserXorSupExcess 2 : ℝ) ≤ (16 : ℕ) := by push_cast; linarith
  exact_mod_cast h16

end Papers.arxiv_2510_01509
