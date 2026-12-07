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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2510_01509.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher XOR-Powers of Kneser Graphs: Inductive Upper Bounds and Partition Constructions

This module formalizes the general order-of-magnitude upper and lower bounds for the clique
number $f_\ell(n, k) = \omega(KG(n, k)^{\cdot \ell})$ of higher XOR-powers of Kneser graphs,
the exact asymptotic order for $1 \le \ell \le 4$, and the general higher-power order conjecture
from Füredi, Imolay, and Schweitzer, *Clique number of xor-powers of Kneser graphs*
(`Furedi_Imolay_Schweitzer_kneser_xor_products.tex`, Sections 1.4
and 4), under standard Lean axioms:

1. **Inductive upper bounds via vertex links (`semiIntersectingLink`)**: proves coordinate
   deletion is injective on $\{S \in \mathcal{S} \mid v \in S\}$ and yields an
   $(\ell - 1)$-semi-intersecting link, deduces the recurrences
   $k f_\ell(n, k) \le n f_{\ell - 1}(n, k)$ and (for even $\ell$)
   $f_\ell(n, k) \le k \ell f_{\ell - 1}(n, k)$, and establishes $f_{2r}(n, k) \le 2^r r! n^r$,
   $k f_{2r + 1}(n, k) \le 2^r r! n^{r + 1}$, and
   $f_\ell(n, k) \le 2^{\lfloor \ell / 2 \rfloor} \lfloor \ell / 2 \rfloor!
   n^{\lfloor (\ell + 1) / 2 \rfloor}$ for $k \ge 1$.
2. **Hamming-matrix partition lower bound**: constructs an explicit $(2^t - 1)$-semi-intersecting
   family of size $m^t$ on base sets of size $mk$ for $1 \le t \le k$, deducing
   $\lfloor n / k \rfloor^{\lfloor \log_2(\ell + 1) \rfloor} \le f_\ell(n, k)$ whenever
   $\lfloor \log_2(\ell + 1) \rfloor \le k$.
3. **Asymptotic order for $\ell \le 4$ and higher-power conjecture**: proves `thm_generalpowers`
   and $f_\ell(n, k) = \Theta(n^{\lfloor \log_2(\ell + 1) \rfloor})$ for $1 \le \ell \le 4$ and
   $k \ge \lfloor \log_2(\ell + 1) \rfloor$, states `HigherPowerOrderConjecture`, and provides
   sharpness and non-vacuity witnesses.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- **Vertex links and inductive upper bounds**:
  `semiIntersectingLink`, `semiIntersectingLink_def`, `mem_semiIntersectingLink`,
  `card_semiIntersectingLink`, `isSemiIntersecting_semiIntersectingLink`,
  `card_filter_mem_le_kneserXorCliqueNum`, `mul_kneserXorCliqueNum_le`,
  `kneserXorCliqueNum_le_div_mul`, `kneserXorCliqueNum_even_le`,
  `kneserXorCliqueNum_two_mul_le`, `mul_kneserXorCliqueNum_two_mul_add_one_le`,
  `kneserXorCliqueNum_two_mul_add_one_le`, `kneserXorCliqueNum_le_general`,
  `kneserXorCliqueNum_le_general_sharp_zero`.
- **Hamming-matrix lower bound and log bridge**:
  `pow_le_kneserXorCliqueNum_two_pow_sub_one`, `pow_div_le_kneserXorCliqueNum`,
  `nat_log_two_succ_eq_floor_logb`.
- **Main theorem, small-exponent exact order, conjecture, and witnesses**:
  `thm_generalpowers`, `isBigO_kneserXorCliqueNum`, `isBigO_pow_kneserXorCliqueNum`,
  `isTheta_kneserXorCliqueNum_of_le_four`, `HigherPowerOrderConjecture`,
  `higherPowerOrderConjecture_def`, `higherPowerOrderConjecture_iff`,
  `higherPowerOrder_of_le_four`, `not_isTheta_kneserXorCliqueNum_zero_right`,
  `kneserXorCliqueNum_three_four_two_bounds`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`:
- Section 1.4 (`\label{ss_14}`, L273–293): Theorem 1.4 (`\label{thm_generalpowers}`,
  `\label{eq13}`, `\label{eq14}`), the exact order remark for $\ell \le 4$ (L288), and
  Conjecture 1.5 (L290–293).
- Section 4.1 (`\label{ss41}`, L714–738): vertex links $\mathcal{S}[v]$, recurrences
  `\label{eq411}` and `\label{eq412}`, and parity-specific upper bounds (L735–737).
- Section 4.2 (`\label{ss42}`, L741–783): Hamming-matrix partition construction proving
  `\label{eq14}`.
-/

public section

namespace Papers.arxiv_2510_01509

open Asymptotics Finset Function SimpleGraph

/-! ### 1. Vertex Links and Inductive Upper Bounds -/

/-- Given base sets `A : ι → Finset α`, an index `i : ι`, and a vertex `v : α`, the vertex link
`𝒮[v] = {S \ A i | v ∈ S ∈ 𝒮}` obtained by restricting to members containing `v` and deleting
the `i`-th base set `A i`. -/
def semiIntersectingLink {ι α : Type*} [DecidableEq α] (A : ι → Finset α) (i : ι) (v : α)
    (𝒮 : Finset (Finset α)) : Finset (Finset α) :=
  (𝒮.filter fun S ↦ v ∈ S).image (· \ A i)

/-- Definitional unfolding of `semiIntersectingLink`. -/
theorem semiIntersectingLink_def {ι α : Type*} [DecidableEq α] (A : ι → Finset α) (i : ι)
    (v : α) (𝒮 : Finset (Finset α)) :
    semiIntersectingLink A i v 𝒮 = (𝒮.filter fun S ↦ v ∈ S).image (· \ A i) := by rfl

/-- Membership characterization for `semiIntersectingLink`. -/
@[simp, grind =]
theorem mem_semiIntersectingLink {ι α : Type*} [DecidableEq α] {A : ι → Finset α} {i : ι}
    {v : α} {𝒮 : Finset (Finset α)} {U : Finset α} :
    U ∈ semiIntersectingLink A i v 𝒮 ↔ ∃ S ∈ 𝒮, v ∈ S ∧ S \ A i = U := by
  simp [semiIntersectingLink_def, and_assoc]

private lemma sdiff_inter_eq_inter_of_ne {ι α : Type*} [DecidableEq α] {A : ι → Finset α}
    (hdisj : Pairwise (Disjoint on A)) {i j : ι} (hij : j ≠ i) (S : Finset α) :
    (S \ A i) ∩ A j = S ∩ A j := by
  rw [sdiff_inter_right_comm, sdiff_eq_self_of_disjoint ((hdisj hij).mono_left inter_subset_right)]

private lemma injOn_sdiff_of_isSemiIntersecting {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    {i : ι} {v : α} (hv : v ∈ A i) :
    Set.InjOn (· \ A i) (𝒮.filter fun S ↦ v ∈ S : Set (Finset α)) := by
  intro S hS T hT hdiff
  obtain ⟨hS_mem, hvS⟩ := mem_filter.mp (mem_coe.mp hS)
  obtain ⟨hT_mem, hvT⟩ := mem_filter.mp (mem_coe.mp hT)
  dsimp only at hdiff
  by_contra hST
  have hodd := h𝒮.odd_card_disjoint hS_mem hT_mem hST
  have hpos : 0 < (Finset.univ.filter fun j ↦ Disjoint (S ∩ A j) (T ∩ A j)).card :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  obtain ⟨j, hj⟩ := card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and] at hj
  by_cases hji : j = i
  · subst hji
    exact disjoint_left.mp hj (mem_inter.mpr ⟨hvS, hv⟩) (mem_inter.mpr ⟨hvT, hv⟩)
  · have heq : S ∩ A j = T ∩ A j := by
      rw [← sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint hji S, hdiff,
        sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint hji T]
    rw [heq] at hj
    have hTempty : T ∩ A j = ∅ := Disjoint.eq_bot_of_self hj
    have hk0 : k = 0 := by
      have hcard := h𝒮.card_inter_eq hT_mem j
      rwa [hTempty, card_empty, eq_comm] at hcard
    have hSi : (S ∩ A i).card = 0 := hk0 ▸ h𝒮.card_inter_eq hS_mem i
    exact notMem_empty v (card_eq_zero.mp hSi ▸ mem_inter.mpr ⟨hvS, hv⟩)

/-- Coordinate deletion `S ↦ S \ A i` creates no duplicate hyperedges on `{S ∈ 𝒮 | v ∈ S}` when
`v ∈ A i`, so `(semiIntersectingLink A i v 𝒮).card` equals the degree of `v` in `𝒮`. -/
theorem card_semiIntersectingLink {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : ι → Finset α} {k : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    {i : ι} {v : α} (hv : v ∈ A i) :
    (semiIntersectingLink A i v 𝒮).card = (𝒮.filter fun S ↦ v ∈ S).card :=
  card_image_of_injOn (injOn_sdiff_of_isSemiIntersecting h𝒮 hv)

/-- For an `(ℓ + 1)`-semi-intersecting family `𝒮` and any `v ∈ A i`, the vertex link
`semiIntersectingLink A i v 𝒮` is an `ℓ`-semi-intersecting family on the remaining `ℓ` base sets
`A ∘ i.succAbove`. -/
theorem isSemiIntersecting_semiIntersectingLink {α : Type*} [DecidableEq α] {ℓ k : ℕ}
    {A : Fin (ℓ + 1) → Finset α} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    {i : Fin (ℓ + 1)} {v : α} (hv : v ∈ A i) :
    IsSemiIntersecting (A ∘ i.succAbove) k (semiIntersectingLink A i v 𝒮) := by
  rw [isSemiIntersecting_iff]
  refine ⟨fun j₁ j₂ hj ↦ h𝒮.pairwise_disjoint (Fin.succAbove_right_injective.ne hj), ?_, ?_⟩
  · intro U hU
    obtain ⟨S, hS, -, rfl⟩ := mem_semiIntersectingLink.mp hU
    refine ⟨?_, fun j ↦ ?_⟩
    · intro x hx
      obtain ⟨hxS, hxAi⟩ := mem_sdiff.mp hx
      obtain ⟨r, -, hxAr⟩ := mem_biUnion.mp (h𝒮.subset_biUnion hS hxS)
      have hri : r ≠ i := fun h ↦ hxAi (h ▸ hxAr)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
      exact mem_biUnion.mpr ⟨j, mem_univ j, hxAr⟩
    · simp only [Function.comp_apply]
      rw [sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint (Fin.succAbove_ne i j) S]
      exact h𝒮.card_inter_eq hS (i.succAbove j)
  · intro U hU V hV hUV
    obtain ⟨S, hS, hvS, rfl⟩ := mem_semiIntersectingLink.mp hU
    obtain ⟨T, hT, hvT, rfl⟩ := mem_semiIntersectingLink.mp hV
    have hST : S ≠ T := fun h ↦ hUV (congrArg (· \ A i) h)
    have hcard :
        (Finset.univ.filter fun j : Fin ℓ ↦
          Disjoint ((S \ A i) ∩ (A ∘ i.succAbove) j)
            ((T \ A i) ∩ (A ∘ i.succAbove) j)).card =
          (Finset.univ.filter fun r : Fin (ℓ + 1) ↦ Disjoint (S ∩ A r) (T ∩ A r)).card := by
      refine Finset.card_bij (fun j _ ↦ i.succAbove j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h12 ↦ Fin.succAbove_right_injective h12) (fun r hr ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hj ⊢
        rwa [sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint (Fin.succAbove_ne i j) S,
          sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint (Fin.succAbove_ne i j) T] at hj
      · simp only [mem_filter, mem_univ, true_and] at hr
        have hri : r ≠ i := fun h ↦ disjoint_left.mp (h ▸ hr)
          (mem_inter.mpr ⟨hvS, hv⟩) (mem_inter.mpr ⟨hvT, hv⟩)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
        refine ⟨j, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
        rwa [sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint (Fin.succAbove_ne i j) S,
          sdiff_inter_eq_inter_of_ne h𝒮.pairwise_disjoint (Fin.succAbove_ne i j) T]
    rw [hcard]
    exact h𝒮.odd_card_disjoint hS hT hST

/-- In an `(ℓ + 1)`-semi-intersecting family `𝒮` on base sets of size `n`, every vertex `v ∈ A i`
lies in at most `kneserXorCliqueNum ℓ n k` members of `𝒮`. -/
theorem card_filter_mem_le_kneserXorCliqueNum {α : Type*} [DecidableEq α] {ℓ n k : ℕ}
    {A : Fin (ℓ + 1) → Finset α} {𝒮 : Finset (Finset α)} (h𝒮 : IsSemiIntersecting A k 𝒮)
    (hcard : ∀ j, (A j).card = n) {i : Fin (ℓ + 1)} {v : α} (hv : v ∈ A i) :
    (𝒮.filter fun S ↦ v ∈ S).card ≤ kneserXorCliqueNum ℓ n k := by
  rw [← card_semiIntersectingLink h𝒮 hv]
  exact card_le_kneserXorCliqueNum_of_isSemiIntersecting
    (isSemiIntersecting_semiIntersectingLink h𝒮 hv) (Fintype.card_fin ℓ)
    (fun j ↦ hcard (i.succAbove j))

/-- Cleared-denominator degree-sum recurrence for `kneserXorCliqueNum`: for `1 ≤ ℓ`,
`k * f_ℓ(n, k) ≤ n * f_{ℓ - 1}(n, k)`. -/
theorem mul_kneserXorCliqueNum_le {ℓ n k : ℕ} (hℓ : 1 ≤ ℓ) :
    k * kneserXorCliqueNum ℓ n k ≤ n * kneserXorCliqueNum (ℓ - 1) n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp only [Nat.add_sub_cancel]
  let A : Fin (m + 1) → Finset (Fin (m + 1) × Fin n) :=
    fun j ↦ Finset.univ.map ⟨Prod.mk j, Prod.mk_right_injective j⟩
  have hA_card (j : Fin (m + 1)) : (A j).card = n := by simp [A]
  obtain ⟨𝒮, h𝒮, h𝒮_card⟩ := exists_isSemiIntersecting_card_eq_kneserXorCliqueNum (m + 1) n k
  rw [← h𝒮_card]
  calc
    k * 𝒮.card = ∑ _S ∈ 𝒮, k := by simp [mul_comm]
    _ = ∑ S ∈ 𝒮, (S ∩ A 0).card := sum_congr rfl fun S hS ↦ (h𝒮.card_inter_eq hS 0).symm
    _ = ∑ S ∈ 𝒮, ∑ v ∈ A 0, if v ∈ S then 1 else 0 :=
      sum_congr rfl fun S _ ↦ by rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    _ = ∑ v ∈ A 0, (𝒮.filter fun S ↦ v ∈ S).card := by
      rw [sum_comm]; exact sum_congr rfl fun v _ ↦ (card_filter _ _).symm
    _ ≤ ∑ _v ∈ A 0, kneserXorCliqueNum m n k :=
      sum_le_sum fun v hv ↦ card_filter_mem_le_kneserXorCliqueNum h𝒮 hA_card hv
    _ = n * kneserXorCliqueNum m n k := by simp [hA_card 0]

/-- Real division form of the degree-sum recurrence: for `1 ≤ ℓ` and `1 ≤ k`,
`f_ℓ(n, k) ≤ (n / k) * f_{ℓ - 1}(n, k)`. -/
theorem kneserXorCliqueNum_le_div_mul {ℓ n k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    (kneserXorCliqueNum ℓ n k : ℝ) ≤
      ((n : ℝ) / (k : ℝ)) * (kneserXorCliqueNum (ℓ - 1) n k : ℝ) := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.mpr hk)]
  exact_mod_cast mul_kneserXorCliqueNum_le hℓ

/-- Even-exponent intersecting recurrence: when `2 ≤ ℓ`, `ℓ` is even, and `1 ≤ k`,
`f_ℓ(n, k) ≤ k * ℓ * f_{ℓ - 1}(n, k)`. -/
theorem kneserXorCliqueNum_even_le {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (heven : Even ℓ) (hk : 1 ≤ k) :
    kneserXorCliqueNum ℓ n k ≤ k * ℓ * kneserXorCliqueNum (ℓ - 1) n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ ℓ)
  simp only [Nat.add_sub_cancel]
  have hm : 1 ≤ m := by omega
  let A : Fin (m + 1) → Finset (Fin (m + 1) × Fin n) :=
    fun j ↦ Finset.univ.map ⟨Prod.mk j, Prod.mk_right_injective j⟩
  have hA_card (j : Fin (m + 1)) : (A j).card = n := by simp [A]
  obtain ⟨𝒮, h𝒮, h𝒮_card⟩ := exists_isSemiIntersecting_card_eq_kneserXorCliqueNum (m + 1) n k
  rw [← h𝒮_card]
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨T, hT⟩
  · simp
  · have hkn : k ≤ n := by
      calc
        k = (T ∩ A 0).card := (h𝒮.card_inter_eq hT 0).symm
        _ ≤ (A 0).card := card_le_card inter_subset_right
        _ = n := hA_card 0
    have hF_pos : 1 ≤ kneserXorCliqueNum m n k :=
      le_trans (Nat.div_pos hkn hk) ((kneserXorCliqueNum_one hk).symm ▸
        kneserXorCliqueNum_mono_left_of_pos le_rfl hm)
    have herase_sub : 𝒮.erase T ⊆ T.biUnion fun v ↦ (𝒮.erase T).filter fun S ↦ v ∈ S := by
      intro S hS
      obtain ⟨hST, hS_mem⟩ := mem_erase.mp hS
      have hnd := h𝒮.not_disjoint_of_ne (by simpa using heven) hS_mem hT hST
      obtain ⟨v, hvS, hvT⟩ := not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨v, hvT, mem_filter.mpr ⟨hS, hvS⟩⟩
    have hdeg_le (v : Fin (m + 1) × Fin n) (hvT : v ∈ T) :
        ((𝒮.erase T).filter fun S ↦ v ∈ S).card ≤ kneserXorCliqueNum m n k - 1 := by
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp (h𝒮.subset_biUnion hT hvT)
      have heq : ((𝒮.erase T).filter fun S ↦ v ∈ S) = (𝒮.filter fun S ↦ v ∈ S).erase T := by
        ext S; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hT, hvT⟩)]
      exact Nat.sub_le_sub_right (card_filter_mem_le_kneserXorCliqueNum h𝒮 hA_card hvi) 1
    have hcard_T : T.card = k * (m + 1) := by simpa [mul_comm] using h𝒮.card_eq hT
    have herase_card : (𝒮.erase T).card ≤ k * (m + 1) * (kneserXorCliqueNum m n k - 1) := by
      calc
        (𝒮.erase T).card ≤ (T.biUnion fun v ↦ (𝒮.erase T).filter fun S ↦ v ∈ S).card :=
          card_le_card herase_sub
        _ ≤ ∑ v ∈ T, ((𝒮.erase T).filter fun S ↦ v ∈ S).card := card_biUnion_le
        _ ≤ ∑ _v ∈ T, (kneserXorCliqueNum m n k - 1) := sum_le_sum hdeg_le
        _ = k * (m + 1) * (kneserXorCliqueNum m n k - 1) := by simp [hcard_T]
    have h𝒮_eq : 𝒮.card = (𝒮.erase T).card + 1 := (card_erase_add_one hT).symm
    have hL_pos : 1 ≤ k * (m + 1) := Nat.mul_pos hk (by omega)
    have hmul_sub : k * (m + 1) * (kneserXorCliqueNum m n k - 1) + k * (m + 1) =
        k * (m + 1) * kneserXorCliqueNum m n k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hF_pos]
    omega

private lemma parity_bounds_aux (r n k : ℕ) (hk : 1 ≤ k) :
    kneserXorCliqueNum (2 * r) n k ≤ 2 ^ r * r.factorial * n ^ r ∧
      k * kneserXorCliqueNum (2 * r + 1) n k ≤ 2 ^ r * r.factorial * n ^ (r + 1) := by
  induction r with
  | zero =>
    exact ⟨by simp, by simpa [kneserXorCliqueNum_one hk] using Nat.mul_div_le n k⟩
  | succ r ih =>
    have heven_bound :
        kneserXorCliqueNum (2 * (r + 1)) n k ≤
          2 ^ (r + 1) * (r + 1).factorial * n ^ (r + 1) := by
      have hstep := kneserXorCliqueNum_even_le (ℓ := 2 * (r + 1)) (n := n) (k := k)
        (by omega) ⟨r + 1, by ring⟩ hk
      have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [hsub] at hstep
      calc
        kneserXorCliqueNum (2 * (r + 1)) n k
          ≤ k * (2 * (r + 1)) * kneserXorCliqueNum (2 * r + 1) n k := hstep
        _ = 2 * (r + 1) * (k * kneserXorCliqueNum (2 * r + 1) n k) := by ring
        _ ≤ 2 * (r + 1) * (2 ^ r * r.factorial * n ^ (r + 1)) := Nat.mul_le_mul_left _ ih.2
        _ = 2 ^ (r + 1) * (r + 1).factorial * n ^ (r + 1) := by
          rw [Nat.factorial_succ, pow_succ]; ring
    refine ⟨heven_bound, ?_⟩
    have hodd_step := mul_kneserXorCliqueNum_le (ℓ := 2 * (r + 1) + 1) (n := n) (k := k) (by omega)
    simp only [Nat.add_sub_cancel] at hodd_step
    calc
      k * kneserXorCliqueNum (2 * (r + 1) + 1) n k
        ≤ n * kneserXorCliqueNum (2 * (r + 1)) n k := hodd_step
      _ ≤ n * (2 ^ (r + 1) * (r + 1).factorial * n ^ (r + 1)) :=
        Nat.mul_le_mul_left n heven_bound
      _ = 2 ^ (r + 1) * (r + 1).factorial * n ^ (r + 1 + 1) := by rw [pow_succ]; ring

/-- Even-exponent upper bound: for `1 ≤ k` and any `r, n : ℕ`,
`f_{2r}(n, k) ≤ 2 ^ r * r! * n ^ r`. -/
theorem kneserXorCliqueNum_two_mul_le {r n k : ℕ} (hk : 1 ≤ k) :
    kneserXorCliqueNum (2 * r) n k ≤ 2 ^ r * r.factorial * n ^ r :=
  (parity_bounds_aux r n k hk).1

/-- Stronger odd-exponent upper bound in cleared-denominator form: for `1 ≤ k` and any `r, n : ℕ`,
`k * f_{2r + 1}(n, k) ≤ 2 ^ r * r! * n ^ (r + 1)`. -/
theorem mul_kneserXorCliqueNum_two_mul_add_one_le {r n k : ℕ} (hk : 1 ≤ k) :
    k * kneserXorCliqueNum (2 * r + 1) n k ≤ 2 ^ r * r.factorial * n ^ (r + 1) :=
  (parity_bounds_aux r n k hk).2

/-- Stronger odd-exponent upper bound in division form: for `1 ≤ k` and any `r, n : ℕ`,
`f_{2r + 1}(n, k) ≤ 2 ^ r * r! * n ^ (r + 1) / k`. -/
theorem kneserXorCliqueNum_two_mul_add_one_le {r n k : ℕ} (hk : 1 ≤ k) :
    kneserXorCliqueNum (2 * r + 1) n k ≤ 2 ^ r * r.factorial * n ^ (r + 1) / k := by
  rw [Nat.le_div_iff_mul_le hk, mul_comm]
  exact mul_kneserXorCliqueNum_two_mul_add_one_le hk

/-- General inductive upper bound on `f_ℓ(n, k)` for all `ℓ, n : ℕ` and `1 ≤ k`:
`f_ℓ(n, k) ≤ 2 ^ (ℓ / 2) * (ℓ / 2)! * n ^ ((ℓ + 1) / 2)`. -/
theorem kneserXorCliqueNum_le_general {ℓ n k : ℕ} (hk : 1 ≤ k) :
    kneserXorCliqueNum ℓ n k ≤ 2 ^ (ℓ / 2) * (ℓ / 2).factorial * n ^ ((ℓ + 1) / 2) := by
  rcases Nat.even_or_odd' ℓ with ⟨r, rfl | rfl⟩
  · rw [show 2 * r / 2 = r by omega, show (2 * r + 1) / 2 = r by omega]
    exact kneserXorCliqueNum_two_mul_le hk
  · rw [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]
    calc
      kneserXorCliqueNum (2 * r + 1) n k
        = 1 * kneserXorCliqueNum (2 * r + 1) n k := (one_mul _).symm
      _ ≤ k * kneserXorCliqueNum (2 * r + 1) n k := Nat.mul_le_mul_right _ hk
      _ ≤ 2 ^ r * r.factorial * n ^ (r + 1) := mul_kneserXorCliqueNum_two_mul_add_one_le hk

/-- Sharpness witness showing the necessity of `1 ≤ k` in `kneserXorCliqueNum_le_general`: at
`ℓ = 1, n = 0, k = 0`, `f_1(0, 0) = 1` whereas `2 ^ (1 / 2) * (1 / 2)! * 0 ^ ((1 + 1) / 2) = 0`. -/
theorem kneserXorCliqueNum_le_general_sharp_zero :
    kneserXorCliqueNum 1 0 0 = 1 ∧ 2 ^ (1 / 2) * (1 / 2).factorial * 0 ^ ((1 + 1) / 2) = 0 :=
  ⟨kneserXorCliqueNum_zero_right 1 0, by decide⟩

/-! ### 2. Hamming-Matrix Partition Construction and Lower Bound -/

section HammingConstruction

private abbrev NonzeroBitVec (t : ℕ) := {v : Fin t → Bool // v ≠ fun _ ↦ false}

private lemma card_nonzeroBitVec (t : ℕ) : Fintype.card (NonzeroBitVec t) = 2 ^ t - 1 := by
  have heq : (Finset.univ : Finset (NonzeroBitVec t)).map (Function.Embedding.subtype _) =
      (Finset.univ : Finset (Fin t → Bool)).erase (fun _ ↦ false) := by
    ext w; simp [and_comm]
  have hcard := congrArg Finset.card heq
  simp only [card_map, card_univ, card_erase_of_mem (mem_univ _), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] at hcard
  exact hcard

private def hammingSupp {t : ℕ} (v : NonzeroBitVec t) : Finset (Fin t) :=
  Finset.univ.filter fun β ↦ v.1 β = true

private lemma hammingSupp_nonempty {t : ℕ} (v : NonzeroBitVec t) : (hammingSupp v).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  apply v.2
  funext β
  have hnot : β ∉ hammingSupp v := by simp [hempty]
  simpa [hammingSupp] using hnot

private lemma card_hammingSupp_le {t : ℕ} (v : NonzeroBitVec t) : (hammingSupp v).card ≤ t := by
  simpa using card_le_univ (hammingSupp v)

private def hammingWeight {t : ℕ} (k : ℕ) (v : NonzeroBitVec t) (β : Fin t) : ℕ :=
  if v.1 β = true then
    if β = (hammingSupp v).min' (hammingSupp_nonempty v) then
      k - ((hammingSupp v).card - 1)
    else 1
  else 0

private lemma hammingWeight_pos_iff {t k : ℕ} (htk : t ≤ k) (v : NonzeroBitVec t) (β : Fin t) :
    0 < hammingWeight k v β ↔ v.1 β = true := by
  unfold hammingWeight
  by_cases hv : v.1 β = true
  · simp only [hv, ↓reduceIte, iff_true]
    split_ifs
    · have hpos : 1 ≤ (hammingSupp v).card := (hammingSupp_nonempty v).card_pos
      have hle : (hammingSupp v).card ≤ t := card_hammingSupp_le v
      omega
    · exact Nat.zero_lt_one
  · simp [hv]

private lemma sum_hammingWeight {t k : ℕ} (htk : t ≤ k) (v : NonzeroBitVec t) :
    ∑ β : Fin t, hammingWeight k v β = k := by
  let β₀ := (hammingSupp v).min' (hammingSupp_nonempty v)
  have hβ₀ : β₀ ∈ hammingSupp v := min'_mem (hammingSupp v) (hammingSupp_nonempty v)
  have hpos : 1 ≤ (hammingSupp v).card := (hammingSupp_nonempty v).card_pos
  have hle : (hammingSupp v).card ≤ t := card_hammingSupp_le v
  have hsum : ∑ β : Fin t, hammingWeight k v β =
      ∑ β ∈ hammingSupp v, (if β = β₀ then k - ((hammingSupp v).card - 1) else 1) := by
    rw [hammingSupp, sum_filter]; rfl
  have herase : ∑ β ∈ (hammingSupp v).erase β₀,
      (if β = β₀ then k - ((hammingSupp v).card - 1) else 1) =
        ((hammingSupp v).erase β₀).card := by
    rw [sum_congr rfl fun β hβ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hβ)]
    simp
  rw [hsum, ← add_sum_erase _ _ hβ₀]
  simp only [↓reduceIte, herase, card_erase_of_mem hβ₀]
  omega

private def unitBitVec {t : ℕ} (β : Fin t) : NonzeroBitVec t :=
  ⟨fun γ ↦ decide (γ = β), fun h ↦ by have hβ := congrFun h β; simp at hβ⟩

private abbrev HammingVertex (t m k : ℕ) :=
  Σ v : NonzeroBitVec t, Fin m × Σ β : Fin t, Fin (hammingWeight k v β)

private def hammingBase (t m k : ℕ) (v : NonzeroBitVec t) : Finset (HammingVertex t m k) :=
  Finset.univ.map ⟨Sigma.mk v, sigma_mk_injective⟩

private lemma mem_hammingBase_iff {t m k : ℕ} {v : NonzeroBitVec t} {x : HammingVertex t m k} :
    x ∈ hammingBase t m k v ↔ x.1 = v := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨_, -, rfl⟩ := mem_map.mp hx; rfl
  · cases x with
    | mk v' y => subst hx; exact mem_map.mpr ⟨y, mem_univ y, rfl⟩

private lemma pairwise_disjoint_hammingBase (t m k : ℕ) :
    Pairwise (Disjoint on hammingBase t m k) := by
  intro v₁ v₂ hv
  exact disjoint_left.mpr fun _ hx₁ hx₂ ↦ hv ((mem_hammingBase_iff.mp hx₁).symm.trans
    (mem_hammingBase_iff.mp hx₂))

private lemma card_hammingBase {t m k : ℕ} (htk : t ≤ k) (v : NonzeroBitVec t) :
    (hammingBase t m k v).card = m * k := by
  simp [hammingBase, sum_hammingWeight htk v]

private def hammingBlock {t m k : ℕ} (β : Fin t) (p : Fin m) : Finset (HammingVertex t m k) :=
  Finset.univ.filter fun x ↦ x.2.1 = p ∧ x.2.2.1 = β

private def hammingEdge {t m k : ℕ} (φ : Fin t → Fin m) : Finset (HammingVertex t m k) :=
  Finset.univ.biUnion fun β ↦ hammingBlock (k := k) β (φ β)

private lemma mem_hammingEdge_iff {t m k : ℕ} {φ : Fin t → Fin m} {x : HammingVertex t m k} :
    x ∈ hammingEdge (k := k) φ ↔ x.2.1 = φ x.2.2.1 := by
  simp only [hammingEdge, hammingBlock, mem_biUnion, mem_univ, mem_filter, true_and]
  exact ⟨fun ⟨β, hp, hβ⟩ ↦ hβ ▸ hp, fun hp ↦ ⟨x.2.2.1, hp, rfl⟩⟩

private lemma hammingEdge_injective {t m k : ℕ} (htk : t ≤ k) :
    Injective (hammingEdge (t := t) (m := m) (k := k)) := by
  intro φ σ hφσ
  funext β
  have hpos : 0 < hammingWeight k (unitBitVec β) β :=
    (hammingWeight_pos_iff htk (unitBitVec β) β).mpr (by simp [unitBitVec])
  let x : HammingVertex t m k := ⟨unitBitVec β, (φ β, ⟨β, ⟨0, hpos⟩⟩)⟩
  have hx : x ∈ hammingEdge (k := k) φ := mem_hammingEdge_iff.mpr rfl
  rw [hφσ] at hx
  exact mem_hammingEdge_iff.mp hx

private lemma card_hammingEdge_inter_base {t m k : ℕ} (htk : t ≤ k) (φ : Fin t → Fin m)
    (v : NonzeroBitVec t) :
    (hammingEdge (k := k) φ ∩ hammingBase t m k v).card = k := by
  let g : (Σ β : Fin t, Fin (hammingWeight k v β)) ↪ HammingVertex t m k :=
    ⟨fun z ↦ ⟨v, (φ z.1, z)⟩, fun z₁ z₂ h ↦
      (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2⟩
  have heq : Finset.univ.map g = hammingEdge (k := k) φ ∩ hammingBase t m k v := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_inter, mem_hammingEdge_iff, mem_hammingBase_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨hp, hv⟩
      rcases x with ⟨v', ⟨p, z⟩⟩
      dsimp only at hp hv
      subst hv; subst hp
      exact ⟨z, rfl⟩
  rw [← heq, card_map, card_univ, Fintype.card_sigma]
  simpa using sum_hammingWeight htk v

private lemma disjoint_hammingEdge_inter_iff {t m k : ℕ} (htk : t ≤ k) {φ σ : Fin t → Fin m}
    (v : NonzeroBitVec t) :
    Disjoint (hammingEdge (k := k) φ ∩ hammingBase t m k v)
        (hammingEdge (k := k) σ ∩ hammingBase t m k v) ↔
      ∀ β : Fin t, φ β = σ β → v.1 β = false := by
  refine ⟨fun hdisj β hβ ↦ ?_, fun hall ↦ disjoint_left.mpr fun x hxφ hxσ ↦ ?_⟩
  · by_contra htrue
    rw [Bool.not_eq_false] at htrue
    have hpos : 0 < hammingWeight k v β := (hammingWeight_pos_iff htk v β).mpr htrue
    let x : HammingVertex t m k := ⟨v, (φ β, ⟨β, ⟨0, hpos⟩⟩)⟩
    have hxφ : x ∈ hammingEdge (k := k) φ ∩ hammingBase t m k v :=
      mem_inter.mpr ⟨mem_hammingEdge_iff.mpr rfl, mem_hammingBase_iff.mpr rfl⟩
    have hxσ : x ∈ hammingEdge (k := k) σ ∩ hammingBase t m k v :=
      mem_inter.mpr ⟨mem_hammingEdge_iff.mpr hβ, mem_hammingBase_iff.mpr rfl⟩
    exact disjoint_left.mp hdisj hxφ hxσ
  · rcases x with ⟨v', ⟨p, ⟨β, r⟩⟩⟩
    have hpφ : p = φ β := mem_hammingEdge_iff.mp (mem_inter.mp hxφ).1
    have hpσ : p = σ β := mem_hammingEdge_iff.mp (mem_inter.mp hxσ).1
    have hv' : v' = v := mem_hammingBase_iff.mp (mem_inter.mp hxφ).2
    subst v'
    have hfalse : v.1 β = false := hall β (hpφ.symm.trans hpσ)
    have htrue : v.1 β = true := (hammingWeight_pos_iff htk v β).mp (Nat.zero_lt_of_lt r.isLt)
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

private lemma odd_card_zero_on_eq {t m : ℕ} {φ σ : Fin t → Fin m} (hne : φ ≠ σ) :
    Odd (Finset.univ.filter fun v : NonzeroBitVec t ↦
      ∀ β : Fin t, φ β = σ β → v.1 β = false).card := by
  classical
  let D := {β : Fin t // φ β ≠ σ β}
  obtain ⟨β₁, hβ₁⟩ := Function.ne_iff.mp hne
  have hd_pos : 1 ≤ Fintype.card D := Fintype.card_pos_iff.mpr ⟨⟨β₁, hβ₁⟩⟩
  let W : Finset (Fin t → Bool) :=
    Finset.univ.filter fun w ↦ ∀ β : Fin t, φ β = σ β → w β = false
  let extMap : (D → Bool) ↪ (Fin t → Bool) :=
    ⟨fun u β ↦ if h : φ β ≠ σ β then u ⟨β, h⟩ else false, fun u₁ u₂ hu ↦ by
      funext ⟨β, hβ⟩
      simpa [hβ] using congrFun hu β⟩
  have hW_eq : Finset.univ.map extMap = W := by
    ext w
    simp only [W, mem_map, mem_univ, true_and, mem_filter]
    refine ⟨?_, fun hw ↦ ⟨fun ⟨β, _⟩ ↦ w β, funext fun β ↦ ?_⟩⟩
    · rintro ⟨u, rfl⟩ β hβ
      simp [extMap, hβ]
    · by_cases hβ : φ β ≠ σ β
      · simp [extMap, hβ]
      · push Not at hβ
        simp [extMap, hβ, hw β hβ]
  have hW_card : W.card = 2 ^ Fintype.card D := by
    rw [← hW_eq, card_map, card_univ, Fintype.card_fun, Fintype.card_bool]
  let F := Finset.univ.filter fun v : NonzeroBitVec t ↦
    ∀ β : Fin t, φ β = σ β → v.1 β = false
  have hF_map : F.map (Function.Embedding.subtype _) = W.erase (fun _ ↦ false) := by
    ext w
    simp only [F, W, mem_map, mem_filter, mem_univ, true_and, mem_erase]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ ⟨v.2, hv⟩, fun ⟨hw_ne, hw_eq⟩ ↦ ⟨⟨w, hw_ne⟩, hw_eq, rfl⟩⟩
  have hF_card : F.card = 2 ^ Fintype.card D - 1 := by
    rw [← card_map (Function.Embedding.subtype _), hF_map, card_erase_of_mem (by simp [W]),
      hW_card]
  rw [hF_card]
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hd_pos
  rw [hq, pow_succ]
  have h2q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  exact ⟨2 ^ q - 1, by omega⟩

end HammingConstruction

/-- Hamming-matrix partition lower bound at Mersenne exponents `ℓ = 2 ^ t - 1`: whenever `1 ≤ t`
and `t ≤ k`, `m ^ t ≤ f_{2 ^ t - 1}(m * k, k)` for every `m : ℕ`. -/
theorem pow_le_kneserXorCliqueNum_two_pow_sub_one {t m k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    m ^ t ≤ kneserXorCliqueNum (2 ^ t - 1) (m * k) k := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _
  · let 𝒮 : Finset (Finset (HammingVertex t m k)) :=
      Finset.univ.image (hammingEdge (t := t) (m := m) (k := k))
    have h𝒮 : IsSemiIntersecting (hammingBase t m k) k 𝒮 := by
      rw [isSemiIntersecting_iff]
      refine ⟨pairwise_disjoint_hammingBase t m k, ?_, ?_⟩
      · intro S hS
        obtain ⟨φ, -, rfl⟩ := mem_image.mp hS
        exact ⟨fun x _ ↦ mem_biUnion.mpr ⟨x.1, mem_univ x.1, mem_hammingBase_iff.mpr rfl⟩,
          fun v ↦ card_hammingEdge_inter_base htk φ v⟩
      · intro S hS T hT hST
        obtain ⟨φ, -, rfl⟩ := mem_image.mp hS
        obtain ⟨σ, -, rfl⟩ := mem_image.mp hT
        have heqF : (Finset.univ.filter fun v : NonzeroBitVec t ↦
            Disjoint (hammingEdge (k := k) φ ∩ hammingBase t m k v)
              (hammingEdge (k := k) σ ∩ hammingBase t m k v)) =
            Finset.univ.filter fun v : NonzeroBitVec t ↦
              ∀ β : Fin t, φ β = σ β → v.1 β = false := by
          ext v; simp only [mem_filter, mem_univ, true_and, disjoint_hammingEdge_inter_iff htk v]
        rw [heqF]
        exact odd_card_zero_on_eq fun h ↦ hST (congrArg _ h)
    have hcard_𝒮 : 𝒮.card = m ^ t := by
      rw [card_image_of_injective _ (hammingEdge_injective htk), card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    exact hcard_𝒮 ▸ card_le_kneserXorCliqueNum_of_isSemiIntersecting h𝒮 (card_nonzeroBitVec t)
      (card_hammingBase htk)

/-- General lower bound on `f_ℓ(n, k)` via binary logarithm: whenever `Nat.log 2 (ℓ + 1) ≤ k`,
`(n / k) ^ Nat.log 2 (ℓ + 1) ≤ f_ℓ(n, k)`. -/
theorem pow_div_le_kneserXorCliqueNum {ℓ n k : ℕ} (hk : Nat.log 2 (ℓ + 1) ≤ k) :
    (n / k) ^ Nat.log 2 (ℓ + 1) ≤ kneserXorCliqueNum ℓ n k := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · set t := Nat.log 2 (ℓ + 1)
    have ht : 1 ≤ t := Nat.log_pos (by decide) (by omega)
    have hpow : 2 ^ t ≤ ℓ + 1 := Nat.pow_log_le_self 2 (by omega)
    have h2t : 2 ≤ 2 ^ t := (pow_one 2).symm ▸ Nat.pow_le_pow_right (by decide) ht
    exact (pow_le_kneserXorCliqueNum_two_pow_sub_one ht hk).trans
      ((kneserXorCliqueNum_mono_mid (Nat.div_mul_le_self n k)).trans
        (kneserXorCliqueNum_mono_left_of_pos (by omega) (by omega)))

/-- Equivalence between `Nat.log 2 (ℓ + 1)` and the floor of the base-`2` real logarithm
`⌊Real.logb 2 ((ℓ : ℝ) + 1)⌋₊`. -/
theorem nat_log_two_succ_eq_floor_logb (ℓ : ℕ) :
    Nat.log 2 (ℓ + 1) = ⌊Real.logb 2 ((ℓ : ℝ) + 1)⌋₊ := by
  simpa [Nat.cast_add, Nat.cast_one] using (Real.natFloor_logb_natCast 2 (ℓ + 1)).symm

/-! ### 3. Main General-Powers Theorem, Exact Order for `ℓ ≤ 4`, and Conjecture -/

/-- Combined general bounds on `f_ℓ(n, k)` for `1 ≤ k`: the upper bound
`f_ℓ(n, k) ≤ 2 ^ (ℓ / 2) * (ℓ / 2)! * n ^ ((ℓ + 1) / 2)` holds unconditionally, and when
`Nat.log 2 (ℓ + 1) ≤ k` the lower bound `(n / k) ^ Nat.log 2 (ℓ + 1) ≤ f_ℓ(n, k)` also holds. -/
theorem thm_generalpowers {ℓ n k : ℕ} (hk : 1 ≤ k) :
    kneserXorCliqueNum ℓ n k ≤ 2 ^ (ℓ / 2) * (ℓ / 2).factorial * n ^ ((ℓ + 1) / 2) ∧
      (Nat.log 2 (ℓ + 1) ≤ k →
        (n / k) ^ Nat.log 2 (ℓ + 1) ≤ kneserXorCliqueNum ℓ n k) :=
  ⟨kneserXorCliqueNum_le_general hk, fun hlog ↦ pow_div_le_kneserXorCliqueNum hlog⟩

/-- Asymptotic upper bound: for any `ℓ : ℕ` and `1 ≤ k`,
`f_ℓ(n, k) = O(n ^ ((ℓ + 1) / 2))` as `n → ∞`. -/
theorem isBigO_kneserXorCliqueNum {ℓ k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((ℓ + 1) / 2)) := by
  refine IsBigO.of_bound ((2 ^ (ℓ / 2) * (ℓ / 2).factorial : ℕ) : ℝ)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact_mod_cast kneserXorCliqueNum_le_general (ℓ := ℓ) (n := n) hk

/-- Asymptotic lower bound: whenever `Nat.log 2 (ℓ + 1) ≤ k`,
`n ^ Nat.log 2 (ℓ + 1) = O(f_ℓ(n, k))` as `n → ∞`. -/
theorem isBigO_pow_kneserXorCliqueNum {ℓ k : ℕ} (hk : Nat.log 2 (ℓ + 1) ≤ k) :
    (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  · set t := Nat.log 2 (ℓ + 1)
    have hk1 : 1 ≤ k := le_trans (Nat.log_pos (by decide) (by omega)) hk
    refine IsBigO.of_bound (((2 * k) ^ t : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hn_le : n ≤ (2 * k) * (n / k) := by
      calc
        n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
        _ ≤ k * (n / k) + k := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt n hk1)) _
        _ ≤ k * (n / k) + k * (n / k) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right k (Nat.div_pos hn hk1)) _
        _ = (2 * k) * (n / k) := by ring
    have hpow_le : n ^ t ≤ (2 * k) ^ t * kneserXorCliqueNum ℓ n k := by
      calc
        n ^ t ≤ ((2 * k) * (n / k)) ^ t := Nat.pow_le_pow_left hn_le t
        _ = (2 * k) ^ t * (n / k) ^ t := Nat.mul_pow (2 * k) (n / k) t
        _ ≤ (2 * k) ^ t * kneserXorCliqueNum ℓ n k :=
          Nat.mul_le_mul_left _ (pow_div_le_kneserXorCliqueNum hk)
    exact_mod_cast hpow_le

/-- Exact asymptotic order of `f_ℓ(n, k)` for `1 ≤ ℓ ≤ 4` and `Nat.log 2 (ℓ + 1) ≤ k`:
`f_ℓ(n, k) = Θ(n ^ Nat.log 2 (ℓ + 1))` as `n → ∞`. -/
theorem isTheta_kneserXorCliqueNum_of_le_four {ℓ k : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓ₄ : ℓ ≤ 4)
    (hk : Nat.log 2 (ℓ + 1) ≤ k) :
    (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1)) := by
  have hk1 : 1 ≤ k := le_trans (Nat.log_pos (by decide) (by omega)) hk
  have hexp : (ℓ + 1) / 2 = Nat.log 2 (ℓ + 1) := by interval_cases ℓ <;> decide
  refine IsBigO.antisymm ?_ (isBigO_pow_kneserXorCliqueNum hk)
  simpa [hexp] using isBigO_kneserXorCliqueNum (ℓ := ℓ) hk1

/-- Open conjecture on the exact asymptotic order of higher Kneser XOR-powers: for every fixed
`ℓ ≥ 1` and all sufficiently large `k`, `f_ℓ(n, k) = Θ(n ^ Nat.log 2 (ℓ + 1))` as `n → ∞`. -/
def HigherPowerOrderConjecture : Prop :=
  ∀ ℓ ≥ 1, ∀ᶠ k in Filter.atTop,
    (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1))

/-- Definitional unfolding of `HigherPowerOrderConjecture`. -/
theorem higherPowerOrderConjecture_def :
    HigherPowerOrderConjecture =
      (∀ ℓ ≥ 1, ∀ᶠ k in Filter.atTop,
        (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) =Θ[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1))) := by rfl

@[simp, grind =]
theorem higherPowerOrderConjecture_iff :
    HigherPowerOrderConjecture ↔
      ∀ ℓ ≥ 1, ∀ᶠ k in Filter.atTop,
        (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) =Θ[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1)) := by rfl

/-- Unconditional verification of the `HigherPowerOrderConjecture` predicate in the settled
regime `1 ≤ ℓ ≤ 4`. -/
theorem higherPowerOrder_of_le_four {ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓ₄ : ℓ ≤ 4) :
    ∀ᶠ k in Filter.atTop,
      (fun n : ℕ ↦ (kneserXorCliqueNum ℓ n k : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1)) := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.log 2 (ℓ + 1))] with k hk
  exact isTheta_kneserXorCliqueNum_of_le_four hℓ₁ hℓ₄ hk

/-- Sharpness witness for the large-`k` requirement in `HigherPowerOrderConjecture` and
`isTheta_kneserXorCliqueNum_of_le_four`: at `k = 0`, `f_ℓ(n, 0) = 1` is bounded and hence is not
`Θ(n ^ Nat.log 2 (ℓ + 1))` for any `ℓ ≥ 1`. -/
theorem not_isTheta_kneserXorCliqueNum_zero_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ ((fun n : ℕ ↦ (kneserXorCliqueNum ℓ n 0 : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ Nat.log 2 (ℓ + 1))) := by
  intro hΘ
  have ht : 1 ≤ Nat.log 2 (ℓ + 1) := Nat.log_pos (by decide) (by omega)
  obtain ⟨c, hc⟩ := hΘ.isBigO_symm.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  let M : ℕ := max (max N 1) (⌊c⌋₊ + 1)
  have hMN : N ≤ M := (le_max_left N 1).trans (le_max_left _ _)
  have hM1 : 1 ≤ M := (le_max_right N 1).trans (le_max_left _ _)
  have hbound := hN M hMN
  simp only [kneserXorCliqueNum_zero_right, Nat.cast_one, norm_one, mul_one,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg M) _)] at hbound
  have hM_le_pow : (M : ℝ) ≤ (M : ℝ) ^ Nat.log 2 (ℓ + 1) := by
    simpa using pow_le_pow_right₀ (Nat.one_le_cast.mpr hM1) ht
  have hc_lt : c < (M : ℝ) := (Nat.lt_floor_add_one c).trans_le
    (by exact_mod_cast (le_max_right (max N 1) (⌊c⌋₊ + 1)))
  linarith

/-- Concrete non-vacuity bounds at `ℓ = 3, n = 4, k = 2`: the Hamming-matrix construction yields
`4 ≤ f_3(4, 2)` while the inductive upper bound yields `f_3(4, 2) ≤ 32` (and in fact `≤ 16` via
the refined odd-exponent bound). -/
theorem kneserXorCliqueNum_three_four_two_bounds :
    4 ≤ kneserXorCliqueNum 3 4 2 ∧ kneserXorCliqueNum 3 4 2 ≤ 32 := by
  refine ⟨?_, ?_⟩
  · have hlow := pow_div_le_kneserXorCliqueNum (ℓ := 3) (n := 4) (k := 2) (by decide)
    rwa [show (4 / 2) ^ Nat.log 2 (3 + 1) = 4 by decide] at hlow
  · have hup := mul_kneserXorCliqueNum_two_mul_add_one_le (r := 1) (n := 4) (k := 2) (by decide)
    change 2 * kneserXorCliqueNum 3 4 2 ≤ _ at hup
    rw [show 2 ^ 1 * (1 : ℕ).factorial * 4 ^ (1 + 1) = 32 by decide] at hup
    omega

end Papers.arxiv_2510_01509
