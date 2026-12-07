module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.DeterministicApprox
public import Papers.arxiv_2510_19122.PerformanceBounds

public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous and Correlated Guarantees for `[ECA-SP]` (Theorem 2, Corollary 4)

Formalization of the general heterogeneous-probability and correlated-acceptance approximation
guarantees in Section 3.3.2 (and Sections EC.1.12–EC.1.13) of Liu, Liu, and Qi
(`arXiv:2510.19122v3`) for the unshifted MIECP `[ECA-SP]` (`|D| ≤ |S|`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Top-`k` demand sets (`topKDemands`, `IsTopKDemands`)**: construction and tie-breaking
  sum-invariance (`sum_eq_of_isTopKDemands`), defining `heterTopDemands` (`A^{D'}`),
  `heterLowerDemands` (`A^{\underline{D}}`), and `heterDenominator`.
- **Feasible block lower bounds (`blockRec`)**: constructive bipartite recommendation matrix
  attaining arbitrary feasible demand degrees `cap i ≤ θ` (`∑ i, cap i ≤ |S|`), yielding the
  `[SP]` lower bounds with (`heterDenominator_le_objE_of_isOptimalSP`) and without
  (`pLo_mul_sum_lower_le_objE_of_isOptimalSP`) supplier independence.
- **Theorem 2 (`theorem_heter`, `theorem_heter_of_isTopKDemands`)**: parametric gap bound for
  `[ECA-SP]` under heterogeneous probabilities `pLo ≤ p i j ≤ pHi`, arbitrary utility lower bounds
  `a i ≤ u i j`, and per-demand supplier independence (`|D| ≤ |S|`).
- **Corollary 4 (`corollary_general`, `corollary_general_of_isTopKDemands`)**: parametric gap
  bound for `[ECA-SP]` under arbitrarily correlated Bernoulli acceptances (`|D| ≤ |S|`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory unitInterval

namespace Papers.arxiv_2510_19122

/-! ### Top-`k` demand sets, tie-breaking invariance, and `A^{D'}` / `A^{\underline{D}}` -/

section TopKDemands

variable {D S : Type*}

/-- Predicate characterizing any subset `AD' : Finset D` of `min k |D|` demands with the highest
utility lower bounds `a : D → ℝ`. -/
def IsTopKDemands [Fintype D] (a : D → ℝ) (k : ℕ) (AD' : Finset D) : Prop :=
  AD'.card = min k (Fintype.card D) ∧ ∀ i₁ ∈ AD', ∀ i₂ ∉ AD', a i₂ ≤ a i₁

lemma isTopKDemands_def [Fintype D] (a : D → ℝ) (k : ℕ) (AD' : Finset D) :
    IsTopKDemands a k AD' =
      (AD'.card = min k (Fintype.card D) ∧ ∀ i₁ ∈ AD', ∀ i₂ ∉ AD', a i₂ ≤ a i₁) := rfl

@[simp]
lemma isTopKDemands_iff [Fintype D] {a : D → ℝ} {k : ℕ} {AD' : Finset D} :
    IsTopKDemands a k AD' ↔
      AD'.card = min k (Fintype.card D) ∧ ∀ i₁ ∈ AD', ∀ i₂ ∉ AD', a i₂ ≤ a i₁ := .rfl

/-- Canonical top-`k` demand subset sorted by descending `a : D → ℝ`. -/
noncomputable def topKDemands [Fintype D] (a : D → ℝ) (k : ℕ) : Finset D := by
  classical
  let eD : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  let perm := Tuple.sortDesc (fun r : Fin (Fintype.card D) ↦ a (eD r))
  exact Finset.univ.filter fun i : D ↦ (perm.symm (eD.symm i)).1 < k

/-- Canonical `topKDemands a k` satisfies `IsTopKDemands a k`. -/
theorem isTopKDemands_topKDemands [Fintype D] (a : D → ℝ) (k : ℕ) :
    IsTopKDemands a k (topKDemands a k) := by
  classical
  let eD : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  let g : Fin (Fintype.card D) → ℝ := fun r ↦ a (eD r)
  let perm := Tuple.sortDesc g
  let rk : D ≃ Fin (Fintype.card D) := eD.symm.trans perm.symm
  have hanti : Antitone (fun r ↦ a (rk.symm r)) := by
    simpa [rk, g, Function.comp_def] using Tuple.antitone_sortDesc g
  have hmem : ∀ i : D, i ∈ topKDemands a k ↔ (rk i).1 < k := fun i ↦ by
    dsimp only [topKDemands, rk, perm, g, eD]
    simp
  refine ⟨?_, fun i₁ hi₁ i₂ hi₂ ↦ ?_⟩
  · have hbij : (topKDemands a k).card = (Finset.univ.filter fun r : Fin (Fintype.card D) ↦
        r.1 < k).card := by
      refine Finset.card_bij (fun i _ ↦ rk i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ rk.injective h)
        (fun r hr ↦ ⟨rk.symm r, (hmem _).mpr (by simpa using (Finset.mem_filter.mp hr).2),
          by simp⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem i).mp hi⟩
    have hfin_card : (Finset.univ.filter fun r : Fin (Fintype.card D) ↦ r.1 < k).card =
        min k (Fintype.card D) := by
      have heq : (Finset.univ.filter fun r : Fin (Fintype.card D) ↦ r.1 < k).card =
          Fintype.card (Fin (min k (Fintype.card D))) :=
        Finset.card_bij (fun r hr ↦ ⟨r.1, lt_min (Finset.mem_filter.mp hr).2 r.isLt⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩,
            rfl⟩)
      simpa using heq
    rw [hbij, hfin_card]
  · have h1 : (rk i₁).1 < k := (hmem i₁).mp hi₁
    have h2 : ¬(rk i₂).1 < k := fun h ↦ hi₂ ((hmem i₂).mpr h)
    have hle : rk i₁ ≤ rk i₂ := Fin.mk_le_mk.mpr (h1.le.trans (not_lt.mp h2))
    simpa [rk] using hanti hle

/-- Sum over `AD'` is invariant under arbitrary tie-breaking among top-`k` demand sets. -/
theorem sum_eq_of_isTopKDemands [Fintype D] {a : D → ℝ} {k : ℕ} {AD₁ AD₂ : Finset D}
    (h1 : IsTopKDemands a k AD₁) (h2 : IsTopKDemands a k AD₂) :
    ∑ i ∈ AD₁, a i = ∑ i ∈ AD₂, a i := by
  classical
  have haux : ∀ n : ℕ, ∀ s : Finset D, IsTopKDemands a k s → (s \ AD₂).card ≤ n →
      ∑ i ∈ s, a i = ∑ i ∈ AD₂, a i := by
    intro n
    induction n with
    | zero =>
      intro s hs hle
      have hemp1 : s \ AD₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      have hsub : s ⊆ AD₂ := Finset.sdiff_eq_empty_iff_subset.mp hemp1
      have heq : s = AD₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hs.1, h2.1])
      rw [heq]
    | succ m ih =>
      intro s hs hle
      by_cases hemp : s \ AD₂ = ∅
      · exact ih s hs (by simp [hemp])
      · obtain ⟨i₁, hi₁_diff⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hi₁_s : i₁ ∈ s := (Finset.mem_sdiff.mp hi₁_diff).1
        have hi₁_not : i₁ ∉ AD₂ := (Finset.mem_sdiff.mp hi₁_diff).2
        have hdiff2_ne : (AD₂ \ s).Nonempty := by
          by_contra hemp2
          have hsub2 : AD₂ ⊆ s := Finset.sdiff_eq_empty_iff_subset.mp
            (Finset.not_nonempty_iff_eq_empty.mp hemp2)
          have heq : AD₂ = s := Finset.eq_of_subset_of_card_le hsub2 (by rw [hs.1, h2.1])
          exact hi₁_not (heq ▸ hi₁_s)
        obtain ⟨i₂, hi₂_diff⟩ := hdiff2_ne
        have hi₂_2 : i₂ ∈ AD₂ := (Finset.mem_sdiff.mp hi₂_diff).1
        have hi₂_not : i₂ ∉ s := (Finset.mem_sdiff.mp hi₂_diff).2
        have ha_eq : a i₁ = a i₂ :=
          le_antisymm (h2.2 i₂ hi₂_2 i₁ hi₁_not) (hs.2 i₁ hi₁_s i₂ hi₂_not)
        let s' : Finset D := insert i₂ (s.erase i₁)
        have hne12 : i₂ ≠ i₁ := fun h ↦ hi₂_not (h ▸ hi₁_s)
        have hi₂_not_er : i₂ ∉ s.erase i₁ := fun h ↦ hi₂_not (Finset.erase_subset i₁ s h)
        have hs'_card : s'.card = min k (Fintype.card D) := by
          rw [Finset.card_insert_of_notMem hi₂_not_er, Finset.card_erase_add_one hi₁_s, hs.1]
        have hs'_top : IsTopKDemands a k s' := by
          refine ⟨hs'_card, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
          have hj₂_cases : j₂ = i₁ ∨ j₂ ∉ s := by
            by_cases hj₂1 : j₂ = i₁
            · exact Or.inl hj₂1
            · refine Or.inr fun hj₂s ↦ hj₂ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨hj₂1, hj₂s⟩))
          rcases Finset.mem_insert.mp hj₁ with rfl | hj₁_er
          · rcases hj₂_cases with rfl | hj₂_not_s
            · exact ha_eq.le
            · exact ha_eq ▸ hs.2 i₁ hi₁_s j₂ hj₂_not_s
          · have hj₁_s : j₁ ∈ s := Finset.erase_subset i₁ s hj₁_er
            rcases hj₂_cases with hj₂_eq | hj₂_not_s
            · rw [hj₂_eq, ha_eq]
              exact hs.2 j₁ hj₁_s i₂ hi₂_not
            · exact hs.2 j₁ hj₁_s j₂ hj₂_not_s
        have hsum_eq : ∑ i ∈ s', a i = ∑ i ∈ s, a i := by
          rw [Finset.sum_insert hi₂_not_er, ha_eq.symm, Finset.add_sum_erase s a hi₁_s]
        have hs'_diff : s' \ AD₂ = (s \ AD₂).erase i₁ := by
          ext j
          simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hj1, hjs⟩, hj2⟩
            · exact False.elim (hj2 hi₂_2)
            · exact ⟨hj1, hjs, hj2⟩
          · rintro ⟨hj1, hjs, hj2⟩
            exact ⟨Or.inr ⟨hj1, hjs⟩, hj2⟩
        have hs'_le : (s' \ AD₂).card ≤ m := by
          rw [hs'_diff]
          have hc := Finset.card_erase_add_one hi₁_diff
          omega
        rw [← hsum_eq]
        exact ih s' hs'_top hs'_le
  exact haux (AD₁ \ AD₂).card AD₁ h1 le_rfl

/-- Predicate characterizing any valid choice of `A^{D'}` in Theorem 2: empty when `γ ≥ θ`,
and any top-`(|S| - ⌊γ⌋ |D|)^+` subset when `γ < θ`. -/
def IsHeterTopDemands (S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (a : D → ℝ)
    (AD' : Finset D) : Prop :=
  if supplyDemandRatio D S < (θ : ℝ) then
    IsTopKDemands a (Fintype.card S - Nat.floor (supplyDemandRatio D S) * Fintype.card D) AD'
  else AD' = ∅

lemma isHeterTopDemands_def (S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (a : D → ℝ)
    (AD' : Finset D) :
    IsHeterTopDemands S θ a AD' =
      (if supplyDemandRatio D S < (θ : ℝ) then
        IsTopKDemands a (Fintype.card S - Nat.floor (supplyDemandRatio D S) * Fintype.card D) AD'
      else AD' = ∅) := rfl

/-- Canonical subset `A^{D'}` of demands receiving `⌊γ⌋ + 1` recommendations when `γ < θ`
(empty when `γ ≥ θ`). -/
noncomputable def heterTopDemands (S : Type*) [Fintype D] [Fintype S] (θ : ℕ)
    (a : D → ℝ) : Finset D :=
  if supplyDemandRatio D S < (θ : ℝ) then
    topKDemands a (Fintype.card S - Nat.floor (supplyDemandRatio D S) * Fintype.card D)
  else ∅

lemma heterTopDemands_def (S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (a : D → ℝ) :
    heterTopDemands S θ a =
      if supplyDemandRatio D S < (θ : ℝ) then
        topKDemands a (Fintype.card S - Nat.floor (supplyDemandRatio D S) * Fintype.card D)
      else ∅ := rfl

theorem isHeterTopDemands_heterTopDemands (S : Type*) [Fintype D] [Fintype S] (θ : ℕ)
    (a : D → ℝ) :
    IsHeterTopDemands S θ a (heterTopDemands S θ a) := by
  rw [isHeterTopDemands_def, heterTopDemands_def]
  split_ifs with h
  · exact isTopKDemands_topKDemands a _
  · rfl

/-- Subset `A^{\underline{D}}` in Corollary 4: `A^{D'}` when `⌊γ⌋ = 0`, otherwise `A^D`. -/
noncomputable def heterLowerDemands (S : Type*) [Fintype D] [Fintype S] (θ : ℕ)
    (a : D → ℝ) : Finset D :=
  if Nat.floor (supplyDemandRatio D S) = 0 then heterTopDemands S θ a else Finset.univ

lemma heterLowerDemands_def (S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (a : D → ℝ) :
    heterLowerDemands S θ a =
      if Nat.floor (supplyDemandRatio D S) = 0 then heterTopDemands S θ a else Finset.univ := rfl

/-- Denominator lower bound expression from Theorem 2 (Section 3.3.2). -/
noncomputable def heterDenominator (S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (pLo : ℝ)
    (a : D → ℝ) (AD' : Finset D) : ℝ := by
  classical
  exact ∑ i ∈ AD', (1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1)) * a i +
    ∑ i ∈ Finset.univ \ AD', (1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ) * a i

lemma heterDenominator_def (S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (pLo : ℝ) (a : D → ℝ)
    (AD' : Finset D) :
    heterDenominator S θ pLo a AD' =
      ∑ i ∈ AD', (1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1)) * a i +
        ∑ i ∈ @SDiff.sdiff (Finset D) (@Finset.instSDiff D (Classical.decEq D))
            Finset.univ AD',
          (1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ) * a i := rfl

lemma heterDenominator_eq_sum (S : Type*) [Fintype D] [Fintype S] [DecidableEq D] (θ : ℕ)
    (pLo : ℝ) (a : D → ℝ) (AD' : Finset D) :
    heterDenominator S θ pLo a AD' =
      ∑ i ∈ AD', (1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1)) * a i +
        ∑ i ∈ Finset.univ \ AD',
          (1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ) * a i := by
  rw [heterDenominator_def]
  congr 2
  ext i
  simp

theorem heterDenominator_eq_of_isHeterTopDemands (S : Type*) [Fintype D] [Fintype S] {θ : ℕ}
    {pLo : ℝ} {a : D → ℝ} {AD₁ AD₂ : Finset D}
    (h1 : IsHeterTopDemands S θ a AD₁) (h2 : IsHeterTopDemands S θ a AD₂) :
    heterDenominator S θ pLo a AD₁ = heterDenominator S θ pLo a AD₂ := by
  classical
  have hsum_AD : ∑ i ∈ AD₁, a i = ∑ i ∈ AD₂, a i := by
    rw [isHeterTopDemands_def] at h1 h2
    split_ifs at h1 h2 with h
    · exact sum_eq_of_isTopKDemands h1 h2
    · rw [h1, h2]
  have hsum_comp : ∑ i ∈ Finset.univ \ AD₁, a i = ∑ i ∈ Finset.univ \ AD₂, a i := by
    have hs1 : ∑ i ∈ Finset.univ \ AD₁, a i + ∑ i ∈ AD₁, a i = ∑ i : D, a i :=
      Finset.sum_sdiff (Finset.subset_univ AD₁)
    have hs2 : ∑ i ∈ Finset.univ \ AD₂, a i + ∑ i ∈ AD₂, a i = ∑ i : D, a i :=
      Finset.sum_sdiff (Finset.subset_univ AD₂)
    linarith
  rw [heterDenominator_eq_sum, heterDenominator_eq_sum]
  simp_rw [← Finset.mul_sum]
  rw [hsum_AD, hsum_comp]

lemma floor_supplyDemandRatio_eq_div (D S : Type*) [Fintype D] [Fintype S]
    (hD : 0 < Fintype.card D) :
    Nat.floor (supplyDemandRatio D S) = Fintype.card S / Fintype.card D := by
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast hD
  rw [supplyDemandRatio_def, Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hD_pos.le)]
  constructor
  · rw [le_div_iff₀ hD_pos]
    exact_mod_cast Nat.div_mul_le_self (Fintype.card S) (Fintype.card D)
  · rw [div_lt_iff₀ hD_pos]
    have hdiv := Nat.div_add_mod (Fintype.card S) (Fintype.card D)
    have hmod := Nat.mod_lt (Fintype.card S) hD
    have hlt : Fintype.card S < (Fintype.card S / Fintype.card D + 1) * Fintype.card D := by
      nlinarith
    exact_mod_cast hlt

theorem heterDenominator_pos (S : Type*) [Fintype D] [Fintype S] (hS : 0 < Fintype.card S)
    {θ : ℕ} (hθ : 1 ≤ θ) {pLo : ℝ} (hpLo : 0 < pLo) (hpLo1 : pLo ≤ 1)
    {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    {AD' : Finset D} (hAD' : IsHeterTopDemands S θ a AD') :
    0 < heterDenominator S θ pLo a AD' := by
  classical
  obtain ⟨i₀, hi₀⟩ := ha_pos
  have hD_pos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hfl := floor_supplyDemandRatio_eq_div D S hD_pos
  have hpow1_pos : 0 < 1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1) :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hpLo1) (sub_lt_self 1 hpLo) (Nat.succ_ne_zero _))
  rcases eq_or_lt_of_le (Nat.zero_le (Nat.floor (supplyDemandRatio D S))) with hfl0 | hfl_pos
  · have hfl0' : Nat.floor (supplyDemandRatio D S) = 0 := hfl0.symm
    have hS_lt : Fintype.card S < Fintype.card D := by
      rw [hfl] at hfl0'
      exact (Nat.div_eq_zero_iff.mp hfl0').resolve_left hD_pos.ne'
    have hγ_lt : supplyDemandRatio D S < (θ : ℝ) := by
      have h1 : supplyDemandRatio D S < 1 := by
        rw [supplyDemandRatio_def, div_lt_one (by exact_mod_cast hD_pos)]
        exact_mod_cast hS_lt
      exact h1.trans_le (by exact_mod_cast hθ)
    simp only [isHeterTopDemands_def, hγ_lt, ↓reduceIte, hfl0', zero_mul, Nat.sub_zero] at hAD'
    have hcard_pos : 0 < AD'.card := by
      rw [hAD'.1]
      exact lt_min hS hD_pos
    obtain ⟨j_ex, hj_ex⟩ := Finset.card_pos.mp hcard_pos
    have hex_pos : ∃ i ∈ AD', 0 < a i := by
      by_cases hi₀_in : i₀ ∈ AD'
      · exact ⟨i₀, hi₀_in, hi₀⟩
      · exact ⟨j_ex, hj_ex, hi₀.trans_le (hAD'.2 j_ex hj_ex i₀ hi₀_in)⟩
    obtain ⟨i₁, hi₁, hai₁⟩ := hex_pos
    have hsum1 : 0 < ∑ i ∈ AD', (1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1)) * a i :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg hpow1_pos.le (ha_nn i))
        ⟨i₁, hi₁, mul_pos hpow1_pos hai₁⟩
    have hsum2 : 0 ≤ ∑ i ∈ Finset.univ \ AD',
        (1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ) * a i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
        (pow_le_one₀ (sub_nonneg.mpr hpLo1) (sub_le_self 1 hpLo.le))) (ha_nn i)
    rw [heterDenominator_eq_sum]
    linarith
  · have hmin_pos : 0 < min (Nat.floor (supplyDemandRatio D S)) θ := lt_min hfl_pos hθ
    have hpow2_pos : 0 < 1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hpLo1) (sub_lt_self 1 hpLo) hmin_pos.ne')
    have hsum1 : 0 ≤ ∑ i ∈ AD', (1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1)) * a i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg hpow1_pos.le (ha_nn i)
    have hsum2 : 0 ≤ ∑ i ∈ Finset.univ \ AD',
        (1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ) * a i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg hpow2_pos.le (ha_nn i)
    rw [heterDenominator_eq_sum]
    by_cases hi₀_in : i₀ ∈ AD'
    · have hpos1 : 0 < ∑ i ∈ AD',
          (1 - (1 - pLo) ^ (Nat.floor (supplyDemandRatio D S) + 1)) * a i :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg hpow1_pos.le (ha_nn i))
          ⟨i₀, hi₀_in, mul_pos hpow1_pos hi₀⟩
      linarith
    · have hpos2 : 0 < ∑ i ∈ Finset.univ \ AD',
          (1 - (1 - pLo) ^ min (Nat.floor (supplyDemandRatio D S)) θ) * a i :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg hpow2_pos.le (ha_nn i))
          ⟨i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_in⟩, mul_pos hpow2_pos hi₀⟩
      linarith

end TopKDemands

/-! ### Feasible degree-specified block matrices and `[SP]` lower bounds -/

section BlockLowerBound

variable {D S Ω : Type*}

/-- Prefix sum of demand recommendation capacities preceding `i` under ordering `eD`. -/
noncomputable def blockPref [Fintype D] (eD : D ≃ Fin (Fintype.card D))
    (cap : D → ℕ) (i : D) : ℕ :=
  ∑ i' ∈ Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i).1), cap i'

lemma blockPref_def [Fintype D] (eD : D ≃ Fin (Fintype.card D)) (cap : D → ℕ) (i : D) :
    blockPref eD cap i =
      ∑ i' ∈ Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i).1), cap i' := rfl

/-- Constructive bipartite feasible matrix assigning exactly `cap i` disjoint suppliers to each
demand `i`, whenever `∀ i, cap i ≤ θ` and `∑ i, cap i ≤ |S|`. -/
noncomputable def blockRec (S : Type*) [Fintype D] [Fintype S] (cap : D → ℕ) : D → S → ℝ := by
  classical
  exact fun i j ↦
    if blockPref (Fintype.equivFin D) cap i ≤ (Fintype.equivFin S j).1 ∧
        (Fintype.equivFin S j).1 < blockPref (Fintype.equivFin D) cap i + cap i
    then 1 else 0

private lemma blockPref_lt_sum [Fintype D] (eD : D ≃ Fin (Fintype.card D)) (cap : D → ℕ) (i : D) :
    blockPref eD cap i + cap i ≤ ∑ i' : D, cap i' := by
  classical
  let s := insert i (Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i).1))
  have hi_not : i ∉ Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i).1) := by simp
  have hsum : cap i + blockPref eD cap i = ∑ i' ∈ s, cap i' := by
    rw [Finset.sum_insert hi_not]
    rfl
  linarith [Finset.sum_le_sum_of_subset (f := cap) (Finset.subset_univ s)]

private lemma blockPref_disjoint [Fintype D] (eD : D ≃ Fin (Fintype.card D)) (cap : D → ℕ)
    {i₁ i₂ : D} (hlt : (eD i₁).1 < (eD i₂).1) :
    blockPref eD cap i₁ + cap i₁ ≤ blockPref eD cap i₂ := by
  classical
  let s₁ := insert i₁ (Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i₁).1))
  let s₂ := Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i₂).1)
  have hi₁_not : i₁ ∉ Finset.univ.filter (fun i' : D ↦ (eD i').1 < (eD i₁).1) := by simp
  have hsub : s₁ ⊆ s₂ := by
    intro i' hi'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hi' with rfl | hmem
    · exact hlt
    · exact lt_trans (Finset.mem_filter.mp hmem).2 hlt
  have hsum1 : cap i₁ + blockPref eD cap i₁ = ∑ i' ∈ s₁, cap i' := by
    rw [Finset.sum_insert hi₁_not]; rfl
  have hle := Finset.sum_le_sum_of_subset (f := cap) hsub
  change ∑ i' ∈ s₁, cap i' ≤ blockPref eD cap i₂ at hle
  omega

theorem card_activeSupSet_blockRec (S : Type*) [Fintype D] [Fintype S] {cap : D → ℕ}
    (hsum : ∑ i : D, cap i ≤ Fintype.card S) (i : D) :
    (activeSupSet (blockRec S cap) i).card = cap i := by
  classical
  have hlt_S : ∀ r : Fin (cap i),
      blockPref (Fintype.equivFin D) cap i + r.1 < Fintype.card S := fun r ↦ by
    have h1 : blockPref (Fintype.equivFin D) cap i + r.1 <
        blockPref (Fintype.equivFin D) cap i + cap i := Nat.add_lt_add_left r.isLt _
    exact h1.trans_le ((blockPref_lt_sum (Fintype.equivFin D) cap i).trans hsum)
  have hbij : (activeSupSet (blockRec S cap) i).card = Fintype.card (Fin (cap i)) :=
    Finset.card_bij
      (fun j hj ↦ ⟨(Fintype.equivFin S j).1 - blockPref (Fintype.equivFin D) cap i, by
        have hxj : blockRec S cap i j = 1 := mem_activeSupSet_iff.mp hj
        dsimp only [blockRec] at hxj
        split_ifs at hxj with h
        · omega
        · norm_num at hxj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have hx1 : blockRec S cap i j₁ = 1 := mem_activeSupSet_iff.mp hj₁
        have hx2 : blockRec S cap i j₂ = 1 := mem_activeSupSet_iff.mp hj₂
        dsimp only [blockRec] at hx1 hx2
        split_ifs at hx1 with h1 <;> [skip; norm_num at hx1]
        split_ifs at hx2 with h2 <;> [skip; norm_num at hx2]
        exact (Fintype.equivFin S).injective (Fin.ext (by have := Fin.mk.inj h; omega)))
      (fun r _ ↦ ⟨(Fintype.equivFin S).symm ⟨blockPref (Fintype.equivFin D) cap i + r.1, hlt_S r⟩,
        mem_activeSupSet_iff.mpr (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by
          simp only [Equiv.apply_symm_apply]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩))),
        by ext; simp⟩)
  simpa using hbij

theorem isFeasibleRec_blockRec (S : Type*) [Fintype D] [Fintype S] {θ : ℕ} {cap : D → ℕ}
    (hcap : ∀ i : D, cap i ≤ θ) (hsum : ∑ i : D, cap i ≤ Fintype.card S) :
    IsFeasibleRec θ (blockRec S cap) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [blockRec]; split_ifs <;> simp
  · have hsum_row : ∑ j : S, blockRec S cap i j =
        ((activeSupSet (blockRec S cap) i).card : ℝ) := by
      have heq : ∑ j : S, blockRec S cap i j =
          ∑ j : S, if blockRec S cap i j = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [blockRec]
          split_ifs <;> simp_all
      rw [heq, Finset.sum_boole]
      congr 1
    rw [hsum_row, card_activeSupSet_blockRec S hsum i]
    exact_mod_cast hcap i
  · by_cases hex : ∃ i₀ : D,
        blockPref (Fintype.equivFin D) cap i₀ ≤ (Fintype.equivFin S j).1 ∧
          (Fintype.equivFin S j).1 < blockPref (Fintype.equivFin D) cap i₀ + cap i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ False.elim (h hi₀))
      · intro i _ hne
        refine ite_eq_right_iff.mpr fun hi ↦ False.elim
          (hne ((Fintype.equivFin D).injective (Fin.ext ?_)))
        by_contra hne_val
        rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
        · have hdisj := blockPref_disjoint (Fintype.equivFin D) cap hlt
          omega
        · have hdisj := blockPref_disjoint (Fintype.equivFin D) cap hgt
          omega
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    · push Not at hex
      have h0 : ∀ i : D, blockRec S cap i j = 0 := fun i ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr (hex i h.1))
      simp [h0]

theorem valE_lower_bound_indep [Fintype S] [MeasurableSpace Ω] {u : D → S → ℝ}
    {i : D} {a_i pLo : ℝ} (ha : 0 ≤ a_i) (hu : ∀ j, a_i ≤ u i j) {p : D → S → unitInterval}
    (hp : ∀ j, pLo ≤ (p i j : ℝ)) (hp1 : pLo ≤ 1)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ) (x : D → S → ℝ) :
    (1 - (1 - pLo) ^ (activeSupSet x i).card) * a_i ≤ valE u ξ μ x i := by
  classical
  let T := activeSupSet x i
  have hae : ∀ᵐ ω ∂μ, subsetMaxUtil (fun _ _ ↦ a_i) ξ T i ω ≤ demandMaxUtil u ξ x i ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff T.countable_toSet).mpr fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw j)
    filter_upwards [hall] with ω hω
    rw [subsetMaxUtil_le_iff]
    refine ⟨subsetMaxUtil_nonneg _ _ _ _ _, fun j hj ↦ ?_⟩
    have hle : a_i * ξ i j ω ≤ u i j * ξ i j ω := by
      rcases hω j hj with h0 | h1
      · simp [h0]
      · simp only [h1, mul_one]; exact hu j
    exact hle.trans (le_subsetMaxUtil_of_mem u ξ hj i ω)
  have hint := integral_mono_ae (integrable_subsetMaxUtil hLaw T)
    (integrable_subsetMaxUtil hLaw T) hae
  rw [← subsetValE_def, subsetValE_const_eq ha hLaw hIndep T, ← subsetValE_def,
    ← valE_eq_subsetValE] at hint
  have hprod : ∏ j ∈ T, (1 - (p i j : ℝ)) ≤ (1 - pLo) ^ T.card := by
    induction T using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
      exact mul_le_mul (sub_le_sub_left (hp j) 1) ih
        (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (p i k).2.2) (sub_nonneg.mpr hp1)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hprod 1) ha).trans hint

/-- Step 4 lower bound on `Obj^E(x_star)` under per-demand supplier independence (`Theorem 2`). -/
theorem heterDenominator_le_objE_of_isOptimalSP [Fintype D] [Fintype S] [Nonempty D]
    [MeasurableSpace Ω] {θ : ℕ} {u : D → S → ℝ} {a : D → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval} {pLo : ℝ}
    (hp1 : pLo ≤ 1) (hp : ∀ i j, pLo ≤ (p i j : ℝ))
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {AD' : Finset D} (hAD' : IsHeterTopDemands S θ a AD')
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star) :
    heterDenominator S θ pLo a AD' ≤ objE u ξ μ x_star := by
  classical
  let qf : ℕ := Nat.floor (supplyDemandRatio D S)
  have hfl : qf = Fintype.card S / Fintype.card D :=
    floor_supplyDemandRatio_eq_div D S Fintype.card_pos
  let cap : D → ℕ := fun i ↦ if i ∈ AD' then qf + 1 else min qf θ
  have hcap_le : ∀ i : D, cap i ≤ θ := fun i ↦ by
    dsimp only [cap]
    split_ifs with hi
    · have hlt : supplyDemandRatio D S < (θ : ℝ) := by
        by_contra hge
        have hemp : AD' = ∅ := by simpa [isHeterTopDemands_def, hge] using hAD'
        rw [hemp] at hi
        exact Finset.notMem_empty i hi
      have hqf_lt : (qf : ℝ) < (θ : ℝ) :=
        (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_lt hlt
      exact_mod_cast (by exact_mod_cast hqf_lt : qf < θ)
    · exact min_le_right _ _
  have hsum_cap : ∑ i : D, cap i ≤ Fintype.card S := by
    by_cases hlt : supplyDemandRatio D S < (θ : ℝ)
    · have hqf_lt : (qf : ℝ) < (θ : ℝ) :=
        (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_lt hlt
      have hqf_lt_nat : qf < θ := by exact_mod_cast hqf_lt
      have hmin : min qf θ = qf := min_eq_left hqf_lt_nat.le
      have hAD_card : AD'.card = Fintype.card S - qf * Fintype.card D := by
        have htop : IsTopKDemands a (Fintype.card S - qf * Fintype.card D) AD' := by
          simpa [isHeterTopDemands_def, hlt, qf] using hAD'
        have hmod : Fintype.card S - qf * Fintype.card D ≤ Fintype.card D := by
          have hdiv : (Fintype.card S / Fintype.card D) * Fintype.card D +
              Fintype.card S % Fintype.card D = Fintype.card S := by
            rw [Nat.mul_comm]
            exact Nat.div_add_mod (Fintype.card S) (Fintype.card D)
          have hmod_lt := Nat.mod_lt (Fintype.card S) (Fintype.card_pos : 0 < Fintype.card D)
          rw [hfl]
          omega
        exact htop.1.trans (min_eq_left hmod)
      have hsplit : ∑ i : D, cap i =
          ∑ i ∈ AD', (qf + 1) + ∑ _i ∈ Finset.univ \ AD', qf := by
        rw [← Finset.sum_sdiff (Finset.subset_univ AD'), add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [cap, hi]
        · exact Finset.sum_congr rfl fun i hi ↦ by
            simp [cap, (Finset.mem_sdiff.mp hi).2, hmin]
      have hdiff_card : (Finset.univ \ AD').card + AD'.card = Fintype.card D := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ AD')
      rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hmul_le : qf * Fintype.card D ≤ Fintype.card S := by
        rw [hfl]
        exact Nat.div_mul_le_self _ _
      zify [hmul_le] at hAD_card
      zify at hdiff_card
      zify
      have hsum_id : (AD'.card : ℤ) * ((qf : ℤ) + 1) + ((Finset.univ \ AD').card : ℤ) * (qf : ℤ) =
          ((Finset.univ \ AD').card + AD'.card : ℤ) * (qf : ℤ) + (AD'.card : ℤ) := by ring
      rw [hsum_id, hdiff_card, hAD_card]
      linarith
    · have hemp : AD' = ∅ := by simpa [isHeterTopDemands_def, hlt] using hAD'
      have hge_qf : θ ≤ qf := by
        have h : (θ : ℝ) ≤ supplyDemandRatio D S := not_lt.mp hlt
        exact Nat.le_floor h
      have hmin : min qf θ = θ := min_eq_right hge_qf
      have hterm : ∀ i : D, cap i = θ := fun i ↦ by
        simp [cap, hemp, hmin]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hmul_le : Fintype.card D * θ ≤ Fintype.card S := by
        have h : (θ : ℝ) ≤ (Fintype.card S : ℝ) / (Fintype.card D : ℝ) := by
          simpa [supplyDemandRatio_def] using not_lt.mp hlt
        rw [le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card D))] at h
        rw [Nat.mul_comm]
        exact_mod_cast h
      exact hmul_le
  let x_blk := blockRec S cap
  have hx_blk : IsFeasibleRec θ x_blk := isFeasibleRec_blockRec S hcap_le hsum_cap
  have hblk_lb : heterDenominator S θ pLo a AD' ≤ objE u ξ μ x_blk := by
    rw [heterDenominator_eq_sum, objE_def]
    conv_rhs => rw [← Finset.sum_sdiff (Finset.subset_univ AD'), add_comm]
    refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) (Finset.sum_le_sum fun i hi ↦ ?_)
    · have hact := card_activeSupSet_blockRec S hsum_cap i
      have hcap_i : cap i = qf + 1 := by simp [cap, hi]
      rw [← hcap_i, ← hact]
      exact valE_lower_bound_indep (ha i) (hu i) (hp i) hp1 (hLaw i) (hIndep i) x_blk
    · have hact := card_activeSupSet_blockRec S hsum_cap i
      have hcap_i : cap i = min qf θ := by simp [cap, (Finset.mem_sdiff.mp hi).2]
      rw [← hcap_i, ← hact]
      exact valE_lower_bound_indep (ha i) (hu i) (hp i) hp1 (hLaw i) (hIndep i) x_blk
  exact hblk_lb.trans (hx_star.2 x_blk hx_blk)

/-- Correlated Step 4 lower bound on `Obj^E(x_star)` (`Corollary 4`, no independence). -/
theorem pLo_mul_sum_lower_le_objE_of_isOptimalSP [Fintype D] [Fintype S] [Nonempty D]
    [MeasurableSpace Ω] {θ : ℕ} (hθ : 1 ≤ θ) {u : D → S → ℝ} {a : D → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval} {pLo : ℝ} (hpLo : 0 ≤ pLo)
    (hp : ∀ i j, pLo ≤ (p i j : ℝ)) {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {AD_low : Finset D}
    (hAD_low : if Nat.floor (supplyDemandRatio D S) = 0 then
      IsHeterTopDemands S θ a AD_low else AD_low = Finset.univ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star) :
    pLo * ∑ i ∈ AD_low, a i ≤ objE u ξ μ x_star := by
  classical
  let qf : ℕ := Nat.floor (supplyDemandRatio D S)
  have hfl : qf = Fintype.card S / Fintype.card D :=
    floor_supplyDemandRatio_eq_div D S Fintype.card_pos
  let cap : D → ℕ := fun i ↦ if qf = 0 then (if i ∈ AD_low then 1 else 0) else 1
  have hcap_le : ∀ i : D, cap i ≤ θ := fun i ↦ by
    dsimp only [cap]; split_ifs <;> omega
  have hsum_cap : ∑ i : D, cap i ≤ Fintype.card S := by
    by_cases hqf0 : qf = 0
    · have hS_lt : Fintype.card S < Fintype.card D := by
        rw [hfl] at hqf0
        exact (Nat.div_eq_zero_iff.mp hqf0).resolve_left Fintype.card_pos.ne'
      have hγ_lt : supplyDemandRatio D S < (θ : ℝ) := by
        have h1 : supplyDemandRatio D S < 1 := by
          have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
          rw [supplyDemandRatio_def, div_lt_one hD_pos]
          exact_mod_cast hS_lt
        exact h1.trans_le (by exact_mod_cast hθ)
      have hAD_top : IsTopKDemands a (Fintype.card S - 0 * Fintype.card D) AD_low := by
        have hh : IsHeterTopDemands S θ a AD_low := by simpa [qf, hqf0] using hAD_low
        simpa [isHeterTopDemands_def, hγ_lt, qf, hqf0] using hh
      have hcard_eq : AD_low.card = Fintype.card S := by
        simpa [min_eq_left hS_lt.le] using hAD_top.1
      have hsum_eq : ∑ i : D, cap i = AD_low.card := by
        have hterm : ∀ i : D, cap i = if i ∈ AD_low then 1 else 0 := fun i ↦ by simp [cap, hqf0]
        simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Nat.cast_id]
      rw [hsum_eq, hcard_eq]
    · have hD_le_S : Fintype.card D ≤ Fintype.card S := by
        by_contra hlt
        have h0 : qf = 0 := by rw [hfl]; exact Nat.div_eq_of_lt (not_le.mp hlt)
        exact hqf0 h0
      have hterm : ∀ i : D, cap i = 1 := fun i ↦ by simp [cap, hqf0]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      exact hD_le_S
  let x_blk := blockRec S cap
  have hx_blk : IsFeasibleRec θ x_blk := isFeasibleRec_blockRec S hcap_le hsum_cap
  have hblk_lb : pLo * ∑ i ∈ AD_low, a i ≤ objE u ξ μ x_blk := by
    rw [Finset.mul_sum, objE_def]
    calc
      ∑ i ∈ AD_low, pLo * a i ≤ ∑ i ∈ AD_low, valE u ξ μ x_blk i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hcap1 : cap i = 1 := by
          by_cases hqf0 : qf = 0 <;> simp [cap, hqf0, hi]
        have hact : (activeSupSet x_blk i).card = 1 := by
          rw [card_activeSupSet_blockRec S hsum_cap i, hcap1]
        obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hact
        have hle := p_mul_demandMaxRec_le_valE (u := u) (ξ := ξ) (p := p) (μ := μ)
          (x := x_blk) (i := i) (pLo := pLo) (fun j _ ↦ (ha i).trans (hu i j)) (hx_blk.1 i)
          (fun j _ ↦ hp i j) (hLaw i)
        have hxj0 : x_blk i j₀ = 1 := mem_activeSupSet_iff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
        have hai_le : a i ≤ demandMaxRec u x_blk i := by
          have := le_demandMaxRec u x_blk i j₀
          rw [hxj0, mul_one] at this
          exact (hu i j₀).trans this
        exact (mul_le_mul_of_nonneg_left hai_le hpLo).trans hle
      _ ≤ ∑ i : D, valE u ξ μ x_blk i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ AD_low) fun i _ _ ↦ by
          rw [valE_def]
          exact integral_nonneg fun _ ↦ subsetMaxUtil_nonneg _ _ _ _ _
  exact hblk_lb.trans (hx_star.2 x_blk hx_blk)

end BlockLowerBound

/-! ### Theorem 2 and Corollary 4 for `[ECA-SP]` (`|D| ≤ |S|`) -/

section HeterogeneousTheorems

variable {D S Ω : Type*}

/-- Core comparison between `Obj^E(x_star)` and `Obj^E(xA)` for unshifted `[ECA-SP]` (`|D| ≤ |S|`),
holding even without supplier independence when `qHi = 1`. -/
lemma heter_objE_lower_bound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} (hu : ∀ i j, 0 ≤ u i j) {p : D → S → unitInterval} {pLo pHi qTop : ℝ}
    (hpLo : 0 < pLo) (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    (hqTop : 0 < qTop) {ξ : D → S → Ω → ℝ} {μ : Measure Ω}
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ} (hx_star : IsFeasibleRec θ x_star)
    (hVstar : ∀ i : D, valE u ξ μ x_star i ≤ qTop * demandMaxRec u x_star i)
    (hxA : IsOptimalECASP τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z)
    (hVA : ∀ i : D, pLo * demandMaxRec u xA i ≤ valE u ξ μ xA i) :
    (pLo / qTop) * objE u ξ μ x_star -
        τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) ≤
      objE u ξ μ xA := by
  by_cases hDe : Nonempty D
  · obtain ⟨i₀⟩ := hDe
    have hD_pos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hS_pos : 0 < Fintype.card S := lt_of_lt_of_le hD_pos hcard
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS_pos
    have hpHi_pos : 0 < pHi := hpLo.trans_le ((hp i₀ j₀).1.trans (hp i₀ j₀).2)
    have hxA_asp := ((isOptimalECASP_iff_isOptimalASP hτ).mp hxA).1
    obtain ⟨x_tilde, _, hx_tilde_asp, hx_tilde_card, hx_tilde_U⟩ :=
      exists_isFeasibleASPEps_zero_rep_of_isFeasibleRec hcard hθ τ hu
        (fun i j ↦ hpLo.trans_le (hp i j).1) hx_star
    have hE_star : objE u ξ μ x_star ≤ qTop * ∑ i : D, demandMaxRec u x_tilde i := by
      rw [objE_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (hVstar i).trans (mul_le_mul_of_nonneg_left (hx_tilde_U i) hqTop.le)
    have hA_tilde : τ * (Fintype.card D : ℝ) * Real.log pLo +
        ∑ i : D, demandMaxRec u x_tilde i ≤ objA τ u (fun i j ↦ (p i j : ℝ)) x_tilde := by
      rw [objA_def]
      calc
        τ * (Fintype.card D : ℝ) * Real.log pLo + ∑ i : D, demandMaxRec u x_tilde i
            = ∑ i : D, (τ * Real.log pLo + demandMaxRec u x_tilde i) := by
              simp [Finset.sum_add_distrib, mul_assoc]; ring
        _ ≤ ∑ i : D, valA τ u (fun i j ↦ (p i j : ℝ)) x_tilde i :=
              Finset.sum_le_sum fun i _ ↦
                tau_log_add_demandMaxRec_le_valA hτ hpLo
                  (Finset.card_pos.mp (by rw [hx_tilde_card i]; exact Nat.one_pos))
                  (fun j _ ↦ hu i j) (hx_tilde_asp.1.1 i) (fun j _ ↦ (hp i j).1)
    have hA_opt := hxA_asp.2 x_tilde hx_tilde_asp
    have hxA_ne : ∀ i : D, (activeSupSet xA i).Nonempty := fun i ↦ by
      by_contra hemp
      have hemp' : activeSupSet xA i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have hx0 : ∀ j : S, xA i j = 0 := fun j ↦ (hxA_asp.1.1.1 i j).resolve_right fun h1 ↦ by
        have hm := mem_activeSupSet_iff.mpr h1
        rw [hemp'] at hm
        exact Finset.notMem_empty j hm
      have hpos := hxA_asp.1.2 i
      simp [hx0] at hpos
    have hA_xA : objA τ u (fun i j ↦ (p i j : ℝ)) xA ≤
        τ * (Fintype.card D : ℝ) * Real.log pHi + ∑ i : D, demandMaxRec u xA i +
          τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) := by
      rw [objA_def]
      calc
        ∑ i : D, valA τ u (fun i j ↦ (p i j : ℝ)) xA i
            ≤ ∑ i : D, (τ * Real.log pHi + demandMaxRec u xA i + τ * Real.log (θ : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦
                valA_le_tau_log_add_demandMaxRec_add_tau_log_theta hτ hpHi_pos (hxA_ne i)
                  (card_activeSupSet_le hxA_asp.1.1 i) (fun j _ ↦ hu i j) (hxA_asp.1.1.1 i)
                  fun j _ ↦ ⟨hpLo.trans_le (hp i j).1, (hp i j).2⟩
        _ = τ * (Fintype.card D : ℝ) * Real.log pHi + ∑ i : D, demandMaxRec u xA i +
              τ * (Fintype.card D : ℝ) * Real.log (θ : ℝ) := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
    have hE_A : pLo * ∑ i : D, demandMaxRec u xA i ≤ objE u ξ μ xA := by
      rw [objE_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hVA i
    have hlog_eq : Real.log ((θ : ℝ) * pHi / pLo) =
        Real.log (θ : ℝ) + Real.log pHi - Real.log pLo := by
      have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
      rw [Real.log_div (mul_pos hθ_pos hpHi_pos).ne' hpLo.ne',
        Real.log_mul hθ_pos.ne' hpHi_pos.ne']
    have h1 : objE u ξ μ x_star / qTop ≤ ∑ i : D, demandMaxRec u x_tilde i :=
      (div_le_iff₀ hqTop).mpr (by linarith)
    have h2 : ∑ i : D, demandMaxRec u x_tilde i - ∑ i : D, demandMaxRec u xA i ≤
        τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) := by
      rw [hlog_eq]
      linarith
    have h3 : (objE u ξ μ x_star / qTop - objE u ξ μ xA / pLo) * pLo ≤
        τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) * pLo := by
      have hsum_A : ∑ i : D, demandMaxRec u xA i ≤ objE u ξ μ xA / pLo :=
        (le_div_iff₀ hpLo).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) hpLo.le
    have hlhs : (objE u ξ μ x_star / qTop - objE u ξ μ xA / pLo) * pLo =
        (pLo / qTop) * objE u ξ μ x_star - objE u ξ μ xA := by
      field_simp [hpLo.ne']
    linarith
  · have hD0 : Fintype.card D = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun d ↦ hDe ⟨d⟩⟩
    have h0_star : objE u ξ μ x_star = 0 := by simp [objE_def, Finset.univ_eq_empty_iff.mpr
      (Fintype.card_eq_zero_iff.mp hD0)]
    have h0_A : objE u ξ μ xA = 0 := by simp [objE_def, Finset.univ_eq_empty_iff.mpr
      (Fintype.card_eq_zero_iff.mp hD0)]
    simp [h0_star, h0_A, hD0]

/-- **Theorem 2 (Section 3.3.2)** for any valid top-`k` demand subset `AD'` (`|D| ≤ |S|`). -/
theorem theorem_heter_of_isTopKDemands [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ω]
    (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval} {pLo pHi : ℝ}
    (hpLo : 0 < pLo) (hpHi : pHi ≤ 1)
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {AD' : Finset D} (hAD' : IsHeterTopDemands S θ a AD')
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASP τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    let qHi : ℝ := 1 - (1 - pHi) ^ θ
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo / qHi +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            heterDenominator S θ pLo a AD' := by
  have hS_pos : 0 < Fintype.card S := lt_of_lt_of_le Fintype.card_pos hcard
  obtain ⟨i₀⟩ := (inferInstance : Nonempty D)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS_pos
  have hpLo1 : pLo ≤ 1 := (hp i₀ j₀).1.trans (p i₀ j₀).2.2
  have hpHi_pos : 0 < pHi := hpLo.trans_le ((hp i₀ j₀).1.trans (hp i₀ j₀).2)
  let qHi : ℝ := 1 - (1 - pHi) ^ θ
  have hqHi_pos : 0 < qHi :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hpHi) (sub_lt_self 1 hpHi_pos) (by omega))
  have hu_nn : ∀ i j, 0 ≤ u i j := fun i j ↦ (ha_nn i).trans (hu i j)
  have hVstar : ∀ i : D, valE u ξ μ x_star i ≤ qHi * demandMaxRec u x_star i := fun i ↦
    valE_le_one_sub_pow_mul_demandMaxRec (hx_star.1.1 i) (card_activeSupSet_le hx_star.1 i)
      (fun j _ ↦ (hp i j).2) hpHi (hLaw i) (hIndep i)
  have hVA : ∀ i : D, pLo * demandMaxRec u xA i ≤ valE u ξ μ xA i := fun i ↦
    p_mul_demandMaxRec_le_valE (fun j _ ↦ hu_nn i j) (hxA.1.1.1 i) (fun j _ ↦ (hp i j).1) (hLaw i)
  have hEA := heter_objE_lower_bound hcard hθ hτ hu_nn hpLo hp hqHi_pos hx_star.1 hVstar hxA hVA
  have hden_pos : 0 < heterDenominator S θ pLo a AD' :=
    heterDenominator_pos S hS_pos hθ hpLo hpLo1 ha_nn ha_pos hAD'
  have hstar_lb : heterDenominator S θ pLo a AD' ≤ objE u ξ μ x_star :=
    heterDenominator_le_objE_of_isOptimalSP ha_nn hu hpLo1 (fun i j ↦ (hp i j).1)
      hLaw hIndep hAD' hx_star
  have hstar_pos : 0 < objE u ξ μ x_star := hden_pos.trans_le hstar_lb
  have hp_le : pLo ≤ pHi := (hp i₀ j₀).1.trans (hp i₀ j₀).2
  have hlog_nn : 0 ≤ Real.log ((θ : ℝ) * pHi / pLo) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hpLo, one_mul]
    exact hp_le.trans (le_mul_of_one_le_left hpHi_pos.le
      (by exact_mod_cast hθ : (1 : ℝ) ≤ (θ : ℝ)))
  have hnum_nn : 0 ≤ τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) :=
    mul_nonneg (mul_nonneg (mul_nonneg hτ.le hpLo.le) (Nat.cast_nonneg _)) hlog_nn
  refine ⟨hstar_pos, ?_⟩
  rw [approxGap_def]
  calc
    (objE u ξ μ x_star - objE u ξ μ xA) / objE u ξ μ x_star
        ≤ ((1 - pLo / qHi) * objE u ξ μ x_star +
            τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            objE u ξ μ x_star :=
          div_le_div_of_nonneg_right (by linarith) hstar_pos.le
    _ = 1 - pLo / qHi +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            objE u ξ μ x_star := by
          rw [add_div, mul_div_cancel_right₀ _ hstar_pos.ne']
    _ ≤ 1 - pLo / qHi +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            heterDenominator S θ pLo a AD' := by
          gcongr

/-- **Theorem 2 (Section 3.3.2)** (`|D| ≤ |S|`): parametric approximation gap bound for `[ECA-SP]`
under heterogeneous acceptance probabilities and general utilities with lower bounds `a_i`. -/
theorem theorem_heter [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ω]
    (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval} {pLo pHi : ℝ}
    (hpLo : 0 < pLo) (hpHi : pHi ≤ 1)
    (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASP τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    let qHi : ℝ := 1 - (1 - pHi) ^ θ
    let AD' : Finset D := heterTopDemands S θ a
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo / qHi +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            heterDenominator S θ pLo a AD' :=
  theorem_heter_of_isTopKDemands hcard hθ hτ ha_nn ha_pos hu hpLo hpHi hp hLaw hIndep
    (isHeterTopDemands_heterTopDemands S θ a) hx_star hxA

/-- **Corollary 4 (Section 3.3.2)** for any valid lower demand set `AD_low` (`|D| ≤ |S|`),
without assuming supplier independence. -/
theorem corollary_general_of_isTopKDemands [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ω]
    (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval} {pLo pHi : ℝ}
    (hpLo : 0 < pLo) (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {AD_low : Finset D}
    (hAD_low : if Nat.floor (supplyDemandRatio D S) = 0 then
      IsHeterTopDemands S θ a AD_low else AD_low = Finset.univ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASP τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo +
          (τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            ∑ i ∈ AD_low, a i := by
  have hS_pos : 0 < Fintype.card S := lt_of_lt_of_le Fintype.card_pos hcard
  obtain ⟨i₀⟩ := (inferInstance : Nonempty D)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hS_pos
  have hpHi_pos : 0 < pHi := hpLo.trans_le ((hp i₀ j₀).1.trans (hp i₀ j₀).2)
  have hu_nn : ∀ i j, 0 ≤ u i j := fun i j ↦ (ha_nn i).trans (hu i j)
  have hVstar : ∀ i : D, valE u ξ μ x_star i ≤ 1 * demandMaxRec u x_star i := fun i ↦ by
    simpa only [one_mul] using valE_le_demandMaxRec (hLaw i)
  have hVA : ∀ i : D, pLo * demandMaxRec u xA i ≤ valE u ξ μ xA i := fun i ↦
    p_mul_demandMaxRec_le_valE (fun j _ ↦ hu_nn i j) (hxA.1.1.1 i) (fun j _ ↦ (hp i j).1) (hLaw i)
  have hEA := heter_objE_lower_bound hcard hθ hτ hu_nn hpLo hp one_pos hx_star.1 hVstar hxA hVA
  have hfl_ge1 : Nat.floor (supplyDemandRatio D S) ≠ 0 := by
    rw [floor_supplyDemandRatio_eq_div D S Fintype.card_pos]
    exact (Nat.div_pos hcard Fintype.card_pos).ne'
  have hAD_univ : AD_low = Finset.univ := by simpa [hfl_ge1] using hAD_low
  obtain ⟨i_pos, hi_pos⟩ := ha_pos
  have hsum_pos : 0 < ∑ i ∈ AD_low, a i := by
    rw [hAD_univ]
    exact Finset.sum_pos' (fun i _ ↦ ha_nn i) ⟨i_pos, Finset.mem_univ _, hi_pos⟩
  have hstar_lb : pLo * ∑ i ∈ AD_low, a i ≤ objE u ξ μ x_star :=
    pLo_mul_sum_lower_le_objE_of_isOptimalSP hθ ha_nn hu hpLo.le (fun i j ↦ (hp i j).1)
      hLaw hAD_low hx_star
  have hstar_pos : 0 < objE u ξ μ x_star := (mul_pos hpLo hsum_pos).trans_le hstar_lb
  have hp_le : pLo ≤ pHi := (hp i₀ j₀).1.trans (hp i₀ j₀).2
  have hlog_nn : 0 ≤ Real.log ((θ : ℝ) * pHi / pLo) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hpLo, one_mul]
    exact hp_le.trans (le_mul_of_one_le_left hpHi_pos.le
      (by exact_mod_cast hθ : (1 : ℝ) ≤ (θ : ℝ)))
  have hnum_nn : 0 ≤ τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo) :=
    mul_nonneg (mul_nonneg (mul_nonneg hτ.le hpLo.le) (Nat.cast_nonneg _)) hlog_nn
  refine ⟨hstar_pos, ?_⟩
  rw [approxGap_def]
  calc
    (objE u ξ μ x_star - objE u ξ μ xA) / objE u ξ μ x_star
        ≤ ((1 - pLo) * objE u ξ μ x_star +
            τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            objE u ξ μ x_star := by
          refine div_le_div_of_nonneg_right ?_ hstar_pos.le
          rw [div_one] at hEA
          linarith
    _ = 1 - pLo +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            objE u ξ μ x_star := by
          rw [add_div, mul_div_cancel_right₀ _ hstar_pos.ne']
    _ ≤ 1 - pLo +
          (τ * pLo * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            (pLo * ∑ i ∈ AD_low, a i) :=
          add_le_add_right (div_le_div_of_nonneg_left hnum_nn (mul_pos hpLo hsum_pos) hstar_lb) _
    _ = 1 - pLo +
          (τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            ∑ i ∈ AD_low, a i := by
          congr 1
          field_simp [hpLo.ne']

/-- **Corollary 4 (Section 3.3.2)** (`|D| ≤ |S|`): performance guarantee for `[ECA-SP]` with
arbitrarily correlated Bernoulli supplier acceptances. -/
theorem corollary_general [Fintype D] [Fintype S] [Nonempty D] [MeasurableSpace Ω]
    (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ) {τ : ℝ} (hτ : 0 < τ)
    {u : D → S → ℝ} {a : D → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    (hu : ∀ i j, a i ≤ u i j) {p : D → S → unitInterval} {pLo pHi : ℝ}
    (hpLo : 0 < pLo) (hp : ∀ i j, pLo ≤ (p i j : ℝ) ∧ (p i j : ℝ) ≤ pHi)
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star xA : D → S → ℝ} {Y Z : D → ℝ}
    (hx_star : IsOptimalSP θ u ξ μ x_star)
    (hxA : IsOptimalECASP τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z) :
    let AD_low : Finset D := heterLowerDemands S θ a
    0 < objE u ξ μ x_star ∧
      approxGap u ξ μ x_star xA ≤
        1 - pLo +
          (τ * (Fintype.card D : ℝ) * Real.log ((θ : ℝ) * pHi / pLo)) /
            ∑ i ∈ AD_low, a i := by
  have hAD_low : if Nat.floor (supplyDemandRatio D S) = 0 then
      IsHeterTopDemands S θ a (heterLowerDemands S θ a)
      else heterLowerDemands S θ a = Finset.univ := by
    rw [heterLowerDemands_def]
    split_ifs with h0
    · exact isHeterTopDemands_heterTopDemands S θ a
    · rfl
  exact corollary_general_of_isTopKDemands hcard hθ hτ ha_nn ha_pos hu hpLo hp hLaw
    hAD_low hx_star hxA

end HeterogeneousTheorems

end Papers.arxiv_2510_19122
