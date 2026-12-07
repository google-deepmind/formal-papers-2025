module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Intersections of Sylow
   2-subgroups in symmetric groups", arXiv:2506.11609 (v2), https://arxiv.org/abs/2506.11609v2,
   DOI: https://doi.org/10.1515/jgth-2025-0094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11609.BinaryForest
public import Papers.arxiv_2506_11609.CycleClassBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Support-Size Bounds and Reduction of Random Sylow $2$-Intersections

This module combines the binary-forest support decomposition (`BinaryForest`) with the
analytic phase-transition and cycle-class bounds (`CycleClassBounds`), all scoped strictly inside
`namespace Papers.arxiv_2506_11609`, to establish:

1. **Support-size upper bounds for `swapSubgroup P` and `P \ swapSubgroup P`**:
   - Exact support-$0$ counts `card_swapSubgroup_support_zero` and
     `card_diff_swapSubgroup_support_zero`.
   - Explicit-constant bounds `card_swapSubgroup_support_le_exp`,
     `card_diff_swapSubgroup_support_le_const`, and `card_sylow_support_le_const` for
     all positive even support sizes, together with the combined $O(1)^s$ forms
     `exists_const_card_swapSubgroup_support_le` ($s > 0$) and
     `exists_const_card_swapSubgroup_support_le_even` ($s \ge 0$).
2. **Conjugacy-class expectation identity**:
   - `expected_card_inter_diff_swapSubgroup`: expresses the expected size of
     $(P \cap P^x) \setminus \mathrm{swapSubgroup}(P)$ over a uniformly random $x \in S_n$ as a sum
     over cycle types.
3. **$O(1 / n)$ expectation bound and reduction to swap subgroups**:
   - `exists_expected_card_inter_diff_swapSubgroup_le`: proves
     $\mathbb{E}|(P \cap P^x) \setminus \mathrm{swapSubgroup}(P)| = O(1 / n)$.
   - `exists_prob_inter_ne_swapSubgroup_inter_le`, `exists_prob_inter_eq_swapSubgroup_inter`,
     and `exists_prob_inter_inv_eq_swapSubgroup_inter`: prove that
     $P \cap P^x = \mathrm{swapSubgroup}(P) \cap \mathrm{swapSubgroup}(P^x)$ (and likewise for
     right conjugation $P^{x^{-1}}$) with probability $1 - O(1 / n)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `card_swapSubgroup_support_zero`, `card_diff_swapSubgroup_support_zero`
- `card_swapSubgroup_support_le_exp`, `card_diff_swapSubgroup_support_le_const`,
  `exists_const_card_swapSubgroup_support_le`,
  `exists_const_card_swapSubgroup_support_le_even`, `card_sylow_support_le_const`
- `expected_card_inter_diff_swapSubgroup`
- `exists_expected_card_inter_diff_swapSubgroup_le`
- `exists_prob_inter_ne_swapSubgroup_inter_le`, `exists_prob_inter_eq_swapSubgroup_inter`,
  `exists_prob_inter_inv_eq_swapSubgroup_inter`

## Source correspondence

Source file: `main.tex` (lines 140–243):

- `\label{key-lemma}` (lines 140–147): `card_swapSubgroup_support_zero`,
  `card_diff_swapSubgroup_support_zero`, `card_swapSubgroup_support_le_exp`,
  `card_diff_swapSubgroup_support_le_const`, `exists_const_card_swapSubgroup_support_le`,
  `exists_const_card_swapSubgroup_support_le_even`, `card_sylow_support_le_const`.
- Expectation identity over conjugacy classes (lines 226–230):
  `expected_card_inter_diff_swapSubgroup`.
- $O(1 / n)$ bound on $\mathbb{E}|P \cap P^x \setminus A|$ (lines 233–241):
  `exists_expected_card_inter_diff_swapSubgroup_le`.
- Reduction of $P \cap P^x$ to $A \cap A^x$ with probability $1 - O(1 / n)$ (lines 221–243):
  `exists_prob_inter_ne_swapSubgroup_inter_le`, `exists_prob_inter_eq_swapSubgroup_inter`,
  `exists_prob_inter_inv_eq_swapSubgroup_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_11609

open scoped Finset Pointwise

/-! ### 1. Support-Size Bounds for `swapSubgroup P` and `P \ swapSubgroup P` -/

/-- The identity is the unique element of `swapSubgroup P` with support size `0`. -/
theorem card_swapSubgroup_support_zero {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = 0} = 1 := by
  rw [card_swapSubgroup_support_eq P 0]
  simp

/-- No element of `P \ swapSubgroup P` has support size `0`. -/
theorem card_diff_swapSubgroup_support_zero {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = 0} = 0 :=
  card_diff_swapSubgroup_support_eq_zero_of_le_two P (Nat.zero_le 2)

/-- Explicit-constant upper bound on the number of elements in `swapSubgroup P` of positive even
support size `s`: at most $e^{s / 2} (n / s)^{s / 2}$. -/
theorem card_swapSubgroup_support_le_exp {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    (Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
      (Real.exp (1 / 2 : ℝ)) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) := by
  rw [card_swapSubgroup_support_eq P s]
  simp only [hs, ↓reduceIte]
  obtain ⟨k, rfl⟩ := hs
  have hk : 1 ≤ k := by omega
  have hhalf : (k + k) / 2 = k := by omega
  have hcast : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hexp : Real.exp (k : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ (k + k) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hhalf, hcast, ← hexp]
  exact choose_half_le_exp_mul_div_pow n hk

/-- Explicit-constant upper bound on the number of elements in `P \ swapSubgroup P` of positive
even support size `s`: at most $32^s (n / s)^{s / 2 - 1}$. -/
theorem card_diff_swapSubgroup_support_le_const {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    (Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
      (32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2 - 1) := by
  by_cases hs2 : s ≤ 2
  · rw [card_diff_swapSubgroup_support_eq_zero_of_le_two P hs2, Nat.cast_zero]
    positivity
  · by_cases hsn : n < s
    · rw [card_diff_swapSubgroup_support_eq_zero_of_gt P hsn, Nat.cast_zero]
      positivity
    · obtain ⟨k, rfl⟩ := hs
      have hk : 2 ≤ k := by omega
      have hkn : 2 * k ≤ n := by omega
      have hkk : k + k = 2 * k := by omega
      have hhalf : (2 * k) / 2 = k := by omega
      have hcast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; rfl
      rw [hkk, hhalf, hcast]
      exact (card_diff_swapSubgroup_support_le_bigSum P hk).trans
        (bigSum_le_pow_mul_div_pow hk hkn)

private lemma exp_half_le_const : Real.exp (1 / 2 : ℝ) ≤ (32 : ℝ) := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  exact h1.trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- Uniform exponential-constant upper bounds on the numbers of elements of positive even support
size `s` in `swapSubgroup P` and in `P \ swapSubgroup P`, for all `n : ℕ` and all Sylow
`2`-subgroups `P` of `Equiv.Perm (Fin n)`. -/
theorem exists_const_card_swapSubgroup_support_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : Sylow 2 (Equiv.Perm (Fin n))) {s : ℕ},
      Even s → 0 < s →
        (Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
          C ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) ∧
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
          C ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2 - 1) := by
  refine ⟨32, by norm_num, fun n P s hs hs0 ↦
    ⟨?_, card_diff_swapSubgroup_support_le_const P hs hs0⟩⟩
  calc
    (Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} : ℝ)
        ≤ (Real.exp (1 / 2 : ℝ)) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) :=
          card_swapSubgroup_support_le_exp P hs hs0
    _ ≤ (32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_const s) (by positivity)

/-- Uniform exponential-constant upper bounds on the numbers of elements of even support size
`s ≥ 0` in `swapSubgroup P` and in `P \ swapSubgroup P`, for all `n : ℕ` and all Sylow
`2`-subgroups `P` of `Equiv.Perm (Fin n)`. -/
theorem exists_const_card_swapSubgroup_support_le_even :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : Sylow 2 (Equiv.Perm (Fin n))) {s : ℕ},
      Even s →
        (Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
          C ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) ∧
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
          C ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2 - 1) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_card_swapSubgroup_support_le
  refine ⟨C, hC_pos, fun n P {s} hs ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [card_swapSubgroup_support_zero P, card_diff_swapSubgroup_support_zero P]
    simp
  · exact hC n P hs hs0

/-- Explicit-constant upper bound on the total number of elements of positive even support size
`s` in a Sylow `2`-subgroup `P` of `Equiv.Perm (Fin n)`: at most $64^s (n / s)^{s / 2}$. -/
theorem card_sylow_support_le_const {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {s : ℕ} (hs : Even s) (hs0 : 0 < s) :
    (Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = s} : ℝ) ≤
      (64 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) := by
  classical
  by_cases hsn : n < s
  · have hzero : Nat.card {g : Equiv.Perm (Fin n) //
        g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = s} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨g, _, hgs⟩ ↦ ?_⟩
      have hle : #g.support ≤ n := (Finset.card_le_univ g.support).trans_eq (Fintype.card_fin n)
      omega
    rw [hzero, Nat.cast_zero]
    positivity
  · have hle_n : s ≤ n := Nat.le_of_not_lt hsn
    have hsplit_nat :
        Nat.card {g : Equiv.Perm (Fin n) //
            g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = s} =
          Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} +
            Nat.card {g : Equiv.Perm (Fin n) //
              g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      let S := Finset.univ.filter
        (fun g : Equiv.Perm (Fin n) ↦ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = s)
      have h1 : S.filter (fun g ↦ g ∈ swapSubgroup P) =
          Finset.univ.filter
            (fun g : Equiv.Perm (Fin n) ↦ g ∈ swapSubgroup P ∧ #g.support = s) := by
        ext g
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hgs⟩, hA⟩ ↦ ⟨hA, hgs⟩, fun ⟨hA, hgs⟩ ↦ ⟨⟨swapSubgroup_le P hA, hgs⟩, hA⟩⟩
      have h2 : S.filter (fun g ↦ ¬ g ∈ swapSubgroup P) =
          Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦
            g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s) := by
        ext g
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← h1, ← h2, Finset.card_filter_add_card_filter_not]
    have hdiv_ge : (1 : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hs0)]
      exact_mod_cast hle_n
    have hpow_le : ((n : ℝ) / (s : ℝ)) ^ (s / 2 - 1) ≤ ((n : ℝ) / (s : ℝ)) ^ (s / 2) :=
      pow_le_pow_right₀ hdiv_ge (Nat.sub_le _ 1)
    have hA : (Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
        (32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) :=
      (card_swapSubgroup_support_le_exp P hs hs0).trans <|
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_const s) (by positivity)
    have hdiff : (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} : ℝ) ≤
        (32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) :=
      (card_diff_swapSubgroup_support_le_const P hs hs0).trans <|
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hs0)
    calc
      (Nat.card {g : Equiv.Perm (Fin n) //
            g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = s} : ℝ)
          = (Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} : ℝ) +
              (Nat.card {g : Equiv.Perm (Fin n) //
                g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧
                  #g.support = s} : ℝ) := by exact_mod_cast hsplit_nat
      _ ≤ (32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) +
            (32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) := add_le_add hA hdiff
      _ = (2 : ℝ) * ((32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2)) := by ring
      _ ≤ (2 : ℝ) ^ s * ((32 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2)) :=
            mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (64 : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) ^ (s / 2) := by
            rw [← mul_assoc, ← mul_pow]; norm_num

/-! ### 2. Conjugacy-Class Expectation Identity -/

private lemma mem_smul_sylow_iff {α : Type*} (x g : Equiv.Perm α)
    (P : Sylow 2 (Equiv.Perm α)) :
    g ∈ (↑(x • P) : Subgroup (Equiv.Perm α)) ↔
      x⁻¹ * g * x ∈ (P : Subgroup (Equiv.Perm α)) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv]

private lemma card_conj_fiber_eq {n : ℕ} (g h₁ h₂ : Equiv.Perm (Fin n))
    (h1 : h₁.cycleType = g.cycleType) (h2 : h₂.cycleType = g.cycleType) :
    #(Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = h₁)) =
      #(Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = h₂)) := by
  have hconj : IsConj h₁ h₂ := Equiv.Perm.isConj_iff_cycleType_eq.mpr (h1.trans h2.symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  let c : Equiv.Perm (Fin n) := u⁻¹
  have hc : c⁻¹ * h₁ * c = h₂ := by
    dsimp [c]
    simpa [inv_inv] using hu
  have hc' : c * h₂ * c⁻¹ = h₁ := by
    rw [← hc]
    group
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1 * c, by
        have hx := x.2
        calc
          (x.1 * c)⁻¹ * g * (x.1 * c) = c⁻¹ * (x.1⁻¹ * g * x.1) * c := by group
          _ = c⁻¹ * h₁ * c := by rw [hx]
          _ = h₂ := hc⟩
      invFun := fun y ↦ ⟨y.1 * c⁻¹, by
        have hy := y.2
        calc
          (y.1 * c⁻¹)⁻¹ * g * (y.1 * c⁻¹) = c * (y.1⁻¹ * g * y.1) * c⁻¹ := by group
          _ = c * h₂ * c⁻¹ := by rw [hy]
          _ = h₁ := hc'⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun y ↦ Subtype.ext (by group) }

private lemma card_smul_mem_mul_card_cycleType {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    Nat.card {x : Equiv.Perm (Fin n) // g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))} *
      Nat.card {h : Equiv.Perm (Fin n) // h.cycleType = g.cycleType} =
    Fintype.card (Equiv.Perm (Fin n)) *
      Nat.card {h : Equiv.Perm (Fin n) //
        h.cycleType = g.cycleType ∧ h ∈ (P : Subgroup (Equiv.Perm (Fin n)))} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let conjClass := Finset.univ.filter (fun h : Equiv.Perm (Fin n) ↦ h.cycleType = g.cycleType)
  let conjClassP := Finset.univ.filter (fun h : Equiv.Perm (Fin n) ↦
    h.cycleType = g.cycleType ∧ h ∈ (P : Subgroup (Equiv.Perm (Fin n))))
  let stabCard := #(Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = g))
  have hcyc_conj (x : Equiv.Perm (Fin n)) : (x⁻¹ * g * x).cycleType = g.cycleType :=
    (Equiv.Perm.isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨x⁻¹, by group⟩)).symm
  have hmaps_all : ∀ x ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      x⁻¹ * g * x ∈ conjClass := fun x _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc_conj x⟩
  have htotal : Fintype.card (Equiv.Perm (Fin n)) = #conjClass * stabCard := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps_all]
    have hconst : ∀ h ∈ conjClass,
        #(Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = h)) = stabCard := by
      intro h hh
      exact card_conj_fiber_eq g h g (Finset.mem_filter.mp hh).2 rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  let Xset := Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦
    g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))))
  have hmaps_P : ∀ x ∈ Xset, x⁻¹ * g * x ∈ conjClassP := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc_conj x,
      (mem_smul_sylow_iff x g P).mp (Finset.mem_filter.mp hx).2⟩
  have hpart_P : #Xset = #conjClassP * stabCard := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_P]
    have hconst : ∀ h ∈ conjClassP,
        #(Xset.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = h)) = stabCard := by
      intro h hh
      obtain ⟨hcyc, hP⟩ := (Finset.mem_filter.mp hh).2
      have hfilt : Xset.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = h) =
          Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦ x⁻¹ * g * x = h) := by
        ext x
        simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and, mem_smul_sylow_iff]
        exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq.symm ▸ hP, heq⟩⟩
      rw [hfilt]
      exact card_conj_fiber_eq g h g hcyc rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  change #Xset * #conjClass = Fintype.card (Equiv.Perm (Fin n)) * #conjClassP
  rw [hpart_P, htotal]
  ring

/-- Conjugacy-class formula for the expected cardinality of `(P ⊓ x • P) \ swapSubgroup P` over a
uniformly random permutation `x : Equiv.Perm (Fin n)`. -/
theorem expected_card_inter_diff_swapSubgroup {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    (∑ x : Equiv.Perm (Fin n),
      (Nat.card {g : Equiv.Perm (Fin n) //
        g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
          g ∉ swapSubgroup P} : ℝ)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
    ∑ m ∈ Finset.univ.image (Equiv.Perm.cycleType (α := Fin n)),
      ((Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) *
        (Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} : ℝ)) /
        (Nat.card {g : Equiv.Perm (Fin n) // g.cycleType = m} : ℝ) := by
  classical
  let Pdiff := Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦
    g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P)
  let M := Finset.univ.image (Equiv.Perm.cycleType (α := Fin n))
  have hswap_nat :
      ∑ x : Equiv.Perm (Fin n),
        Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} =
      ∑ g ∈ Pdiff,
        Nat.card {x : Equiv.Perm (Fin n) // g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))} := by
    have hinner (x : Equiv.Perm (Fin n)) :
        Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} =
        ∑ g ∈ Pdiff, if g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) then 1 else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_filter]
      congr 1
      ext g
      simp only [Pdiff, Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_inf]
      tauto
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hG_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmaps_M : ∀ g ∈ Pdiff, g.cycleType ∈ M := fun g _ ↦
    Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
  have hsum_cast :
      (∑ x : Equiv.Perm (Fin n),
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} : ℝ)) =
      ∑ g ∈ Pdiff,
        (Nat.card {x : Equiv.Perm (Fin n) //
          g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))} : ℝ) := by
    exact_mod_cast hswap_nat
  rw [hsum_cast, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hm
  have hC_pos :
      (0 : ℝ) < (Nat.card {h : Equiv.Perm (Fin n) // h.cycleType = g0.cycleType} : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨g0, rfl⟩⟩)
  have hterm : ∀ g ∈ Pdiff.filter (fun g ↦ g.cycleType = g0.cycleType),
      (Nat.card {x : Equiv.Perm (Fin n) // g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (Nat.card {h : Equiv.Perm (Fin n) //
        h.cycleType = g0.cycleType ∧ h ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) /
        (Nat.card {h : Equiv.Perm (Fin n) // h.cycleType = g0.cycleType} : ℝ) := by
    intro g hg
    have hgc : g.cycleType = g0.cycleType := (Finset.mem_filter.mp hg).2
    have hnat := card_smul_mem_mul_card_cycleType P g
    rw [hgc] at hnat
    have hreal :
        (Nat.card {x : Equiv.Perm (Fin n) // g ∈ (↑(x • P) : Subgroup (Equiv.Perm (Fin n)))} : ℝ) *
        (Nat.card {h : Equiv.Perm (Fin n) // h.cycleType = g0.cycleType} : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (Nat.card {h : Equiv.Perm (Fin n) //
          h.cycleType = g0.cycleType ∧ h ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_div_iff hG_pos.ne' hC_pos.ne']
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hPdiff_filt :
      #(Pdiff.filter (fun g ↦ g.cycleType = g0.cycleType)) =
        Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = g0.cycleType ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp only [Pdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hPdiff_filt]
  ring

/-! ### 3. `O(1 / n)` Bound on the Expected Non-Swap Intersection Size -/

private lemma card_cycleType_mem_sylow_le {n s : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {m : Multiset ℕ} (hsum : m.sum = s) :
    Nat.card {g : Equiv.Perm (Fin n) //
      g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} ≤
    Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = s} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card fun g hg ↦ ?_
  obtain ⟨hcyc, hP⟩ := (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, hP, ?_⟩
  rw [← g.sum_cycleType, hcyc, hsum]

private lemma card_cycleType_mem_diff_le {n s : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {m : Multiset ℕ} (hsum : m.sum = s) :
    Nat.card {g : Equiv.Perm (Fin n) //
      g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P} ≤
    Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card fun g hg ↦ ?_
  obtain ⟨hcyc, hP, hA⟩ := (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, hP, hA, ?_⟩
  rw [← g.sum_cycleType, hcyc, hsum]

private lemma cycleType_summand_le {n k : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {m : Multiset ℕ} (hm : ∀ d ∈ m, 2 ≤ d) (hsum : m.sum = 2 * k)
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    ((Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) *
      (Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
          g ∉ swapSubgroup P} : ℝ)) /
      (Nat.card {g : Equiv.Perm (Fin n) // g.cycleType = m} : ℝ) ≤
    ((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := by
  have hk_pos : 0 < 2 * k := by omega
  have heven : Even (2 * k) := even_two_mul k
  have hhalf : (2 * k) / 2 = k := by omega
  have hnum1 :
      (Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) ≤
      (64 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ k := by
    have hle : (Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) ≤
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ #g.support = 2 * k} : ℝ) := by
      exact_mod_cast card_cycleType_mem_sylow_le P hsum
    refine hle.trans ?_
    simpa [hhalf] using card_sylow_support_le_const P heven hk_pos
  have hnum2 :
      (Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P} : ℝ) ≤
      (32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1) := by
    have hle : (Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P} : ℝ) ≤
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧
            #g.support = 2 * k} : ℝ) := by
      exact_mod_cast card_cycleType_mem_diff_le P hsum
    refine hle.trans ?_
    simpa [hhalf] using card_diff_swapSubgroup_support_le_const P heven hk_pos
  have hden_le :
      Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) / ((2 * k : ℝ) ^ k) ≤
        (Nat.card {g : Equiv.Perm (Fin n) // g.cycleType = m} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact exp_neg_mul_pow_div_le_card_of_cycleType hm hsum hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) / ((2 * k : ℝ) ^ k) := by
    positivity
  have hnum_le :
      (Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) *
        (Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} : ℝ) ≤
      ((64 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ k) *
        ((32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1)) :=
    mul_le_mul hnum1 hnum2 (Nat.cast_nonneg _) (by positivity)
  have hratio :
      (((64 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ k) *
        ((32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1))) /
        (Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) / ((2 * k : ℝ) ^ k)) =
      ((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := by
    have hexp_inv : Real.exp (-(2 * k : ℝ)) = ((Real.exp 1) ^ (2 * k))⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hn_pow : (n : ℝ) ^ (2 * k) = (n : ℝ) ^ k * (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have h6432 : (64 : ℝ) ^ (2 * k) * (32 : ℝ) ^ (2 * k) = (2048 : ℝ) ^ (2 * k) := by
      rw [← mul_pow]; norm_num
    have hexp_ne : (Real.exp 1) ^ (2 * k) ≠ 0 := by positivity
    have h2k_ne : (2 * k : ℝ) ≠ 0 := h2k_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [hexp_inv, hn_pow, div_pow, div_pow]
    field_simp [hexp_ne, h2k_ne, hn_ne]
    rw [h6432, ← mul_pow]
  calc
    ((Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) *
        (Nat.card {g : Equiv.Perm (Fin n) //
          g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} : ℝ)) /
        (Nat.card {g : Equiv.Perm (Fin n) // g.cycleType = m} : ℝ)
        ≤ (((64 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ k) *
            ((32 : ℝ) ^ (2 * k) * ((n : ℝ) / (2 * k : ℝ)) ^ (k - 1))) /
            (Real.exp (-(2 * k : ℝ)) * (n : ℝ) ^ (2 * k) / ((2 * k : ℝ) ^ k)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_le
    _ = ((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := hratio

/-- Uniform `O(1 / n)` upper bound on the expected size of `(P ⊓ x • P) \ swapSubgroup P` for a
uniformly random `x : Equiv.Perm (Fin n)`. -/
theorem exists_expected_card_inter_diff_swapSubgroup_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
      (∑ x : Equiv.Perm (Fin n),
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} : ℝ)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        C / (n : ℝ) := by
  classical
  obtain ⟨M, hM_pos, hM⟩ := exists_sum_pow_div_self_pow_le (4096 * Real.exp 1)
  refine ⟨M, hM_pos.le, fun n hn P ↦ ?_⟩
  rw [expected_card_inter_diff_swapSubgroup P]
  let allM := Finset.univ.image (Equiv.Perm.cycleType (α := Fin n))
  let nzM := allM.filter fun m ↦
    ∃ g : Equiv.Perm (Fin n),
      g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P
  let term : Multiset ℕ → ℝ := fun m ↦
    ((Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n)))} : ℝ) *
      (Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
          g ∉ swapSubgroup P} : ℝ)) /
      (Nat.card {g : Equiv.Perm (Fin n) // g.cycleType = m} : ℝ)
  have hsum_nz : ∑ m ∈ allM, term m = ∑ m ∈ nzM, term m := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    have hzero : Nat.card {g : Equiv.Perm (Fin n) //
        g.cycleType = m ∧ g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨g, hcyc, hP, hA⟩ ↦ hnot (Finset.mem_filter.mpr ⟨hm, g, hcyc, hP, hA⟩)⟩
    dsimp only [term]
    rw [hzero]
    simp
  have hnz_props : ∀ m ∈ nzM,
      (∀ d ∈ m, 2 ≤ d) ∧ Even m.sum ∧ 4 ≤ m.sum ∧ m.sum ≤ n := by
    intro m hm
    obtain ⟨g, rfl, hgP, hgA⟩ := (Finset.mem_filter.mp hm).2
    have h2 : ∀ d ∈ g.cycleType, 2 ≤ d := fun d hd ↦ Equiv.Perm.two_le_of_mem_cycleType hd
    have hsum_eq : g.cycleType.sum = #g.support := g.sum_cycleType
    have heven : Even #g.support := by
      by_contra hodd
      have h0 := card_diff_swapSubgroup_support_eq_zero_of_odd P hodd
      have hpos : 0 < Nat.card {h : Equiv.Perm (Fin n) //
          h ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ h ∉ swapSubgroup P ∧
            #h.support = #g.support} := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨g, hgP, hgA, rfl⟩⟩
      omega
    have hgt2 : ¬ (#g.support ≤ 2) := by
      intro hle
      have h0 := card_diff_swapSubgroup_support_eq_zero_of_le_two P hle
      have hpos : 0 < Nat.card {h : Equiv.Perm (Fin n) //
          h ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ h ∉ swapSubgroup P ∧
            #h.support = #g.support} := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨g, hgP, hgA, rfl⟩⟩
      omega
    have hle_n : #g.support ≤ n :=
      (Finset.card_le_univ g.support).trans_eq (Fintype.card_fin n)
    obtain ⟨k, hk⟩ := heven
    rw [hsum_eq]
    exact ⟨h2, ⟨k, hk⟩, by omega, hle_n⟩
  have hmaps : ∀ m ∈ nzM, m.sum / 2 ∈ Finset.Icc 2 (n / 2) := by
    intro m hm
    obtain ⟨_, _, h4, hle⟩ := hnz_props m hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinner_le : ∀ k ∈ Finset.Icc 2 (n / 2),
      ∑ m ∈ nzM.filter (fun m ↦ m.sum / 2 = k), term m ≤
        ((4096 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := by
    intro k hkIcc
    obtain ⟨hk2, hkn2⟩ := Finset.mem_Icc.mp hkIcc
    have hkn : 2 * k ≤ n := by omega
    have hsub : nzM.filter (fun m ↦ m.sum / 2 = k) ⊆ cycleTypesOfSum (2 * k) := by
      intro m hm
      obtain ⟨hm_nz, hm_div⟩ := Finset.mem_filter.mp hm
      obtain ⟨h2, ⟨r, hr⟩, _, _⟩ := hnz_props m hm_nz
      exact mem_cycleTypesOfSum_iff.mpr ⟨h2, by omega⟩
    have hcard_le : (#(nzM.filter (fun m ↦ m.sum / 2 = k)) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_cycleTypesOfSum_le (2 * k))
    have hterm_le : ∀ m ∈ nzM.filter (fun m ↦ m.sum / 2 = k),
        term m ≤ ((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := by
      intro m hm
      obtain ⟨hm_nz, hm_div⟩ := Finset.mem_filter.mp hm
      obtain ⟨h2, ⟨r, hr⟩, _, _⟩ := hnz_props m hm_nz
      exact cycleType_summand_le P h2 (by omega) hk2 hkn
    calc
      ∑ m ∈ nzM.filter (fun m ↦ m.sum / 2 = k), term m
          ≤ ∑ _m ∈ nzM.filter (fun m ↦ m.sum / 2 = k),
              ((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) :=
            Finset.sum_le_sum hterm_le
      _ = (#(nzM.filter (fun m ↦ m.sum / 2 = k)) : ℝ) *
            (((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 * k) *
            (((2048 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((4096 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := by
            have h4096 : (2 : ℝ) ^ (2 * k) * (2048 * Real.exp 1) ^ (2 * k) =
                (4096 * Real.exp 1) ^ (2 * k) := by
              rw [← mul_pow]; congr 1; ring
            rw [← mul_div_assoc, ← mul_div_assoc, h4096]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  change ∑ m ∈ allM, term m ≤ M / (n : ℝ)
  rw [hsum_nz, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    ∑ k ∈ Finset.Icc 2 (n / 2), ∑ m ∈ nzM.filter (fun m ↦ m.sum / 2 = k), term m
        ≤ ∑ k ∈ Finset.Icc 2 (n / 2),
            ((4096 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) :=
          Finset.sum_le_sum hinner_le
    _ = (∑ k ∈ Finset.Icc 2 (n / 2),
          (4096 * Real.exp 1) ^ (2 * k) / ((2 * k : ℝ) ^ (k - 1))) / (n : ℝ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ M / (n : ℝ) := div_le_div_of_nonneg_right (hM (n / 2)) hn_pos.le

/-! ### 4. Reduction of Random Sylow `2`-Intersections to Swap Subgroups -/

private lemma inter_le_smul_swapSubgroup_iff {α : Type*} [DecidableEq α]
    (P : Sylow 2 (Equiv.Perm α)) (x : Equiv.Perm α) :
    (P : Subgroup (Equiv.Perm α)) ⊓ (↑(x • P) : Subgroup (Equiv.Perm α)) ≤ swapSubgroup (x • P) ↔
      (P : Subgroup (Equiv.Perm α)) ⊓ (↑(x⁻¹ • P) : Subgroup (Equiv.Perm α)) ≤ swapSubgroup P := by
  have hmem_swap (y g : Equiv.Perm α) :
      g ∈ swapSubgroup (y • P) ↔ y⁻¹ * g * y ∈ swapSubgroup P := by
    rw [swapSubgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv]
  constructor
  · intro h k hk
    obtain ⟨hkP, hkx⟩ := Subgroup.mem_inf.mp hk
    rw [mem_smul_sylow_iff, inv_inv] at hkx
    have hmem : x * k * x⁻¹ ∈
        (P : Subgroup (Equiv.Perm α)) ⊓ (↑(x • P) : Subgroup (Equiv.Perm α)) := by
      refine Subgroup.mem_inf.mpr ⟨hkx, (mem_smul_sylow_iff x (x * k * x⁻¹) P).mpr ?_⟩
      simpa [mul_assoc] using hkP
    have hswap := (hmem_swap x (x * k * x⁻¹)).mp (h hmem)
    simpa [mul_assoc] using hswap
  · intro h g hg
    obtain ⟨hgP, hgx⟩ := Subgroup.mem_inf.mp hg
    rw [mem_smul_sylow_iff] at hgx
    have hmem : x⁻¹ * g * x ∈
        (P : Subgroup (Equiv.Perm α)) ⊓ (↑(x⁻¹ • P) : Subgroup (Equiv.Perm α)) := by
      refine Subgroup.mem_inf.mpr ⟨hgx, (mem_smul_sylow_iff x⁻¹ (x⁻¹ * g * x) P).mpr ?_⟩
      simpa [mul_assoc] using hgP
    exact (hmem_swap x g).mpr (h hmem)

private lemma card_not_le_smul_swapSubgroup_eq {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card {x : Equiv.Perm (Fin n) //
      ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
        swapSubgroup (x • P))} =
    Nat.card {x : Equiv.Perm (Fin n) //
      ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
        swapSubgroup P)} := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1⁻¹, by
        intro h
        exact x.2 ((inter_le_smul_swapSubgroup_iff P x.1).mpr h)⟩
      invFun := fun y ↦ ⟨y.1⁻¹, by
        intro h
        exact y.2 (by simpa [inv_inv] using (inter_le_smul_swapSubgroup_iff P y.1⁻¹).mp h)⟩
      left_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      right_inv := fun y ↦ Subtype.ext (inv_inv y.1) }

private lemma inter_eq_swapSubgroup_inter_iff {α : Type*} [DecidableEq α]
    (P : Sylow 2 (Equiv.Perm α)) (x : Equiv.Perm α) :
    (P : Subgroup (Equiv.Perm α)) ⊓ (↑(x • P) : Subgroup (Equiv.Perm α)) =
        swapSubgroup P ⊓ swapSubgroup (x • P) ↔
      ((P : Subgroup (Equiv.Perm α)) ⊓ (↑(x • P) : Subgroup (Equiv.Perm α)) ≤ swapSubgroup P ∧
        (P : Subgroup (Equiv.Perm α)) ⊓ (↑(x • P) : Subgroup (Equiv.Perm α)) ≤
          swapSubgroup (x • P)) := by
  constructor
  · intro h
    rw [h]
    exact ⟨inf_le_left, inf_le_right⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (le_inf h1 h2) (inf_le_inf (swapSubgroup_le P)
      (swapSubgroup_le (x • P)))

private lemma card_not_le_swapSubgroup_le_sum {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card {x : Equiv.Perm (Fin n) //
      ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
        swapSubgroup P)} ≤
    ∑ x : Equiv.Perm (Fin n),
      Nat.card {g : Equiv.Perm (Fin n) //
        g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
          g ∉ swapSubgroup P} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx :
      (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
        swapSubgroup P
  · simp [hx]
  · simp only [hx, not_false_eq_true, ↓reduceIte]
    have hex : ∃ g : Equiv.Perm (Fin n),
        g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
          g ∉ swapSubgroup P := by
      by_contra hnone
      push Not at hnone
      exact hx fun g hg ↦ hnone g hg
    obtain ⟨g, hg, hnotA⟩ := hex
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨g, hg, hnotA⟩⟩

/-- For a uniformly random `x : Equiv.Perm (Fin n)`, the probability that
`P ⊓ x • P ≠ swapSubgroup P ⊓ swapSubgroup (x • P)` is `O(1 / n)`, uniformly in `n ≥ 1` and
`P : Sylow 2 (Equiv.Perm (Fin n))`. -/
theorem exists_prob_inter_ne_swapSubgroup_inter_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
      (Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
            swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        C / (n : ℝ) := by
  classical
  obtain ⟨C, hC_nonneg, hC⟩ := exists_expected_card_inter_diff_swapSubgroup_le
  refine ⟨2 * C, by linarith, fun n hn P ↦ ?_⟩
  have hunion :
      Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
          swapSubgroup P ⊓ swapSubgroup (x • P)} ≤
      2 * Nat.card {x : Equiv.Perm (Fin n) //
        ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
          swapSubgroup P)} := by
    have htwo :
        Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
            swapSubgroup P ⊓ swapSubgroup (x • P)} ≤
        Nat.card {x : Equiv.Perm (Fin n) //
          ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
            swapSubgroup (x • P))} +
        Nat.card {x : Equiv.Perm (Fin n) //
          ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
            swapSubgroup P)} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsub :
          Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦
            (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
              swapSubgroup P ⊓ swapSubgroup (x • P)) ⊆
          Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦
            ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
              swapSubgroup (x • P))) ∪
          Finset.univ.filter (fun x : Equiv.Perm (Fin n) ↦
            ¬ ((P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≤
              swapSubgroup P)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_contra hneither
        push Not at hneither
        exact hx.2 ((inter_eq_swapSubgroup_inter_iff P x).mpr
          ⟨hneither.2 (Finset.mem_univ x), hneither.1 (Finset.mem_univ x)⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_not_le_smul_swapSubgroup_eq P, ← two_mul] at htwo
    exact htwo
  have hmarkov :
      (Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
          swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) ≤
      2 * ∑ x : Equiv.Perm (Fin n),
        (Nat.card {g : Equiv.Perm (Fin n) //
          g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
            g ∉ swapSubgroup P} : ℝ) := by
    have hnat := hunion.trans (Nat.mul_le_mul_left 2 (card_not_le_swapSubgroup_le_sum P))
    exact_mod_cast hnat
  have hG_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
          swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
        ≤ (2 * ∑ x : Equiv.Perm (Fin n),
            (Nat.card {g : Equiv.Perm (Fin n) //
              g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓
                (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
                g ∉ swapSubgroup P} : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
          div_le_div_of_nonneg_right hmarkov hG_pos.le
    _ = 2 * ((∑ x : Equiv.Perm (Fin n),
            (Nat.card {g : Equiv.Perm (Fin n) //
              g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ⊓
                (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ∧
                g ∉ swapSubgroup P} : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := mul_div_assoc _ _ _
    _ ≤ 2 * (C / (n : ℝ)) := mul_le_mul_of_nonneg_left (hC n hn P) (by norm_num)
    _ = (2 * C) / (n : ℝ) := (mul_div_assoc _ _ _).symm

/-- For a uniformly random `x : Equiv.Perm (Fin n)`, the equality
`P ⊓ x • P = swapSubgroup P ⊓ swapSubgroup (x • P)` holds with probability `1 - O(1 / n)`,
uniformly in `n ≥ 1` and `P : Sylow 2 (Equiv.Perm (Fin n))`. -/
theorem exists_prob_inter_eq_swapSubgroup_inter :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
      |(Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) =
            swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) - 1| ≤
        C / (n : ℝ) := by
  classical
  obtain ⟨C, hC_nonneg, hC⟩ := exists_prob_inter_ne_swapSubgroup_inter_le
  refine ⟨C, hC_nonneg, fun n hn P ↦ ?_⟩
  have hcomp_nat :
      Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) =
          swapSubgroup P ⊓ swapSubgroup (x • P)} +
      Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
          swapSubgroup P ⊓ swapSubgroup (x • P)} =
      Fintype.card (Equiv.Perm (Fin n)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  have hcomp :
      (Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) =
          swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) +
      (Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
          swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hcomp_nat
  have hG_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdiff_eq :
      (Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) =
            swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) - 1 =
      -((Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) ≠
            swapSubgroup P ⊓ swapSubgroup (x • P)} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
    have hG_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := hG_pos.ne'
    field_simp [hG_ne]
    linarith
  rw [hdiff_eq, abs_neg, abs_of_nonneg (by positivity)]
  exact hC n hn P

/-- Right-conjugation (`x⁻¹ • P`) companion of `exists_prob_inter_eq_swapSubgroup_inter`: for a
uniformly random `x : Equiv.Perm (Fin n)`, the equality
`P ⊓ x⁻¹ • P = swapSubgroup P ⊓ swapSubgroup (x⁻¹ • P)` holds with probability `1 - O(1 / n)`,
uniformly in `n ≥ 1` and `P : Sylow 2 (Equiv.Perm (Fin n))`. -/
theorem exists_prob_inter_inv_eq_swapSubgroup_inter :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (P : Sylow 2 (Equiv.Perm (Fin n))),
      |(Nat.card {x : Equiv.Perm (Fin n) //
          (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x⁻¹ • P) : Subgroup (Equiv.Perm (Fin n))) =
            swapSubgroup P ⊓ swapSubgroup (x⁻¹ • P)} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) - 1| ≤
        C / (n : ℝ) := by
  obtain ⟨C, hC_nonneg, hC⟩ := exists_prob_inter_eq_swapSubgroup_inter
  refine ⟨C, hC_nonneg, fun n hn P ↦ ?_⟩
  have hcard :
      Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x⁻¹ • P) : Subgroup (Equiv.Perm (Fin n))) =
          swapSubgroup P ⊓ swapSubgroup (x⁻¹ • P)} =
      Nat.card {x : Equiv.Perm (Fin n) //
        (P : Subgroup (Equiv.Perm (Fin n))) ⊓ (↑(x • P) : Subgroup (Equiv.Perm (Fin n))) =
          swapSubgroup P ⊓ swapSubgroup (x • P)} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1⁻¹, x.2⟩
        invFun := fun y ↦ ⟨y.1⁻¹, by simpa [inv_inv] using y.2⟩
        left_inv := fun x ↦ Subtype.ext (inv_inv x.1)
        right_inv := fun y ↦ Subtype.ext (inv_inv y.1) }
  rw [hcard]
  exact hC n hn P

end Papers.arxiv_2506_11609
