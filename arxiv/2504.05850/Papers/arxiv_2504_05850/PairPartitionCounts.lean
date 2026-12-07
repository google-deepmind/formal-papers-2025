module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.PairPartitions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Cardinality Formulas for Spin Pair Partitions

Exact enumeration formulas and recurrences for $\Pi_0^\alpha$, $\Pi_1^\alpha$, and
$\Pi_2^\alpha$ from Sections 4, 5, and 6 of `arXiv:2504.05850v2` (`gft2.tex`).

## Main declarations

* `card_coloredPairPartition_eq_sum_div`: master enumeration of colored pair partitions.
* `card_pairPartition0`, `card_pairPartition0_fin_two`, `card_pairPartition0_fin_four`:
  $|\Pi_0^\alpha| = (|\alpha| - 1)!!$ and small-spin values ($|\alpha| = 2, 4$).
* `card_pairPartition1_eq_sum`, `card_pairPartition1_add_two`:
  $|\Pi_1^\alpha| = \sum_{j=0}^{\lfloor |\alpha|/2 \rfloor} \frac{|\alpha|!}{2^j(|\alpha|-2j)!j!}$
  and two-step recurrence.
* `card_pairPartition2_eq_sum`, `card_pairPartition2_fin_one`, `card_pairPartition2_fin_two`:
  $|\Pi_2^\alpha|$ sum formula over $0 \le j \le \lfloor |\alpha|/2 \rfloor$
  and small-spin values ($|\alpha| = 1, 2$).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(line 473), Section 5 (line 575), and Section 6 (line 719).
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2504_05850

section Cardinality

private theorem sigma_mk_eq_of_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (ha : a₁ = a₂) (hb : HEq b₁ b₂) :
    (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst ha
  cases eq_of_heq hb
  rfl

private theorem prod_heq_of_heq.{u, v} {α₁ α₂ : Type u} {β₁ β₂ : Type v} {a₁ : α₁} {a₂ : α₂}
    {b₁ : β₁} {b₂ : β₂} (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  cases ha
  cases hb
  rfl

private theorem perfectMatching_heq_of_eq {I : Type*} {S₁ S₂ : Finset I} (hS : S₁ = S₂)
    {M₁ : TauCeti.PerfectMatching S₁} {M₂ : TauCeti.PerfectMatching S₂}
    (hval : ∀ (x : I) (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂),
      (M₁.val ⟨x, hx₁⟩ : I) = (M₂.val ⟨x, hx₂⟩ : I)) :
    HEq M₁ M₂ := by
  subst hS
  exact heq_of_eq (Subtype.ext (Equiv.ext fun x => Subtype.ext (hval x.1 x.2 x.2)))

private theorem pi_compl_heq_of_eq {I C : Type*} {S₁ S₂ : Finset I} (hS : S₁ = S₂)
    {f₁ : {x : I // x ∉ S₁} → C} {f₂ : {x : I // x ∉ S₂} → C}
    (hval : ∀ (x : I) (hx₁ : x ∉ S₁) (hx₂ : x ∉ S₂), f₁ ⟨x, hx₁⟩ = f₂ ⟨x, hx₂⟩) :
    HEq f₁ f₂ := by
  subst hS
  exact heq_of_eq (funext fun x => hval x.1 x.2 x.2)

/-- Decomposition of a colored pair partition into its moved-point subset `S`, a perfect matching
on `S`, and a singleton coloring on `I \ S`. -/
def coloredPairPartitionSplitEquiv (I C : Type*) [Fintype I] [DecidableEq I] :
    ColoredPairPartition I C ≃
      Σ S : Finset I, TauCeti.PerfectMatching S × ({x : I // x ∉ S} → C) where
  toFun π :=
    let S : Finset I := Finset.univ.filter fun x => π.pair x ≠ x
    have hiff : ∀ x, π.pair x ∈ S ↔ x ∈ S := by
      intro x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h hx => h (by rw [hx, hx]), fun h hx => h (by rw [← hx, π.apply_apply])⟩
    let M : TauCeti.PerfectMatching S :=
      TauCeti.PerfectMatching.mk (π.pair.subtypePerm hiff)
        (fun x => Subtype.ext (π.apply_apply x.1))
        (fun x h => (Finset.mem_filter.mp x.2).2 (congrArg Subtype.val h))
    let col : {x : I // x ∉ S} → C := fun x =>
      have hx : π.pair x.1 = x.1 := by
        by_contra hne
        exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      Option.get (π.label x.1) ((π.label_isSome_iff x.1).mpr hx)
    ⟨S, M, col⟩
  invFun := fun ⟨S, M, col⟩ =>
    let f : I → I := fun x => if hx : x ∈ S then (M.val ⟨x, hx⟩ : I) else x
    have hf_inv : Function.Involutive f := by
      intro x
      by_cases hx : x ∈ S
      · have hy : (M.val ⟨x, hx⟩ : I) ∈ S := (M.val ⟨x, hx⟩).2
        simp only [f, dite_eq_left hx, dite_eq_left hy]
        exact congrArg Subtype.val (M.apply_apply ⟨x, hx⟩)
      · simp [f, hx]
    let p : Equiv.Perm I := hf_inv.toPerm f
    have hp_fix : ∀ x, p x = x ↔ x ∉ S := by
      intro x
      change f x = x ↔ x ∉ S
      by_cases hx : x ∈ S
      · simp only [f, dite_eq_left hx, hx, not_true_eq_false, iff_false]
        exact fun h => M.apply_ne ⟨x, hx⟩ (Subtype.ext h)
      · simp [f, hx]
    { pair := p
      pair_involutive := fun x => hf_inv.coe_toPerm ▸ hf_inv x
      label := fun x => if hx : x ∈ S then none else some (col ⟨x, hx⟩)
      label_isSome_iff := fun x => by
        rw [hp_fix x]
        by_cases hx : x ∈ S <;> simp [hx] }
  left_inv π := by
    refine ColoredPairPartition.ext (Equiv.ext fun x => ?_) (funext fun x => ?_)
    · dsimp only
      rw [Function.Involutive.coe_toPerm]
      split_ifs with hx
      · simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        exact hx.symm
    · dsimp only
      split_ifs with hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact (π.label_eq_none_of_pair_ne hx).symm
      · exact Option.some_get _
  right_inv := fun ⟨S, M, col⟩ => by
    dsimp only
    have hS : (Finset.univ.filter fun x =>
        (Function.Involutive.toPerm
          (fun y => if hy : y ∈ S then (M.val ⟨y, hy⟩ : I) else y)
          (fun y => by
            by_cases hy : y ∈ S
            · have hz : (M.val ⟨y, hy⟩ : I) ∈ S := (M.val ⟨y, hy⟩).2
              simp only [dite_eq_left hy, dite_eq_left hz]
              exact congrArg Subtype.val (M.apply_apply ⟨y, hy⟩)
            · simp [hy])) x ≠ x) = S := by
      ext x
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change ((if hy : x ∈ S then (M.val ⟨x, hy⟩ : I) else x) ≠ x) ↔ x ∈ S
      by_cases hx : x ∈ S
      · rw [dite_eq_left hx]
        simp only [hx, iff_true]
        exact fun h => M.apply_ne ⟨x, hx⟩ (Subtype.ext h)
      · rw [dite_eq_right hx]
        simp [hx]
    refine sigma_mk_eq_of_eq hS (prod_heq_of_heq
      (perfectMatching_heq_of_eq hS fun x hx₁ hx₂ => ?_)
      (pi_compl_heq_of_eq hS fun x hx₁ hx₂ => ?_))
    · rw [TauCeti.PerfectMatching.val_mk, Equiv.Perm.subtypePerm_apply]
      change (if hy : x ∈ S then (M.val ⟨x, hy⟩ : I) else x) = (M.val ⟨x, hx₂⟩ : I)
      exact dite_eq_left hx₂
    · simp [hx₂]

private theorem card_coloredPairPartition_aux (I C : Type*) [Fintype I] [DecidableEq I]
    [Fintype C] :
    Fintype.card (ColoredPairPartition I C) =
      ∑ m ∈ Finset.range (Fintype.card I + 1),
        (Finset.univ.powersetCard m (α := I)).sum fun S =>
          Fintype.card (TauCeti.PerfectMatching S) * (Fintype.card C) ^ (Fintype.card I - m) := by
  rw [Fintype.card_congr (coloredPairPartitionSplitEquiv I C), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun]
  have hcompl : ∀ S : Finset I,
      Fintype.card {x : I // x ∉ S} = Fintype.card I - S.card := by
    intro S
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  simp_rw [hcompl]
  have hrhs :
      (∑ m ∈ Finset.range (Fintype.card I + 1),
        (Finset.univ.powersetCard m (α := I)).sum fun S =>
          Fintype.card (TauCeti.PerfectMatching S) * (Fintype.card C) ^ (Fintype.card I - m)) =
      ∑ x ∈ (Finset.range (Fintype.card I + 1)).sigma
          (fun m => Finset.univ.powersetCard m (α := I)),
        Fintype.card (TauCeti.PerfectMatching x.2) *
          (Fintype.card C) ^ (Fintype.card I - x.2.card) := by
    calc
      (∑ m ∈ Finset.range (Fintype.card I + 1),
        (Finset.univ.powersetCard m (α := I)).sum fun S =>
          Fintype.card (TauCeti.PerfectMatching S) * (Fintype.card C) ^ (Fintype.card I - m))
        = ∑ m ∈ Finset.range (Fintype.card I + 1),
            (Finset.univ.powersetCard m (α := I)).sum fun S =>
              Fintype.card (TauCeti.PerfectMatching S) *
                (Fintype.card C) ^ (Fintype.card I - S.card) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
      _ = ∑ x ∈ (Finset.range (Fintype.card I + 1)).sigma
            (fun m => Finset.univ.powersetCard m (α := I)),
          Fintype.card (TauCeti.PerfectMatching x.2) *
            (Fintype.card C) ^ (Fintype.card I - x.2.card) :=
          Finset.sum_sigma' (Finset.range (Fintype.card I + 1))
            (fun m => Finset.univ.powersetCard m (α := I))
            (fun _ S => Fintype.card (TauCeti.PerfectMatching S) *
              (Fintype.card C) ^ (Fintype.card I - S.card))
  rw [hrhs]
  refine Finset.sum_bij (fun S _ => ⟨S.card, S⟩) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨Nat.lt_succ_of_le (Finset.card_le_univ S), Finset.subset_univ S, rfl⟩
  · intro S₁ _ S₂ _ h
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  · rintro ⟨m, S⟩ hm
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hm
    exact ⟨S, Finset.mem_univ S, Sigma.ext hm.2.2 (heq_of_eq rfl)⟩
  · intro S _
    rfl

/-- Factorial identity `(2 * j)! = 2 ^ j * j ! * (2 * j - 1)‼`. -/
theorem two_pow_mul_factorial_mul_doubleFactorial (j : ℕ) :
    2 ^ j * j ! * (2 * j - 1)‼ = (2 * j)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h1, Nat.doubleFactorial_add_one (2 * j), h2, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, Nat.factorial_succ]
    calc
      2 ^ j * 2 * ((j + 1) * j !) * ((2 * j + 1) * (2 * j - 1)‼)
        = (2 * j + 1 + 1) * ((2 * j + 1) * (2 ^ j * j ! * (2 * j - 1)‼)) := by ring
      _ = (2 * j + 1 + 1) * ((2 * j + 1) * (2 * j)!) := by rw [ih]

/-- Divisibility `2 ^ j * (n - 2 * j)! * j ! ∣ n !` for `2 * j ≤ n`. -/
theorem pairPartitionTerm_dvd_factorial {n j : ℕ} (hj : 2 * j ≤ n) :
    2 ^ j * (n - 2 * j)! * j ! ∣ n ! := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial hj
  rw [← two_pow_mul_factorial_mul_doubleFactorial j] at hchoose
  refine ⟨n.choose (2 * j) * (2 * j - 1)‼, ?_⟩
  calc
    n ! = n.choose (2 * j) * (2 ^ j * j ! * (2 * j - 1)‼) * (n - 2 * j)! := hchoose.symm
    _ = 2 ^ j * (n - 2 * j)! * j ! * (n.choose (2 * j) * (2 * j - 1)‼) := by ring

/-- Binomial-double-factorial identity
`n.choose (2 * j) * (2 * j - 1)‼ = n ! / (2 ^ j * (n - 2 * j)! * j !)` for `2 * j ≤ n`. -/
theorem choose_two_mul_doubleFactorial_eq_factorial_div {n j : ℕ} (hj : 2 * j ≤ n) :
    n.choose (2 * j) * (2 * j - 1)‼ = n ! / (2 ^ j * (n - 2 * j)! * j !) := by
  have hpos : 0 < 2 ^ j * (n - 2 * j)! * j ! :=
    mul_pos (mul_pos (pow_pos (by omega) j) (Nat.factorial_pos _)) (Nat.factorial_pos j)
  refine (Nat.div_eq_of_eq_mul_left hpos ?_).symm
  have hchoose := Nat.choose_mul_factorial_mul_factorial hj
  rw [← two_pow_mul_factorial_mul_doubleFactorial j] at hchoose
  calc
    n ! = n.choose (2 * j) * (2 ^ j * j ! * (2 * j - 1)‼) * (n - 2 * j)! := hchoose.symm
    _ = n.choose (2 * j) * (2 * j - 1)‼ * (2 ^ j * (n - 2 * j)! * j !) := by ring

/-- Cardinality of `ColoredPairPartition I C` as a binomial-double-factorial sum. -/
theorem card_coloredPairPartition (I C : Type*) [Fintype I] [DecidableEq I] [Fintype C] :
    Fintype.card (ColoredPairPartition I C) =
      ∑ j ∈ Finset.range (Fintype.card I / 2 + 1),
        (Fintype.card I).choose (2 * j) * (2 * j - 1)‼ *
          (Fintype.card C) ^ (Fintype.card I - 2 * j) := by
  rw [card_coloredPairPartition_aux]
  set n := Fintype.card I
  have heven_term : ∀ m,
      (Finset.univ.powersetCard m (α := I)).sum (fun S =>
        Fintype.card (TauCeti.PerfectMatching S) * (Fintype.card C) ^ (n - m)) =
      if Even m then n.choose m * (m - 1)‼ * (Fintype.card C) ^ (n - m) else 0 := by
    intro m
    split_ifs with hm
    · obtain ⟨j, rfl⟩ := hm
      have hconst : ∀ S ∈ Finset.univ.powersetCard (j + j) (α := I),
          Fintype.card (TauCeti.PerfectMatching S) * (Fintype.card C) ^ (n - (j + j)) =
            (2 * j - 1)‼ * (Fintype.card C) ^ (n - (j + j)) := by
        intro S hS
        have hcard : Fintype.card S = 2 * j := by
          rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]
          omega
        rw [TauCeti.card_perfectMatching S hcard]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, smul_eq_mul]
      have hj2 : j + j = 2 * j := by omega
      rw [hj2]
      ring
    · refine Finset.sum_eq_zero fun S hS => ?_
      have hcard : ¬ Even (Fintype.card S) := by
        rwa [Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]
      have : IsEmpty (TauCeti.PerfectMatching S) :=
        @TauCeti.isEmpty_perfectMatching_of_not_even S _ hcard
      simp
  simp_rw [heven_term]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hj' : j < n / 2 + 1 := Finset.mem_range.mp hj
    exact ⟨by omega, ⟨j, by omega⟩⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨j, rfl⟩ := hm.2
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Cardinality of `ColoredPairPartition I C` as a factorial quotient sum. -/
theorem card_coloredPairPartition_eq_sum_div (I C : Type*) [Fintype I] [DecidableEq I]
    [Fintype C] :
    Fintype.card (ColoredPairPartition I C) =
      ∑ j ∈ Finset.range (Fintype.card I / 2 + 1),
        (Fintype.card I)! / (2 ^ j * (Fintype.card I - 2 * j)! * j !) *
          (Fintype.card C) ^ (Fintype.card I - 2 * j) := by
  rw [card_coloredPairPartition]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : 2 * j ≤ Fintype.card I := by
    have := Finset.mem_range.mp hj
    omega
  rw [choose_two_mul_doubleFactorial_eq_factorial_div hjle]

/-- Cardinality of `PairPartition0 I` when `Fintype.card I = 2 * m`. -/
theorem card_pairPartition0 (I : Type*) [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) :
    Fintype.card (PairPartition0 I) = (2 * m - 1)‼ := by
  rw [Fintype.card_congr (pairPartition0Equiv I), TauCeti.card_perfectMatching I hcard]

/-- There is a unique `PairPartition0 (Fin 2)`. -/
theorem card_pairPartition0_fin_two : Fintype.card (PairPartition0 (Fin 2)) = 1 := by
  simpa using card_pairPartition0 (Fin 2) (m := 1) (by simp)

/-- There are `3` elements in `PairPartition0 (Fin 4)`. -/
theorem card_pairPartition0_fin_four : Fintype.card (PairPartition0 (Fin 4)) = 3 := by
  simpa using card_pairPartition0 (Fin 4) (m := 2) (by simp)

/-- Cardinality of `PairPartition1 (Fin n)` as a factorial sum
`∑ j ∈ Finset.range (n / 2 + 1), n ! / (2 ^ j * (n - 2 * j)! * j !)`. -/
theorem card_pairPartition1_eq_sum (n : ℕ) :
    Fintype.card (PairPartition1 (Fin n)) =
      ∑ j ∈ Finset.range (n / 2 + 1), n ! / (2 ^ j * (n - 2 * j)! * j !) := by
  rw [Fintype.card_congr (pairPartition1ColoredEquiv (Fin n)),
    card_coloredPairPartition_eq_sum_div]
  simp

/-- There is `1` element in `PairPartition1 (Fin 0)`. -/
theorem card_pairPartition1_zero : Fintype.card (PairPartition1 (Fin 0)) = 1 := by
  simp [card_pairPartition1_eq_sum]

/-- There is `1` element in `PairPartition1 (Fin 1)`. -/
theorem card_pairPartition1_one : Fintype.card (PairPartition1 (Fin 1)) = 1 := by
  simp [card_pairPartition1_eq_sum]

private theorem pairPartition1_term_rec {n j : ℕ} (hj : 2 * j + 1 ≤ n) :
    (n + 1)! / (2 ^ (j + 1) * ((n + 1) - 2 * (j + 1))! * (j + 1)!) +
      (n + 1) * (n ! / (2 ^ j * (n - 2 * j)! * j !)) =
    (n + 2)! / (2 ^ (j + 1) * ((n + 2) - 2 * (j + 1))! * (j + 1)!) := by
  have hdvd1 := pairPartitionTerm_dvd_factorial (n := n + 1) (j := j + 1) (by omega)
  have hdvd2 := pairPartitionTerm_dvd_factorial (n := n) (j := j) (by omega)
  have hdvd3 := pairPartitionTerm_dvd_factorial (n := n + 2) (j := j + 1) (by omega)
  set D := 2 ^ (j + 1) * ((n + 2) - 2 * (j + 1))! * (j + 1)!
  have hDpos : 0 < D :=
    mul_pos (mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hs1 : (n + 2) - 2 * (j + 1) = n - 2 * j := by omega
  have hs2 : n - 2 * j = ((n + 1) - 2 * (j + 1)) + 1 := by omega
  have hD1 : D = (n - 2 * j) * (2 ^ (j + 1) * ((n + 1) - 2 * (j + 1))! * (j + 1)!) := by
    dsimp [D]
    rw [hs1, hs2, Nat.factorial_succ]
    ring
  have hD2 : D = 2 * (j + 1) * (2 ^ j * (n - 2 * j)! * j !) := by
    dsimp [D]
    rw [hs1, pow_succ, Nat.factorial_succ j]
    ring
  suffices hmul :
      ((n + 1)! / (2 ^ (j + 1) * ((n + 1) - 2 * (j + 1))! * (j + 1)!) +
        (n + 1) * (n ! / (2 ^ j * (n - 2 * j)! * j !))) * D =
      ((n + 2)! / D) * D from
    Nat.eq_of_mul_eq_mul_right hDpos hmul
  rw [Nat.add_mul, Nat.div_mul_cancel hdvd3]
  have t1 : ((n + 1)! / (2 ^ (j + 1) * ((n + 1) - 2 * (j + 1))! * (j + 1)!)) * D =
      (n - 2 * j) * (n + 1)! := by
    rw [hD1, ← mul_assoc, mul_comm _ (n - 2 * j), mul_assoc, Nat.div_mul_cancel hdvd1]
  have t2 : (n + 1) * (n ! / (2 ^ j * (n - 2 * j)! * j !)) * D =
      2 * (j + 1) * (n + 1)! := by
    rw [hD2]
    calc
      (n + 1) * (n ! / (2 ^ j * (n - 2 * j)! * j !)) *
          (2 * (j + 1) * (2 ^ j * (n - 2 * j)! * j !))
        = 2 * (j + 1) * ((n + 1) * ((n ! / (2 ^ j * (n - 2 * j)! * j !)) *
            (2 ^ j * (n - 2 * j)! * j !))) := by ring
      _ = 2 * (j + 1) * ((n + 1) * n !) := by rw [Nat.div_mul_cancel hdvd2]
      _ = 2 * (j + 1) * (n + 1)! := by rw [← Nat.factorial_succ n]
  rw [t1, t2, ← Nat.add_mul]
  have hsum : (n - 2 * j) + 2 * (j + 1) = n + 2 := by omega
  rw [hsum, ← Nat.factorial_succ (n + 1)]

/-- Involutive recurrence for `PairPartition1`:
`a_{n + 2} = a_{n + 1} + (n + 1) * a_n`. -/
theorem card_pairPartition1_add_two (n : ℕ) :
    Fintype.card (PairPartition1 (Fin (n + 2))) =
      Fintype.card (PairPartition1 (Fin (n + 1))) +
        (n + 1) * Fintype.card (PairPartition1 (Fin n)) := by
  simp only [card_pairPartition1_eq_sum]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm]
    have hdiv2 : (2 * m + 2) / 2 = m + 1 := by omega
    have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hdiv0 : (2 * m) / 2 = m := by omega
    rw [hdiv2, hdiv1, hdiv0]
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
    rw [Nat.mul_add (2 * m + 1), Finset.mul_sum]
    have h0_l : (2 * m + 2)! / (2 ^ 0 * (2 * m + 2 - 2 * 0)! * 0!) = 1 := by
      simp [Nat.div_self (Nat.factorial_pos _)]
    have h0_r : (2 * m + 1)! / (2 ^ 0 * (2 * m + 1 - 2 * 0)! * 0!) = 1 := by
      simp [Nat.div_self (Nat.factorial_pos _)]
    have hmid : ∑ j ∈ Finset.range m,
        ((2 * m + 1)! / (2 ^ (j + 1) * (2 * m + 1 - 2 * (j + 1))! * (j + 1)!) +
          (2 * m + 1) * ((2 * m)! / (2 ^ j * (2 * m - 2 * j)! * j !))) =
        ∑ j ∈ Finset.range m,
          (2 * m + 2)! / (2 ^ (j + 1) * (2 * m + 2 - 2 * (j + 1))! * (j + 1)!) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact pairPartition1_term_rec (n := 2 * m) (by have := Finset.mem_range.mp hj; omega)
    have htop : (2 * m + 1) * ((2 * m)! / (2 ^ m * (2 * m - 2 * m)! * m !)) =
        (2 * m + 2)! / (2 ^ (m + 1) * (2 * m + 2 - 2 * (m + 1))! * (m + 1)!) := by
      have hs0 : 2 * m - 2 * m = 0 := by omega
      have hs1 : 2 * m + 2 - 2 * (m + 1) = 0 := by omega
      have hdvd_m := pairPartitionTerm_dvd_factorial (n := 2 * m) (j := m) (by omega)
      have hdvd_m1 := pairPartitionTerm_dvd_factorial (n := 2 * m + 2) (j := m + 1) (by omega)
      have hpos : 0 < 2 ^ (m + 1) * 0! * (m + 1)! :=
        mul_pos (mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      rw [hs0, hs1]
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      rw [Nat.div_mul_cancel (by simpa [hs1] using hdvd_m1)]
      calc
        (2 * m + 1) * ((2 * m)! / (2 ^ m * 0! * m !)) * (2 ^ (m + 1) * 0! * (m + 1)!)
          = (2 * m + 2) * (2 * m + 1) *
              (((2 * m)! / (2 ^ m * 0! * m !)) * (2 ^ m * 0! * m !)) := by
            rw [pow_succ, Nat.factorial_succ m]
            ring
        _ = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
            rw [Nat.div_mul_cancel (by simpa [hs0] using hdvd_m)]
        _ = (2 * m + 2)! := by
            rw [mul_assoc, ← Nat.factorial_succ (2 * m), ← Nat.factorial_succ (2 * m + 1)]
    rw [Finset.sum_add_distrib] at hmid
    omega
  · have hdiv2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hdiv0 : (2 * m + 1) / 2 = m := by omega
    rw [hdiv2, hdiv1, hdiv0]
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1), Finset.mul_sum]
    have h0_l : (2 * m + 1 + 2)! / (2 ^ 0 * (2 * m + 1 + 2 - 2 * 0)! * 0!) = 1 := by
      simp [Nat.div_self (Nat.factorial_pos _)]
    have h0_r : (2 * m + 1 + 1)! / (2 ^ 0 * (2 * m + 1 + 1 - 2 * 0)! * 0!) = 1 := by
      simp [Nat.div_self (Nat.factorial_pos _)]
    have hmid : ∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1 + 1)! / (2 ^ (j + 1) * (2 * m + 1 + 1 - 2 * (j + 1))! * (j + 1)!) +
          (2 * m + 1 + 1) * ((2 * m + 1)! / (2 ^ j * (2 * m + 1 - 2 * j)! * j !))) =
        ∑ j ∈ Finset.range (m + 1),
          (2 * m + 1 + 2)! / (2 ^ (j + 1) * (2 * m + 1 + 2 - 2 * (j + 1))! * (j + 1)!) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact pairPartition1_term_rec (n := 2 * m + 1) (by have := Finset.mem_range.mp hj; omega)
    rw [Finset.sum_add_distrib] at hmid
    omega

/-- Cardinality of `PairPartition2 (Fin n)` as a factorial sum
`∑ j ∈ Finset.range (n / 2 + 1), (n ! / (2 ^ j * (n - 2 * j)! * j !)) * 2 ^ (n - 2 * j)`. -/
theorem card_pairPartition2_eq_sum (n : ℕ) :
    Fintype.card (PairPartition2 (Fin n)) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (n ! / (2 ^ j * (n - 2 * j)! * j !)) * 2 ^ (n - 2 * j) := by
  rw [Fintype.card_congr (pairPartition2ColoredEquiv (Fin n)),
    card_coloredPairPartition_eq_sum_div]
  simp

/-- There are `2` elements in `PairPartition2 (Fin 1)`. -/
theorem card_pairPartition2_fin_one : Fintype.card (PairPartition2 (Fin 1)) = 2 := by
  simp [card_pairPartition2_eq_sum]

/-- There are `5` elements in `PairPartition2 (Fin 2)`. -/
theorem card_pairPartition2_fin_two : Fintype.card (PairPartition2 (Fin 2)) = 5 := by
  simp [card_pairPartition2_eq_sum, Finset.sum_range_succ]

end Cardinality

end Papers.arxiv_2504_05850
