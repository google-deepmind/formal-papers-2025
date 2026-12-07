module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Bijections Between
   Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs", arXiv:2510.26597,
   https://arxiv.org/abs/2510.26597v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26597.AdmissibleWords
public import Papers.arxiv_2510_26597.GeneratingSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumeration of Smirnov Color-Words, Laguerre-Laplace Identification, and Table 1

Formalization of Section 3 (`lem:rec`, `lem:symmetry`, `th:closed`), Section 6.1
(`eq:IE-nonuniform`), and Table 1 (`tab:first_values_S`) of El-Mehdi Mehiri, *Bijections Between
Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs* (`arXiv:2510.26597v2`),
together with the Laguerre-Laplace polynomial identification and exact integer list evaluation.

## Main declarations

- **Lemma 1 (`lem:rec`)**: `Papers.arxiv_2510_26597.fAfter_zero`,
  `Papers.arxiv_2510_26597.fAfter_step`, `Papers.arxiv_2510_26597.fAfterInt`,
  `Papers.arxiv_2510_26597.fAfterInt_zero`, `Papers.arxiv_2510_26597.fAfterInt_step`.
- **Lemma 2 (`lem:symmetry`)**: `Papers.arxiv_2510_26597.endpointColorWordPermEquiv`,
  `Papers.arxiv_2510_26597.fTotal_perm`, `Papers.arxiv_2510_26597.fBal_eq_of_ne`,
  `Papers.arxiv_2510_26597.S_eq_mul_fBal`.
- **Laguerre-Laplace identification**:
  `Papers.arxiv_2510_26597.fTotal_eq_laplaceFunctional`,
  `Papers.arxiv_2510_26597.S_eq_laplaceFunctional`.
- **Theorem 1 (`th:closed`) & Section 6.1 (`eq:IE-nonuniform`)**:
  `Papers.arxiv_2510_26597.adjCount`, `Papers.arxiv_2510_26597.fTotal_eq_zero_of_adjCount_neg`,
  `Papers.arxiv_2510_26597.fTotal_eq_zero_of_adjCount_neg_of_ne`,
  `Papers.arxiv_2510_26597.fTotal_eq_zero_of_adjCount_neg_mul`,
  `Papers.arxiv_2510_26597.fTotal_eq_closed_sum`,
  `Papers.arxiv_2510_26597.fTotal_eq_closed_sum_mul`,
  `Papers.arxiv_2510_26597.SNonuniform_eq_closed_sum`,
  `Papers.arxiv_2510_26597.fTotal_eq_closed_sum_active`,
  `Papers.arxiv_2510_26597.th_closed_zero_count_counterexample`.
- **Table 1 (`tab:first_values_S`)**:
  `Papers.arxiv_2510_26597.S_mul_factorial_pow_eq_listLaplaceEval`,
  `Papers.arxiv_2510_26597.S_one_eq_zero`, `Papers.arxiv_2510_26597.S_two_eq_two`,
  `Papers.arxiv_2510_26597.table_one_row_1`, `Papers.arxiv_2510_26597.table_one_row_2`,
  `Papers.arxiv_2510_26597.table_one_row_3`, `Papers.arxiv_2510_26597.table_one_row_4`,
  `Papers.arxiv_2510_26597.table_one_row_5`, `Papers.arxiv_2510_26597.table_one_values`.

## Source correspondence

- `main.tex`: Section 3, Table 1, and Section 6.1.

## Formalization Notes

In `arXiv:2510.26597v2`, Theorem 1 only assumes `a_i ≥ 0` rather than
`a_i ≥ 1`: when some non-endpoint color has `a_i = 0`, the upper limit `a_i - 1 = -1` under
standard mathematical convention makes the literal sum in Eq. (3) empty (`0`), whereas
`F_m(a_1, ..., a_m; s → r)` can be nonzero (`th_closed_zero_count_counterexample` at `m = 3`,
`a = ![3, 3, 0]`, `s = 0`, `r = 1`, where `fTotal a 0 1 = 1`).
-/

public section

open scoped Nat BigOperators

namespace Papers.arxiv_2510_26597

/-! ### Section 1: Recurrence for Endpoint-Constrained Color-Words (Lemma 1) -/

section Recurrence

private lemma occCount_comp_finCast {m M N : ℕ} (h : M = N) (w : Fin N → Fin m) (i : Fin m) :
    Function.occCount (w ∘ Fin.cast h) i = Function.occCount w i := by subst h; rfl

/-- With zero remaining occurrences after the first letter, there is a unique `AfterColorWord`
if and only if `s = r`. -/
theorem fAfter_zero (m : ℕ) (s r : Fin m) :
    fAfter (fun _ ↦ 0) s r = if s = r then 1 else 0 := by
  rw [fAfter_def]
  have hsum : (∑ _ : Fin m, (0 : ℕ)) + 1 = 1 := by simp
  by_cases hsr : s = r
  · subst hsr
    rw [ite_eq_left rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ ↦ s, rfl, rfl,
      (isSmirnov_comp_finCast hsum (fun _ : Fin 1 ↦ s)).2 (isSmirnov_one _), ?_⟩,
      fun w ↦ AfterColorWord.ext <| funext fun k ↦ ?_⟩
    · intro i
      exact Function.occCount_of_notMem_range _ _ fun ⟨k, _⟩ ↦ by
        have hk : k.1 < 0 := by simpa using k.isLt
        exact absurd hk (Nat.not_lt_zero _)
    · have hk0 : k = 0 := Fin.ext (by have := k.isLt; omega)
      rw [hk0, w.head_eq]
  · rw [ite_eq_right hsr, Fintype.card_eq_zero_iff]
    refine ⟨fun w ↦ ?_⟩
    have hlast0 : Fin.last (∑ _ : Fin m, (0 : ℕ)) = 0 := Fin.ext (by simp)
    exact hsr (w.head_eq.symm.trans (by rw [← hlast0, w.last_eq]))

private lemma sum_update_sub_one {m : ℕ} (a : Fin m → ℕ) {x : Fin m} (hx : 1 ≤ a x) :
    ∑ i : Fin m, Function.update a x (a x - 1) i + 1 = ∑ i : Fin m, a i := by
  have hsum : ∑ i : Fin m, Function.update a x (a x - 1) i =
      (∑ i ∈ Finset.univ.erase x, a i) + (a x - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), Function.update_self, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  have ha_eq : ∑ i : Fin m, a i = (∑ i ∈ Finset.univ.erase x, a i) + a x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_comm]
  omega

private def afterColorWordStepEquiv {m : ℕ} (a : Fin m → ℕ) (ha : 1 ≤ ∑ i, a i) (s r : Fin m) :
    AfterColorWord a s r ≃
      Σ x : {x : Fin m // x ≠ s ∧ 1 ≤ a x},
        AfterColorWord (Function.update a x.1 (a x.1 - 1)) x.1 r :=
  let hlen (x : Fin m) (hx : 1 ≤ a x) :
      (∑ i : Fin m, Function.update a x (a x - 1) i + 1) + 1 = ∑ i : Fin m, a i + 1 := by
    rw [sum_update_sub_one a hx]
  { toFun := fun w ↦
      let h1lt : 1 < ∑ i : Fin m, a i + 1 := by omega
      let pos1 : Fin (∑ i : Fin m, a i + 1) := ⟨1, h1lt⟩
      let x : Fin m := w.word pos1
      have hxs : x ≠ s := by
        have hadj := w.smirnov 0 h1lt
        change w.word 0 ≠ w.word pos1 at hadj; rw [w.head_eq] at hadj; exact hadj.symm
      have hxpos : 1 ≤ a x := by
        have hpos : 0 < Function.occCount (w.word ∘ Fin.succ) x :=
          (Function.occCount_pos _ x).mpr ⟨⟨0, ha⟩, rfl⟩
        rwa [w.occCount_tail x] at hpos
      let tailWord : Fin (∑ i : Fin m, Function.update a x (a x - 1) i + 1) → Fin m :=
        w.word ∘ Fin.succ ∘ Fin.cast (by rw [sum_update_sub_one a hxpos])
      have htail_head : tailWord 0 = x := rfl
      have htail_last : tailWord (Fin.last _) = r := by
        change w.word (Fin.succ (Fin.cast _ (Fin.last _))) = r
        have hlast : Fin.succ (Fin.cast (by rw [sum_update_sub_one a hxpos])
            (Fin.last (∑ i, Function.update a x (a x - 1) i))) = Fin.last (∑ i, a i) := by
          ext; simp [sum_update_sub_one a hxpos]
        rw [hlast, w.last_eq]
      have htail_smirnov : IsSmirnov tailWord :=
        (isSmirnov_comp_finCast _ (w.word ∘ Fin.succ)).2 w.smirnov.comp_succ
      have htail_occ : ∀ i, Function.occCount (tailWord ∘ Fin.succ) i =
          Function.update a x (a x - 1) i := by
        classical
        intro i
        have hsub : ∑ k, Function.update a x (a x - 1) k + 1 = ∑ k, a k :=
          sum_update_sub_one a hxpos
        have hsub'' : ∑ k, Function.update a x (a x - 1) k = ∑ k, a k - 1 := by omega
        have hsum_succ : ∑ k, a k - 1 + 1 = ∑ k, a k := by omega
        let mid : Fin (∑ k, a k - 1 + 1) → Fin m := (w.word ∘ Fin.succ) ∘ Fin.cast hsum_succ
        have hcast : (tailWord ∘ Fin.succ) = (mid ∘ Fin.succ) ∘ Fin.cast hsub'' := by
          ext k; dsimp only [tailWord, mid, Function.comp_def]; congr 1
        rw [hcast, occCount_comp_finCast]
        have hocc := Function.occCount_succ mid i
        have hocc_mid : Function.occCount mid i = Function.occCount (w.word ∘ Fin.succ) i :=
          occCount_comp_finCast hsum_succ (w.word ∘ Fin.succ) i
        have hhead1 : mid 0 = x := rfl
        rw [hocc_mid, hhead1, w.occCount_tail i] at hocc
        rw [Function.update_apply]; split_ifs with hix
        · subst hix; rw [ite_eq_left rfl] at hocc; omega
        · rw [ite_eq_right (Ne.symm hix)] at hocc; omega
      ⟨⟨x, hxs, hxpos⟩, ⟨tailWord, htail_head, htail_last, htail_smirnov, htail_occ⟩⟩
    invFun := fun ⟨⟨x, hxs, hxpos⟩, u⟩ ↦
      let fullWord : Fin (∑ i : Fin m, a i + 1) → Fin m :=
        Fin.cons (α := fun _ ↦ Fin m) s u.word ∘ Fin.cast (hlen x hxpos).symm
      have hfull_head : fullWord 0 = s := rfl
      have hfull_last : fullWord (Fin.last _) = r := by
        change Fin.cons (α := fun _ ↦ Fin m) s u.word (Fin.cast (hlen x hxpos).symm (Fin.last _)) =
          r
        have hlast : Fin.cast (hlen x hxpos).symm (Fin.last (∑ i, a i)) =
            Fin.succ (Fin.last (∑ i, Function.update a x (a x - 1) i)) := by
          ext; simp [sum_update_sub_one a hxpos]
        rw [hlast, Fin.cons_succ, u.last_eq]
      have hfull_smirnov : IsSmirnov fullWord := by
        refine (isSmirnov_comp_finCast (hlen x hxpos).symm
          (Fin.cons (α := fun _ ↦ Fin m) s u.word)).2 ?_
        rw [isSmirnov_cons_iff]; refine ⟨fun h0 ↦ ?_, u.smirnov⟩
        rw [show (⟨0, h0⟩ : Fin (_ + 1)) = 0 from rfl, u.head_eq]; exact hxs.symm
      have hfull_occ : ∀ i, Function.occCount (fullWord ∘ Fin.succ) i = a i := by
        classical
        intro i
        have hsucc : fullWord ∘ Fin.succ =
            u.word ∘ Fin.cast (sum_update_sub_one a hxpos).symm := by
          ext k; dsimp only [fullWord, Function.comp_def]
          have hcast_succ : Fin.cast (hlen x hxpos).symm k.succ =
              Fin.succ (Fin.cast (sum_update_sub_one a hxpos).symm k) := by ext; rfl
          rw [hcast_succ, Fin.cons_succ]
        rw [hsucc, occCount_comp_finCast]
        have hocc := Function.occCount_succ u.word i
        rw [u.head_eq, u.occCount_tail i] at hocc; rw [← hocc]
        by_cases hix : i = x
        · subst hix
          rw [Function.update_self i (a i - 1) a, ite_eq_left rfl]; omega
        · rw [Function.update_of_ne hix, ite_eq_right (Ne.symm hix), add_zero]
      ⟨fullWord, hfull_head, hfull_last, hfull_smirnov, hfull_occ⟩
    left_inv := fun w ↦ by
      apply AfterColorWord.ext; funext ⟨k, hk⟩
      cases k with
      | zero => exact w.head_eq.symm
      | succ k' => rfl
    right_inv := fun ⟨⟨x, hxs, hxpos⟩, u⟩ ↦ by
      have hx_eq : (Fin.cons (α := fun _ ↦ Fin m) s u.word ∘ Fin.cast (hlen x hxpos).symm)
          ⟨1, by omega⟩ = x := by
        have hcast1 : Fin.cast (hlen x hxpos).symm ⟨1, by omega⟩ = Fin.succ 0 := by ext; rfl
        change Fin.cons (α := fun _ ↦ Fin m) s u.word
          (Fin.cast (hlen x hxpos).symm ⟨1, by omega⟩) = x
        rw [hcast1, Fin.cons_succ, u.head_eq]
      refine Sigma.ext (Subtype.ext hx_eq) ?_
      have hheq : ∀ (x₁ x₂ : {x : Fin m // x ≠ s ∧ 1 ≤ a x}) (hx : x₁ = x₂)
          (u₁ : AfterColorWord (Function.update a x₁.1 (a x₁.1 - 1)) x₁.1 r)
          (u₂ : AfterColorWord (Function.update a x₂.1 (a x₂.1 - 1)) x₂.1 r),
          (∀ j, u₁.word j = u₂.word (Fin.cast (by subst hx; rfl) j)) → HEq u₁ u₂ :=
        fun x₁ x₂ hx u₁ u₂ hu ↦ by subst hx; exact heq_of_eq (AfterColorWord.ext (funext hu))
      refine hheq _ _ (Subtype.ext hx_eq) _ u fun j ↦ ?_
      have hcast_eq : ∀ {K N M : ℕ} (h1 : N + 1 = M + 1) (h2 : K = M) (k : Fin K),
          Fin.cast h1.symm (Fin.succ (Fin.cast h2 k)) =
            Fin.succ (Fin.cast (h2.trans (Nat.succ.inj h1).symm) k) := by
        intro K N M h1 h2 k; ext; rfl
      dsimp only [Function.comp_def]
      change Fin.cons (α := fun _ ↦ Fin m) s u.word
          (Fin.cast (hlen x hxpos).symm (Fin.succ (Fin.cast _ j))) = u.word (Fin.cast _ j)
      rw [hcast_eq (hlen x hxpos) _ j, Fin.cons_succ] }

/-- Second-letter recurrence for `fAfter`: for `1 ≤ ∑ i, a i`, decomposing an `AfterColorWord`
by its second letter yields the sum over colors `x ≠ s` with `1 ≤ a x`. -/
theorem fAfter_step {m : ℕ} (a : Fin m → ℕ) (ha : 1 ≤ ∑ i, a i) (s r : Fin m) :
    fAfter a s r =
      ∑ x ∈ Finset.univ.erase s,
        if 1 ≤ a x then fAfter (Function.update a x (a x - 1)) x r else 0 := by
  classical
  rw [fAfter_def, Fintype.card_congr (afterColorWordStepEquiv a ha s r), Fintype.card_sigma]
  simp_rw [← fAfter_def]
  let S : Finset (Fin m) := (Finset.univ.erase s).filter (fun x ↦ 1 ≤ a x)
  have hsub :
      (∑ x : {x : Fin m // x ≠ s ∧ 1 ≤ a x},
        fAfter (Function.update a x.1 (a x.1 - 1)) x.1 r) =
      ∑ x ∈ S, fAfter (Function.update a x (a x - 1)) x r := by
    let e : {x : Fin m // x ≠ s ∧ 1 ≤ a x} ≃ S :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩, x.2.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp (Finset.mem_filter.mp x.2).1).1,
          (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort S]; exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsub, Finset.sum_filter]

/-- Integer-indexed extension of `fAfter` returning `0` whenever any coordinate of `a` is
negative. -/
noncomputable def fAfterInt (m : ℕ) (a : Fin m → ℤ) (s r : Fin m) : ℕ :=
  if _ : ∀ i, 0 ≤ a i then fAfter (fun i ↦ (a i).toNat) s r else 0

/-- Definitional unfolding of `fAfterInt`. -/
theorem fAfterInt_def (m : ℕ) (a : Fin m → ℤ) (s r : Fin m) :
    fAfterInt m a s r = if _ : ∀ i, 0 ≤ a i then fAfter (fun i ↦ (a i).toNat) s r else 0 := by
  rw [fAfterInt]

/-- Base value of `fAfterInt` at the zero multiplicity vector: `1` if `s = r` and `0`
otherwise. -/
theorem fAfterInt_zero (m : ℕ) (s r : Fin m) :
    fAfterInt m (fun _ ↦ 0) s r = if s = r then 1 else 0 := by
  rw [fAfterInt_def, dite_eq_left (fun _ ↦ le_rfl)]; exact fAfter_zero m s r

/-- Second-letter recurrence for `fAfterInt` when `1 ≤ ∑ i, a i`, with out-of-range terms
contributing `0` automatically. -/
theorem fAfterInt_step {m : ℕ} (a : Fin m → ℕ) (ha : 1 ≤ ∑ i, a i) (s r : Fin m) :
    fAfterInt m (fun i ↦ (a i : ℤ)) s r =
      ∑ x ∈ Finset.univ.erase s,
        fAfterInt m (fun i ↦ (a i : ℤ) - if i = x then 1 else 0) x r := by
  rw [fAfterInt_def, dite_eq_left (fun i ↦ Int.natCast_nonneg (a i))]
  have hcast : (fun i : Fin m ↦ ((a i : ℤ)).toNat) = a := funext fun i ↦ Int.toNat_natCast (a i)
  rw [hcast, fAfter_step a ha s r]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fAfterInt_def]
  by_cases hx : 1 ≤ a x
  · have hnonneg : ∀ i : Fin m, 0 ≤ (a i : ℤ) - if i = x then 1 else 0 := fun i ↦ by
      by_cases hix : i = x
      · subst hix; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hix]; omega
    rw [ite_eq_left hx, dite_eq_left hnonneg]
    congr 1; funext i; rw [Function.update_apply]; split_ifs with hix
    · subst hix; omega
    · simp
  · rw [ite_eq_right hx, dite_eq_right (fun hnonneg ↦ by
      have hx0 : 0 ≤ (a x : ℤ) - if x = x then 1 else 0 := hnonneg x
      simp only [ite_true] at hx0; omega)]

end Recurrence

/-! ### Section 2: Endpoint Symmetry (Lemma 2) -/

section Symmetry

/-- Relabeling all colors of an `EndpointColorWord` by a permutation `σ : Equiv.Perm (Fin m)`
yields a bijection between endpoint-constrained color-word sets. -/
def endpointColorWordPermEquiv {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (s r : Fin m) :
    EndpointColorWord a s r ≃ EndpointColorWord (a ∘ σ.symm) (σ s) (σ r) :=
  let hsum : (∑ j : Fin m, (a ∘ σ.symm) j) = ∑ j : Fin m, a j := Equiv.sum_comp σ.symm a
  { toFun := fun w ↦
      { word := (σ ∘ w.word) ∘ Fin.cast hsum
        occCount_eq := fun i ↦ by
          classical
          rw [occCount_comp_finCast hsum (σ ∘ w.word) i, Function.occCount_eq_card_filter,
            Function.comp_def]
          have hfilt : (Finset.univ.filter fun k ↦ σ (w.word k) = i) =
              Finset.univ.filter fun k ↦ w.word k = σ.symm i := by
            ext k; rw [Finset.mem_filter, Finset.mem_filter]
            exact and_congr_right fun _ ↦ (σ.eq_symm_apply).symm
          rw [hfilt, ← Function.occCount_eq_card_filter, w.occCount_eq (σ.symm i)]; rfl
        smirnov := ((isSmirnov_comp_finCast hsum w.word).2 w.smirnov).comp_injective σ.injective
        endpoints := by
          obtain ⟨h0, hs, hr⟩ := w.endpoints
          refine ⟨hsum ▸ h0, ?_, ?_⟩
          · change σ (w.word (Fin.cast hsum ⟨0, hsum ▸ h0⟩)) = σ s
            rw [show Fin.cast hsum ⟨0, hsum ▸ h0⟩ = ⟨0, h0⟩ from rfl, hs]
          · change σ (w.word (Fin.cast hsum ⟨∑ i, (a ∘ σ.symm) i - 1, _⟩)) = σ r
            have hcast : Fin.cast hsum ⟨∑ i, (a ∘ σ.symm) i - 1,
                Nat.sub_lt (hsum ▸ h0) zero_lt_one⟩ =
                ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ := by
              ext; dsimp only [Fin.val_cast]; rw [hsum]
            rw [hcast, hr] }
    invFun := fun w ↦
      { word := (σ.symm ∘ w.word) ∘ Fin.cast hsum.symm
        occCount_eq := fun i ↦ by
          classical
          rw [occCount_comp_finCast hsum.symm (σ.symm ∘ w.word) i]
          have hocc_sub :
              Function.occCount (σ.symm ∘ w.word) i = Function.occCount w.word (σ i) := by
            rw [Function.occCount_eq_card_filter, Function.occCount_eq_card_filter]
            refine congrArg Finset.card (Finset.ext fun k ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              Equiv.symm_apply_eq]
          rw [hocc_sub]
          simpa only [Function.comp_def, Equiv.symm_apply_apply] using w.occCount_eq (σ i)
        smirnov :=
          ((isSmirnov_comp_finCast hsum.symm w.word).2 w.smirnov).comp_injective σ.symm.injective
        endpoints := by
          obtain ⟨h0, hs, hr⟩ := w.endpoints
          refine ⟨hsum ▸ h0, ?_, ?_⟩
          · change σ.symm (w.word (Fin.cast hsum.symm ⟨0, hsum ▸ h0⟩)) = s
            rw [show Fin.cast hsum.symm ⟨0, hsum ▸ h0⟩ = ⟨0, h0⟩ from rfl, hs, σ.symm_apply_apply]
          · change σ.symm (w.word (Fin.cast hsum.symm ⟨∑ i, a i - 1, _⟩)) = r
            have hcast : Fin.cast hsum.symm ⟨∑ i, a i - 1, Nat.sub_lt (hsum ▸ h0) zero_lt_one⟩ =
                ⟨∑ i, (a ∘ σ.symm) i - 1, Nat.sub_lt h0 zero_lt_one⟩ := by
              ext; dsimp only [Fin.val_cast]; rw [hsum]
            rw [hcast, hr, σ.symm_apply_apply] }
    left_inv := fun w ↦ by apply EndpointColorWord.ext; funext k; simp [Function.comp_def]
    right_inv := fun w ↦ by apply EndpointColorWord.ext; funext k; simp [Function.comp_def] }

/-- Color permutation invariance of `fTotal`: `fTotal a s r = fTotal (a ∘ σ.symm) (σ s) (σ r)`. -/
theorem fTotal_perm {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (s r : Fin m) :
    fTotal a s r = fTotal (a ∘ σ.symm) (σ s) (σ r) := by
  rw [fTotal_def, fTotal_def]
  exact Fintype.card_congr (endpointColorWordPermEquiv a σ s r)

private def permTwoPairs {m : ℕ} (s r s' r' : Fin m) : Equiv.Perm (Fin m) :=
  let τ : Equiv.Perm (Fin m) := Equiv.swap s s'
  let ρ : Equiv.Perm (Fin m) := Equiv.swap (τ r) r'
  ρ * τ

private lemma permTwoPairs_fst {m : ℕ} {s r s' r' : Fin m} (hsr : s ≠ r) (hsr' : s' ≠ r') :
    permTwoPairs s r s' r' s = s' := by
  dsimp only [permTwoPairs, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_left]
  have hne : s' ≠ Equiv.swap s s' r := fun h ↦
    hsr ((Equiv.swap s s').injective (h.symm.trans (Equiv.swap_apply_left s s').symm)).symm
  exact Equiv.swap_apply_of_ne_of_ne hne hsr'

private lemma permTwoPairs_snd {m : ℕ} (s r s' r' : Fin m) :
    permTwoPairs s r s' r' r = r' := by
  dsimp only [permTwoPairs, Equiv.Perm.mul_apply]
  exact Equiv.swap_apply_left _ _

/-- Endpoint symmetry in the balanced case: `fBal m n s r` takes the same value on all ordered
pairs `(s, r)` of distinct colors. -/
theorem fBal_eq_of_ne {m n : ℕ} {s r s' r' : Fin m} (hsr : s ≠ r)
    (hsr' : s' ≠ r') : fBal m n s r = fBal m n s' r' := by
  rw [fBal_def, fBal_def]
  let σ := permTwoPairs s r s' r'
  have h := fTotal_perm (m := m) (fun _ ↦ n) σ s r
  rw [permTwoPairs_fst hsr hsr', permTwoPairs_snd s r s' r'] at h
  exact h

/-- Balanced endpoint factor reduction: `S m n = m * (m - 1) * fBal m n 0 1` for all `2 ≤ m` and
`1 ≤ n`. -/
theorem S_eq_mul_fBal {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    S m n = m * (m - 1) * fBal m n ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [S_eq_sum_fBal m n (by omega) hn]
  let s0 : Fin m := ⟨0, by omega⟩
  let r0 : Fin m := ⟨1, by omega⟩
  have h01 : s0 ≠ r0 := by
    intro h
    have hval := congrArg Fin.val h
    simp [s0, r0] at hval
  have hrow : ∀ s : Fin m, (∑ r : Fin m, if s ≠ r then fBal m n s r else 0) =
      (m - 1) * fBal m n s0 r0 := fun s ↦ by
    have hcongr : (∑ r : Fin m, if s ≠ r then fBal m n s r else 0) =
        ∑ r ∈ Finset.univ.erase s, fBal m n s0 r0 := by
      rw [← Finset.sum_filter (p := fun r ↦ s ≠ r)]
      have hfilt : (Finset.univ.filter fun r : Fin m ↦ s ≠ r) = Finset.univ.erase s := by
        ext r; simp [ne_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      exact fBal_eq_of_ne (Finset.mem_erase.mp hr).1.symm h01
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin,
      smul_eq_mul]
  simp_rw [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

end Symmetry

/-! ### Section 3: Laguerre-Laplace Identification -/

section LaguerreLaplace

private lemma lagFactor_split_pred {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (hc : c ≤ 1) :
    lagFactor (n + 1) (c + 1) = lagFactor n c - lagFactor n (c + 1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · rw [lagFactor_one_of_ne_zero (by omega), lagFactor_zero_of_ne_zero (by omega),
      lagFactor_one_of_ne_zero (by omega), lagQ_succ hn]
  · rw [lagFactor_two_of_ne_zero (by omega), lagFactor_one_of_ne_zero (by omega),
      lagFactor_two_of_ne_zero (by omega), lagR_succ hn]

private lemma lagFactor_eq_sub_derivative {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (hc : c ≤ 1) :
    lagFactor (n + 1) (c + 1) = lagFactor n c - Polynomial.derivative (lagFactor n c) := by
  rw [lagFactor_split_pred hn c hc]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · rw [derivative_lagFactor_zero]
  · rw [derivative_lagFactor_one]

private lemma prod_lagFactor_drop_one {m : ℕ} (b : Fin (m + 1) → ℕ) (s r : Fin (m + 1))
    (hs : b s = 1) :
    (∏ i : Fin (m + 1),
        lagFactor (b i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) =
      if s = r then 0 else
        ∏ i : Fin m, lagFactor (b (s.succAbove i)) (if s.succAbove i = r then 1 else 0) := by
  rw [Fin.prod_univ_succAbove
    (fun i ↦ lagFactor (b i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) s, hs]
  by_cases hsr : s = r
  · subst hsr; simp [lagFactor_one_two]
  · simp [hsr, lagFactor_one_one, Fin.succAbove_ne]

private lemma fTotal_one_eq_zero_of_same {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (s : Fin m) (hs1 : a s = 1) :
    fTotal a s s = 0 := by
  rw [fTotal_def, Fintype.card_eq_zero_iff]
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨h0, hstart, hlast⟩ := w.endpoints
  have hsum2 : 2 ≤ ∑ i, a i := by
    let j0 : Fin m := ⟨if s.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hj0 : j0 ≠ s := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j0] at this; split_ifs at this <;> omega
    have h1 : 1 ≤ ∑ i ∈ Finset.univ.erase s, a i :=
      le_trans (ha j0) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩))
    rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ s)]
    omega
  have hne : (⟨0, h0⟩ : Fin (∑ i, a i)) ≠ ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp only at this; omega
  have hlt := Function.occCount_lt_of_comp
    (⟨fun (_ : Fin 1) ↦ ⟨0, h0⟩, fun x y _ ↦ Fin.ext (by omega)⟩ : Fin 1 ↪ Fin (∑ i, a i))
    (fun _ ↦ hstart) hlast (fun _ ↦ hne)
  rw [w.occCount_eq s, hs1] at hlt
  have hocc1 : Function.occCount (fun _ : Fin 1 ↦ s) s = 1 := by
    simp [Function.occCount_eq_sum]
  rw [hocc1] at hlt
  omega

private lemma fTotal_step_by_second {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (s r : Fin m) (hs2 : 2 ≤ a s) :
    fTotal a s r =
      ∑ x ∈ Finset.univ.erase s, fTotal (Function.update a s (a s - 1)) x r := by
  let a' := Function.update a s (a s - 1)
  have ha' : ∀ i, 1 ≤ a' i := fun i ↦ by
    dsimp only [a']; rw [Function.update_apply]
    split_ifs <;> [exact Nat.le_sub_one_of_lt hs2; exact ha i]
  have ha'_eq : a' = fun i ↦ a i - if i = s then 1 else 0 := by
    funext i; dsimp only [a']; rw [Function.update_apply]; split_ifs with his
    · subst his; rfl
    · simp
  have ha1 : 1 ≤ ∑ i, a' i :=
    le_trans (ha' s) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))
  rw [fTotal_eq_fAfter a s r (ha s), ← ha'_eq, fAfter_step a' ha1 s r]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ite_eq_left (ha' x), fTotal_eq_fAfter a' x r (ha' x)]
  congr 1; funext i; rw [Function.update_apply]
  split_ifs with hix
  · subst hix; rfl
  · simp

private lemma fTotal_two_one_eq_zero {a : Fin 2 → ℕ} {s r : Fin 2}
    (hs1 : a s = 1) (hsr : s ≠ r) (hr2 : 2 ≤ a r) :
    fTotal a s r = 0 := by
  rw [fTotal_def, Fintype.card_eq_zero_iff]
  refine ⟨fun w ↦ ?_⟩
  have hsum : ∑ i : Fin 2, a i = a s + a r := by
    rw [Fin.sum_univ_two]; fin_cases s <;> fin_cases r <;> simp_all; omega
  have hlt : 2 < ∑ i : Fin 2, a i := by omega
  obtain ⟨h0, hstart, _⟩ := w.endpoints
  have hsr_val : s.1 ≠ r.1 := fun h ↦ hsr (Fin.ext h)
  have hpos1 : w.word ⟨1, by omega⟩ = r := by
    have hadj := w.smirnov 0 (by omega)
    change w.word ⟨0, h0⟩ ≠ w.word ⟨1, by omega⟩ at hadj
    rw [hstart] at hadj
    have hne : (w.word ⟨1, by omega⟩).1 ≠ s.1 := fun h ↦ hadj (Fin.ext h).symm
    exact Fin.ext (by have := (w.word ⟨1, by omega⟩).isLt; have := s.isLt; have := r.isLt; omega)
  have hpos2 : w.word ⟨2, hlt⟩ = s := by
    have hadj := w.smirnov 1 hlt
    change w.word ⟨1, by omega⟩ ≠ w.word ⟨2, hlt⟩ at hadj
    rw [hpos1] at hadj
    have hne : (w.word ⟨2, hlt⟩).1 ≠ r.1 := fun h ↦ hadj (Fin.ext h).symm
    exact Fin.ext (by have := (w.word ⟨2, hlt⟩).isLt; have := s.isLt; have := r.isLt; omega)
  have hocc_lt := Function.occCount_lt_of_comp
    (⟨fun (_ : Fin 1) ↦ ⟨0, h0⟩, fun x y _ ↦ Fin.ext (by omega)⟩ : Fin 1 ↪ Fin (∑ i, a i))
    (fun _ ↦ hstart) hpos2 (fun _ h ↦ by have := congrArg Fin.val h; simp at this)
  have hocc1 : Function.occCount (fun _ : Fin 1 ↦ s) s = 1 := by
    simp [Function.occCount_eq_sum]
  rw [w.occCount_eq s, hs1, hocc1] at hocc_lt
  omega

private lemma fTotal_two_one_one {a : Fin 2 → ℕ} {s r : Fin 2} (hs1 : a s = 1) (hr1 : a r = 1)
    (hsr : s ≠ r) : fTotal a s r = 1 := by
  have hsum : ∑ i : Fin 2, a i = 2 := by
    rw [Fin.sum_univ_two]; fin_cases s <;> fin_cases r <;> simp_all
  rw [fTotal_def, Fintype.card_eq_one_iff]
  let w0Word : Fin (∑ i : Fin 2, a i) → Fin 2 := fun k ↦ if k.1 = 0 then s else r
  have hw0_occ : ∀ i : Fin 2, Function.occCount w0Word i = a i := fun i ↦ by
    classical
    rw [Function.occCount_eq_sum]
    have hsplit : (∑ k : Fin (∑ j, a j), if w0Word k = i then 1 else 0) =
        ∑ k : Fin 2, if w0Word (Fin.cast hsum.symm k) = i then 1 else 0 :=
      Fintype.sum_equiv (finCongr hsum) _ _ (fun _ ↦ rfl)
    rw [hsplit, Fin.sum_univ_two]
    dsimp only [w0Word]
    fin_cases s <;> fin_cases r <;> fin_cases i <;> simp_all [Fin.val_cast]
  have hw0_smirnov : IsSmirnov w0Word := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    change (if (0 : ℕ) = 0 then s else r) ≠ if (1 : ℕ) = 0 then s else r
    simpa using hsr
  have hw0_end : ∃ h0 : 0 < ∑ i, a i,
      w0Word ⟨0, h0⟩ = s ∧ w0Word ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ = r :=
    ⟨by omega, by simp [w0Word], by simp [w0Word, hsum]⟩
  refine ⟨⟨w0Word, hw0_occ, hw0_smirnov, hw0_end⟩,
    fun w ↦ EndpointColorWord.ext <| funext fun k ↦ ?_⟩
  obtain ⟨h0, hstart, hlast⟩ := w.endpoints
  rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
  · have hk' : k = ⟨0, h0⟩ := Fin.ext hk0
    rw [hk', hstart]; simp [w0Word]
  · have hk' : k = ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [hk', hlast]; simp [w0Word, hsum]

private noncomputable def succAboveSubtypeEquiv {m : ℕ} (s : Fin (m + 1)) :
    Fin m ≃ {x : Fin (m + 1) // x ≠ s} where
  toFun i := ⟨s.succAbove i, Fin.succAbove_ne s i⟩
  invFun x := Classical.choose (Fin.exists_succAbove_eq x.2)
  left_inv i := Fin.succAbove_right_injective
    (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne s i)))
  right_inv x := Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq x.2))

private lemma fTotal_one_step {m : ℕ} (a : Fin (m + 1) → ℕ) (ha : ∀ i, 1 ≤ a i)
    {s r : Fin (m + 1)} (hs1 : a s = 1) (hsr : s ≠ r) :
    let r' : Fin m := (succAboveSubtypeEquiv s).symm ⟨r, Ne.symm hsr⟩
    fTotal a s r =
      ∑ i : Fin m, fTotal (fun j : Fin m ↦ a (s.succAbove j)) i r' := by
  intro r'
  let b : Fin m → ℕ := fun j ↦ a (s.succAbove j)
  have hb : ∀ j, 1 ≤ b j := fun j ↦ ha (s.succAbove j)
  let eDrop : Fin m ≃ {x : Fin (m + 1) // x ≠ s} := succAboveSubtypeEquiv s
  have heDrop_symm (x : {x : Fin (m + 1) // x ≠ s}) : s.succAbove (eDrop.symm x) = x.1 :=
    congrArg Subtype.val (eDrop.apply_symm_apply x)
  have hr' : s.succAbove r' = r := heDrop_symm ⟨r, Ne.symm hsr⟩
  let tailVec : Fin (m + 1) → ℕ := fun i ↦ a i - if i = s then 1 else 0
  have hsum_b' : ∑ j : Fin m, b j = ∑ i : Fin (m + 1), tailVec i := by
    dsimp only [tailVec]
    rw [Fin.sum_univ_succAbove (fun i ↦ a i - if i = s then 1 else 0) s]
    simp only [ite_true, hs1, Nat.sub_self, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ite_eq_right (Fin.succAbove_ne s j), Nat.sub_zero]
  have h1 : 1 ≤ ∑ j : Fin m, b j :=
    le_trans (hb r') (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r'))
  have ha1 : 1 ≤ ∑ i : Fin (m + 1), tailVec i := hsum_b' ▸ h1
  have htail_s : tailVec s = 0 := by simp [tailVec, hs1]
  have htail_ne : ∀ j : Fin m, tailVec (s.succAbove j) = b j := fun j ↦ by
    simp [tailVec, b, Fin.succAbove_ne s j]
  have hequiv : AfterColorWord tailVec s r ≃ Σ i : Fin m, EndpointColorWord b i r' :=
    let toF : AfterColorWord tailVec s r → Σ i : Fin m, EndpointColorWord b i r' := fun w ↦
      let pos1 : Fin (∑ i, tailVec i + 1) := ⟨1, by omega⟩
      let x : Fin (m + 1) := w.word pos1
      have hxs : x ≠ s := by
        have hadj := w.smirnov 0 (by omega)
        change w.word 0 ≠ w.word pos1 at hadj; rw [w.head_eq] at hadj; exact hadj.symm
      let i0 : Fin m := eDrop.symm ⟨x, hxs⟩
      have hi0 : s.succAbove i0 = x := heDrop_symm ⟨x, hxs⟩
      have htail_word :
          ∀ k : Fin (∑ j : Fin m, b j), (w.word (Fin.succ (Fin.cast hsum_b' k))) ≠ s :=
        fun k hk ↦ by
          have hpos : 0 < Function.occCount (w.word ∘ Fin.succ) s :=
            (Function.occCount_pos _ s).mpr ⟨Fin.cast hsum_b' k, hk⟩
          rw [w.occCount_tail s, htail_s] at hpos; omega
      let wB : Fin (∑ j : Fin m, b j) → Fin m :=
        fun k ↦ eDrop.symm ⟨w.word (Fin.succ (Fin.cast hsum_b' k)), htail_word k⟩
      have hwB_succ : ∀ k, s.succAbove (wB k) = w.word (Fin.succ (Fin.cast hsum_b' k)) :=
        fun k ↦ heDrop_symm ⟨w.word (Fin.succ (Fin.cast hsum_b' k)), htail_word k⟩
      have hwB_occ : ∀ j : Fin m, Function.occCount wB j = b j := fun j ↦ by
        classical
        rw [Function.occCount_eq_card_filter]
        have hfilt : (Finset.univ.filter fun k ↦ wB k = j) =
            Finset.univ.filter fun k ↦ w.word (Fin.succ (Fin.cast hsum_b' k)) = s.succAbove j := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ by rw [← hwB_succ k, h],
            fun h ↦ Fin.succAbove_right_injective (p := s) (by rw [hwB_succ k, h])⟩
        rw [hfilt, ← Function.occCount_eq_card_filter]
        change Function.occCount ((w.word ∘ Fin.succ) ∘ Fin.cast hsum_b') (s.succAbove j) = b j
        rw [occCount_comp_finCast, w.occCount_tail, htail_ne j]
      have hwB_smirnov : IsSmirnov wB := fun k hk heq ↦ by
        have h1' := congrArg s.succAbove heq; rw [hwB_succ, hwB_succ] at h1'
        have hadj := w.smirnov (k + 1) (by omega)
        have hidx1 : (⟨k + 1, by omega⟩ : Fin (∑ i, tailVec i + 1)) =
            Fin.succ (Fin.cast hsum_b' ⟨k, by omega⟩) := by ext; rfl
        have hidx2 : (⟨k + 1 + 1, by omega⟩ : Fin (∑ i, tailVec i + 1)) =
            Fin.succ (Fin.cast hsum_b' ⟨k + 1, hk⟩) := by ext; rfl
        rw [hidx1, hidx2] at hadj; exact hadj h1'
      have hwB_end : ∃ h0 : 0 < ∑ j, b j,
          wB ⟨0, h0⟩ = i0 ∧ wB ⟨∑ j, b j - 1, Nat.sub_lt h0 zero_lt_one⟩ = r' := by
        refine ⟨h1, ?_, ?_⟩
        · apply Fin.succAbove_right_injective (p := s); rw [hwB_succ, hi0]; rfl
        · apply Fin.succAbove_right_injective (p := s); rw [hwB_succ, hr']
          have hlast : Fin.succ (Fin.cast hsum_b' ⟨∑ j, b j - 1, Nat.sub_lt h1 zero_lt_one⟩) =
              Fin.last (∑ i, tailVec i) := by ext; dsimp; omega
          rw [hlast, w.last_eq]
      ⟨i0, ⟨wB, hwB_occ, hwB_smirnov, hwB_end⟩⟩
    let invF : (Σ i : Fin m, EndpointColorWord b i r') → AfterColorWord tailVec s r := fun ⟨_, u⟩ ↦
      let fullTail : Fin (∑ i, tailVec i) → Fin (m + 1) :=
        fun k ↦ s.succAbove (u.word (Fin.cast hsum_b'.symm k))
      let fullWord : Fin (∑ i, tailVec i + 1) → Fin (m + 1) :=
        Fin.cons (α := fun _ ↦ Fin (m + 1)) s fullTail
      have hfull_head : fullWord 0 = s := Fin.cons_zero _ _
      have hfull_last : fullWord (Fin.last _) = r := by
        have hlast : Fin.last (∑ i, tailVec i) =
            Fin.succ ⟨∑ i, tailVec i - 1, Nat.sub_lt ha1 zero_lt_one⟩ := by ext; dsimp; omega
        rw [hlast]
        change Fin.cons (α := fun _ ↦ Fin (m + 1)) s fullTail
          (Fin.succ ⟨∑ i, tailVec i - 1, _⟩) = r
        rw [Fin.cons_succ]; dsimp only [fullTail]
        obtain ⟨h0, _, hlast_u⟩ := u.endpoints
        have hcast : Fin.cast hsum_b'.symm ⟨∑ i, tailVec i - 1, Nat.sub_lt ha1 zero_lt_one⟩ =
            ⟨∑ j, b j - 1, Nat.sub_lt h0 zero_lt_one⟩ := by ext; dsimp; omega
        rw [hcast, hlast_u, hr']
      have hfull_smirnov : IsSmirnov fullWord := by
        rw [isSmirnov_cons_iff]; refine ⟨fun _ ↦ (Fin.succAbove_ne s _).symm, ?_⟩
        exact (isSmirnov_comp_finCast hsum_b'.symm (s.succAbove ∘ u.word)).2
          (u.smirnov.comp_injective Fin.succAbove_right_injective)
      have hfull_occ : ∀ i, Function.occCount (fullWord ∘ Fin.succ) i = tailVec i := by
        classical
        intro i
        have hcomp : fullWord ∘ Fin.succ =
            (fun j ↦ s.succAbove (u.word j)) ∘ Fin.cast hsum_b'.symm := rfl
        rw [hcomp, occCount_comp_finCast]
        by_cases his : i = s
        · subst his; rw [htail_s]
          exact Function.occCount_of_notMem_range _ _ fun ⟨k, hk⟩ ↦ Fin.succAbove_ne _ _ hk
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq his
          rw [← hj, htail_ne j, Function.occCount_eq_card_filter, ← u.occCount_eq j,
            Function.occCount_eq_card_filter]
          congr 1; ext k; simp [Fin.succAbove_right_injective.eq_iff]
      ⟨fullWord, hfull_head, hfull_last, hfull_smirnov, hfull_occ⟩
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        apply AfterColorWord.ext; funext ⟨k, hk⟩
        cases k with
        | zero => exact w.head_eq.symm
        | succ k' =>
          have hk' : k' < ∑ i, tailVec i := by omega
          rw [show (⟨k' + 1, hk⟩ : Fin (∑ i, tailVec i + 1)) = Fin.succ ⟨k', hk'⟩ from rfl]
          dsimp only [invF, toF]; rw [Fin.cons_succ, heDrop_symm]; congr 2
      right_inv := fun ⟨i0, u⟩ ↦ by
        obtain ⟨h0, hstart, _⟩ := u.endpoints
        let fw : Fin (∑ i, tailVec i + 1) → Fin (m + 1) :=
          Fin.cons (α := fun _ ↦ Fin (m + 1)) s
            (fun k ↦ s.succAbove (u.word (Fin.cast hsum_b'.symm k)))
        have hfw1 : fw ⟨1, by omega⟩ =
            s.succAbove (u.word (Fin.cast hsum_b'.symm ⟨0, ha1⟩)) := by
          dsimp only [fw]
          rw [show (⟨1, by omega⟩ : Fin (∑ i, tailVec i + 1)) = Fin.succ ⟨0, ha1⟩ from rfl,
            Fin.cons_succ]
        have hi_eq : (toF (invF ⟨i0, u⟩)).1 = i0 := by
          apply Fin.succAbove_right_injective (p := s)
          dsimp only [toF, invF]; rw [heDrop_symm]
          change fw ⟨1, by omega⟩ = s.succAbove i0
          rw [hfw1, show Fin.cast hsum_b'.symm ⟨0, ha1⟩ = ⟨0, h0⟩ from rfl, hstart]
        refine Sigma.ext hi_eq ?_
        have hheq : ∀ (i₁ i₂ : Fin m) (hi : i₁ = i₂)
            (u₁ : EndpointColorWord b i₁ r') (u₂ : EndpointColorWord b i₂ r'),
            u₁.word = u₂.word → HEq u₁ u₂ := fun i₁ i₂ hi u₁ u₂ hu ↦ by
          subst hi; exact heq_of_eq (EndpointColorWord.ext hu)
        refine hheq _ _ hi_eq _ u (funext fun k ↦ ?_)
        apply Fin.succAbove_right_injective (p := s)
        change s.succAbove (eDrop.symm ⟨_, _⟩) = s.succAbove (u.word k)
        rw [heDrop_symm]
        change fw (Fin.succ (Fin.cast hsum_b' k)) = s.succAbove (u.word k)
        dsimp only [fw]; rw [Fin.cons_succ]
        exact congrArg (fun j ↦ s.succAbove (u.word j)) (Fin.ext rfl) }
  change fTotal a s r = ∑ i : Fin m, fTotal b i r'
  rw [fTotal_eq_fAfter a s r (ha s)]
  change fAfter tailVec s r = ∑ i : Fin m, fTotal b i r'
  rw [fAfter_def, Fintype.card_congr hequiv, Fintype.card_sigma]; simp only [fTotal_def]

private lemma fTotal_eq_laplaceFunctional_aux (N : ℕ) :
    ∀ {m : ℕ}, 2 ≤ m → ∀ (a : Fin m → ℕ), (∀ i, 1 ≤ a i) → ∑ i, a i ≤ N →
      ∀ (s r : Fin m),
      (fTotal a s r : ℚ) =
        laplaceFunctional
          (∏ i : Fin m, lagFactor (a i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m hm a ha hsum s r
    by_cases hs1 : a s = 1
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hm
      have hm_eq : m = m' + 2 := by omega
      subst hm_eq
      by_cases hsr : s = r
      · subst hsr
        have hdrop := prod_lagFactor_drop_one a s s hs1
        rw [ite_eq_left rfl] at hdrop
        rw [hdrop, map_zero, fTotal_one_eq_zero_of_same hm a ha s hs1, Nat.cast_zero]
      · have hdrop := prod_lagFactor_drop_one a s r hs1
        rw [ite_eq_right hsr] at hdrop
        rw [hdrop]
        rcases eq_or_ne m' 0 with rfl | hm'0
        · let r' : Fin 1 := (succAboveSubtypeEquiv s).symm ⟨r, Ne.symm hsr⟩
          have hr' : s.succAbove r' = r := congrArg Subtype.val
            ((succAboveSubtypeEquiv s).apply_symm_apply ⟨r, Ne.symm hsr⟩)
          have hprod1 : (∏ i : Fin 1,
              lagFactor (a (s.succAbove i)) (if s.succAbove i = r then 1 else 0)) =
              lagQ (a r) := by
            rw [Fin.prod_univ_one]
            have h0 : r' = 0 := Fin.ext (by omega)
            rw [← h0, hr', ite_eq_left rfl, lagFactor_one_of_ne_zero (by have := ha r; omega)]
          rw [hprod1]
          rcases Nat.eq_or_lt_of_le (ha r) with hr1 | hr2
          · rw [← hr1, lagQ_one, ← Polynomial.C_1, laplaceFunctional_C,
              fTotal_two_one_one hs1 hr1.symm hsr, Nat.cast_one]
          · rw [laplaceFunctional_lagQ_eq_zero hr2, fTotal_two_one_eq_zero hs1 hsr hr2,
              Nat.cast_zero]
        · have hm1 : 2 ≤ m' + 1 := by omega
          let b : Fin (m' + 1) → ℕ := fun j ↦ a (s.succAbove j)
          have hb : ∀ j, 1 ≤ b j := fun j ↦ ha (s.succAbove j)
          have hsum_b : ∑ j : Fin (m' + 1), b j < N := by
            have hsum_eq : ∑ i, a i = a s + ∑ j, b j := Fin.sum_univ_succAbove a s
            rw [hs1] at hsum_eq; omega
          let r' : Fin (m' + 1) := (succAboveSubtypeEquiv s).symm ⟨r, Ne.symm hsr⟩
          have hr' : s.succAbove r' = r := congrArg Subtype.val
            ((succAboveSubtypeEquiv s).apply_symm_apply ⟨r, Ne.symm hsr⟩)
          rw [fTotal_one_step a ha hs1 hsr, Nat.cast_sum]
          have hih : ∀ i : Fin (m' + 1),
              (fTotal b i r' : ℚ) =
                laplaceFunctional
                  (∏ j : Fin (m' + 1),
                    lagFactor (b j) ((if j = i then 1 else 0) + (if j = r' then 1 else 0))) :=
            fun i ↦ ih (∑ j, b j) hsum_b hm1 b hb le_rfl i r'
          rw [Finset.sum_congr rfl (fun i _ ↦ hih i), ← map_sum]
          let Q : Fin (m' + 1) → Polynomial ℚ :=
            fun j ↦ lagFactor (b j) (if j = r' then 1 else 0)
          have hderivQ : (∏ j : Fin (m' + 1), Q j).eval 0 = 0 := by
            let i0 : Fin (m' + 1) := ⟨if r'.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
            have hi0 : i0 ≠ r' := fun h ↦ by
              have := congrArg Fin.val h; dsimp [i0] at this; split_ifs at this <;> omega
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by
              dsimp only [Q]; rw [ite_eq_right hi0]; exact eval_zero_lagFactor_zero (hb i0))
          have hibpQ := laplaceFunctional_derivative (∏ j : Fin (m' + 1), Q j)
          rw [hderivQ, sub_zero, Polynomial.derivative_prod_finset] at hibpQ
          have hQ_eq : (∏ i : Fin (m' + 1), lagFactor (b i) (if s.succAbove i = r then 1 else 0)) =
              ∏ j : Fin (m' + 1), Q j := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp only [Q, b]
            have hiff : s.succAbove j = r ↔ j = r' := by
              rw [← hr']; exact Fin.succAbove_right_injective.eq_iff
            by_cases hj : j = r'
            · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
            · rw [ite_eq_right (mt hiff.mp hj), ite_eq_right hj]
          rw [hQ_eq, ← hibpQ]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hir : i = r'
          · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              mul_comm (∏ b_1 ∈ Finset.univ.erase i, Q b_1)]
            congr 1
            · dsimp only [Q]; simp only [hir, ite_true, derivative_lagFactor_one]
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              dsimp only [Q]; rw [ite_eq_right hji, zero_add]
          · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              mul_comm (∏ b_1 ∈ Finset.univ.erase i, Q b_1)]
            congr 1
            · dsimp only [Q]
              rw [ite_eq_right hir, ite_eq_left rfl, add_zero, derivative_lagFactor_zero]
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              dsimp only [Q]; rw [ite_eq_right hji, zero_add]
    · have hs2 : 2 ≤ a s := by have := ha s; omega
      let a' : Fin m → ℕ := Function.update a s (a s - 1)
      have ha' : ∀ i, 1 ≤ a' i := fun i ↦ by
        dsimp only [a']; rw [Function.update_apply]; split_ifs <;> [omega; exact ha i]
      have hsum' : ∑ i, a' i < N := by
        have hlt : ∑ i, a' i + 1 = ∑ i, a i := sum_update_sub_one a (ha s)
        omega
      have hrec : (fTotal a s r : ℚ) = ∑ x ∈ Finset.univ.erase s, (fTotal a' x r : ℚ) := by
        rw [fTotal_step_by_second a ha s r hs2, Nat.cast_sum]
      rw [hrec]
      have hih : ∀ x ∈ Finset.univ.erase s, (fTotal a' x r : ℚ) =
          laplaceFunctional (∏ i : Fin m,
            lagFactor (a' i) ((if i = x then 1 else 0) + (if i = r then 1 else 0))) :=
        fun x _ ↦ ih (∑ i, a' i) hsum' hm a' ha' le_rfl x r
      rw [Finset.sum_congr rfl hih, ← map_sum]
      let P : Fin m → Polynomial ℚ :=
        fun i ↦ lagFactor (a' i) (if i = r then 1 else 0)
      have hprod_eval : (∏ i : Fin m, P i).eval 0 = 0 := by
        let i0 : Fin m := ⟨if r.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hi0 : i0 ≠ r := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i0] at this; split_ifs at this <;> omega
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by
          dsimp only [P]; rw [ite_eq_right hi0]; exact eval_zero_lagFactor_zero (ha' i0))
      have hibp := laplaceFunctional_derivative (∏ i : Fin m, P i)
      rw [hprod_eval, sub_zero] at hibp
      have hterm_eq : ∀ x ∈ Finset.univ.erase s,
          (∏ i ∈ Finset.univ.erase x, P i) * Polynomial.derivative (P x) =
            ∏ i : Fin m,
              lagFactor (a' i) ((if i = x then 1 else 0) + (if i = r then 1 else 0)) := by
        intro x _
        rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
        congr 1
        · dsimp only [P]
          by_cases hxr : x = r
          · subst hxr; simp only [ite_true, derivative_lagFactor_one]
          · rw [ite_eq_right hxr, ite_eq_left rfl, add_zero, derivative_lagFactor_zero]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hix : i ≠ x := (Finset.mem_erase.mp hi).1
          dsimp only [P]; rw [ite_eq_right hix, zero_add]
      have hsum_poly :
          (∑ x ∈ Finset.univ.erase s,
            ∏ i : Fin m,
              lagFactor (a' i) ((if i = x then 1 else 0) + (if i = r then 1 else 0))) =
          Polynomial.derivative (∏ i : Fin m, P i) -
            (∏ i ∈ Finset.univ.erase s, P i) * Polynomial.derivative (P s) := by
        rw [Finset.sum_congr rfl (fun x hx ↦ (hterm_eq x hx).symm),
          Polynomial.derivative_prod_finset,
          ← Finset.add_sum_erase Finset.univ
            (fun x ↦ (∏ i ∈ Finset.univ.erase x, P i) * Polynomial.derivative (P x))
            (Finset.mem_univ s)]
        ring
      have htarget :
          (∏ i : Fin m, lagFactor (a i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) =
            (P s - Polynomial.derivative (P s)) * ∏ i ∈ Finset.univ.erase s, P i := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        congr 1
        · have has_eq : a s = a' s + 1 := by dsimp only [a']; rw [Function.update_self]; omega
          rw [has_eq]
          dsimp only [P]
          by_cases hsr : s = r
          · subst hsr; simp only [ite_true, lagFactor_eq_sub_derivative (ha' s) 1 le_rfl]
          · simp only [ite_true, hsr, ite_false, add_zero,
              lagFactor_eq_sub_derivative (ha' s) 0 (Nat.zero_le 1)]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have his : i ≠ s := (Finset.mem_erase.mp hi).1
          dsimp only [P, a']
          rw [ite_eq_right his, zero_add, Function.update_of_ne his]
      rw [hsum_poly, map_sub, hibp, htarget, sub_mul, map_sub,
        Finset.mul_prod_erase Finset.univ P (Finset.mem_univ s),
        mul_comm (Polynomial.derivative (P s))]

/-- Exact Laguerre-Laplace identification for arbitrary multiplicity vectors `a : Fin m → ℕ` with
`a i ≥ 1` and `m ≥ 2`. -/
theorem fTotal_eq_laplaceFunctional {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (s r : Fin m) :
    (fTotal a s r : ℚ) =
      laplaceFunctional
        (∏ i : Fin m, lagFactor (a i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) :=
  fTotal_eq_laplaceFunctional_aux (∑ i, a i) hm a ha le_rfl s r

/-- Exact Laguerre-Laplace identification for balanced circular Smirnov counts:
`S m n = m * (m - 1) * laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2))` for `m ≥ 2, n ≥ 1`. -/
theorem S_eq_laplaceFunctional {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (S m n : ℚ) = (m * (m - 1) : ℚ) * laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2)) := by
  let s0 : Fin m := ⟨0, by omega⟩
  let r0 : Fin m := ⟨1, by omega⟩
  have h01 : s0 ≠ r0 := by
    intro h; have hval := congrArg Fin.val h; simp [s0, r0] at hval
  have hS := S_eq_mul_fBal hm hn
  rw [fBal_def] at hS
  have hS_q : (S m n : ℚ) = (m * (m - 1) : ℚ) * (fTotal (m := m) (fun _ ↦ n) s0 r0 : ℚ) := by
    calc (S m n : ℚ) = ((m * (m - 1) * fTotal (m := m) (fun _ ↦ n) s0 r0 : ℕ) : ℚ) := by rw [hS]
      _ = (m : ℚ) * ((m - 1 : ℕ) : ℚ) * (fTotal (m := m) (fun _ ↦ n) s0 r0 : ℚ) := by
        push_cast; rfl
      _ = (m * (m - 1) : ℚ) * (fTotal (m := m) (fun _ ↦ n) s0 r0 : ℚ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
  rw [hS_q, fTotal_eq_laplaceFunctional hm (fun _ ↦ n) (fun _ ↦ hn) s0 r0]
  congr 2
  have hn0 : n ≠ 0 := by omega
  have hsplit : (∏ i : Fin m, lagFactor n ((if i = s0 then 1 else 0) + (if i = r0 then 1 else 0))) =
      lagQ n ^ 2 * lagP n ^ (m - 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
      ← Finset.mul_prod_erase (Finset.univ.erase s0) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ r0⟩)]
    have h0 : lagFactor n ((if s0 = s0 then 1 else 0) + (if s0 = r0 then 1 else 0)) = lagQ n := by
      rw [ite_eq_left rfl, ite_eq_right h01, add_zero, lagFactor_one_of_ne_zero hn0]
    have h1 : lagFactor n ((if r0 = s0 then 1 else 0) + (if r0 = r0 then 1 else 0)) = lagQ n := by
      rw [ite_eq_right h01.symm, ite_eq_left rfl, zero_add, lagFactor_one_of_ne_zero hn0]
    have hrest : ∏ i ∈ (Finset.univ.erase s0).erase r0,
        lagFactor n ((if i = s0 then 1 else 0) + (if i = r0 then 1 else 0)) =
        lagP n ^ (m - 2) := by
      have hcongr : ∏ i ∈ (Finset.univ.erase s0).erase r0,
          lagFactor n ((if i = s0 then 1 else 0) + (if i = r0 then 1 else 0)) =
          ∏ _i ∈ (Finset.univ.erase s0).erase r0, lagP n := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hir : i ≠ r0 := (Finset.mem_erase.mp hi).1
        have his : i ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [ite_eq_right his, ite_eq_right hir, add_zero, lagFactor_zero_of_ne_zero hn0]
      rw [hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ r0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_fin,
        show m - 1 - 1 = m - 2 by omega]
    rw [h0, h1, hrest]; ring
  exact hsplit

end LaguerreLaplace

/-! ### Section 4: Closed Inclusion-Exclusion Formula (Theorem 1 & Section 6.1) -/

section ClosedFormula

/-- Adjusted multiplicity `a_i' = a_i - 1_{i = s} - 1_{i = r}` of color `i` after removing the
prescribed starting and ending endpoint occurrences. -/
def adjCount {m : ℕ} (a : Fin m → ℕ) (s r i : Fin m) : ℤ :=
  (a i : ℤ) - (if i = s then 1 else 0) - (if i = r then 1 else 0)

/-- Definitional unfolding of `adjCount`. -/
theorem adjCount_def {m : ℕ} (a : Fin m → ℕ) (s r i : Fin m) :
    adjCount a s r i = (a i : ℤ) - (if i = s then 1 else 0) - (if i = r then 1 else 0) := by
  rw [adjCount]

@[simp, grind =]
theorem adjCount_apply {m : ℕ} (a : Fin m → ℕ) (s r i : Fin m) :
    adjCount a s r i = (a i : ℤ) - (if i = s then 1 else 0) - (if i = r then 1 else 0) := by
  rw [adjCount]

/-- Whenever the total length `∑ i, a i` differs from `1`, `fTotal a s r = 0` if some adjusted
count `adjCount a s r i` is negative. -/
theorem fTotal_eq_zero_of_adjCount_neg {m : ℕ} (a : Fin m → ℕ) (s r : Fin m)
    (hsum : ∑ i, a i ≠ 1) (hneg : ∃ i, adjCount a s r i < 0) :
    fTotal a s r = 0 := by
  obtain ⟨i, hi⟩ := hneg
  rw [adjCount_apply] at hi
  by_cases his : i = s
  · subst his
    by_cases hir : i = r
    · subst hir
      simp only [ite_true] at hi
      rcases (by omega : a i = 0 ∨ a i = 1) with hi0 | hi1
      · exact fTotal_eq_zero_of_count_eq_zero a i i hi0
      · rw [fTotal_def, Fintype.card_eq_zero_iff]
        refine ⟨fun w ↦ ?_⟩
        obtain ⟨h0, hstart, hlast⟩ := w.endpoints
        have hne : (⟨0, h0⟩ : Fin (∑ j, a j)) ≠ ⟨∑ j, a j - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp only at this; omega
        have hlt := Function.occCount_lt_of_comp
          (⟨fun (_ : Fin 1) ↦ ⟨0, h0⟩, fun x y _ ↦ Fin.ext (by omega)⟩ :
            Fin 1 ↪ Fin (∑ j, a j))
          (fun _ ↦ hstart) hlast (fun _ ↦ hne)
        have hocc1 : Function.occCount (fun _ : Fin 1 ↦ i) i = 1 := by
          simp [Function.occCount_eq_sum]
        rw [w.occCount_eq i, hi1, hocc1] at hlt
        omega
    · rw [ite_eq_left rfl, ite_eq_right hir] at hi
      exact fTotal_eq_zero_of_count_eq_zero a i r (by omega)
  · rw [ite_eq_right his] at hi
    by_cases hir : i = r
    · subst hir
      rw [ite_eq_left rfl] at hi
      exact fTotal_eq_zero_of_last_count_eq_zero a s i (by omega)
    · rw [ite_eq_right hir] at hi; omega

/-- For distinct endpoints `s ≠ r`, `fTotal a s r = 0` whenever any adjusted count
`adjCount a s r i` is negative. -/
theorem fTotal_eq_zero_of_adjCount_neg_of_ne {m : ℕ} (a : Fin m → ℕ) {s r : Fin m}
    (hsr : s ≠ r) (hneg : ∃ i, adjCount a s r i < 0) :
    fTotal a s r = 0 := by
  by_cases hsum : ∑ i, a i = 1
  · rw [fTotal_def, Fintype.card_eq_zero_iff]
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨h0, hstart, hlast⟩ := w.endpoints
    have heq : (⟨0, h0⟩ : Fin (∑ i, a i)) = ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
      Fin.ext (by dsimp; omega)
    exact hsr (hstart.symm.trans (heq ▸ hlast))
  · exact fTotal_eq_zero_of_adjCount_neg a s r hsum hneg

/-- When `2 ≤ m` and `∑ i, a i = m * n`, `fTotal a s r = 0` whenever some adjusted count
`adjCount a s r i` is negative. -/
theorem fTotal_eq_zero_of_adjCount_neg_mul {m n : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ)
    (hlen : ∑ i, a i = m * n) (s r : Fin m) (hneg : ∃ i, adjCount a s r i < 0) :
    fTotal a s r = 0 :=
  fTotal_eq_zero_of_adjCount_neg a s r (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · omega
    · have : 2 ≤ m * n := le_trans hm (Nat.le_mul_of_pos_right m hn)
      omega) hneg

private lemma lagFactor_eq_sum_choose_max (n : ℕ) {c : ℕ} (hc : c ≤ 2) :
    lagFactor n c =
      ∑ k ∈ Finset.range (max 1 n),
        if k + c ≤ n then
          Polynomial.C ((-1 : ℚ) ^ k * ((n - 1).choose k : ℚ) /
            ((n - c - k).factorial : ℚ)) * Polynomial.X ^ (n - c - k)
        else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.max_zero, Finset.sum_range_one, lagFactor_zero]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rw [ite_eq_right hc0, ite_eq_right (by omega)]
  · rw [max_eq_right (Nat.succ_le_of_lt hn)]
    exact lagFactor_eq_sum_choose (Nat.succ_le_of_lt hn) hc

private lemma laplaceFunctional_prod_lagFactor_closed {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    laplaceFunctional
        (∏ i : Fin m, lagFactor (a i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (max 1 (a i))),
        if ∀ i, (k i : ℤ) ≤ adjCount a s r i then
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
            ((∑ i, a i - 2 - ∑ i, k i).factorial : ℚ) /
            (∏ i, (((adjCount a s r i - k i).toNat).factorial : ℚ))
        else 0 := by
  let c : Fin m → ℕ := fun i ↦ (if i = s then 1 else 0) + (if i = r then 1 else 0)
  have hc : ∀ i, c i ≤ 2 := fun i ↦ by dsimp only [c]; split_ifs <;> omega
  have hadj : ∀ i, adjCount a s r i = (a i : ℤ) - (c i : ℤ) := fun i ↦ by
    rw [adjCount_apply]; dsimp only [c]; push_cast; ring
  have hsum_c : ∑ i : Fin m, c i = 2 := by dsimp only [c]; simp [Finset.sum_add_distrib]
  let term : Fin m → ℕ → Polynomial ℚ := fun i k ↦
    if k + c i ≤ a i then Polynomial.C ((-1 : ℚ) ^ k * ((a i - 1).choose k : ℚ) /
      ((a i - c i - k).factorial : ℚ)) * Polynomial.X ^ (a i - c i - k) else 0
  have hprod : (∏ i : Fin m, lagFactor (a i) (c i)) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (max 1 (a i))), ∏ i, term i (k i) := by
    calc ∏ i : Fin m, lagFactor (a i) (c i)
        = ∏ i : Fin m, ∑ k ∈ Finset.range (max 1 (a i)), term i k :=
          Finset.prod_congr rfl fun i _ ↦ lagFactor_eq_sum_choose_max (a i) (hc i)
      _ = _ := Finset.prod_univ_sum (fun i ↦ Finset.range (max 1 (a i))) term
  change laplaceFunctional (∏ i : Fin m, lagFactor (a i) (c i)) = _
  rw [hprod, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcond : (∀ i, k i + c i ≤ a i) ↔ ∀ i, (k i : ℤ) ≤ adjCount a s r i :=
    forall_congr' fun i ↦ by rw [hadj i]; omega
  by_cases hk : ∀ i, k i + c i ≤ a i
  · rw [ite_eq_left (hcond.mp hk)]
    have hfactor : ∀ i : Fin m, term i (k i) =
        Polynomial.C ((-1 : ℚ) ^ k i * ((a i - 1).choose (k i) : ℚ) /
          ((a i - c i - k i).factorial : ℚ)) * Polynomial.X ^ (a i - c i - k i) :=
      fun i ↦ ite_eq_left (hk i)
    simp_rw [hfactor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      laplaceFunctional_C_mul_X_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    have hsum_num : ∑ i : Fin m, (a i - c i - k i) = ∑ i, a i - 2 - ∑ i, k i := by
      have hadd : (∑ i : Fin m, (a i - c i - k i)) + (∑ i, c i + ∑ i, k i) = ∑ i, a i := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by have := hk i; omega
      omega
    have hden : ∀ i : Fin m, (adjCount a s r i - (k i : ℤ)).toNat = a i - c i - k i := fun i ↦ by
      rw [hadj i]; have := hk i; omega
    simp_rw [hsum_num, hden]; ring
  · rw [ite_eq_right (mt hcond.mpr hk)]
    push Not at hk; obtain ⟨i₀, hi₀⟩ := hk
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (Nat.not_le.mpr hi₀)), map_zero]

/-- Closed inclusion-exclusion formula for endpoint-constrained Smirnov color-words: when `2 ≤ m`
and every color has positive multiplicity `1 ≤ a i`, `fTotal a s r` equals the alternating
multi-sum over merge counts `0 ≤ k i ≤ a i - 1`. -/
theorem fTotal_eq_closed_sum {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (s r : Fin m) :
    (fTotal a s r : ℚ) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i)),
        if ∀ i, (k i : ℤ) ≤ adjCount a s r i then
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
            ((∑ i, a i - 2 - ∑ i, k i).factorial : ℚ) /
            (∏ i, (((adjCount a s r i - k i).toNat).factorial : ℚ))
        else 0 := by
  rw [fTotal_eq_laplaceFunctional hm a ha s r, laplaceFunctional_prod_lagFactor_closed]
  have hmax : (fun i : Fin m ↦ Finset.range (max 1 (a i))) = fun i ↦ Finset.range (a i) :=
    funext fun i ↦ congrArg Finset.range (max_eq_right (ha i))
  rw [hmax]

/-- Closed inclusion-exclusion formula for `fTotal a s r` written with total length `m * n` when
`2 ≤ m`, `∀ i, 1 ≤ a i`, and `∑ i, a i = m * n`. -/
theorem fTotal_eq_closed_sum_mul {m n : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hlen : ∑ i, a i = m * n) (s r : Fin m) :
    (fTotal a s r : ℚ) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i)),
        if ∀ i, (k i : ℤ) ≤ adjCount a s r i then
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
            ((m * n - 2 - ∑ i, k i).factorial : ℚ) /
            (∏ i, (((adjCount a s r i - k i).toNat).factorial : ℚ))
        else 0 := by
  rw [fTotal_eq_closed_sum hm a ha s r, hlen]

/-- Closed inclusion-exclusion formula for the nonuniform circular Smirnov count `SNonuniform a`
when `2 ≤ m` and `∀ i, 1 ≤ a i`, obtained by summing over all distinct endpoint pairs `s ≠ r`. -/
theorem SNonuniform_eq_closed_sum {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (SNonuniform a : ℚ) =
      ∑ s : Fin m, ∑ r : Fin m,
        if s ≠ r then
          ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i)),
            if ∀ i, (k i : ℤ) ≤ adjCount a s r i then
              (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
                ((∑ i, a i - 2 - ∑ i, k i).factorial : ℚ) /
                (∏ i, (((adjCount a s r i - k i).toNat).factorial : ℚ))
            else 0
        else 0 := by
  have hpos : 0 < ∑ i, a i :=
    lt_of_lt_of_le zero_lt_one
      (le_trans (ha ⟨0, by omega⟩)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)))
  rw [SNonuniform_eq_sum_fTotal a hpos]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hsr
  · exact fTotal_eq_closed_sum hm a ha s r
  · rfl

private lemma fTotal_eq_laplaceFunctional_active {m : ℕ} (a : Fin m → ℕ) {s r : Fin m}
    (hact : s ≠ r ∨ 2 ≤ (Finset.univ.filter (fun i : Fin m ↦ 1 ≤ a i)).card) :
    (fTotal a s r : ℚ) =
      laplaceFunctional
        (∏ i : Fin m, lagFactor (a i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))) := by
  classical
  rcases Nat.eq_zero_or_pos (a s) with hs0 | hspos
  · rw [fTotal_eq_zero_of_count_eq_zero a s r hs0, Nat.cast_zero]
    have hfac0 : lagFactor (a s) ((if s = s then 1 else 0) + (if s = r then 1 else 0)) = 0 := by
      rw [hs0]; by_cases hsr' : s = r <;> simp [hsr']
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hfac0, map_zero]
  · rcases Nat.eq_zero_or_pos (a r) with hr0 | hrpos
    · rw [fTotal_eq_zero_of_last_count_eq_zero a s r hr0, Nat.cast_zero]
      have hfac0 : lagFactor (a r) ((if r = s then 1 else 0) + (if r = r then 1 else 0)) = 0 := by
        rw [hr0]; by_cases hrs' : r = s <;> simp [hrs']
      rw [Finset.prod_eq_zero (Finset.mem_univ r) hfac0, map_zero]
    · let act : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ 1 ≤ a i)
      have hs_mem : s ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hspos⟩
      have hr_mem : r ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrpos⟩
      have hcard : 2 ≤ act.card := by
        rcases hact with hsr | h2
        · have hsub : ({s, r} : Finset (Fin m)) ⊆ act := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with hxs | hxr
            · exact hxs ▸ hs_mem
            · exact (Finset.mem_singleton.mp hxr) ▸ hr_mem
          exact (Finset.card_pair hsr) ▸ Finset.card_le_card hsub
        · exact h2
      let e : Fin act.card ≃ act := (act.orderIsoOfFin rfl).toEquiv
      let aAct : Fin act.card → ℕ := fun j ↦ a (e j).1
      have haAct : ∀ j, 1 ≤ aAct j := fun j ↦ (Finset.mem_filter.mp (e j).2).2
      let sAct : Fin act.card := e.symm ⟨s, hs_mem⟩
      let rAct : Fin act.card := e.symm ⟨r, hr_mem⟩
      have hsum_act : ∑ j : Fin act.card, aAct j = ∑ i : Fin m, a i := by
        calc ∑ j : Fin act.card, a (e j).1
            = ∑ x : act, a x.1 := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
          _ = ∑ i ∈ act, a i := Finset.sum_coe_sort act a
          _ = ∑ i : Fin m, a i := Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
                have hnot : ¬ 1 ≤ a i := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
                omega
      have hequiv : EndpointColorWord a s r ≃ EndpointColorWord aAct sAct rAct :=
        { toFun := fun w ↦
            let hw_mem : ∀ k : Fin (∑ j, aAct j), w.word (Fin.cast hsum_act k) ∈ act := fun k ↦ by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hpos := (Function.occCount_pos w.word _).mpr ⟨Fin.cast hsum_act k, rfl⟩
              rw [w.occCount_eq] at hpos; exact hpos
            { word := fun k ↦ e.symm ⟨w.word (Fin.cast hsum_act k), hw_mem k⟩
              occCount_eq := fun j ↦ by
                rw [Function.occCount_eq_card_filter]
                have hfilt : (Finset.univ.filter fun k ↦
                    e.symm ⟨w.word (Fin.cast hsum_act k), hw_mem k⟩ = j) =
                    Finset.univ.filter fun k ↦ w.word (Fin.cast hsum_act k) = (e j).1 := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h ↦ by simpa using congrArg Subtype.val (e.symm_apply_eq.mp h),
                    fun h ↦ e.symm_apply_eq.mpr (Subtype.ext h)⟩
                rw [hfilt, ← Function.occCount_eq_card_filter]
                change Function.occCount (w.word ∘ Fin.cast hsum_act) (e j).1 = aAct j
                rw [occCount_comp_finCast hsum_act w.word (e j).1, w.occCount_eq]
              smirnov := fun k hk heq ↦ by
                have h1 := congrArg (fun x ↦ (e x).1) heq
                simp only [Equiv.apply_symm_apply] at h1; exact w.smirnov k (by omega) h1
              endpoints := by
                obtain ⟨h0, hstart, hlast⟩ := w.endpoints
                have h0' : 0 < ∑ j, aAct j := hsum_act.symm ▸ h0
                refine ⟨h0', ?_, ?_⟩
                · dsimp only [sAct]
                  exact e.symm_apply_eq.mpr (Subtype.ext (by
                    change w.word (Fin.cast hsum_act ⟨0, h0'⟩) = _
                    rw [show Fin.cast hsum_act ⟨0, h0'⟩ = ⟨0, h0⟩ from rfl, hstart,
                      e.apply_symm_apply]))
                · dsimp only [rAct]; refine e.symm_apply_eq.mpr (Subtype.ext ?_)
                  have hcast : Fin.cast hsum_act ⟨∑ j, aAct j - 1, Nat.sub_lt h0' zero_lt_one⟩ =
                      ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ := by ext; dsimp; omega
                  change w.word (Fin.cast hsum_act ⟨∑ j, aAct j - 1, _⟩) = _
                  rw [hcast, hlast, e.apply_symm_apply] }
          invFun := fun u ↦
            { word := fun k ↦ (e (u.word (Fin.cast hsum_act.symm k))).1
              occCount_eq := fun i ↦ by
                by_cases hi : i ∈ act
                · rw [Function.occCount_eq_card_filter]
                  have hfilt : (Finset.univ.filter fun k ↦
                      (e (u.word (Fin.cast hsum_act.symm k))).1 = i) =
                      Finset.univ.filter fun k ↦
                        u.word (Fin.cast hsum_act.symm k) = e.symm ⟨i, hi⟩ := by
                    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun h ↦ e.eq_symm_apply.mpr (Subtype.ext h),
                      fun h ↦ by rw [h, e.apply_symm_apply]⟩
                  rw [hfilt, ← Function.occCount_eq_card_filter]
                  change Function.occCount (u.word ∘ Fin.cast hsum_act.symm) (e.symm ⟨i, hi⟩) = a i
                  rw [occCount_comp_finCast hsum_act.symm u.word, u.occCount_eq]
                  dsimp only [aAct]; rw [e.apply_symm_apply]
                · have hai0 : a i = 0 := by
                    have hnot : ¬ 1 ≤ a i :=
                      fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
                    omega
                  rw [hai0]
                  exact Function.occCount_of_notMem_range _ _ fun ⟨k, hk⟩ ↦
                    hi (hk ▸ (e (u.word (Fin.cast hsum_act.symm k))).2)
              smirnov := fun k hk heq ↦ u.smirnov k (by omega) (e.injective (Subtype.ext heq))
              endpoints := by
                obtain ⟨h0, hstart, hlast⟩ := u.endpoints
                have h0' : 0 < ∑ i, a i := hsum_act ▸ h0
                refine ⟨h0', ?_, ?_⟩
                · rw [show Fin.cast hsum_act.symm ⟨0, h0'⟩ = ⟨0, h0⟩ from rfl, hstart,
                    e.apply_symm_apply]
                · have hcast : Fin.cast hsum_act.symm ⟨∑ i, a i - 1, Nat.sub_lt h0' zero_lt_one⟩ =
                      ⟨∑ j, aAct j - 1, Nat.sub_lt h0 zero_lt_one⟩ := by ext; dsimp; omega
                  rw [hcast, hlast, e.apply_symm_apply] }
          left_inv := fun w ↦ by apply EndpointColorWord.ext; funext k; simp
          right_inv := fun u ↦ by
            apply EndpointColorWord.ext; funext k; exact e.injective (Subtype.ext (by simp)) }
      have hcard_eq : fTotal a s r = fTotal aAct sAct rAct := by
        rw [fTotal_def, fTotal_def]; exact Fintype.card_congr hequiv
      rw [hcard_eq, fTotal_eq_laplaceFunctional hcard aAct haAct sAct rAct]
      congr 1
      let g : Fin m → Polynomial ℚ :=
        fun i ↦ lagFactor (a i) ((if i = s then 1 else 0) + (if i = r then 1 else 0))
      have hprod_eq : (∏ j : Fin act.card,
          lagFactor (aAct j) ((if j = sAct then 1 else 0) + (if j = rAct then 1 else 0))) =
          ∏ j : Fin act.card, g (e j).1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [aAct, g]
        have hjs : (j = sAct) ↔ ((e j).1 = s) :=
          ⟨fun h ↦ by rw [h]; exact congrArg Subtype.val (e.apply_symm_apply ⟨s, hs_mem⟩),
            fun h ↦ e.eq_symm_apply.mpr (Subtype.ext h)⟩
        have hjr : (j = rAct) ↔ ((e j).1 = r) :=
          ⟨fun h ↦ by rw [h]; exact congrArg Subtype.val (e.apply_symm_apply ⟨r, hr_mem⟩),
            fun h ↦ e.eq_symm_apply.mpr (Subtype.ext h)⟩
        simp only [hjs, hjr]
      rw [hprod_eq]
      calc ∏ j : Fin act.card, g (e j).1
          = ∏ x : act, g x.1 := Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
        _ = ∏ i ∈ act, g i := Finset.prod_coe_sort act g
        _ = ∏ i : Fin m, g i := Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
              have hnot : ¬ 1 ≤ a i := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
              have hai0 : a i = 0 := by omega
              have his : i ≠ s := fun h ↦ hi (h ▸ hs_mem)
              have hir : i ≠ r := fun h ↦ hi (h ▸ hr_mem)
              dsimp only [g]
              rw [hai0, ite_eq_right his, ite_eq_right hir, add_zero, lagFactor_zero,
                ite_eq_left rfl]

/-- Active-support inclusion-exclusion formula allowing zero-multiplicity colors (`a i ≥ 0`):
whenever `s ≠ r` or at least two colors have positive multiplicity, clamping each upper summation
bound to `max 1 (a i)` yields the exact rational count `fTotal a s r`. -/
theorem fTotal_eq_closed_sum_active {m : ℕ} (a : Fin m → ℕ) {s r : Fin m}
    (hact : s ≠ r ∨ 2 ≤ (Finset.univ.filter (fun i : Fin m ↦ 1 ≤ a i)).card) :
    (fTotal a s r : ℚ) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (max 1 (a i))),
        if ∀ i, (k i : ℤ) ≤ adjCount a s r i then
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
            ((∑ i, a i - 2 - ∑ i, k i).factorial : ℚ) /
            (∏ i, (((adjCount a s r i - k i).toNat).factorial : ℚ))
        else 0 := by
  rw [fTotal_eq_laplaceFunctional_active a hact, laplaceFunctional_prod_lagFactor_closed]

private lemma laplaceFunctional_lagQ_sq {n : ℕ} (hn : 1 ≤ n) :
    laplaceFunctional (lagQ n ^ 2) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => rw [Nat.zero_add, lagQ_one, one_pow, ← Polynomial.C_1, laplaceFunctional_C]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hderiv : Polynomial.derivative (lagP (k + 1) ^ 2) = 2 * lagP (k + 1) * lagQ (k + 1) := by
      rw [pow_two, Polynomial.derivative_mul, derivative_lagP]; ring
    have hibp := laplaceFunctional_derivative (lagP (k + 1) ^ 2)
    rw [hderiv, Polynomial.eval_pow, eval_zero_lagP, zero_pow two_ne_zero, sub_zero] at hibp
    have hsq : lagQ (k + 2) ^ 2 =
        lagP (k + 1) ^ 2 - 2 * lagP (k + 1) * lagQ (k + 1) + lagQ (k + 1) ^ 2 := by
      rw [show k + 2 = (k + 1) + 1 from rfl, lagQ_succ hk1]; ring
    rw [hsq, map_add, map_sub, hibp, sub_self, zero_add, ih hk1]

/-- Counterexample to the unclamped `Finset.range (a i)` inclusion-exclusion multi-sum when a
non-endpoint color has multiplicity zero: at `m = 3`, `n = 2`, `a = ![3, 3, 0]`, `s = 0`, `r = 1`,
all hypotheses `2 ≤ 3`, `∑ i, a i = 3 * 2`, and `∀ i, 0 ≤ adjCount a 0 1 i` hold and
`fTotal ![3, 3, 0] 0 1 = 1`, whereas the literal `Finset.range (a i)` multi-sum has empty index
set (`a 2 = 0`) and evaluates to `0`. -/
theorem th_closed_zero_count_counterexample :
    let a : Fin 3 → ℕ := ![3, 3, 0]
    let rhs : ℚ :=
      ∑ k ∈ Fintype.piFinset (fun i : Fin 3 ↦ Finset.range (a i)),
        if ∀ i, (k i : ℤ) ≤ adjCount a 0 1 i then
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
            ((3 * 2 - 2 - ∑ i, k i).factorial : ℚ) /
            (∏ i, (((adjCount a 0 1 i - k i).toNat).factorial : ℚ))
        else 0
    (2 ≤ (3 : ℕ)) ∧ (∑ i : Fin 3, a i = 3 * 2) ∧ (∀ i : Fin 3, 0 ≤ adjCount a 0 1 i) ∧
    fTotal a 0 1 = 1 ∧ rhs = 0 ∧ (fTotal a 0 1 : ℚ) ≠ rhs := by
  intro a rhs
  have hlen : ∑ i : Fin 3, a i = 3 * 2 := by decide
  have hadj : ∀ i : Fin 3, 0 ≤ adjCount a 0 1 i := fun i ↦ by
    fin_cases i <;> simp [a, adjCount_apply]
  have hf : fTotal a 0 1 = 1 := by
    have hq := fTotal_eq_laplaceFunctional_active a (Or.inl (show (0 : Fin 3) ≠ 1 by decide))
    have hprod : (∏ i : Fin 3,
        lagFactor (a i) ((if i = 0 then 1 else 0) + (if i = 1 then 1 else 0))) = lagQ 3 ^ 2 := by
      rw [Fin.prod_univ_three]; simp [a, lagFactor_one_of_ne_zero]; ring
    rw [hprod, laplaceFunctional_lagQ_sq (by omega)] at hq
    exact Nat.cast_injective (R := ℚ) (hq.trans Nat.cast_one.symm)
  have hempty : Fintype.piFinset (fun i : Fin 3 ↦ Finset.range (a i)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun k hk ↦ ?_
    have hk2 := (Fintype.mem_piFinset.mp hk) 2; simp [a] at hk2
  have hrhs : rhs = 0 := by dsimp only [rhs]; rw [hempty, Finset.sum_empty]
  refine ⟨by decide, hlen, hadj, hf, hrhs, ?_⟩
  rw [hf, hrhs]; norm_num

end ClosedFormula

/-! ### Section 5: Exact Computable Bridge and Table 1 Values (`tab:first_values_S`) -/

section TableOne

/-- Exact computable `List ℤ` formula for `S m n * (n!)^m` (`W m n`) when `2 ≤ m` and `1 ≤ n`. -/
theorem S_mul_factorial_pow_eq_listLaplaceEval {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ((S m n * n.factorial ^ m : ℕ) : ℤ) =
      (m * (m - 1) : ℤ) * listLaplaceEval
        (listMul (listPow (intLagQList n) 2) (listPow (intLagPList n) (m - 2))) := by
  apply Int.cast_injective (α := ℚ); push_cast
  calc (S m n : ℚ) * (n.factorial : ℚ) ^ m
      = ((m : ℚ) * ((m : ℚ) - 1)) *
          ((n.factorial : ℚ) ^ m * laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2))) := by
        rw [S_eq_laplaceFunctional hm hn]; ring
    _ = ((m : ℚ) * ((m : ℚ) - 1)) *
          (intLaplaceEval (intLagQ n ^ 2 * intLagP n ^ (m - 2)) : ℚ) := by
        rw [intLaplaceEval_prod_eq_laplaceFunctional n m hm]
    _ = ((m : ℚ) * ((m : ℚ) - 1)) * (listLaplaceEval
          (listMul (listPow (intLagQList n) 2) (listPow (intLagPList n) (m - 2))) : ℚ) := by
        rw [intLaplaceEval_pow_mul_pow_eq_list]

private lemma S_eq_of_listLaplaceEval {m n k : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (heval : (m * (m - 1) : ℤ) *
      listLaplaceEval (listMul (listPow (intLagQList n) 2) (listPow (intLagPList n) (m - 2))) =
      (k : ℤ) * (n.factorial : ℤ) ^ m) :
    S m n = k := by
  have hmul := S_mul_factorial_pow_eq_listLaplaceEval hm hn
  rw [heval] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos n) m) (by exact_mod_cast hmul)

/-- For a single color and `1 ≤ n`, no circular Smirnov word exists (`S 1 n = 0`). -/
theorem S_one_eq_zero (n : ℕ) (hn : 1 ≤ n) : S 1 n = 0 := by
  rw [S_def, Fintype.card_eq_zero_iff]; refine ⟨fun w ↦ ?_⟩
  have hpos : 0 < ∑ _ : Fin 1, n := by simp; omega
  exact absurd (Subsingleton.elim _ _) (w.distinctEndpoints hpos)

/-- For two colors and `1 ≤ n`, there are precisely `2` balanced circular Smirnov words
(`S 2 n = 2`). -/
theorem S_two_eq_two (n : ℕ) (hn : 1 ≤ n) : S 2 n = 2 := by
  have hq := S_eq_laplaceFunctional (m := 2) (by omega) hn
  rw [show 2 - 2 = 0 from rfl, pow_zero, mul_one, laplaceFunctional_lagQ_sq hn] at hq
  norm_num at hq
  exact Nat.cast_injective (R := ℚ) (hq.trans (by norm_num : ((2 : ℕ) : ℚ) = 2).symm)

/-- Exact values `[S 1 1, ..., S 1 7]` of balanced circular Smirnov word counts for `m = 1`. -/
theorem table_one_row_1 : List.map (S 1) [1, 2, 3, 4, 5, 6, 7] = [0, 0, 0, 0, 0, 0, 0] := by
  simp [S_one_eq_zero]

/-- Exact values `[S 2 1, ..., S 2 7]` of balanced circular Smirnov word counts for `m = 2`. -/
theorem table_one_row_2 : List.map (S 2) [1, 2, 3, 4, 5, 6, 7] = [2, 2, 2, 2, 2, 2, 2] := by
  simp [S_two_eq_two]

/-- Exact values `[S 3 1, ..., S 3 7]` of balanced circular Smirnov word counts for `m = 3`. -/
theorem table_one_row_3 :
    List.map (S 3) [1, 2, 3, 4, 5, 6, 7] = [6, 24, 132, 804, 5196, 34872, 240288] := by
  simp only [List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact S_eq_of_listLaplaceEval (by decide) (by decide) (by decide)

/-- Exact values `[S 4 1, ..., S 4 7]` of balanced circular Smirnov word counts for `m = 4`. -/
theorem table_one_row_4 :
    List.map (S 4) [1, 2, 3, 4, 5, 6, 7] =
      [24, 744, 33960, 1820232, 106721784, 6627719256, 428434032456] := by
  simp only [List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact S_eq_of_listLaplaceEval (by decide) (by decide) (by decide)

/-- Exact values `[S 5 1, ..., S 5 7]` of balanced circular Smirnov word counts for `m = 5`. -/
theorem table_one_row_5 :
    List.map (S 5) [1, 2, 3, 4, 5, 6, 7] =
      [120, 35160, 16841160, 9960343920, 6633577962720, 4768569352231680,
       3615532424230568640] := by
  simp only [List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact S_eq_of_listLaplaceEval (by decide) (by decide) (by decide)

/-- Complete matrix of exact balanced circular Smirnov word counts `S m n` for `1 ≤ m ≤ 5` and
`1 ≤ n ≤ 7`. -/
theorem table_one_values :
    List.map (fun m ↦ List.map (S m) [1, 2, 3, 4, 5, 6, 7]) [1, 2, 3, 4, 5] =
      [[0, 0, 0, 0, 0, 0, 0],
       [2, 2, 2, 2, 2, 2, 2],
       [6, 24, 132, 804, 5196, 34872, 240288],
       [24, 744, 33960, 1820232, 106721784, 6627719256, 428434032456],
       [120, 35160, 16841160, 9960343920, 6633577962720, 4768569352231680,
        3615532424230568640]] := by
  change [List.map (S 1) [1, 2, 3, 4, 5, 6, 7], List.map (S 2) [1, 2, 3, 4, 5, 6, 7],
    List.map (S 3) [1, 2, 3, 4, 5, 6, 7], List.map (S 4) [1, 2, 3, 4, 5, 6, 7],
    List.map (S 5) [1, 2, 3, 4, 5, 6, 7]] = _
  rw [table_one_row_1, table_one_row_2, table_one_row_3, table_one_row_4, table_one_row_5]

end TableOne

end Papers.arxiv_2510_26597
