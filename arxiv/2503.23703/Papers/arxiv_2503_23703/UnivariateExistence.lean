module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23703.Univariate
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.BigOperators

/-!
# Univariate Existence Criterion, Worked Examples, and Solutions at Infinity ($n = 1$)

Continuation of Section 3.1 of Grigoriev and Garay López, *Minimal solutions of tropical linear
differential systems* (`arXiv:2503.23703v1`), formalized under standard Lean axioms:

- Theorem 3.16: empty-solution criterion (i) and sharp characterization of
  two-element minimal solutions (repaired (ii), with counterexample `P = ![0, 1, 1]` for `k = 2`).
- Worked examples: `k = 1` (Example 3.10) and `P = 0` (`k(k+1)/2` minimal
  solutions).
- Tropical solutions at $\infty$, repaired Lemma 3.18, and repaired Corollary 3.19.

## Formalization Notes

- Theorem 3.16 (ii): the forward direction fails for `k ≥ 2` (`P = ![0, 1, 1]` is
  holonomic with no two-element minimal solutions yet `P 2 - 2 < P 0`); repaired via
  `no_two_elem_minSol1_iff_injOn` and `injective_evalA1_iff`.
- Lemma 3.18 (ii): `{0, -r}` is minimal iff `r = maxShift1 P - P 0 ≥ 1`
  and `¬ IsMaxShiftAttainedTwice P`.
- Corollary 3.19 (ii): requires `(minSolSet1 P).Nonempty` and
  `k = 1 ∨ IsMaxShiftAttainedTwice P`.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Criterion of existence of a nonzero solution (Theorem 3.16) -/

section ExistenceCriterion

private theorem discrete_ivt_step_le_one {f : ℕ → ℤ} (hstep : ∀ n, f (n + 1) ≤ f n + 1)
    {t : ℤ} {N : ℕ} (h0 : f 0 ≤ t) (hN : t ≤ f N) : ∃ n ≤ N, f n = t := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hN⟩
  | succ N ih =>
    by_cases h : t ≤ f N
    · obtain ⟨n, hn, hfn⟩ := ih h; exact ⟨n, Nat.le_succ_of_le hn, hfn⟩
    · have := hstep N; exact ⟨N + 1, le_rfl, by omega⟩

/-- `evalA1 P j = P 0 + j` for all `j : ℕ` iff `P 0 ≤ P i - i` for all `i : Fin (k + 1)`. -/
theorem evalA1_eq_add_iff {k : ℕ} {P : TLDE1 k} :
    (∀ j : ℕ, evalA1 P j = P 0 + (j : ℤ)) ↔ ∀ i : Fin (k + 1), P 0 ≤ P i - (i.1 : ℤ) := by
  constructor
  · intro hall i; have hle := evalA1_le P i le_rfl; rw [hall i.1] at hle; omega
  · intro hall j
    refine le_antisymm (by simpa using evalA1_le P 0 (Nat.zero_le j))
      (le_evalA1_iff.mpr fun i _ ↦ by have := hall i; omega)

/-- `evalA1 P` is injective on `ℕ` iff `P 0 ≤ P i - i` for all `i : Fin (k + 1)`. -/
theorem injective_evalA1_iff {k : ℕ} {P : TLDE1 k} :
    Function.Injective (evalA1 P) ↔ ∀ i : Fin (k + 1), P 0 ≤ P i - (i.1 : ℤ) := by
  constructor
  · intro hinj; rw [← evalA1_eq_add_iff]; by_contra hnot
    have hex_drop : ∃ j : ℕ, evalA1 P (j + 1) ≤ evalA1 P j := by
      by_contra hno; push Not at hno; refine hnot fun j ↦ ?_
      induction j with
      | zero => simp [evalA1_zero]
      | succ j ih => have := evalA1_succ_le P j; have := hno j; omega
    obtain ⟨j₀, hj₀⟩ := hex_drop
    let N : ℕ := k + (evalA1 P j₀ - evalA1 P k).toNat
    have hN : evalA1 P j₀ ≤ evalA1 P (j₀ + 1 + N) := by
      rw [evalA1_eq_add_sub_of_ge P (by omega : k ≤ j₀ + 1 + N)]; omega
    obtain ⟨n, _, hn⟩ := discrete_ivt_step_le_one (f := fun n ↦ evalA1 P (j₀ + 1 + n))
      (fun n ↦ by simpa [Nat.add_assoc] using evalA1_succ_le P (j₀ + 1 + n)) hj₀ hN
    have := hinj hn; omega
  · intro hall p q hpq
    rw [evalA1_eq_add_iff.mpr hall p, evalA1_eq_add_iff.mpr hall q] at hpq; omega

/-- Theorem 3.16 (i): `minSolSet1 P = ∅` iff `P 0 < P i - i` for all `1 ≤ i ≤ k`. -/
theorem minSolSet1_eq_empty_iff {k : ℕ} {P : TLDE1 k} :
    minSolSet1 P = ∅ ↔ ∀ i : Fin (k + 1), 1 ≤ i.1 → P 0 < P i - (i.1 : ℤ) := by
  constructor
  · intro hempty i hi
    have hno_sing : ∀ j : ℕ, ¬ IsInHyperplaneA1 P j := fun j hj ↦ by
      have : ({j} : Set ℕ) ∈ minSolSet1 P := singleton_mem_minSolSet1_iff.mpr hj
      rw [hempty] at this; exact this
    have hinj : Function.Injective (evalA1 P) := fun p q hpq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : ({p, q} : Set ℕ) ∈ minSolSet1 P :=
          (pair_mem_minSolSet1_iff hlt).mpr ⟨hno_sing p, hno_sing q, hpq⟩
        rw [hempty] at hmem; exact hmem
      · have hmem : ({q, p} : Set ℕ) ∈ minSolSet1 P :=
          (pair_mem_minSolSet1_iff hgt).mpr ⟨hno_sing q, hno_sing p, hpq.symm⟩
        rw [hempty] at hmem; exact hmem
    rcases lt_or_eq_of_le (injective_evalA1_iff.mp hinj i) with hlt | heq
    · exact hlt
    · exfalso
      have hA := evalA1_eq_add_iff.mpr (injective_evalA1_iff.mp hinj) i.1
      exact hno_sing i.1 (isInHyperplaneA1_iff.mpr
        ⟨0, i, fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
          Nat.zero_le _, le_rfl, by simp [hA], by rw [hA]; omega⟩)
  · intro hstrict
    have hle : ∀ i : Fin (k + 1), P 0 ≤ P i - (i.1 : ℤ) := fun i ↦ by
      rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
      · have : i = 0 := Fin.ext h0; subst this; simp
      · exact (hstrict i hpos).le
    have hA := evalA1_eq_add_iff.mpr hle
    have hno_sing : ∀ j : ℕ, ¬ IsInHyperplaneA1 P j := fun j hj ↦ by
      obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp hj
      rw [hA j] at h1 h2
      have h0 : ∀ i : Fin (k + 1),
          P i + (j : ℤ) - (i.1 : ℤ) = P 0 + (j : ℤ) → i = 0 := fun i hi ↦ by
        by_contra hne
        have := hstrict i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
        omega
      exact h12 ((h0 i₁ h1).trans (h0 i₂ h2).symm)
    ext S; simp only [Set.mem_empty_iff_false, iff_false]
    intro hS; obtain ⟨p, q, hpq, rfl⟩ := exists_pair_of_mem_minSolSet1 hS
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hS; exact hno_sing p hS
    · have heq := ((pair_mem_minSolSet1_iff hlt).mp hS).2.2; rw [hA p, hA q] at heq; omega

/-- Theorem 3.16 (i), solution-set form: `solSet1 P = {∅}` iff
`P 0 < P i - i` for all `1 ≤ i ≤ k`. -/
theorem solSet1_eq_singleton_empty_iff {k : ℕ} {P : TLDE1 k} :
    solSet1 P = {∅} ↔ ∀ i : Fin (k + 1), 1 ≤ i.1 → P 0 < P i - (i.1 : ℤ) := by
  rw [← minSolSet1_eq_empty_iff]
  constructor
  · intro hsol; ext S; simp only [Set.mem_empty_iff_false, iff_false]
    intro hS; obtain ⟨⟨hSsol, hSne⟩, _⟩ := mem_minSolSet1_aux.mp hS
    have hmem : S ∈ solSet1 P := mem_solSet1_aux.mpr hSsol
    rw [hsol, Set.mem_singleton_iff] at hmem; exact hSne hmem
  · intro hempty; ext S; simp only [mem_solSet1_aux, Set.mem_singleton_iff]
    refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ isSol1_empty P⟩
    by_contra hne
    have hfun : ∀ X : Set ℕ, (fun _ : Fin 1 ↦ X) = fun l ↦ if l = 0 then X else ∅ := fun X ↦ by
      ext l x; fin_cases l; simp
    have hS' : IsSol P.toTLDE (fun _ : Fin 1 ↦ S) := by
      rw [hfun]; exact isSol_singleVar_iff.mpr hS
    obtain ⟨j₁, j₂, p, q, _, hT', _⟩ :=
      exists_two_monomials_sol_le hS' (fun hbot ↦ hne (congr_fun hbot 0))
    obtain rfl : j₁ = 0 := Subsingleton.elim _ _
    obtain rfl : j₂ = 0 := Subsingleton.elim _ _
    have hTpair : singleSol (0 : Fin 1) p ⊔ singleSol (0 : Fin 1) q = fun _ : Fin 1 ↦ {p, q} := by
      ext l x; fin_cases l; simp [singleSol_apply, or_comm]
    rw [hTpair, hfun] at hT'
    have hTsol : IsSol1 P {p, q} := isSol_singleVar_iff.mp hT'
    by_cases hsp : IsSol1 P {p}
    · have hm : ({p} : Set ℕ) ∈ minSolSet1 P := singleton_mem_minSolSet1_iff.mpr hsp
      rw [hempty] at hm; exact hm
    · by_cases hsq : IsSol1 P {q}
      · have hm : ({q} : Set ℕ) ∈ minSolSet1 P := singleton_mem_minSolSet1_iff.mpr hsq
        rw [hempty] at hm; exact hm
      · have hm : ({p, q} : Set ℕ) ∈ minSolSet1 P := mem_minSolSet1_aux.mpr
          ⟨⟨hTsol, Set.nonempty_iff_ne_empty.mp ⟨p, by simp⟩⟩, fun U hU hUne hUsub ↦ by
            by_contra hnot; rcases subset_pair_cases hUsub hUne hnot with rfl | rfl
            · exact hsp hU
            · exact hsq hU⟩
        rw [hempty] at hm; exact hm

/-- Exact characterization of absence of two-element minimal solutions (repaired Theorem
3.16 (ii)). -/
theorem no_two_elem_minSol1_iff_injOn {k : ℕ} {P : TLDE1 k} :
    (∀ p q : ℕ, p < q → ({p, q} : Set ℕ) ∉ minSolSet1 P) ↔
      Set.InjOn (evalA1 P) {j : ℕ | ¬ IsInHyperplaneA1 P j} := by
  constructor
  · intro hno p hp q hq heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno p q hlt ((pair_mem_minSolSet1_iff hlt).mpr ⟨hp, hq, heq⟩)
    · exact hno q p hgt ((pair_mem_minSolSet1_iff hgt).mpr ⟨hq, hp, heq.symm⟩)
  · intro hinj p q hlt hmin
    obtain ⟨hp, hq, heq⟩ := (pair_mem_minSolSet1_iff hlt).mp hmin
    exact hlt.ne (hinj hp hq heq)

/-- Theorem 3.16 (ii) reverse direction (unconditional for all `k`). -/
theorem no_two_elem_minSol1_of_le_sub {k : ℕ} {P : TLDE1 k}
    (h : ∀ i : Fin (k + 1), P 0 ≤ P i - (i.1 : ℤ)) :
    ∀ p q : ℕ, p < q → ({p, q} : Set ℕ) ∉ minSolSet1 P :=
  no_two_elem_minSol1_iff_injOn.mpr ((injective_evalA1_iff.mpr h).injOn)

/-- Counterexample showing the forward direction of Theorem 3.16 (ii) fails for
`k = 2`: `P = ![0, 1, 1]` is holonomic with no two-element minimal solutions yet `P 2 - 2 < P 0`. -/
theorem counterexample_existence_ii :
    let P : TLDE1 2 := ![0, 1, 1]
    IsHolonomic1 P ∧
      (∀ p q : ℕ, p < q → ({p, q} : Set ℕ) ∉ minSolSet1 P) ∧
      ¬ (∀ i : Fin 3, P 0 ≤ P i - (i.1 : ℤ)) := by
  intro P
  have hA0 : evalA1 P 0 = 0 := by simp [evalA1_zero, P]
  have hA1 : evalA1 P 1 = 1 := le_antisymm (by simpa [P] using evalA1_le P 0 (Nat.zero_le 1))
    (le_evalA1_iff.mpr fun i hi ↦ by fin_cases i <;> simp [P] at hi ⊢)
  have hhyp1 : IsInHyperplaneA1 P 1 := isInHyperplaneA1_iff.mpr
    ⟨0, 1, by decide, by decide, by decide, by simp [P, hA1], by simp [P, hA1]⟩
  have hA2 : evalA1 P 2 = 1 := le_antisymm (by simpa [P] using evalA1_le P 2 le_rfl)
    (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [P])
  have hnot2 : ¬ IsInHyperplaneA1 P 2 := fun hhyp ↦ by
    obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp hhyp
    rw [hA2] at h1 h2; fin_cases i₁ <;> fin_cases i₂ <;> simp [P] at h12 h1 h2
  refine ⟨isHolonomic1_iff_not_isInHyperplaneA1.mpr hnot2, ?_,
    fun h ↦ by have := h 2; simp [P] at this⟩
  rw [no_two_elem_minSol1_iff_injOn]
  intro p hp q hq heq
  have hp1 : p ≠ 1 := fun h ↦ hp (h ▸ hhyp1); have hq1 : q ≠ 1 := fun h ↦ hq (h ▸ hhyp1)
  rcases Nat.eq_zero_or_pos p with rfl | _ <;> rcases Nat.eq_zero_or_pos q with rfl | _
  · rfl
  · rw [hA0, evalA1_eq_add_sub_of_ge P (by omega : 2 ≤ q), hA2] at heq; omega
  · rw [hA0, evalA1_eq_add_sub_of_ge P (by omega : 2 ≤ p), hA2] at heq; omega
  · rw [evalA1_eq_add_sub_of_ge P (by omega : 2 ≤ p),
      evalA1_eq_add_sub_of_ge P (by omega : 2 ≤ q), hA2] at heq; omega

end ExistenceCriterion

/-! ### Worked examples: $k = 1$ (Example 3.10) and $P = 0$ -/

section Examples

private theorem not_hyp_k1_zero (P : TLDE1 1) : ¬ IsInHyperplaneA1 P 0 := fun h ↦ by
  obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
  exact h12 (Fin.ext (by omega))

private theorem evalA1_k1_one (P : TLDE1 1) : evalA1 P 1 = min (P 0 + 1) (P 1) :=
  le_antisymm (le_min (by simpa using evalA1_le P 0 (Nat.zero_le 1))
      (by simpa using evalA1_le P 1 le_rfl))
    (le_evalA1_iff.mpr fun i _ ↦ by
      fin_cases i
      · exact le_trans (min_le_left _ _) (by simp)
      · exact le_trans (min_le_right _ _) (by simp))

/-- Example 3.10 (first bullet): for `k = 1`, `P 1 - 1 > P 0` implies
`minSolSet1 P = ∅`. -/
theorem example_k1_no_sol {P : TLDE1 1} (h : P 1 - 1 > P 0) : minSolSet1 P = ∅ :=
  minSolSet1_eq_empty_iff.mpr fun i hi ↦ by fin_cases i <;> simp at hi ⊢; omega

/-- Example 3.10 (second bullet): for `k = 1`, `P 1 - P 0 = 1` implies
`minSolSet1 P = {{q} | q ≥ 1}` (non-holonomic). -/
theorem example_k1_nonholonomic {P : TLDE1 1} (h : P 1 - P 0 = 1) :
    minSolSet1 P = {S | ∃ q : ℕ, 1 ≤ q ∧ S = {q}} := by
  have h1 : evalA1 P 1 = P 1 := by rw [evalA1_k1_one, min_eq_right (by omega)]
  have hk : IsInHyperplaneA1 P 1 := isInHyperplaneA1_iff.mpr
    ⟨0, 1, by decide, by decide, by decide, by simp [h1]; omega, by simp [h1]⟩
  ext S; simp only [Set.mem_ofPred_eq]
  constructor
  · intro hS
    by_cases hord : ((1 : ℤ) : WithTop ℤ) ≤ setOrd S
    · obtain ⟨i, rfl⟩ := (highPart1_eq_of_mem_singSet1 hk ▸ mem_highPart1_iff.mpr ⟨hS, hord⟩ :
        S ∈ {S | ∃ i : ℕ, S = {i + 1}})
      exact ⟨i + 1, by omega, rfl⟩
    · obtain ⟨p, q, rfl, ⟨hpq, hq1⟩ | ⟨hnotk, _, _, _⟩⟩ :=
        mem_finPart1_cases (mem_finPart1_iff.mpr ⟨hS, hord⟩)
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0
        rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hS
        exact absurd hS (not_hyp_k1_zero P)
      · exact absurd hk hnotk
  · rintro ⟨q, hq, rfl⟩
    rw [singleton_mem_minSolSet1_iff, isInHyperplaneA1_iff_of_ge hq]; exact hk

/-- Example 3.10 (third bullet): for `k = 1`, `P 0 - P 1 ≥ 0` implies
`minSolSet1 P = {{0, (P 0 - P 1 + 1).toNat}}`. -/
theorem example_k1_unique {P : TLDE1 1} (h : P 0 - P 1 ≥ 0) :
    minSolSet1 P = {{0, (P 0 - P 1 + 1).toNat}} := by
  have hanti : ∀ i : Fin 1, P i.succ ≤ P i.castSucc := fun i ↦ by
    fin_cases i; change P 1 ≤ P 0; omega
  have h1 : evalA1 P 1 = P 1 := by rw [evalA1_k1_one, min_eq_right (by omega)]
  have hnot1 : ¬ IsInHyperplaneA1 P 1 := fun hhyp ↦ by
    obtain ⟨i₁, i₂, h12, _, _, he1, he2⟩ := isInHyperplaneA1_iff.mp hhyp
    rw [h1] at he1 he2; fin_cases i₁ <;> fin_cases i₂ <;> simp at h12 he1 he2 <;> omega
  ext S; simp only [Set.mem_singleton_iff]
  constructor
  · intro hS
    have hfin : S ∈ finPart1 P := mem_finPart1_iff.mpr ⟨hS, fun hord ↦ by
      have hmem : S ∈ highPart1 P := mem_highPart1_iff.mpr ⟨hS, hord⟩
      rw [highPart1_eq_empty_of_not_mem_singSet1 hnot1] at hmem; exact hmem⟩
    obtain ⟨p, q, rfl, ⟨hpq, hq1⟩ | ⟨_, hp1, h1q, _⟩⟩ := mem_finPart1_cases hfin
    · have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hS
      exact absurd hS (not_hyp_k1_zero P)
    · have hp0 : p = 0 := by omega
      subst hp0
      have heq := ((pair_mem_minSolSet1_iff h1q).mp hS).2.2
      rw [evalA1_zero, evalA1_eq_add_sub_of_ge P h1q, h1] at heq
      have h0 : P ⟨0, Nat.zero_lt_succ 1⟩ = P 0 := rfl; rw [h0] at heq
      have hqeq : q = (P 0 - P 1 + 1).toNat := by omega
      rw [hqeq]
  · rintro rfl; simpa [Fin.last] using (mem_minSolSet1_of_antitone hanti 0).2

/-- Theorem 3.16 (ii) holds verbatim for `k = 1`. -/
theorem no_two_elem_minSol1_iff_of_k1 {P : TLDE1 1} :
    (∀ p q : ℕ, p < q → ({p, q} : Set ℕ) ∉ minSolSet1 P) ↔
      ∀ i : Fin 2, P 0 ≤ P i - (i.1 : ℤ) := by
  refine ⟨fun hno i ↦ ?_, no_two_elem_minSol1_of_le_sub⟩
  fin_cases i
  · simp
  · by_contra hlt; have hge : P 0 - P 1 ≥ 0 := by simp at hlt; omega
    have hmem : ({0, (P 0 - P 1 + 1).toNat} : Set ℕ) ∈ minSolSet1 P := by
      rw [example_k1_unique hge]; rfl
    exact hno 0 (P 0 - P 1 + 1).toNat (by omega) hmem

/-- The zero TLDE `P = fun _ ↦ 0` of order `k` is holonomic, has
`minSolSet1 P = {{p, q} | p < q ≤ k}`, and `(minSolSet1 P).ncard = k * (k + 1) / 2`. -/
theorem example_zero_tlde1 (k : ℕ) :
    let P : TLDE1 k := fun _ ↦ 0
    IsHolonomic1 P ∧
      minSolSet1 P = {S | ∃ p q : ℕ, p < q ∧ q ≤ k ∧ S = {p, q}} ∧
      (minSolSet1 P).ncard = k * (k + 1) / 2 := by
  intro P
  have hanti : Antitone P := fun _ _ _ ↦ le_rfl
  have hnot_all : ∀ α : ℕ, ¬ IsInHyperplaneA1 P α := fun α ↦ by
    by_cases hα : α ≤ k
    · exact (evalA1_of_antitone hanti ⟨α, Nat.lt_succ_of_le hα⟩).2
    · rw [isInHyperplaneA1_iff_of_ge (Nat.le_of_not_ge hα)]
      exact (evalA1_of_antitone hanti (Fin.last k)).2
  have heval0 : ∀ α : ℕ, α ≤ k → evalA1 P α = 0 := fun α hα ↦
    (evalA1_of_antitone hanti ⟨α, Nat.lt_succ_of_le hα⟩).1
  have hset : minSolSet1 P = {S | ∃ p q : ℕ, p < q ∧ q ≤ k ∧ S = {p, q}} := by
    ext S; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hS; obtain ⟨p, q, hpq, rfl⟩ := exists_pair_of_mem_minSolSet1 hS
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · rw [Set.pair_eq_singleton, singleton_mem_minSolSet1_iff] at hS; exact absurd hS (hnot_all p)
      · have heq := ((pair_mem_minSolSet1_iff hlt).mp hS).2.2
        rw [heval0 p (minSol1_pair_lt hS hlt).le] at heq
        refine ⟨p, q, hlt, ?_, rfl⟩
        by_contra hgt
        rw [evalA1_eq_add_sub_of_ge P (Nat.le_of_not_ge hgt), heval0 k le_rfl] at heq; omega
    · rintro ⟨p, q, hlt, hqk, rfl⟩
      exact (pair_mem_minSolSet1_iff hlt).mpr
        ⟨hnot_all p, hnot_all q, by rw [heval0 p (le_trans hlt.le hqk), heval0 q hqk]⟩
  refine ⟨isHolonomic1_iff_not_isInHyperplaneA1.mpr (hnot_all k), hset, ?_⟩
  let idx : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun x ↦ x.1 < x.2
  let f : Fin (k + 1) × Fin (k + 1) → Set ℕ := fun x ↦ {x.1.1, x.2.1}
  have himg : minSolSet1 P = f '' (idx : Set (Fin (k + 1) × Fin (k + 1))) := by
    rw [hset]; ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, idx, Finset.mem_filter,
      Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨p, q, hlt, hqk, hS⟩ ↦ ⟨(⟨p, by omega⟩, ⟨q, by omega⟩), hlt, hS.symm⟩,
      fun ⟨⟨p, q⟩, hlt, hS⟩ ↦ ⟨p.1, q.1, hlt, Nat.lt_succ_iff.mp q.2, hS.symm⟩⟩
  have hinj : Set.InjOn f (idx : Set (Fin (k + 1) × Fin (k + 1))) := by
    rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 heq
    simp only [Finset.mem_coe, idx, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only [f] at heq
    have hp1 : p₁.1 ∈ ({p₂.1, q₂.1} : Set ℕ) := heq ▸ Set.mem_insert p₁.1 {q₁.1}
    have hq1 : q₁.1 ∈ ({p₂.1, q₂.1} : Set ℕ) := heq ▸ Set.mem_insert_of_mem p₁.1 rfl
    have hp2 : p₂.1 ∈ ({p₁.1, q₁.1} : Set ℕ) := heq.symm ▸ Set.mem_insert p₂.1 {q₂.1}
    have hq2 : q₂.1 ∈ ({p₁.1, q₁.1} : Set ℕ) := heq.symm ▸ Set.mem_insert_of_mem p₂.1 rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hq1 hp2 hq2
    have h1' : p₁.1 < q₁.1 := h1; have h2' : p₂.1 < q₂.1 := h2
    have hp : p₁.1 = p₂.1 := by omega
    have hq : q₁.1 = q₂.1 := by omega
    exact Prod.ext (Fin.ext hp) (Fin.ext hq)
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset]
  have hcard : idx.card = ∑ q : Fin (k + 1), q.1 := by
    let e : (Σ q : Fin (k + 1), Fin q.1) ≃ {x : Fin (k + 1) × Fin (k + 1) // x ∈ idx} :=
      { toFun := fun ⟨q, p⟩ ↦ ⟨(⟨p.1, lt_trans p.2 q.2⟩, q),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
        invFun := fun ⟨⟨p, q⟩, h⟩ ↦ ⟨q, ⟨p.1, (Finset.mem_filter.mp h).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin] using (Fintype.card_congr e).symm
  rw [hcard, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i), Finset.sum_range_id,
    Nat.add_sub_cancel, Nat.mul_comm]

end Examples

/-! ### Tropical solutions at $\infty$ (repaired Lemma 3.18 and Corollary 3.19) -/

section SolutionsAtInfty

/-- The maximum of a subset `T ⊆ Set.Iic (0 : ℤ)` in `WithBot ℤ`. -/
noncomputable def setMaxNonpos (T : Set ℤ) : WithBot ℤ :=
  let N : Set ℕ := {n : ℕ | -(n : ℤ) ∈ T}
  let _ := Classical.dec N.Nonempty
  let _ := Classical.decPred (· ∈ N)
  if h : N.Nonempty then ((-((Nat.find h : ℕ) : ℤ) : ℤ) : WithBot ℤ) else ⊥

/-- `setMaxNonpos ∅ = ⊥`. -/
@[simp, grind =]
theorem setMaxNonpos_empty : setMaxNonpos ∅ = ⊥ := by classical simp [setMaxNonpos]

/-- `setMaxNonpos` on a nonempty subset of `Set.Iic 0` attains a maximum element in `T`. -/
theorem exists_mem_setMaxNonpos_eq {T : Set ℤ} (hT : T ⊆ Set.Iic 0) (hne : T.Nonempty) :
    ∃ m ∈ T, setMaxNonpos T = (m : WithBot ℤ) ∧ ∀ s ∈ T, s ≤ m := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀_le : s₀ ≤ 0 := hT hs₀
  have hN : ({n : ℕ | -(n : ℤ) ∈ T}).Nonempty :=
    ⟨(-s₀).toNat, by
      change -(((-s₀).toNat : ℕ) : ℤ) ∈ T
      have : -(((-s₀).toNat : ℕ) : ℤ) = s₀ := by omega
      rw [this]; exact hs₀⟩
  refine ⟨-((Nat.find hN : ℕ) : ℤ), Nat.find_spec hN,
    by simp only [setMaxNonpos, dite_eq_left hN], fun s hs ↦ ?_⟩
  have hs_le : s ≤ 0 := hT hs
  have hmem : (-s).toNat ∈ {n : ℕ | -(n : ℤ) ∈ T} := by
    change -(((-s).toNat : ℕ) : ℤ) ∈ T
    have : -(((-s).toNat : ℕ) : ℤ) = s := by omega
    rw [this]; exact hs
  have := Nat.find_min' hN hmem; omega

/-- `setMaxNonpos {s} = (s : WithBot ℤ)` for `s ≤ 0`. -/
@[simp, grind =]
theorem setMaxNonpos_singleton {s : ℤ} (hs : s ≤ 0) :
    setMaxNonpos {s} = (s : WithBot ℤ) := by
  obtain ⟨m, hm, heq, _⟩ := exists_mem_setMaxNonpos_eq (Set.singleton_subset_iff.mpr hs) ⟨s, rfl⟩
  rw [Set.mem_singleton_iff.mp hm] at heq; exact heq

/-- Valuation $\mathrm{val}_S^{(\infty)}(i)$ at $\infty$ for $S \subseteq \mathbb{Z}_{\le 0}$. -/
@[expose]
noncomputable def tropValInfty (S : Set ℤ) (i : ℕ) : WithBot ℤ :=
  if i = 0 then setMaxNonpos S
  else setMaxNonpos {s ∈ S | s ≤ -1} + ((-(i : ℤ) : ℤ) : WithBot ℤ)

/-- Definitional expansion of `tropValInfty`. -/
theorem tropValInfty_def (S : Set ℤ) (i : ℕ) :
    tropValInfty S i = if i = 0 then setMaxNonpos S
      else setMaxNonpos {s ∈ S | s ≤ -1} + ((-(i : ℤ) : ℤ) : WithBot ℤ) := rfl

/-- `tropValInfty S 0 = setMaxNonpos S`. -/
@[simp, grind =]
theorem tropValInfty_zero (S : Set ℤ) : tropValInfty S 0 = setMaxNonpos S := by simp [tropValInfty]

/-- `tropValInfty S i` for `1 ≤ i`. -/
theorem tropValInfty_of_pos (S : Set ℤ) {i : ℕ} (hi : 1 ≤ i) :
    tropValInfty S i = setMaxNonpos {s ∈ S | s ≤ -1} + ((-(i : ℤ) : ℤ) : WithBot ℤ) := by
  simp [tropValInfty, show i ≠ 0 by omega]

/-- `tropValInfty {-(r : ℤ)} i = -(r : ℤ) - i` for all `i : ℕ` when `1 ≤ r`. -/
theorem tropValInfty_singleton_neg {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    tropValInfty {-(r : ℤ)} i = ((-(r : ℤ) - (i : ℤ) : ℤ) : WithBot ℤ) := by
  by_cases hi : i = 0
  · subst hi; rw [tropValInfty_zero, setMaxNonpos_singleton (by omega)]; simp
  · rw [tropValInfty_of_pos _ (Nat.pos_of_ne_zero hi)]
    have hfilt : {s ∈ ({-(r : ℤ)} : Set ℤ) | s ≤ -1} = {-(r : ℤ)} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    rw [hfilt, setMaxNonpos_singleton (by omega), ← WithBot.coe_add, sub_eq_add_neg]

/-- `tropValInfty {0, -(r : ℤ)} i` equals `0` for `i = 0` and `-(r : ℤ) - i` for `i ≥ 1`. -/
theorem tropValInfty_pair_zero_neg {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    tropValInfty {0, -(r : ℤ)} i =
      if i = 0 then (0 : WithBot ℤ) else ((-(r : ℤ) - (i : ℤ) : ℤ) : WithBot ℤ) := by
  split_ifs with hi
  · subst hi; rw [tropValInfty_zero]
    obtain ⟨m, hm, heq, hmax⟩ := exists_mem_setMaxNonpos_eq (T := {0, -(r : ℤ)})
      (fun x hx ↦ by rcases hx with rfl | rfl <;> change _ ≤ (0 : ℤ) <;> omega)
      ⟨0, Set.mem_insert 0 _⟩
    have := hmax 0 (Set.mem_insert 0 _)
    have hm0 : m = 0 := by rcases hm with rfl | rfl <;> omega
    rw [heq, hm0]; rfl
  · rw [tropValInfty_of_pos _ (Nat.pos_of_ne_zero hi)]
    have hfilt : {s ∈ ({0, -(r : ℤ)} : Set ℤ) | s ≤ -1} = {-(r : ℤ)} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hs⟩ ↦ by rcases h with rfl | rfl <;> omega, fun h ↦ ⟨Or.inr h, by omega⟩⟩
    rw [hfilt, setMaxNonpos_singleton (by omega), ← WithBot.coe_add, sub_eq_add_neg]

/-- Single term $a_i + \mathrm{val}_S^{(\infty)}(i)$ of `P : TLDE1 k` at $\infty$. -/
@[expose]
noncomputable def tlde1TermInfty {k : ℕ} (P : TLDE1 k) (S : Set ℤ) (i : Fin (k + 1)) :
    WithBot ℤ :=
  (P i : WithBot ℤ) + tropValInfty S i.1

/-- Definitional expansion of `tlde1TermInfty`. -/
theorem tlde1TermInfty_def {k : ℕ} (P : TLDE1 k) (S : Set ℤ) (i : Fin (k + 1)) :
    tlde1TermInfty P S i = (P i : WithBot ℤ) + tropValInfty S i.1 := rfl

/-- Tropical evaluation at $\infty$:
$\max_{0 \le i \le k} \{a_i + \mathrm{val}_S^{(\infty)}(i)\}$. -/
@[expose]
noncomputable def tropEval1Infty {k : ℕ} (P : TLDE1 k) (S : Set ℤ) : WithBot ℤ :=
  Finset.univ.sup (tlde1TermInfty P S)

/-- Definitional expansion of `tropEval1Infty`. -/
theorem tropEval1Infty_def {k : ℕ} (P : TLDE1 k) (S : Set ℤ) :
    tropEval1Infty P S = Finset.univ.sup (tlde1TermInfty P S) := rfl

/-- `S ⊆ ℤ_{≤ 0}` is a tropical solution of `P : TLDE1 k` at $\infty$. -/
@[expose]
def IsSolInfty {k : ℕ} (P : TLDE1 k) (S : Set ℤ) : Prop :=
  S ⊆ Set.Iic 0 ∧
    (tropEval1Infty P S = ⊥ ∨
      ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧
        tlde1TermInfty P S i₁ = tropEval1Infty P S ∧
        tlde1TermInfty P S i₂ = tropEval1Infty P S)

/-- Characterization of `IsSolInfty P S`. -/
theorem isSolInfty_iff {k : ℕ} {P : TLDE1 k} {S : Set ℤ} :
    IsSolInfty P S ↔
      S ⊆ Set.Iic 0 ∧
        (tropEval1Infty P S = ⊥ ∨
          ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧
            tlde1TermInfty P S i₁ = tropEval1Infty P S ∧
            tlde1TermInfty P S i₂ = tropEval1Infty P S) := Iff.rfl

/-- Minimal nonempty tropical solutions of `P : TLDE1 k` at $\infty$. -/
def minSolSetInfty {k : ℕ} (P : TLDE1 k) : Set (Set ℤ) :=
  {S | Minimal (fun X ↦ IsSolInfty P X ∧ X ≠ ∅) S}

/-- Membership characterization of `minSolSetInfty P`. -/
theorem mem_minSolSetInfty_iff {k : ℕ} {P : TLDE1 k} {S : Set ℤ} :
    S ∈ minSolSetInfty P ↔
      (IsSolInfty P S ∧ S ≠ ∅) ∧ ∀ T, IsSolInfty P T → T ≠ ∅ → T ⊆ S → S ⊆ T :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hT hTne hTS ↦ h2 ⟨hT, hTne⟩ hTS⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun T ⟨hT, hTne⟩ hTS ↦ h2 T hT hTne hTS⟩⟩

/-- The shifted maximum $\max_{0 \le i \le k} \{a_i - i\}$ of `P : TLDE1 k`. -/
def maxShift1 {k : ℕ} (P : TLDE1 k) : ℤ :=
  (Finset.univ.image (fun i : Fin (k + 1) ↦ P i - (i.1 : ℤ))).max'
    (Finset.Nonempty.image ⟨0, Finset.mem_univ 0⟩ _)

/-- `P i - i ≤ maxShift1 P` for every `i : Fin (k + 1)`. -/
theorem le_maxShift1 {k : ℕ} (P : TLDE1 k) (i : Fin (k + 1)) :
    P i - (i.1 : ℤ) ≤ maxShift1 P :=
  Finset.le_max' (Finset.univ.image fun j : Fin (k + 1) ↦ P j - (j.1 : ℤ)) _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- `maxShift1 P` is attained by some `i : Fin (k + 1)`. -/
theorem exists_maxShift1_eq {k : ℕ} (P : TLDE1 k) :
    ∃ i : Fin (k + 1), P i - (i.1 : ℤ) = maxShift1 P := by
  obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image (fun i : Fin (k + 1) ↦ P i - (i.1 : ℤ)))
    (Finset.Nonempty.image ⟨0, Finset.mem_univ 0⟩ _))
  exact ⟨i, heq⟩

/-- `maxShift1 P ≤ z ↔ ∀ i, P i - i ≤ z`. -/
theorem maxShift1_le_iff {k : ℕ} {P : TLDE1 k} {z : ℤ} :
    maxShift1 P ≤ z ↔ ∀ i : Fin (k + 1), P i - (i.1 : ℤ) ≤ z :=
  ⟨fun hz i ↦ le_trans (le_maxShift1 P i) hz, fun hall ↦ by
    obtain ⟨i, hi⟩ := exists_maxShift1_eq P; rw [← hi]; exact hall i⟩

/-- Whether $\max_{0 \le i \le k} \{a_i - i\}$ is attained at two distinct indices `i₁ ≠ i₂`. -/
@[expose]
def IsMaxShiftAttainedTwice {k : ℕ} (P : TLDE1 k) : Prop :=
  ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧
    P i₁ - (i₁.1 : ℤ) = maxShift1 P ∧ P i₂ - (i₂.1 : ℤ) = maxShift1 P

/-- Definitional expansion of `IsMaxShiftAttainedTwice`. -/
theorem isMaxShiftAttainedTwice_def {k : ℕ} (P : TLDE1 k) :
    IsMaxShiftAttainedTwice P ↔
      ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧
        P i₁ - (i₁.1 : ℤ) = maxShift1 P ∧ P i₂ - (i₂.1 : ℤ) = maxShift1 P := Iff.rfl

private theorem not_isSolInfty_zero {k : ℕ} (P : TLDE1 k) : ¬ IsSolInfty P {0} := by
  have hne_bot : tropEval1Infty P {0} ≠ ⊥ := fun hb ↦ by
    have hle : tlde1TermInfty P {0} 0 ≤ tropEval1Infty P {0} := Finset.le_sup (Finset.mem_univ 0)
    rw [hb, tlde1TermInfty_def, Fin.val_zero, tropValInfty_zero,
      setMaxNonpos_singleton le_rfl] at hle
    simp at hle
  rintro ⟨_, hbot | ⟨i₁, i₂, h12, h1, h2⟩⟩
  · exact hne_bot hbot
  · have hpos : ∀ i : Fin (k + 1), i ≠ 0 → tlde1TermInfty P {0} i = ⊥ := fun i hi ↦ by
      rw [tlde1TermInfty_def, tropValInfty_of_pos _ (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))]
      have hem : {s ∈ ({0} : Set ℤ) | s ≤ -1} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]; rintro rfl; omega
      rw [hem, setMaxNonpos_empty, WithBot.bot_add, WithBot.add_bot]
    have h0 : ∀ i, tlde1TermInfty P {0} i = tropEval1Infty P {0} → i = 0 := fun i hi ↦ by
      by_contra h; exact hne_bot (hi.symm.trans (hpos i h))
    exact h12 ((h0 i₁ h1).trans (h0 i₂ h2).symm)

private theorem isSolInfty_singleton_neg_iff {k : ℕ} {P : TLDE1 k} {r : ℕ} (hr : 1 ≤ r) :
    IsSolInfty P {-(r : ℤ)} ↔ IsMaxShiftAttainedTwice P := by
  have hterm : ∀ i : Fin (k + 1),
      tlde1TermInfty P {-(r : ℤ)} i = (((P i - (i.1 : ℤ) - (r : ℤ)) : ℤ) : WithBot ℤ) := fun i ↦ by
    rw [tlde1TermInfty_def, tropValInfty_singleton_neg hr i.1, ← WithBot.coe_add]; congr 1; omega
  have heval : tropEval1Infty P {-(r : ℤ)} = ((maxShift1 P - (r : ℤ) : ℤ) : WithBot ℤ) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ ↦ by
        rw [hterm i, WithBot.coe_le_coe]; have := le_maxShift1 P i; omega
    · obtain ⟨i, hi⟩ := exists_maxShift1_eq P
      exact (by rw [hterm i, hi] : _ = tlde1TermInfty P {-(r : ℤ)} i) ▸
        Finset.le_sup (Finset.mem_univ i)
  rw [isSolInfty_iff, isMaxShiftAttainedTwice_def, heval]
  constructor
  · rintro ⟨_, hbot | ⟨i₁, i₂, h12, h1, h2⟩⟩
    · exact absurd hbot WithBot.coe_ne_bot
    · rw [hterm i₁, WithBot.coe_eq_coe] at h1; rw [hterm i₂, WithBot.coe_eq_coe] at h2
      exact ⟨i₁, i₂, h12, by omega, by omega⟩
  · rintro ⟨i₁, i₂, h12, h1, h2⟩
    exact ⟨Set.singleton_subset_iff.mpr (show -(r : ℤ) ≤ 0 by omega),
      Or.inr ⟨i₁, i₂, h12, by rw [hterm i₁, h1], by rw [hterm i₂, h2]⟩⟩

/-- Lemma 3.18 (i): for `1 ≤ r`, `{-(r : ℤ)} ∈ minSolSetInfty P` iff
`IsMaxShiftAttainedTwice P`. -/
theorem mem_minSolSetInfty_singleton_iff {k : ℕ} {P : TLDE1 k} {r : ℕ} (hr : 1 ≤ r) :
    ({-(r : ℤ)} : Set ℤ) ∈ minSolSetInfty P ↔ IsMaxShiftAttainedTwice P := by
  rw [mem_minSolSetInfty_iff, isSolInfty_singleton_neg_iff hr]
  refine ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, Set.singleton_ne_empty _⟩, fun T _ hTne hTsub ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hTne
  exact fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ (Set.mem_singleton_iff.mp (hTsub hx)) ▸ hx

/-- Repaired Lemma 3.18 (ii): for `1 ≤ r`, `{0, -(r : ℤ)} ∈ minSolSetInfty P` iff
`(r : ℤ) = maxShift1 P - P 0` and `¬ IsMaxShiftAttainedTwice P`. -/
theorem mem_minSolSetInfty_pair_iff {k : ℕ} {P : TLDE1 k} {r : ℕ} (hr : 1 ≤ r) :
    ({0, -(r : ℤ)} : Set ℤ) ∈ minSolSetInfty P ↔
      (r : ℤ) = maxShift1 P - P 0 ∧ ¬ IsMaxShiftAttainedTwice P := by
  have hterm0 : tlde1TermInfty P {0, -(r : ℤ)} 0 = (P 0 : WithBot ℤ) := by
    simp [tlde1TermInfty_def, tropValInfty_pair_zero_neg hr]
  have hterm_pos : ∀ i : Fin (k + 1), i ≠ 0 →
      tlde1TermInfty P {0, -(r : ℤ)} i = (((P i - (i.1 : ℤ) - (r : ℤ)) : ℤ) : WithBot ℤ) :=
    fun i hi ↦ by
      have hi' : i.1 ≠ 0 := by simpa using Fin.val_ne_of_ne hi
      rw [tlde1TermInfty_def, tropValInfty_pair_zero_neg hr i.1, ite_eq_right hi',
        ← WithBot.coe_add]; congr 1; omega
  rw [mem_minSolSetInfty_iff]
  constructor
  · rintro ⟨⟨hsol, _⟩, hmin⟩
    have hnot_twice : ¬ IsMaxShiftAttainedTwice P := fun htw ↦ by
      have h0 := hmin {-(r : ℤ)} ((isSolInfty_singleton_neg_iff hr).mpr htw)
        (Set.singleton_ne_empty _) (fun _ hx ↦ Or.inr hx) (Set.mem_insert 0 _)
      simp only [Set.mem_singleton_iff] at h0; omega
    refine ⟨?_, hnot_twice⟩
    rcases (isSolInfty_iff.mp hsol).2 with hbot | ⟨i₁, i₂, h12, h1, h2⟩
    · have hle : tlde1TermInfty P {0, -(r : ℤ)} 0 ≤ tropEval1Infty P {0, -(r : ℤ)} :=
        Finset.le_sup (Finset.mem_univ 0)
      rw [hterm0, hbot] at hle; simp at hle
    · have hle_eval : ∀ i, tlde1TermInfty P {0, -(r : ℤ)} i ≤ tropEval1Infty P {0, -(r : ℤ)} :=
        fun i ↦ Finset.le_sup (Finset.mem_univ i)
      by_cases hz : i₁ = 0 ∨ i₂ = 0
      · have hex : ∃ j : Fin (k + 1), j ≠ 0 ∧
            tlde1TermInfty P {0, -(r : ℤ)} j = (P 0 : WithBot ℤ) ∧
            tropEval1Infty P {0, -(r : ℤ)} = (P 0 : WithBot ℤ) := by
          rcases hz with rfl | rfl
          · exact ⟨i₂, h12.symm, h2.trans (h1.symm.trans hterm0), h1.symm.trans hterm0⟩
          · exact ⟨i₁, h12, h1.trans (h2.symm.trans hterm0), h2.symm.trans hterm0⟩
        obtain ⟨j, hj0, hj, hev⟩ := hex
        rw [hterm_pos j hj0, WithBot.coe_eq_coe] at hj
        have hmax_le : maxShift1 P ≤ P 0 + (r : ℤ) := maxShift1_le_iff.mpr fun i ↦ by
          by_cases hi : i = 0
          · subst hi; simp
          · have hle := hle_eval i
            rw [hev, hterm_pos i hi, WithBot.coe_le_coe] at hle; omega
        have := le_maxShift1 P j; omega
      · push Not at hz; exfalso; apply hnot_twice
        have h0le := hle_eval 0
        rw [hterm0, ← h1, hterm_pos i₁ hz.1, WithBot.coe_le_coe] at h0le
        have hmax_eq : P i₁ - (i₁.1 : ℤ) = maxShift1 P := le_antisymm (le_maxShift1 P i₁)
          (maxShift1_le_iff.mpr fun i ↦ by
            by_cases hi : i = 0
            · subst hi; simp; omega
            · have hle := hle_eval i
              rw [← h1, hterm_pos i hi, hterm_pos i₁ hz.1, WithBot.coe_le_coe] at hle; omega)
        have h12eq : P i₁ - (i₁.1 : ℤ) = P i₂ - (i₂.1 : ℤ) := by
          have := h1.trans h2.symm
          rw [hterm_pos i₁ hz.1, hterm_pos i₂ hz.2, WithBot.coe_eq_coe] at this; omega
        exact ⟨i₁, i₂, h12, hmax_eq, h12eq.symm.trans hmax_eq⟩
  · rintro ⟨hr_eq, hnot_twice⟩
    obtain ⟨i₀, hi₀⟩ := exists_maxShift1_eq P
    have hi_ne0 : i₀ ≠ 0 := fun h0 ↦ by subst h0; simp at hi₀; omega
    have heval : tropEval1Infty P {0, -(r : ℤ)} = (P 0 : WithBot ℤ) := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (hterm0 ▸ Finset.le_sup (Finset.mem_univ 0))
      by_cases hi : i = 0
      · subst hi; rw [hterm0]
      · rw [hterm_pos i hi, WithBot.coe_le_coe]; have := le_maxShift1 P i; omega
    have hsol : IsSolInfty P {0, -(r : ℤ)} :=
      ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> change _ ≤ (0 : ℤ) <;> omega,
       Or.inr ⟨0, i₀, hi_ne0.symm, hterm0.trans heval.symm,
         by rw [hterm_pos i₀ hi_ne0, heval, WithBot.coe_eq_coe]; omega⟩⟩
    refine ⟨⟨hsol, Set.nonempty_iff_ne_empty.mp ⟨0, by simp⟩⟩, fun T hT hTne hTsub ↦ ?_⟩
    by_contra hnot
    rcases subset_pair_cases hTsub hTne hnot with rfl | rfl
    · exact not_isSolInfty_zero P hT
    · exact hnot_twice ((isSolInfty_singleton_neg_iff hr).mp hT)

private theorem isSolInfty_of_terms_eq {k : ℕ} {P : TLDE1 k} {T S : Set ℤ}
    (hsol : IsSolInfty P S) (hTS : T ⊆ S)
    (ht : ∀ i, tlde1TermInfty P T i = tlde1TermInfty P S i) : IsSolInfty P T := by
  have hev : tropEval1Infty P T = tropEval1Infty P S := Finset.sup_congr rfl fun i _ ↦ ht i
  rw [isSolInfty_iff]; refine ⟨hTS.trans (isSolInfty_iff.mp hsol).1, ?_⟩
  rcases (isSolInfty_iff.mp hsol).2 with hbot | ⟨i₁, i₂, h12, h1, h2⟩
  · exact Or.inl (hev.trans hbot)
  · exact Or.inr ⟨i₁, i₂, h12, (ht i₁).trans (h1.trans hev.symm),
      (ht i₂).trans (h2.trans hev.symm)⟩

/-- Lemma 3.18 (classification): every minimal tropical solution at $\infty$ is either
`{-(r : ℤ)}` or `{0, -(r : ℤ)}` for some `r ≥ 1`. -/
theorem mem_minSolSetInfty_cases {k : ℕ} {P : TLDE1 k} {S : Set ℤ} (hS : S ∈ minSolSetInfty P) :
    (∃ r : ℕ, 1 ≤ r ∧ S = {-(r : ℤ)}) ∨ (∃ r : ℕ, 1 ≤ r ∧ S = {0, -(r : ℤ)}) := by
  obtain ⟨⟨hsol, hne⟩, hmin⟩ := mem_minSolSetInfty_iff.mp hS
  have hsub0 : S ⊆ Set.Iic 0 := (isSolInfty_iff.mp hsol).1
  by_cases h0 : (0 : ℤ) ∈ S
  · have hneg_ne : ({s ∈ S | s ≤ -1}).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have hS0 : S = {0} := by
        ext s; simp only [Set.mem_singleton_iff]
        refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ h0⟩
        have hs0 : s ≤ 0 := hsub0 hs; by_contra hne0
        have : s ∈ ({s ∈ S | s ≤ -1}) := ⟨hs, by omega⟩
        rw [hem] at this; exact this
      exact not_isSolInfty_zero P (hS0 ▸ hsol)
    obtain ⟨m, hm, hm_eq, _⟩ := exists_mem_setMaxNonpos_eq (T := {s ∈ S | s ≤ -1})
      (fun _ hs ↦ le_trans hs.2 (by decide)) hneg_ne
    let r : ℕ := (-m).toNat
    have hr : 1 ≤ r := by have := hm.2; omega
    have hmr : -(r : ℤ) = m := by have := hm.2; omega
    have hTsub : ({0, -(r : ℤ)} : Set ℤ) ⊆ S :=
      fun _ hx ↦ by rcases hx with rfl | rfl; exacts [h0, hmr.symm ▸ hm.1]
    have hTsol := isSolInfty_of_terms_eq hsol hTsub fun i ↦ by
      rw [tlde1TermInfty_def, tlde1TermInfty_def, tropValInfty_pair_zero_neg hr i.1]
      split_ifs with hi
      · rw [hi, tropValInfty_zero]
        obtain ⟨m₀, hm₀, hm₀eq, hmax⟩ := exists_mem_setMaxNonpos_eq hsub0 ⟨0, h0⟩
        rw [hm₀eq, le_antisymm (hsub0 hm₀) (hmax 0 h0)]; rfl
      · rw [tropValInfty_of_pos S (Nat.pos_of_ne_zero hi), hm_eq, ← hmr, sub_eq_add_neg]
        simp only [← WithBot.coe_add]
    exact Or.inr ⟨r, hr, Set.Subset.antisymm
      (hmin _ hTsol (Set.nonempty_iff_ne_empty.mp ⟨0, by simp⟩) hTsub) hTsub⟩
  · obtain ⟨m, hm, hm_eq, _⟩ :=
      exists_mem_setMaxNonpos_eq hsub0 (Set.nonempty_iff_ne_empty.mpr hne)
    have hm_le : m ≤ -1 := by
      have hm0 : m ≤ 0 := hsub0 hm; have : m ≠ 0 := fun h ↦ h0 (h ▸ hm); omega
    let r : ℕ := (-m).toNat
    have hr : 1 ≤ r := by omega
    have hmr : -(r : ℤ) = m := by omega
    have hfilt : {s ∈ S | s ≤ -1} = S := by
      ext s; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hs; have hs0 : s ≤ 0 := hsub0 hs; have : s ≠ 0 := fun h ↦ h0 (h ▸ hs); omega
    have hTsub : ({-(r : ℤ)} : Set ℤ) ⊆ S := Set.singleton_subset_iff.mpr (hmr.symm ▸ hm)
    have hTsol := isSolInfty_of_terms_eq hsol hTsub fun i ↦ by
      rw [tlde1TermInfty_def, tlde1TermInfty_def, tropValInfty_singleton_neg hr i.1]
      by_cases hi : i.1 = 0
      · rw [hi, tropValInfty_zero, hm_eq, ← hmr]; simp
      · rw [tropValInfty_of_pos S (Nat.pos_of_ne_zero hi), hfilt, hm_eq, ← hmr, sub_eq_add_neg]
        simp only [← WithBot.coe_add]
    exact Or.inl ⟨r, hr, Set.Subset.antisymm
      (hmin _ hTsol (Set.singleton_ne_empty _) hTsub) hTsub⟩

/-- Corollary 3.19 (i): every univariate TLDE `P` of order `k ≥ 1` has either a
minimal tropical solution or a minimal tropical solution at $\infty$. -/
theorem exists_sol_or_solInfty {k : ℕ} (hk : 1 ≤ k) (P : TLDE1 k) :
    (minSolSet1 P).Nonempty ∨ (minSolSetInfty P).Nonempty := by
  by_cases hne : (minSolSet1 P).Nonempty
  · exact Or.inl hne
  · right
    have hstrict := minSolSet1_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne)
    have h1 : P 0 < maxShift1 P :=
      lt_of_lt_of_le (hstrict ⟨1, by omega⟩ le_rfl) (le_maxShift1 P ⟨1, by omega⟩)
    by_cases htw : IsMaxShiftAttainedTwice P
    · exact ⟨{-1}, (mem_minSolSetInfty_singleton_iff (r := 1) le_rfl).mpr htw⟩
    · let r : ℕ := (maxShift1 P - P 0).toNat
      exact ⟨{0, -(r : ℤ)}, (mem_minSolSetInfty_pair_iff (by omega : 1 ≤ r)).mpr ⟨by omega, htw⟩⟩

/-- Repaired Corollary 3.19 (ii) for order `k = 1`: if `minSolSet1 P` is nonempty and
consists only of singletons, then `{-(r : ℤ)} ∈ minSolSetInfty P` for every `r ≥ 1`.
For `k ≥ 2`, the literal claim fails (`counterexample_cor_infty_ii`), and the exact
characterization is given by `mem_minSolSetInfty_singleton_iff`. -/
theorem mem_minSolSetInfty_singleton_of_all_singletons_k1 {P : TLDE1 1}
    (hne : (minSolSet1 P).Nonempty) (hsingle : ∀ S ∈ minSolSet1 P, S.Subsingleton) :
    ∀ r : ℕ, 1 ≤ r → ({-(r : ℤ)} : Set ℤ) ∈ minSolSetInfty P := by
  intro r hr
  rw [mem_minSolSetInfty_singleton_iff hr]
  have h1 : ¬ (P 1 - 1 > P 0) := fun hgt ↦ hne.ne_empty (example_k1_no_sol hgt)
  have h2 : ¬ (P 0 - P 1 ≥ 0) := fun hge ↦ by
    have hmem : ({0, (P 0 - P 1 + 1).toNat} : Set ℕ) ∈ minSolSet1 P := by
      rw [example_k1_unique hge]; rfl
    have h0eq : (0 : ℕ) = (P 0 - P 1 + 1).toNat :=
      hsingle _ hmem (Set.mem_insert 0 _) (Set.mem_insert_of_mem 0 rfl)
    omega
  have heq : P 1 - 1 = P 0 := by omega
  have hmax : maxShift1 P = P 0 :=
    le_antisymm (maxShift1_le_iff.mpr fun i ↦ by fin_cases i <;> simp [heq])
      (by simpa using le_maxShift1 P 0)
  exact ⟨0, 1, by decide, by simp [hmax], by simp [hmax, heq]⟩

end SolutionsAtInfty

end Papers.arxiv_2503_23703
