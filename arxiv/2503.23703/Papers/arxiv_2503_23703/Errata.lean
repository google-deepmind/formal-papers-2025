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

public import Papers.arxiv_2503_23703.Defs
public import Papers.arxiv_2503_23703.LinearPolys
public import Papers.arxiv_2503_23703.Univariate
public import Papers.arxiv_2503_23703.UnivariateExistence
public import Papers.arxiv_2503_23703.Multivariate
public import Papers.arxiv_2503_23703.SystemStructure
public import Papers.arxiv_2503_23703.GeneralBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Counterexamples for Source Discrepancies

This module provides compiling counterexamples, proved under standard Lean axioms on the genuine
carriers of `Papers.arxiv_2503_23703`, for source discrepancies 1–7 in Grigoriev and Garay López,
*Minimal solutions of tropical linear differential systems* (`arXiv:2503.23703v1`):

1. `counterexample_prop_eq_sum`: Proposition 2.4 fails for general
   $\mathbb{B}$-subsemimodules of $\mathcal{P}(\mathbb{Z}_{\ge 0})^n$ because
   $(\mathcal{P}(\mathbb{Z}_{\ge 0})^n, \le)$ admits infinite descending chains.
2. `counterexample_def_reg_n1`: Definition 3.12 with the literal intersection
   $\bigcap_{j=0}^k V(A_j)$ (which is empty since $V(A_0) = \emptyset$) fails to match
   Proposition 3.13 and admits non-holonomic equations with singleton minimal solutions.
3. Theorem 3.16 (ii) is already refuted by `counterexample_existence_ii` in
   `Papers.arxiv_2503_23703.UnivariateExistence`.
4. `counterexample_lemma_infty_ii` and `counterexample_cor_infty_ii`: Lemma 3.18 (ii)
   omits the uniqueness condition on $\max_{0 \le i \le k} \{a_i - i\}$, and Corollary 3.19 (ii)
   fails for $k \ge 2$ when the maximum is attained uniquely despite all minimal solutions at $0$
   being singletons.
5. `counterexample_prop_Preg_n_gt_1`: Proposition 3.29 characterizes only the finite
   part $F(P)$ and omits the loop-free condition $L(P) = \emptyset$.
6. `counterexample_thm_construction_regularity`: Theorem 4.10 with weak
   inequalities admits a generic $2 \times 2$ system that is not regular because equality in
   $a_{i+1, u, 1} \ge a_{i, u, 1} + 1$ forces $P_{1, u} \in V(A_1)$.
7. `counterexample_unique_extended_n3` and `counterexample_unique_extended_nonunique`: Lemma 5.3
   fails under `SysIsRegular` and `SysIsGeneric` alone (without `SysIsStronglyGeneric`): at
   $n = 3$ a minimal solution may omit a coordinate entirely, and at $n = 4$ two distinct minimal
   solutions may share the exact same low part while differing on their active slices.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Discrepancy 1: Generation of $\mathbb{B}$-subsemimodules -/

section ErratumBSemimodule

/-- A nontrivial $\mathbb{B}$-subsemimodule of $\mathcal{P}(\mathbb{N})^1$ consisting of $\emptyset$
and all upper tails $\{m \mid r \le m\}$ has no minimal nonzero elements, refuting the unrepaired
generation claim for arbitrary $\mathbb{B}$-subsemimodules. -/
theorem counterexample_prop_eq_sum :
    ∃ M : SubBSemimodule 1,
      (M : Set (Fin 1 → Set ℕ)) ≠ {⊥} ∧
      minNonzero (M : Set (Fin 1 → Set ℕ)) = ∅ ∧
      (M : Set (Fin 1 → Set ℕ)) ≠
        upperClosureIn (M : Set (Fin 1 → Set ℕ)) (minNonzero (M : Set (Fin 1 → Set ℕ))) ∪ {⊥} := by
  let M : SubBSemimodule 1 :=
    { carrier := {S | S 0 = ∅ ∨ ∃ r : ℕ, S 0 = {m : ℕ | r ≤ m}}
      bot_mem' := Or.inl rfl
      sup_mem' := by
        intro S T hS hT
        rcases hS with hS0 | ⟨r₁, hr₁⟩
        · rcases hT with hT0 | ⟨r₂, hr₂⟩
          · exact Or.inl (by simp [Pi.sup_apply, hS0, hT0])
          · exact Or.inr ⟨r₂, by simp [Pi.sup_apply, hS0, hr₂]⟩
        · rcases hT with hT0 | ⟨r₂, hr₂⟩
          · exact Or.inr ⟨r₁, by simp [Pi.sup_apply, hr₁, hT0]⟩
          · refine Or.inr ⟨min r₁ r₂, ?_⟩
            ext m
            simp only [Pi.sup_apply, Set.mem_union, hr₁, hr₂, Set.mem_ofPred_eq, min_le_iff] }
  have huniv_mem : (fun _ : Fin 1 ↦ (Set.univ : Set ℕ)) ∈ (M : Set (Fin 1 → Set ℕ)) :=
    Or.inr ⟨0, by ext m; simp⟩
  have huniv_ne : (fun _ : Fin 1 ↦ (Set.univ : Set ℕ)) ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℕ) ∈ (⊥ : Fin 1 → Set ℕ) 0 := congr_fun h 0 ▸ Set.mem_univ 0
    exact h0
  have hM_ne : (M : Set (Fin 1 → Set ℕ)) ≠ {⊥} := fun heq ↦ by
    have hmem : (fun _ : Fin 1 ↦ (Set.univ : Set ℕ)) ∈ ({⊥} : Set (Fin 1 → Set ℕ)) :=
      heq ▸ huniv_mem
    exact huniv_ne (Set.mem_singleton_iff.mp hmem)
  have hmin_empty : minNonzero (M : Set (Fin 1 → Set ℕ)) = ∅ := by
    ext S
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hS
    obtain ⟨⟨hSM, hSne⟩, hmin⟩ := mem_minNonzero_iff.mp hS
    rcases hSM with hS0 | ⟨r, hr⟩
    · apply hSne
      funext j
      fin_cases j
      exact hS0
    · let T : Fin 1 → Set ℕ := fun _ ↦ {m : ℕ | r + 1 ≤ m}
      have hTM : T ∈ (M : Set (Fin 1 → Set ℕ)) := Or.inr ⟨r + 1, rfl⟩
      have hTne : T ≠ ⊥ := fun h ↦ by
        have h0 : r + 1 ∈ T 0 := by simp [T]
        rw [h] at h0
        exact h0
      have hTS : T ≤ S := fun j m hm ↦ by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [hr]
        exact Nat.le_of_succ_le hm
      have hST := hmin T hTM hTne hTS
      have hr_mem : r ∈ T 0 := hST 0 (by simp [hr])
      simp only [T, Set.mem_ofPred_eq] at hr_mem
      omega
  refine ⟨M, hM_ne, hmin_empty, ?_⟩
  rw [hmin_empty]
  have hup : upperClosureIn (M : Set (Fin 1 → Set ℕ)) ∅ = ∅ := by
    ext S
    simp [mem_upperClosureIn_iff]
  rw [hup, Set.empty_union]
  exact hM_ne

end ErratumBSemimodule

/-! ### Discrepancy 2: Literal univariate regularity with intersection of hyperplanes -/

section ErratumDefRegN1

/-- For $k = 1$, `P = ![0, 1]` satisfies the literal intersection condition
$P \notin \bigcap_{j=0}^1 V(A_j)$ and non-weak-vanishing of $A_0(P)$, yet fails true regularity,
has the singleton minimal solution `{1}`, and is non-holonomic. -/
theorem counterexample_def_reg_n1 :
    let P : TLDE1 1 := ![0, 1]
    (¬ ∀ j : Fin 2, IsInHyperplaneA1 P j.1) ∧
    (¬ WeaklyVanishes (Finset.univ : Finset (Fin 1))
      (fun j : Fin 1 ↦ ((evalA1 P j.1 : ℤ) : WithTop ℤ))) ∧
    ¬ IsRegular1 P ∧
    ({1} : Set ℕ) ∈ minSolSet1 P ∧
    ¬ (∀ S ∈ minSolSet1 P, ∃ p q : ℕ, p < 1 ∧ 1 ≤ q ∧ S = {p, q}) ∧
    ¬ IsHolonomic1 P := by
  intro P
  have hnot0 : ¬ IsInHyperplaneA1 P 0 := fun h ↦ by
    obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
    exact h12 (Fin.ext (by omega))
  have hA1 : evalA1 P 1 = 1 :=
    le_antisymm (by simpa [P] using evalA1_le P 0 (Nat.zero_le 1))
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [P])
  have hhyp1 : IsInHyperplaneA1 P 1 := isInHyperplaneA1_iff.mpr
    ⟨0, 1, by decide, by decide, by decide, by simp [P, hA1], by simp [P, hA1]⟩
  have hsing1 : ({1} : Set ℕ) ∈ minSolSet1 P := singleton_mem_minSolSet1_iff.mpr hhyp1
  refine ⟨fun h ↦ hnot0 (h 0), ?_, ?_, hsing1, ?_, ?_⟩
  · rintro ⟨i₁, _, i₂, _, hne, _, _⟩
    exact hne (Subsingleton.elim i₁ i₂)
  · intro hreg
    exact (isRegular1_iff.mp hreg).1 1 hhyp1
  · intro hall
    obtain ⟨p, q, hp, hq, heq⟩ := hall {1} hsing1
    have hp1 : p ∈ ({1} : Set ℕ) := heq ▸ Set.mem_insert p {q}
    rw [Set.mem_singleton_iff] at hp1
    omega
  · rw [isHolonomic1_iff_not_isInHyperplaneA1]
    exact not_not.mpr hhyp1

end ErratumDefRegN1

/-! ### Discrepancy 4: Solutions at infinity -/

section ErratumInfty

/-- For $k = 2$, `P = ![0, 3, 4]` has $\max_{0 \le i \le 2} \{a_i - i\} - a_0 = 2 \ge 1$, yet
`{-2}` is already a minimal solution at $\infty$, so `{0, -2}` is not minimal. -/
theorem counterexample_lemma_infty_ii :
    let P : TLDE1 2 := ![0, 3, 4]
    maxShift1 P - P 0 = 2 ∧
    IsMaxShiftAttainedTwice P ∧
    ({-2} : Set ℤ) ∈ minSolSetInfty P ∧
    ({0, -2} : Set ℤ) ∉ minSolSetInfty P := by
  intro P
  have hmax : maxShift1 P = 2 :=
    le_antisymm (maxShift1_le_iff.mpr fun i ↦ by fin_cases i <;> simp [P])
      (by simpa [P] using le_maxShift1 P 1)
  have htw : IsMaxShiftAttainedTwice P :=
    ⟨1, 2, by decide, by simp [P, hmax], by simp [P, hmax]⟩
  refine ⟨by simp [P, hmax], htw, ?_, ?_⟩
  · exact (mem_minSolSetInfty_singleton_iff (r := 2) (by omega)).mpr htw
  · intro h
    exact ((mem_minSolSetInfty_pair_iff (r := 2) (by omega)).mp (by simpa using h)).2 htw

/-- For $k = 2$, `P = ![0, 1, 5]` has a nonempty set of minimal solutions at $0$ consisting
exclusively of singletons, yet has no singleton minimal solution `{-r}` at $\infty$ because
$\max_{0 \le i \le 2} \{a_i - i\} = 3$ is attained uniquely at $i = 2$. -/
theorem counterexample_cor_infty_ii :
    let P : TLDE1 2 := ![0, 1, 5]
    (minSolSet1 P).Nonempty ∧
    (∀ S ∈ minSolSet1 P, ∃ p : ℕ, S = {p}) ∧
    (∀ r : ℕ, 1 ≤ r → ({-(r : ℤ)} : Set ℤ) ∉ minSolSetInfty P) := by
  intro P
  have hA1 : evalA1 P 1 = 1 :=
    le_antisymm (by simpa [P] using evalA1_le P 0 (Nat.zero_le 1))
      (le_evalA1_iff.mpr fun i hi ↦ by fin_cases i <;> simp [P] at hi ⊢)
  have hhyp1 : IsInHyperplaneA1 P 1 := isInHyperplaneA1_iff.mpr
    ⟨0, 1, by decide, by decide, by decide, by simp [P, hA1], by simp [P, hA1]⟩
  have hA2 : evalA1 P 2 = 2 :=
    le_antisymm (by simpa [P] using evalA1_le P 0 (Nat.zero_le 2))
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [P])
  have hhyp2 : IsInHyperplaneA1 P 2 := isInHyperplaneA1_iff.mpr
    ⟨0, 1, by decide, by decide, by decide, by simp [P, hA2], by simp [P, hA2]⟩
  have hhyp_pos : ∀ j : ℕ, 1 ≤ j → IsInHyperplaneA1 P j := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hhyp1
    · exact (isInHyperplaneA1_iff_of_ge (by omega : 2 ≤ j)).mpr hhyp2
  have hmax : maxShift1 P = 3 :=
    le_antisymm (maxShift1_le_iff.mpr fun i ↦ by fin_cases i <;> simp [P])
      (by simpa [P] using le_maxShift1 P 2)
  have hnot_tw : ¬ IsMaxShiftAttainedTwice P := by
    rintro ⟨i₁, i₂, h12, h1, h2⟩
    rw [hmax] at h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> simp [P] at h12 h1 h2
  refine ⟨⟨{1}, singleton_mem_minSolSet1_iff.mpr hhyp1⟩, ?_, ?_⟩
  · intro S hS
    obtain ⟨p, q, hpq, rfl⟩ := exists_pair_of_mem_minSolSet1 hS
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact ⟨p, Set.pair_eq_singleton p⟩
    · exfalso
      have hnq := ((pair_mem_minSolSet1_iff hlt).mp hS).2.1
      exact hnq (hhyp_pos q (by omega))
  · intro r hr
    rw [mem_minSolSetInfty_singleton_iff hr]
    exact hnot_tw

end ErratumInfty

/-! ### Discrepancy 5: Multivariate regularity characterization via $F(P)$ -/

section ErratumPropPregNGt1

/-- For $n = 2$ and $\mathbf{k} = (1, 1)$, the TLDE `P` with components `![0, 1]` and `![2, 1]`
has nonempty finite part `finPart P` whose elements all have the two-monomial form
$t_i^p + t_j^q$ with $p < k_i$ and $k_j \le q$, yet `P` is not regular because $0 \in L(P)$. -/
theorem counterexample_prop_Preg_n_gt_1 :
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let P : TLDE k := ![ ![0, 1], ![2, 1] ]
    (finPart P).Nonempty ∧
    (∀ S ∈ finPart P, ∃ i j : Fin 2, ∃ p q : ℕ,
      S = singleSol i p ⊔ singleSol j q ∧ p < k i ∧ k j ≤ q) ∧
    ¬ IsRegular P := by
  intro k P
  have hA00 : evalA1 (P 0) 0 = 0 := by simp [evalA1_zero, P]
  have hA10 : evalA1 (P 1) 0 = 2 := by simp [evalA1_zero, P]
  have hA01 : evalA1 (P 0) 1 = 1 :=
    le_antisymm (by simpa [P, k] using evalA1_le (P 0) 0 (Nat.zero_le 1))
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [P, k])
  have hA11 : evalA1 (P 1) 1 = 1 :=
    le_antisymm (by simpa [P, k] using evalA1_le (P 1) ⟨1, by simp [k]⟩ le_rfl)
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [P, k])
  have hhyp01 : IsInHyperplaneA1 (P 0) 1 := isInHyperplaneA1_iff.mpr
    ⟨0, ⟨1, by simp [k]⟩, by decide, by decide, by decide,
      by rw [hA01]; simp [P, k], by rw [hA01]; simp [P, k]⟩
  have hnot00 : ¬ IsInHyperplaneA1 (P 0) 0 := fun h ↦ by
    obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
    exact h12 (Fin.ext (by omega))
  have hnot10 : ¬ IsInHyperplaneA1 (P 1) 0 := fun h ↦ by
    obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
    exact h12 (Fin.ext (by omega))
  have hnot11 : ¬ IsInHyperplaneA1 (P 1) 1 := fun h ↦ by
    obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp h
    rw [hA11] at h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> simp [P, k] at h12 h1 h2
  have hnot12 : ¬ IsInHyperplaneA1 (P 1) 2 := fun h ↦
    hnot11 ((isInHyperplaneA1_iff_of_ge (by decide : 1 ≤ 2)).mp h)
  have hA12 : evalA1 (P 1) 2 = 2 := by
    rw [evalA1_eq_add_sub_of_ge (P 1) (by simp [k] : k 1 ≤ 2), hA11]
    simp [k]
  have hwit_sol : IsSol P (singleSol (1 : Fin 2) 0 ⊔ singleSol (1 : Fin 2) 2) :=
    isSol_two_monomials_of_evalA_eq (Or.inr (by decide : 0 < 2))
      (by simp [evalA_eq_evalA1, hA10, hA12]) (fun _ ↦ by decide)
  have hwit_min : singleSol (1 : Fin 2) 0 ⊔ singleSol (1 : Fin 2) 2 ∈ minSolSet P := by
    refine mem_minNonzero_iff.mpr ⟨⟨hwit_sol, fun hbot ↦
        singleSol_ne_bot (1 : Fin 2) 0 (le_bot_iff.mp (le_sup_left.trans hbot.le))⟩,
      fun T hTsol hTne hTle ↦ ?_⟩
    by_cases h0 : 0 ∈ T 1 <;> by_cases h2 : 2 ∈ T 1
    · exact sup_le (singleSol_le_iff.mpr h0) (singleSol_le_iff.mpr h2)
    · have hTeq : T = singleSol (1 : Fin 2) 0 := by
        funext l; ext x
        have hx := hTle l
        by_cases hl : l = 1
        · subst hl
          constructor
          · intro hmem
            have hu := hx hmem
            simp only [Pi.sup_apply, singleSol_apply, ite_true, Set.mem_union,
              Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl
            · simp [singleSol_apply]
            · exact (h2 hmem).elim
          · intro hmem
            simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hmem
            exact hmem ▸ h0
        · simp only [singleSol_apply, hl, ite_false, Set.mem_empty_iff_false, iff_false]
          intro hmem
          have hu := hx hmem
          simp [singleSol_apply, hl] at hu
      rw [hTeq] at hTsol
      exact (hnot10 (isInHyperplaneA_iff.mp hTsol)).elim
    · have hTeq : T = singleSol (1 : Fin 2) 2 := by
        funext l; ext x
        have hx := hTle l
        by_cases hl : l = 1
        · subst hl
          constructor
          · intro hmem
            have hu := hx hmem
            simp only [Pi.sup_apply, singleSol_apply, ite_true, Set.mem_union,
              Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl
            · exact (h0 hmem).elim
            · simp [singleSol_apply]
          · intro hmem
            simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hmem
            exact hmem ▸ h2
        · simp only [singleSol_apply, hl, ite_false, Set.mem_empty_iff_false, iff_false]
          intro hmem
          have hu := hx hmem
          simp [singleSol_apply, hl] at hu
      rw [hTeq] at hTsol
      exact (hnot12 (isInHyperplaneA_iff.mp hTsol)).elim
    · exfalso
      apply hTne
      funext l; ext x
      simp only [Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hu := hTle l hmem
      by_cases hl : l = 1
      · subst hl
        simp only [Pi.sup_apply, singleSol_apply, ite_true, Set.mem_union,
          Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact h0 hmem
        · exact h2 hmem
      · simp [singleSol_apply, hl] at hu
  have hwit_fin : singleSol (1 : Fin 2) 0 ⊔ singleSol (1 : Fin 2) 2 ∈ finPart P := by
    rw [mem_finPart_iff]
    refine ⟨hwit_min, 1, fun hle ↦ ?_⟩
    have h0le := le_trans hle (setOrd_le_of_mem (by simp [singleSol_apply] :
      0 ∈ (singleSol (1 : Fin 2) 0 ⊔ singleSol (1 : Fin 2) 2) 1))
    rw [WithTop.coe_le_coe] at h0le
    simp [k] at h0le
  refine ⟨⟨_, hwit_fin⟩, ?_, ?_⟩
  · intro S hS
    obtain ⟨hSmin, l₀, hl₀⟩ := mem_finPart_iff.mp hS
    obtain ⟨i, j, p, q, rfl⟩ := exists_two_monomials_of_mem_minSolSet hSmin
    have hlt_one : p < k i ∨ q < k j := by
      by_contra hboth
      push Not at hboth
      apply hl₀
      rw [Pi.sup_apply, setOrd_union]
      refine le_min ?_ ?_
      · by_cases h : l₀ = i
        · subst h; simp only [singleSol_apply, ite_true, setOrd_singleton, WithTop.coe_le_coe]
          exact Int.ofNat_le.mpr hboth.1
        · simp [singleSol_apply, h]
      · by_cases h : l₀ = j
        · subst h; simp only [singleSol_apply, ite_true, setOrd_singleton, WithTop.coe_le_coe]
          exact Int.ofNat_le.mpr hboth.2
        · simp [singleSol_apply, h]
    have hstep : ∀ (a b : Fin 2) (x y : ℕ),
        singleSol a x ⊔ singleSol b y ∈ minSolSet P → x < 1 → 1 ≤ y := fun a b x y hm hx ↦ by
      by_contra hy
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0 hy0
      by_cases hab : a = b
      · subst hab
        have hsing : singleSol a 0 ∈ minSolSet P := by simpa using hm
        have hhyp := singleSol_mem_minSolSet_iff.mp hsing
        fin_cases a
        · exact hnot00 hhyp
        · exact hnot10 hhyp
      · have heq := (evalA_eq_of_mem_minSolSet_pair (Or.inl hab) hm).2.2
        rw [evalA_eq_evalA1, evalA_eq_evalA1] at heq
        fin_cases a <;> fin_cases b <;> simp [hA00, hA10] at hab heq
    rcases hlt_one with hp | hq
    · exact ⟨i, j, p, q, rfl, hp, hstep i j p q hSmin hp⟩
    · exact ⟨j, i, q, p, sup_comm _ _, hq,
        hstep j i q p (sup_comm (singleSol i p) (singleSol j q) ▸ hSmin) hq⟩
  · intro hreg
    exact (isRegular_iff.mp hreg).1 0 1 hhyp01

end ErratumPropPregNGt1

/-! ### Shared helpers for square systems of order `1` -/

section OrderOneSystemHelpers

/-- Construct a square system of order `(1, ..., 1)` from matrices `B` (order-0 coefficients) and
`C` (order-1 coefficients). -/
private def mkOrderOneSys {n : ℕ} (B C : Fin n → Fin n → ℤ) :
    TLDESystem n (fun _ : Fin n ↦ 1) :=
  fun l j ↦ ![B l j, C l j]

private theorem evalA_mkOrderOneSys_zero {n : ℕ} (B C : Fin n → Fin n → ℤ) (l j : Fin n) :
    evalA (mkOrderOneSys B C l) j 0 = B l j := by
  simp [evalA_eq_evalA1, evalA1_zero, mkOrderOneSys]

private theorem evalA_mkOrderOneSys_one_of_le {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j) (l j : Fin n) :
    evalA (mkOrderOneSys B C l) j 1 = C l j := by
  rw [evalA_eq_evalA1]
  refine le_antisymm (by simpa [mkOrderOneSys] using evalA1_le (mkOrderOneSys B C l j) 1 le_rfl)
    (le_evalA1_iff.mpr fun i _ ↦ ?_)
  fin_cases i
  · have := hBC l j; simp [mkOrderOneSys]; omega
  · simp [mkOrderOneSys]

private theorem evalA_mkOrderOneSys_of_pos {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j) (l j : Fin n) {q : ℕ} (hq : 1 ≤ q) :
    evalA (mkOrderOneSys B C l) j q = C l j + (q : ℤ) - 1 := by
  rw [evalA_eq_add_sub_of_ge (mkOrderOneSys B C l) j hq, evalA_mkOrderOneSys_one_of_le hBC]
  rfl

private theorem not_isInHyperplaneA1_mkOrderOneSys_zero {n : ℕ} (B C : Fin n → Fin n → ℤ)
    (l j : Fin n) : ¬ IsInHyperplaneA1 (mkOrderOneSys B C l j) 0 := fun h ↦ by
  obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
  exact h12 (Fin.ext (by omega))

private theorem not_isInHyperplaneA1_mkOrderOneSys_one {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j) (l j : Fin n) :
    ¬ IsInHyperplaneA1 (mkOrderOneSys B C l j) 1 := fun h ↦ by
  obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp h
  have hA1 : evalA1 (mkOrderOneSys B C l j) 1 = C l j := evalA_mkOrderOneSys_one_of_le hBC l j
  rw [hA1] at h1 h2
  have hle := hBC l j
  fin_cases i₁ <;> fin_cases i₂ <;> simp [mkOrderOneSys] at h12 h1 h2 <;> omega

private theorem sysIsRegular_mkOrderOneSys {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j)
    (hB_inj : ∀ l : Fin n, Function.Injective (B l)) :
    SysIsRegular (mkOrderOneSys B C) := by
  intro l
  rw [isRegular_iff]
  refine ⟨fun j α ↦ ?_, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
  · fin_cases α
    · exact not_isInHyperplaneA1_mkOrderOneSys_zero B C l j
    · exact not_isInHyperplaneA1_mkOrderOneSys_one hBC l j
  · have hα1 : α₁ = 0 := Subsingleton.elim _ _
    have hα2 : α₂ = 0 := Subsingleton.elim _ _
    subst hα1 hα2
    dsimp only at heq
    rw [Fin.val_zero, evalA_mkOrderOneSys_zero, evalA_mkOrderOneSys_zero] at heq
    have hj := hB_inj l heq
    subst hj
    rfl

private theorem sysIsGeneric_mkOrderOneSys {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j)
    (h61 : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ ∑ l : Fin n, C l (σ l)))
    (h62 : ∀ ⦃l₁ l₂ : Fin n⦄, l₁ ≠ l₂ → ∀ j j₁ j₂ : Fin n,
      C l₁ j - B l₁ j₁ ≠ C l₂ j - B l₂ j₂) :
    SysIsGeneric (mkOrderOneSys B C) := by
  rw [sysIsGeneric_def]
  refine ⟨?_, ?_⟩
  · intro σ₁ σ₂ hsum
    apply h61
    simp only [evalA_mkOrderOneSys_one_of_le hBC] at hsum
    exact hsum
  · intro l₁ l₂ hne j j₁ j₂ α β
    have hα : α = 0 := Subsingleton.elim _ _
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hα hβ
    simp only [Fin.val_zero, evalA_mkOrderOneSys_one_of_le hBC, evalA_mkOrderOneSys_zero]
    exact h62 hne j j₁ j₂

/-- If `S` is a tuple of finite sets of monomials, `P` is a regular TLDE, `T ≤ S` is a nonempty
solution of `P`, and `{(j_a, p_a), (j_b, p_b)}` is the unique pair of distinct monomials in `S`
having equal `evalA P` value, then both `(j_a, p_a)` and `(j_b, p_b)` must belong to `T`. -/
private theorem mem_of_unique_tie_in_eq {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    (hreg : IsRegular P) {S T : Fin n → Set ℕ} (hTS : T ≤ S) (hTsol : IsSol P T) (hTne : T ≠ ⊥)
    {ja jb : Fin n} {pa pb : ℕ}
    (huniq : ∀ j₁ j₂ : Fin n, ∀ p q : ℕ, p ∈ S j₁ → q ∈ S j₂ →
      (j₁ ≠ j₂ ∨ p ≠ q) → evalA P j₁ p = evalA P j₂ q →
      (j₁ = ja ∧ p = pa ∧ j₂ = jb ∧ q = pb) ∨ (j₁ = jb ∧ p = pb ∧ j₂ = ja ∧ q = pa)) :
    pa ∈ T ja ∧ pb ∈ T jb := by
  obtain ⟨j₁, j₂, p, q, hle, hpairSol, _⟩ := exists_two_monomials_sol_le hTsol hTne
  have hpT : p ∈ T j₁ := singleSol_le_iff.mp (le_sup_left.trans hle)
  have hqT : q ∈ T j₂ := singleSol_le_iff.mp (le_sup_right.trans hle)
  have hno_hyp : ∀ (j : Fin n) (x : ℕ), ¬ IsInHyperplaneA1 (P j) x := fun j x hx ↦ by
    by_cases hxk : x < k j
    · exact (isRegular_iff.mp hreg).1 j ⟨x, Nat.lt_succ_of_lt hxk⟩ hx
    · exact (isRegular_iff.mp hreg).1 j ⟨k j, Nat.lt_succ_self (k j)⟩
        ((isInHyperplaneA1_iff_of_ge (Nat.le_of_not_lt hxk)).mp hx)
  have hne : j₁ ≠ j₂ ∨ p ≠ q := by
    by_contra hsame
    push Not at hsame
    rcases hsame with ⟨rfl, rfl⟩
    rw [sup_idem] at hpairSol
    exact hno_hyp j₁ p (isInHyperplaneA_iff.mp hpairSol)
  have hpairMin : singleSol j₁ p ⊔ singleSol j₂ q ∈ minSolSet P := by
    refine mem_minNonzero_iff.mpr ⟨⟨hpairSol, fun hbot ↦
        singleSol_ne_bot j₁ p (le_bot_iff.mp (le_sup_left.trans hbot.le))⟩,
      fun U hUsol hUne hUle ↦ ?_⟩
    by_cases hpU : p ∈ U j₁ <;> by_cases hqU : q ∈ U j₂
    · exact sup_le (singleSol_le_iff.mpr hpU) (singleSol_le_iff.mpr hqU)
    · have hUeq : U = singleSol j₁ p := by
        funext l; ext x
        by_cases hl : l = j₁
        · subst hl
          refine ⟨fun hxU ↦ ?_, fun hx ↦ by
            simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hx
            exact hx ▸ hpU⟩
          have hu := hUle l hxU
          simp only [Pi.sup_apply, Set.mem_union, singleSol_apply, ite_true,
            Set.mem_singleton_iff] at hu
          rcases hu with rfl | h2
          · simp [singleSol_apply]
          · split_ifs at h2 with h12
            · subst h12; exact (hqU (Set.mem_singleton_iff.mp h2 ▸ hxU)).elim
            · exact h2.elim
        · simp only [singleSol_apply, hl, ite_false, Set.mem_empty_iff_false, iff_false]
          intro hxU
          have hu := hUle l hxU
          simp only [Pi.sup_apply, Set.mem_union, singleSol_apply, hl, ite_false,
            Set.mem_empty_iff_false, false_or] at hu
          split_ifs at hu with h2
          · subst h2; exact hqU (Set.mem_singleton_iff.mp hu ▸ hxU)
          · exact hu
      rw [hUeq] at hUsol
      exact (hno_hyp j₁ p (isInHyperplaneA_iff.mp hUsol)).elim
    · have hUeq : U = singleSol j₂ q := by
        funext l; ext x
        by_cases hl : l = j₂
        · subst hl
          refine ⟨fun hxU ↦ ?_, fun hx ↦ by
            simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hx
            exact hx ▸ hqU⟩
          have hu := hUle l hxU
          simp only [Pi.sup_apply, Set.mem_union, singleSol_apply, ite_true,
            Set.mem_singleton_iff] at hu
          rcases hu with h1 | rfl
          · split_ifs at h1 with h12
            · subst h12; exact (hpU (Set.mem_singleton_iff.mp h1 ▸ hxU)).elim
            · exact h1.elim
          · simp [singleSol_apply]
        · simp only [singleSol_apply, hl, ite_false, Set.mem_empty_iff_false, iff_false]
          intro hxU
          have hu := hUle l hxU
          simp only [Pi.sup_apply, Set.mem_union, singleSol_apply, hl, ite_false,
            Set.mem_empty_iff_false, or_false] at hu
          split_ifs at hu with h1
          · subst h1; exact hpU (Set.mem_singleton_iff.mp hu ▸ hxU)
          · exact hu
      rw [hUeq] at hUsol
      exact (hno_hyp j₂ q (isInHyperplaneA_iff.mp hUsol)).elim
    · exfalso
      apply hUne
      funext l; ext x
      simp only [Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
      intro hxU
      have hu := hUle l hxU
      simp only [Pi.sup_apply, Set.mem_union, singleSol_apply] at hu
      rcases hu with h1 | h2
      · split_ifs at h1 with h
        · subst h; exact hpU (Set.mem_singleton_iff.mp h1 ▸ hxU)
        · exact h1
      · split_ifs at h2 with h
        · subst h; exact hqU (Set.mem_singleton_iff.mp h2 ▸ hxU)
        · exact h2
  have heqA := (evalA_eq_of_mem_minSolSet_pair hne hpairMin).2.2
  rcases huniq j₁ j₂ p q (hTS j₁ hpT) (hTS j₂ hqT) hne heqA with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨hpT, hqT⟩
  · exact ⟨hqT, hpT⟩

/-- If `T₀ ≤ S`, `IsSol P T₀`, and `evalA P j α ≥ m` for every `α ∈ S j` where
`tropEval P T₀ = m`, then `IsSol P S` and `tropEval P S = m`. -/
private theorem isSol_and_tropEval_of_sub {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    {T₀ S : Fin n → Set ℕ} {m : ℤ}
    (hT₀ : IsSol P T₀) (hle : T₀ ≤ S) (hev : tropEval P T₀ = ((m : ℤ) : WithTop ℤ))
    (hbound : ∀ j : Fin n, ∀ α ∈ S j, m ≤ evalA P j α) :
    IsSol P S ∧ tropEval P S = ((m : ℤ) : WithTop ℤ) := by
  have hge : ((m : ℤ) : WithTop ℤ) ≤ tropEval P S := by
    rw [tropEval_def]
    refine Finset.le_inf fun ⟨j, i⟩ _ ↦ ?_
    rw [tldeTerm_def]
    by_cases htop : tropVal (S j) i.1 = ⊤
    · rw [htop, WithTop.add_top]; exact le_top
    · obtain ⟨s, hsS, his, hval, _⟩ := exists_mem_tropVal_eq htop
      rw [hval, ← WithTop.coe_add, WithTop.coe_le_coe]
      have h1 := hbound j s hsS
      have h2 := evalA1_le (P j) i his
      rw [evalA_eq_evalA1] at h1
      dsimp only at *
      omega
  have hSeq : tropEval P S = ((m : ℤ) : WithTop ℤ) :=
    le_antisymm (hev ▸ tropEval_anti hle) hge
  exact ⟨isSol_of_between_of_tropEval_eq hT₀ hle le_rfl (hev.trans hSeq.symm), hSeq⟩

end OrderOneSystemHelpers

/-! ### Discrepancy 6: Weak inequalities in the $2 \times 2$ lower-bound construction -/

section ErratumConstruction

/-- A concrete generic $2 \times 2$ system of order $(1, 1)$ satisfying all weak inequalities of
the $2 \times 2$ construction theorem, yet failing regularity because equality in the first
inequality places $P_{1, u} \in V(A_1)$. -/
theorem counterexample_thm_construction_regularity :
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let sys : TLDESystem 2 k := ![ ![ ![1, 2], ![0, -1] ], ![ ![0, -10], ![1, 10] ] ]
    SysIsGeneric sys ∧
    sys 0 0 0 + 1 ≤ sys 0 0 1 ∧
    sys 0 1 1 ≤ sys 0 1 0 - 1 ∧
    sys 1 0 1 ≤ sys 1 0 0 - 1 ∧
    sys 1 1 0 + 1 ≤ sys 1 1 1 ∧
    sys 0 1 0 < sys 0 0 0 ∧
    sys 1 0 0 < sys 1 1 0 ∧
    ¬ SysIsRegular sys := by
  intro k sys
  have hA00_0 : evalA (sys 0) 0 0 = 1 := by simp [evalA_eq_evalA1, evalA1_zero, sys]
  have hA01_0 : evalA (sys 0) 1 0 = 0 := by simp [evalA_eq_evalA1, evalA1_zero, sys]
  have hA10_0 : evalA (sys 1) 0 0 = 0 := by simp [evalA_eq_evalA1, evalA1_zero, sys]
  have hA11_0 : evalA (sys 1) 1 0 = 1 := by simp [evalA_eq_evalA1, evalA1_zero, sys]
  have hA00_1 : evalA (sys 0) 0 1 = 2 := by
    rw [evalA_eq_evalA1]
    exact le_antisymm (by simpa [sys, k] using evalA1_le (sys 0 0) 0 (Nat.zero_le 1))
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [sys, k])
  have hA01_1 : evalA (sys 0) 1 1 = -1 := by
    rw [evalA_eq_evalA1]
    exact le_antisymm (by simpa [sys, k] using evalA1_le (sys 0 1) ⟨1, by simp [k]⟩ le_rfl)
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [sys, k])
  have hA10_1 : evalA (sys 1) 0 1 = -10 := by
    rw [evalA_eq_evalA1]
    exact le_antisymm (by simpa [sys, k] using evalA1_le (sys 1 0) ⟨1, by simp [k]⟩ le_rfl)
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [sys, k])
  have hA11_1 : evalA (sys 1) 1 1 = 2 := by
    rw [evalA_eq_evalA1]
    exact le_antisymm (by simpa [sys, k] using evalA1_le (sys 1 1) 0 (Nat.zero_le 1))
      (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> simp [sys, k])
  have hhyp : IsInHyperplaneA1 (sys 0 0) 1 := isInHyperplaneA1_iff.mpr
    ⟨0, ⟨1, by simp [k]⟩, by decide, by decide, by decide,
      by rw [← evalA_eq_evalA1, hA00_1]; simp [sys, k],
      by rw [← evalA_eq_evalA1, hA00_1]; simp [sys, k]⟩
  have hgen : SysIsGeneric sys := by
    rw [sysIsGeneric_def]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    refine ⟨?_, ?_⟩
    · intro σ₁ σ₂ hsum
      have hvals : ∀ σ : Equiv.Perm (Fin 2),
          ∑ l : Fin 2, evalA (sys l) (σ l) 1 = if σ 0 = 0 then 4 else -11 := fun σ ↦ by
        rw [Fin.sum_univ_two]
        by_cases h0 : σ 0 = 0
        · have h1 : σ 1 = 1 := by
            have hne := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            rcases hfin2 (σ 1) with hσ1 | hσ1
            · exact (hne (hσ1.trans h0.symm)).elim
            · exact hσ1
          simp only [h0, h1, ite_true, hA00_1, hA11_1]
          omega
        · have h0' : σ 0 = 1 := (hfin2 (σ 0)).resolve_left h0
          have h1 : σ 1 = 0 := by
            have hne := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            rcases hfin2 (σ 1) with hσ1 | hσ1
            · exact hσ1
            · exact (hne (hσ1.trans h0'.symm)).elim
          rw [h0', h1, hA01_1, hA10_1]
          simp
      change (∑ l : Fin 2, evalA (sys l) (σ₁ l) 1) = ∑ l : Fin 2, evalA (sys l) (σ₂ l) 1 at hsum
      rw [hvals σ₁, hvals σ₂] at hsum
      ext x
      by_cases h1 : σ₁ 0 = 0 <;> by_cases h2 : σ₂ 0 = 0
      · fin_cases x
        · exact congrArg Fin.val (h1.trans h2.symm)
        · have ha : σ₁ 1 = 1 := by
            have hne := σ₁.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            exact (hfin2 (σ₁ 1)).resolve_left fun h ↦ hne (h.trans h1.symm)
          have hb : σ₂ 1 = 1 := by
            have hne := σ₂.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            exact (hfin2 (σ₂ 1)).resolve_left fun h ↦ hne (h.trans h2.symm)
          exact congrArg Fin.val (ha.trans hb.symm)
      · simp [h1, h2] at hsum
      · simp [h1, h2] at hsum
      · have h1' : σ₁ 0 = 1 := (hfin2 (σ₁ 0)).resolve_left h1
        have h2' : σ₂ 0 = 1 := (hfin2 (σ₂ 0)).resolve_left h2
        fin_cases x
        · exact congrArg Fin.val (h1'.trans h2'.symm)
        · have ha : σ₁ 1 = 0 := by
            have hne := σ₁.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            exact (hfin2 (σ₁ 1)).resolve_right fun h ↦ hne (h.trans h1'.symm)
          have hb : σ₂ 1 = 0 := by
            have hne := σ₂.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
            exact (hfin2 (σ₂ 1)).resolve_right fun h ↦ hne (h.trans h2'.symm)
          exact congrArg Fin.val (ha.trans hb.symm)
    · intro l₁ l₂ hne j j₁ j₂ α β
      have hα : α = 0 := Subsingleton.elim _ _
      have hβ : β = 0 := Subsingleton.elim _ _
      subst hα hβ
      rcases hfin2 l₁ with rfl | rfl <;> rcases hfin2 l₂ with rfl | rfl <;>
        rcases hfin2 j with rfl | rfl <;> rcases hfin2 j₁ with rfl | rfl <;>
        rcases hfin2 j₂ with rfl | rfl <;>
        first | exact absurd rfl hne | (
          dsimp only [k, Fin.val_zero]
          simp only [hA00_0, hA01_0, hA10_0, hA11_0, hA00_1, hA01_1, hA10_1, hA11_1]
          omega)
  refine ⟨hgen, by decide, by decide, by decide, by decide, by decide, by decide, fun hreg ↦ ?_⟩
  exact (isRegular_iff.mp (hreg 0)).1 0 1 hhyp

end ErratumConstruction

/-! ### Discrepancy 7: Failure of Lemma 5.3 under `SysIsGeneric` alone -/

section ErratumUniqueExtended

private def matB3 : Fin 3 → Fin 3 → ℤ :=
  ![ ![12, 10, 17], ![19, 16, 18], ![9, 7, 14] ]

private def matC3 : Fin 3 → Fin 3 → ℤ :=
  ![ ![1, 1, -5], ![-1, -4, -2], ![4, -5, 1] ]

private theorem matC3_le_matB3 : ∀ l j : Fin 3, matC3 l j ≤ matB3 l j := by
  decide

private theorem matB3_inj : ∀ l : Fin 3, Function.Injective (matB3 l) := by
  intro l j₁ j₂ h
  fin_cases l <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [matB3] at h ⊢

private def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private theorem mem_perms3_of_ne : ∀ a b c : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → (a, b, c) ∈ perms3 := by
  decide

private theorem matC3_perm_inj :
    Function.Injective (fun σ : Equiv.Perm (Fin 3) ↦ ∑ l : Fin 3, matC3 l (σ l)) := by
  have hlist : ∀ p ∈ perms3, ∀ q ∈ perms3,
      matC3 0 p.1 + matC3 1 p.2.1 + matC3 2 p.2.2 =
      matC3 0 q.1 + matC3 1 q.2.1 + matC3 2 q.2.2 → p = q := by
    decide
  intro σ₁ σ₂ hsum
  dsimp only at hsum
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  have hp₁ : (σ₁ 0, σ₁ 1, σ₁ 2) ∈ perms3 := mem_perms3_of_ne _ _ _
    (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide))
  have hp₂ : (σ₂ 0, σ₂ 1, σ₂ 2) ∈ perms3 := mem_perms3_of_ne _ _ _
    (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide))
  have heq := hlist _ hp₁ _ hp₂ hsum
  ext x
  fin_cases x
  · exact congrArg (fun p ↦ p.1.1) heq
  · exact congrArg (fun p ↦ p.2.1.1) heq
  · exact congrArg (fun p ↦ p.2.2.1) heq

private theorem matC3_generic62 :
    ∀ ⦃l₁ l₂ : Fin 3⦄, l₁ ≠ l₂ → ∀ j j₁ j₂ : Fin 3,
      matC3 l₁ j - matB3 l₁ j₁ ≠ matC3 l₂ j - matB3 l₂ j₂ := by
  decide

/-- For $n = 3$ and $\mathbf{k} = (1, 1, 1)$, there exists a regular generic system having a
minimal solution `S` whose third coordinate is empty, refuting the claim that every coordinate of
every minimal solution contains a high exponent $q_j \ge k_j$. -/
theorem counterexample_unique_extended_n3 :
    let k : Fin 3 → ℕ := fun _ ↦ 1
    let sys : TLDESystem 3 k :=
      ![ ![ ![12, 1], ![10, 1], ![17, -5] ],
         ![ ![19, -1], ![16, -4], ![18, -2] ],
         ![ ![9, 4], ![7, -5], ![14, 1] ] ]
    let S : Fin 3 → Set ℕ := ![ ({0, 12} : Set ℕ), {15}, ∅ ]
    SysIsRegular sys ∧
    SysIsGeneric sys ∧
    S ∈ sysMinSolSet sys ∧
    S 2 = ∅ ∧
    ∀ q : ℕ, k 2 ≤ q → q ∉ S 2 := by
  intro k sys S
  have hsys : sys = mkOrderOneSys matB3 matC3 := by
    funext l j i
    fin_cases l <;> fin_cases j <;> fin_cases i <;> rfl
  rw [hsys]
  have hreg : SysIsRegular (mkOrderOneSys matB3 matC3) :=
    sysIsRegular_mkOrderOneSys matC3_le_matB3 matB3_inj
  have hgen : SysIsGeneric (mkOrderOneSys matB3 matC3) :=
    sysIsGeneric_mkOrderOneSys matC3_le_matB3 matC3_perm_inj matC3_generic62
  have hmemS : ∀ (j : Fin 3) (α : ℕ), α ∈ S j →
      (j = 0 ∧ α = 0) ∨ (j = 0 ∧ α = 12) ∨ (j = 1 ∧ α = 15) := fun j α hα ↦ by
    fin_cases j <;> dsimp only [S] at hα
    · rcases hα with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, Set.mem_singleton_iff.mp hα⟩)
    · exact hα.elim
  have hev0_00 : evalA (mkOrderOneSys matB3 matC3 0) 0 0 = 12 :=
    evalA_mkOrderOneSys_zero matB3 matC3 0 0
  have hev0_012 : evalA (mkOrderOneSys matB3 matC3 0) 0 12 = 12 := by
    rw [evalA_mkOrderOneSys_of_pos matC3_le_matB3 0 0 (by decide : 1 ≤ 12)]; rfl
  have hev0_115 : evalA (mkOrderOneSys matB3 matC3 0) 1 15 = 15 := by
    rw [evalA_mkOrderOneSys_of_pos matC3_le_matB3 0 1 (by decide : 1 ≤ 15)]; rfl
  have hev1_00 : evalA (mkOrderOneSys matB3 matC3 1) 0 0 = 19 :=
    evalA_mkOrderOneSys_zero matB3 matC3 1 0
  have hev1_012 : evalA (mkOrderOneSys matB3 matC3 1) 0 12 = 10 := by
    rw [evalA_mkOrderOneSys_of_pos matC3_le_matB3 1 0 (by decide : 1 ≤ 12)]; rfl
  have hev1_115 : evalA (mkOrderOneSys matB3 matC3 1) 1 15 = 10 := by
    rw [evalA_mkOrderOneSys_of_pos matC3_le_matB3 1 1 (by decide : 1 ≤ 15)]; rfl
  have hev2_00 : evalA (mkOrderOneSys matB3 matC3 2) 0 0 = 9 :=
    evalA_mkOrderOneSys_zero matB3 matC3 2 0
  have hev2_012 : evalA (mkOrderOneSys matB3 matC3 2) 0 12 = 15 := by
    rw [evalA_mkOrderOneSys_of_pos matC3_le_matB3 2 0 (by decide : 1 ≤ 12)]; rfl
  have hev2_115 : evalA (mkOrderOneSys matB3 matC3 2) 1 15 = 9 := by
    rw [evalA_mkOrderOneSys_of_pos matC3_le_matB3 2 1 (by decide : 1 ≤ 15)]; rfl
  have hsol : IsSysSol (mkOrderOneSys matB3 matC3) S := by
    intro l
    fin_cases l <;> dsimp only
    · change IsSol (mkOrderOneSys matB3 matC3 0) S
      refine (isSol_and_tropEval_of_sub (T₀ := singleSol (0 : Fin 3) 0 ⊔ singleSol (0 : Fin 3) 12)
        (m := 12) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inr (by decide : 0 < 12))
          (hev0_00.trans hev0_012.symm) (fun _ ↦ by decide)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hev0_00, hev0_012, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hev0_00, hev0_012, hev0_115] <;> omega
    · change IsSol (mkOrderOneSys matB3 matC3 1) S
      refine (isSol_and_tropEval_of_sub (T₀ := singleSol (0 : Fin 3) 12 ⊔ singleSol (1 : Fin 3) 15)
        (m := 10) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
          (hev1_012.trans hev1_115.symm) (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) h |>.elim)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hev1_012, hev1_115, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hev1_00, hev1_012, hev1_115] <;> omega
    · change IsSol (mkOrderOneSys matB3 matC3 2) S
      refine (isSol_and_tropEval_of_sub (T₀ := singleSol (0 : Fin 3) 0 ⊔ singleSol (1 : Fin 3) 15)
        (m := 9) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
          (hev2_00.trans hev2_115.symm) (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) h |>.elim)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hev2_00, hev2_115, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hev2_00, hev2_012, hev2_115] <;> omega
  have hmin : S ∈ sysMinSolSet (mkOrderOneSys matB3 matC3) := by
    refine mem_minNonzero_iff.mpr ⟨⟨hsol, fun hbot ↦ by
        have h0 : (0 : ℕ) ∈ S 0 := by simp [S]
        rw [hbot] at h0; exact h0⟩,
      fun T hTsol hTne hTS ↦ ?_⟩
    have h012 : (0 : ℕ) ∈ T 0 ∧ (12 : ℕ) ∈ T 0 :=
      mem_of_unique_tie_in_eq (hreg 0) hTS (hTsol 0) hTne fun j₁ j₂ p q hp hq hne heq ↦ by
        rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hev0_00, hev0_012, hev0_115] at heq <;>
          first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
                | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega
    have h1215 : (12 : ℕ) ∈ T 0 ∧ (15 : ℕ) ∈ T 1 :=
      mem_of_unique_tie_in_eq (hreg 1) hTS (hTsol 1) hTne fun j₁ j₂ p q hp hq hne heq ↦ by
        rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hev1_00, hev1_012, hev1_115] at heq <;>
          first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
                | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega
    intro j α hα
    rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h012.1
    · exact h012.2
    · exact h1215.2
  refine ⟨hreg, hgen, hmin, rfl, fun q _ hq ↦ hq⟩

private def matB4 : Fin 4 → Fin 4 → ℤ :=
  ![ ![30, 100, 101, 102],
     ![37, 200, 201, 202],
     ![31, 300, 301, 302],
     ![20, 400, 401, 402] ]

private def matC4 : Fin 4 → Fin 4 → ℤ :=
  ![ ![0, 25, 53, 66],
     ![2, 1, 63, 56],
     ![18, 0, 58, 56],
     ![4, 8, -12, -13] ]

private theorem matC4_le_matB4 : ∀ l j : Fin 4, matC4 l j ≤ matB4 l j := by
  decide

private theorem matB4_inj : ∀ l : Fin 4, Function.Injective (matB4 l) := by
  intro l j₁ j₂ h
  fin_cases l <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [matB4] at h ⊢

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

private theorem mem_perms4_of_ne : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (a, b, c, d) ∈ perms4 := by
  decide

private def matC4Sum (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  matC4 0 p.1 + matC4 1 p.2.1 + matC4 2 p.2.2.1 + matC4 3 p.2.2.2

private theorem matC4_perm_inj :
    Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦ ∑ l : Fin 4, matC4 l (σ l)) := by
  have hnd : (perms4.map matC4Sum).Nodup := by decide
  have hlist : ∀ p ∈ perms4, ∀ q ∈ perms4, matC4Sum p = matC4Sum q → p = q := by
    intro p hp q hq heq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hij : i = j := by
      have hfin : (⟨i, by simpa using hi⟩ : Fin (perms4.map matC4Sum).length) =
          ⟨j, by simpa using hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (by simpa using heq)
      exact congrArg Fin.val hfin
    subst hij
    rfl
  intro σ₁ σ₂ hsum
  dsimp only at hsum
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  have hp₁ : (σ₁ 0, σ₁ 1, σ₁ 2, σ₁ 3) ∈ perms4 := mem_perms4_of_ne _ _ _ _
    (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide))
    (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide))
  have hp₂ : (σ₂ 0, σ₂ 1, σ₂ 2, σ₂ 3) ∈ perms4 := mem_perms4_of_ne _ _ _ _
    (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide))
    (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide))
  have heq := hlist _ hp₁ _ hp₂ hsum
  ext x
  fin_cases x
  · exact congrArg (fun p ↦ p.1.1) heq
  · exact congrArg (fun p ↦ p.2.1.1) heq
  · exact congrArg (fun p ↦ p.2.2.1.1) heq
  · exact congrArg (fun p ↦ p.2.2.2.1) heq

private theorem matC4_generic62 :
    ∀ ⦃l₁ l₂ : Fin 4⦄, l₁ ≠ l₂ → ∀ j j₁ j₂ : Fin 4,
      matC4 l₁ j - matB4 l₁ j₁ ≠ matC4 l₂ j - matB4 l₂ j₂ := by
  decide

private theorem sol4_mem_cases (t : ℕ) :
    let S : Fin 4 → Set ℕ := ![ ({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2} ]
    ∀ (j : Fin 4) (α : ℕ), α ∈ S j →
      (j = 0 ∧ α = 0) ∨ (j = 0 ∧ α = 31) ∨ (j = 1 ∧ α = 32) ∨
      (j = 2 ∧ α = t + 1) ∨ (j = 3 ∧ α = t + 2) := by
  intro S j α hα
  fin_cases j <;> dsimp only [S] at hα
  · rcases hα with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Set.mem_singleton_iff.mp hα⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Set.mem_singleton_iff.mp hα⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Set.mem_singleton_iff.mp hα⟩)))

private theorem sol4_isSysSol (t : ℕ) (ht : t = 0 ∨ t = 1) :
    let sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1) := mkOrderOneSys matB4 matC4
    let S : Fin 4 → Set ℕ := ![ ({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2} ]
    IsSysSol sys S ∧ tropEval (sys 3) S = (((-12 + (t : ℤ) : ℤ) : WithTop ℤ)) := by
  intro sys S
  have hmemS := sol4_mem_cases t
  have hE0_00 : evalA (sys 0) 0 0 = 30 := evalA_mkOrderOneSys_zero matB4 matC4 0 0
  have hE0_031 : evalA (sys 0) 0 31 = 30 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 0 (by decide : 1 ≤ 31)]; rfl
  have hE0_132 : evalA (sys 0) 1 32 = 56 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 1 (by decide : 1 ≤ 32)]; rfl
  have hE0_2 : evalA (sys 0) 2 (t + 1) = 53 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 2 (by omega)]
    change (53 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = 53 + (t : ℤ); omega
  have hE0_3 : evalA (sys 0) 3 (t + 2) = 67 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 3 (by omega)]
    change (66 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = 67 + (t : ℤ); omega
  have hE1_00 : evalA (sys 1) 0 0 = 37 := evalA_mkOrderOneSys_zero matB4 matC4 1 0
  have hE1_031 : evalA (sys 1) 0 31 = 32 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 0 (by decide : 1 ≤ 31)]; rfl
  have hE1_132 : evalA (sys 1) 1 32 = 32 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 1 (by decide : 1 ≤ 32)]; rfl
  have hE1_2 : evalA (sys 1) 2 (t + 1) = 63 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 2 (by omega)]
    change (63 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = 63 + (t : ℤ); omega
  have hE1_3 : evalA (sys 1) 3 (t + 2) = 57 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 3 (by omega)]
    change (56 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = 57 + (t : ℤ); omega
  have hE2_00 : evalA (sys 2) 0 0 = 31 := evalA_mkOrderOneSys_zero matB4 matC4 2 0
  have hE2_031 : evalA (sys 2) 0 31 = 48 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 2 0 (by decide : 1 ≤ 31)]; rfl
  have hE2_132 : evalA (sys 2) 1 32 = 31 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 2 1 (by decide : 1 ≤ 32)]; rfl
  have hE2_2 : evalA (sys 2) 2 (t + 1) = 58 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 2 2 (by omega)]
    change (58 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = 58 + (t : ℤ); omega
  have hE2_3 : evalA (sys 2) 3 (t + 2) = 57 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 2 3 (by omega)]
    change (56 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = 57 + (t : ℤ); omega
  have hE3_00 : evalA (sys 3) 0 0 = 20 := evalA_mkOrderOneSys_zero matB4 matC4 3 0
  have hE3_031 : evalA (sys 3) 0 31 = 34 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 0 (by decide : 1 ≤ 31)]; rfl
  have hE3_132 : evalA (sys 3) 1 32 = 39 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 1 (by decide : 1 ≤ 32)]; rfl
  have hE3_2 : evalA (sys 3) 2 (t + 1) = -12 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 2 (by omega)]
    change (-12 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = -12 + (t : ℤ); omega
  have hE3_3 : evalA (sys 3) 3 (t + 2) = -12 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 3 (by omega)]
    change (-13 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = -12 + (t : ℤ); omega
  have hsol3 : IsSol (sys 3) S ∧ tropEval (sys 3) S = (((-12 + (t : ℤ) : ℤ) : WithTop ℤ)) := by
    refine isSol_and_tropEval_of_sub
      (T₀ := singleSol (2 : Fin 4) (t + 1) ⊔ singleSol (3 : Fin 4) (t + 2))
      (m := -12 + (t : ℤ)) ?_ ?_ ?_ ?_
    · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
        (hE3_2.trans hE3_3.symm) (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) h |>.elim)
    · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        hE3_2, hE3_3, min_self]
    · intro j α hα
      rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE3_00, hE3_031, hE3_132, hE3_2, hE3_3] <;> omega
  refine ⟨fun l ↦ ?_, hsol3.2⟩
  fin_cases l <;> dsimp only
  · change IsSol (sys 0) S
    refine (isSol_and_tropEval_of_sub (T₀ := singleSol (0 : Fin 4) 0 ⊔ singleSol (0 : Fin 4) 31)
      (m := 30) ?_ ?_ ?_ ?_).1
    · exact isSol_two_monomials_of_evalA_eq (Or.inr (by decide : 0 < 31))
        (hE0_00.trans hE0_031.symm) (fun _ ↦ by decide)
    · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        hE0_00, hE0_031, min_self]
    · intro j α hα
      rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE0_00, hE0_031, hE0_132, hE0_2, hE0_3] <;> omega
  · change IsSol (sys 1) S
    refine (isSol_and_tropEval_of_sub (T₀ := singleSol (0 : Fin 4) 31 ⊔ singleSol (1 : Fin 4) 32)
      (m := 32) ?_ ?_ ?_ ?_).1
    · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
        (hE1_031.trans hE1_132.symm) (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) h |>.elim)
    · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        hE1_031, hE1_132, min_self]
    · intro j α hα
      rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE1_00, hE1_031, hE1_132, hE1_2, hE1_3] <;> omega
  · change IsSol (sys 2) S
    refine (isSol_and_tropEval_of_sub (T₀ := singleSol (0 : Fin 4) 0 ⊔ singleSol (1 : Fin 4) 32)
      (m := 31) ?_ ?_ ?_ ?_).1
    · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
        (hE2_00.trans hE2_132.symm) (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) h |>.elim)
    · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        hE2_00, hE2_132, min_self]
    · intro j α hα
      rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE2_00, hE2_031, hE2_132, hE2_2, hE2_3] <;> omega
  · exact hsol3.1

private theorem sol4_eq0_tie (t : ℕ) (ht : t = 0 ∨ t = 1)
    {T : Fin 4 → Set ℕ}
    (hTsol : IsSol (mkOrderOneSys matB4 matC4 0) T) (hTne : T ≠ ⊥)
    (hTS : T ≤ ![({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2}]) :
    (0 : ℕ) ∈ T 0 ∧ (31 : ℕ) ∈ T 0 := by
  let sys := mkOrderOneSys matB4 matC4
  have hreg : SysIsRegular sys := sysIsRegular_mkOrderOneSys matC4_le_matB4 matB4_inj
  have hmemS := sol4_mem_cases t
  have hE0_00 : evalA (sys 0) 0 0 = 30 := evalA_mkOrderOneSys_zero matB4 matC4 0 0
  have hE0_031 : evalA (sys 0) 0 31 = 30 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 0 (by decide : 1 ≤ 31)]; rfl
  have hE0_132 : evalA (sys 0) 1 32 = 56 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 1 (by decide : 1 ≤ 32)]; rfl
  have hE0_2 : evalA (sys 0) 2 (t + 1) = 53 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 2 (by omega)]
    change (53 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = 53 + (t : ℤ); omega
  have hE0_3 : evalA (sys 0) 3 (t + 2) = 67 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 0 3 (by omega)]
    change (66 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = 67 + (t : ℤ); omega
  exact mem_of_unique_tie_in_eq (hreg 0) hTS hTsol hTne fun j₁ j₂ p q hp hq hne heq ↦ by
    rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hE0_00, hE0_031, hE0_132, hE0_2, hE0_3] at heq <;>
      first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
            | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega

private theorem sol4_eq1_tie (t : ℕ)
    {T : Fin 4 → Set ℕ}
    (hTsol : IsSol (mkOrderOneSys matB4 matC4 1) T) (hTne : T ≠ ⊥)
    (hTS : T ≤ ![({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2}]) :
    (31 : ℕ) ∈ T 0 ∧ (32 : ℕ) ∈ T 1 := by
  let sys := mkOrderOneSys matB4 matC4
  have hreg : SysIsRegular sys := sysIsRegular_mkOrderOneSys matC4_le_matB4 matB4_inj
  have hmemS := sol4_mem_cases t
  have hE1_00 : evalA (sys 1) 0 0 = 37 := evalA_mkOrderOneSys_zero matB4 matC4 1 0
  have hE1_031 : evalA (sys 1) 0 31 = 32 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 0 (by decide : 1 ≤ 31)]; rfl
  have hE1_132 : evalA (sys 1) 1 32 = 32 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 1 (by decide : 1 ≤ 32)]; rfl
  have hE1_2 : evalA (sys 1) 2 (t + 1) = 63 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 2 (by omega)]
    change (63 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = 63 + (t : ℤ); omega
  have hE1_3 : evalA (sys 1) 3 (t + 2) = 57 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 1 3 (by omega)]
    change (56 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = 57 + (t : ℤ); omega
  exact mem_of_unique_tie_in_eq (hreg 1) hTS hTsol hTne fun j₁ j₂ p q hp hq hne heq ↦ by
    rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hE1_00, hE1_031, hE1_132, hE1_2, hE1_3] at heq <;>
      first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
            | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega

private theorem sol4_eq3_tie (t : ℕ) (ht : t = 0 ∨ t = 1)
    {T : Fin 4 → Set ℕ}
    (hTsol : IsSol (mkOrderOneSys matB4 matC4 3) T) (hTne : T ≠ ⊥)
    (hTS : T ≤ ![({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2}]) :
    t + 1 ∈ T 2 ∧ t + 2 ∈ T 3 := by
  let sys := mkOrderOneSys matB4 matC4
  have hreg : SysIsRegular sys := sysIsRegular_mkOrderOneSys matC4_le_matB4 matB4_inj
  have hmemS := sol4_mem_cases t
  have hE3_00 : evalA (sys 3) 0 0 = 20 := evalA_mkOrderOneSys_zero matB4 matC4 3 0
  have hE3_031 : evalA (sys 3) 0 31 = 34 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 0 (by decide : 1 ≤ 31)]; rfl
  have hE3_132 : evalA (sys 3) 1 32 = 39 := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 1 (by decide : 1 ≤ 32)]; rfl
  have hE3_2 : evalA (sys 3) 2 (t + 1) = -12 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 2 (by omega)]
    change (-12 : ℤ) + ((t + 1 : ℕ) : ℤ) - 1 = -12 + (t : ℤ); omega
  have hE3_3 : evalA (sys 3) 3 (t + 2) = -12 + (t : ℤ) := by
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 3 (by omega)]
    change (-13 : ℤ) + ((t + 2 : ℕ) : ℤ) - 1 = -12 + (t : ℤ); omega
  exact mem_of_unique_tie_in_eq (hreg 3) hTS hTsol hTne fun j₁ j₂ p q hp hq hne heq ↦ by
    rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hE3_00, hE3_031, hE3_132, hE3_2, hE3_3] at heq <;>
      first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
            | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega

private theorem sol4_minimal (t : ℕ) (ht : t = 0 ∨ t = 1) :
    let sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1) := mkOrderOneSys matB4 matC4
    let S : Fin 4 → Set ℕ := ![ ({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2} ]
    S ∈ sysMinSolSet sys ∧ tropEval (sys 3) S = (((-12 + (t : ℤ) : ℤ) : WithTop ℤ)) := by
  intro sys S
  have hmemS := sol4_mem_cases t
  obtain ⟨hsol, hev3⟩ := sol4_isSysSol t ht
  refine ⟨?_, hev3⟩
  refine mem_minNonzero_iff.mpr ⟨⟨hsol, fun hbot ↦ by
      have h0 : (0 : ℕ) ∈ S 0 := by simp [S]
      rw [hbot] at h0; exact h0⟩,
    fun T hTsol hTne hTS ↦ ?_⟩
  have h031 := sol4_eq0_tie t ht (hTsol 0) hTne hTS
  have h3132 := sol4_eq1_tie t (hTsol 1) hTne hTS
  have h23 := sol4_eq3_tie t ht (hTsol 3) hTne hTS
  intro j α hα
  rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h031.1
  · exact h031.2
  · exact h3132.2
  · exact h23.1
  · exact h23.2

/-- For $n = 4$ and $\mathbf{k} = (1, 1, 1, 1)$, there exists a regular generic system having two
distinct minimal solutions `S₁ ≠ S₂` with the exact same low part `lowPart k S₁ = lowPart k S₂`
and distinct active slices `activeSlice sys S₁ 3 2 ≠ activeSlice sys S₂ 3 2`, refuting the
uniqueness claim of Lemma 5.3 without `SysIsStronglyGeneric`. -/
theorem counterexample_unique_extended_nonunique :
    let k : Fin 4 → ℕ := fun _ ↦ 1
    let sys : TLDESystem 4 k :=
      ![ ![ ![30, 0], ![100, 25], ![101, 53], ![102, 66] ],
         ![ ![37, 2], ![200, 1], ![201, 63], ![202, 56] ],
         ![ ![31, 18], ![300, 0], ![301, 58], ![302, 56] ],
         ![ ![20, 4], ![400, 8], ![401, -12], ![402, -13] ] ]
    let S₁ : Fin 4 → Set ℕ := ![ ({0, 31} : Set ℕ), {32}, {1}, {2} ]
    let S₂ : Fin 4 → Set ℕ := ![ ({0, 31} : Set ℕ), {32}, {2}, {3} ]
    SysIsRegular sys ∧
    SysIsGeneric sys ∧
    S₁ ∈ sysMinSolSet sys ∧
    S₂ ∈ sysMinSolSet sys ∧
    S₁ ≠ S₂ ∧
    lowPart k S₁ = lowPart k S₂ ∧
    activeSlice sys S₁ 3 2 ≠ activeSlice sys S₂ 3 2 := by
  intro k sys S₁ S₂
  have hsys : sys = mkOrderOneSys matB4 matC4 := by
    funext l j i
    fin_cases l <;> fin_cases j <;> fin_cases i <;> rfl
  rw [hsys]
  have hreg : SysIsRegular (mkOrderOneSys matB4 matC4) :=
    sysIsRegular_mkOrderOneSys matC4_le_matB4 matB4_inj
  have hgen : SysIsGeneric (mkOrderOneSys matB4 matC4) :=
    sysIsGeneric_mkOrderOneSys matC4_le_matB4 matC4_perm_inj matC4_generic62
  have h1 := sol4_minimal 0 (Or.inl rfl)
  have h2 := sol4_minimal 1 (Or.inr rfl)
  have hne : S₁ ≠ S₂ := fun heq ↦ by
    have h2' : S₁ 2 = S₂ 2 := congr_fun heq 2
    have hmem : (1 : ℕ) ∈ S₂ 2 := h2' ▸ (by simp [S₁] : (1 : ℕ) ∈ S₁ 2)
    simp [S₂] at hmem
  have hlow : lowPart k S₁ = lowPart k S₂ := by
    ext ⟨j, α⟩
    have hα : α = 0 := Subsingleton.elim _ _
    subst hα
    fin_cases j <;> simp [mem_lowPart_iff, S₁, S₂]
  have hact1 : (1 : ℕ) ∈ activeSlice (mkOrderOneSys matB4 matC4) S₁ 3 2 := by
    rw [mem_activeSlice_iff]
    refine ⟨by simp [S₁], ?_⟩
    have hev := h1.2
    rw [evalA_mkOrderOneSys_of_pos matC4_le_matB4 3 2 (by decide : 1 ≤ 1)]
    simpa [matC4] using hev.symm
  have hact2 : (1 : ℕ) ∉ activeSlice (mkOrderOneSys matB4 matC4) S₂ 3 2 := by
    rw [mem_activeSlice_iff]
    intro h
    have hmem := h.1
    simp [S₂] at hmem
  exact ⟨hreg, hgen, h1.1, h2.1, hne, hlow, fun heq ↦ hact2 (heq ▸ hact1)⟩

end ErratumUniqueExtended

end Papers.arxiv_2503_23703
