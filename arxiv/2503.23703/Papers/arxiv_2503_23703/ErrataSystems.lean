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
public import Papers.arxiv_2503_23703.Multivariate
public import Papers.arxiv_2503_23703.Systems
public import Papers.arxiv_2503_23703.GeneralBounds
public import Papers.arxiv_2503_23703.LowerBound

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Additional System Counterexamples for Source Discrepancies

This module provides compiling genuine-carrier counterexamples, proved under standard Lean axioms,
for Section 5–6 discrepancies (Notes 7–8 in `README.md`, `arXiv:2503.23703v1`):

1. `counterexample_thm_lower_generic`: Theorem 5.1 fails under `SysIsRegular`,
   `SysIsGeneric`, and `SysSatisfiesLowerIneqs` alone (without `SysIsStronglyGeneric`): at
   $n = 3$ and $\mathbf{k} = (1, 1, 1)$, there is a regular generic system satisfying all
   Eqs. (58)–(61) that has no minimal solution of configuration
   $(\{0, q_0\}, \{q_1\}, \{0, q_2\})$ with $q_0, q_1, q_2 \ge 1$.
2. `counterexample_rem_lower_bound_card`: Remark 5.2's literal cardinality
   identity $\sum_{j=1}^n |S_{u_j}| = 2n$ fails when $i_{j1} = i_{j2}$ (witnessed at $n = 3$,
   $\mathbf{k} = (1, 1, 1)$ by a regular strongly-generic lower-bound system where
   $\sum_j |S_j| = 5 \ne 6$).
3. `counterexample_upper_bounds_unbounded`, `counterexample_bound60_generic`, and
   `counterexample_upper_improved_generic`: under `SysIsRegular` and `SysIsGeneric` alone,
   $|\mu(\mathrm{Sol}(\Sigma))|$ is unbounded over regular generic $4 \times 4$ systems of order
   $(1, 1, 1, 1)$, directly refuting both the combinatorial upper bound Eq. (63) and
   Theorem 6.5 without `SysIsStronglyGeneric`.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Shared helpers for order-1 system counterexamples -/

section Helpers

private def mkSys1 {n : ℕ} (B C : Fin n → Fin n → ℤ) :
    TLDESystem n (fun _ : Fin n ↦ 1) :=
  fun l j ↦ ![B l j, C l j]

private theorem evalA_mkSys1_zero {n : ℕ} (B C : Fin n → Fin n → ℤ) (l j : Fin n) :
    evalA (mkSys1 B C l) j 0 = B l j := by
  simp [evalA_eq_evalA1, evalA1_zero, mkSys1]

private theorem evalA_mkSys1_one_of_le {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j) (l j : Fin n) :
    evalA (mkSys1 B C l) j 1 = C l j := by
  rw [evalA_eq_evalA1]
  refine le_antisymm (by simpa [mkSys1] using evalA1_le (mkSys1 B C l j) 1 le_rfl)
    (le_evalA1_iff.mpr fun i _ ↦ ?_)
  fin_cases i
  · have := hBC l j; simp [mkSys1]; omega
  · simp [mkSys1]

private theorem evalA_mkSys1_of_pos {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j) (l j : Fin n) {q : ℕ} (hq : 1 ≤ q) :
    evalA (mkSys1 B C l) j q = C l j + (q : ℤ) - 1 := by
  rw [evalA_eq_add_sub_of_ge (mkSys1 B C l) j hq, evalA_mkSys1_one_of_le hBC]
  rfl

private theorem sysIsRegular_mkSys1 {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j) (hB_inj : ∀ l : Fin n, Function.Injective (B l)) :
    SysIsRegular (mkSys1 B C) := by
  intro l
  rw [isRegular_iff]
  refine ⟨fun j α ↦ ?_, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
  · fin_cases α
    · intro h
      obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
      change i₁.1 ≤ 0 at hi₁
      change i₂.1 ≤ 0 at hi₂
      exact h12 (Fin.ext (by omega))
    · intro h
      obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp h
      have hA1 : evalA1 (mkSys1 B C l j) 1 = C l j := evalA_mkSys1_one_of_le hBC l j
      rw [hA1] at h1 h2
      have hle := hBC l j
      fin_cases i₁ <;> fin_cases i₂ <;> simp [mkSys1] at h12 h1 h2 <;> omega
  · have hα1 : α₁ = 0 := Subsingleton.elim _ _
    have hα2 : α₂ = 0 := Subsingleton.elim _ _
    subst hα1 hα2
    dsimp only at heq
    rw [Fin.val_zero, evalA_mkSys1_zero, evalA_mkSys1_zero] at heq
    have hj := hB_inj l heq
    subst hj
    rfl

private theorem sysIsGeneric_mkSys1 {n : ℕ} {B C : Fin n → Fin n → ℤ}
    (hBC : ∀ l j, C l j ≤ B l j)
    (h61 : Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ ∑ l : Fin n, C l (σ l)))
    (h62 : ∀ ⦃l₁ l₂ : Fin n⦄, l₁ ≠ l₂ → ∀ j j₁ j₂ : Fin n,
      C l₁ j - B l₁ j₁ ≠ C l₂ j - B l₂ j₂) :
    SysIsGeneric (mkSys1 B C) := by
  rw [sysIsGeneric_def]
  refine ⟨?_, ?_⟩
  · intro σ₁ σ₂ hsum
    apply h61
    simp only [evalA_mkSys1_one_of_le hBC] at hsum
    exact hsum
  · intro l₁ l₂ hne j j₁ j₂ α β
    have hα : α = 0 := Subsingleton.elim _ _
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hα hβ
    simp only [Fin.val_zero, evalA_mkSys1_one_of_le hBC, evalA_mkSys1_zero]
    exact h62 hne j j₁ j₂

private theorem isSol_and_tropEval_of_sub' {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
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

/-- For a regular TLDE `P` and a nonzero solution `S`, there exists a pair of distinct monomials
`(j₁, p), (j₂, q)` in `S` whose `evalA P` values coincide and equal `tropEval P S`. -/
private theorem exists_tie_eq_tropEval_of_isSol {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    (hreg : IsRegular P) {S : Fin n → Set ℕ} (hSsol : IsSol P S) (hSne : S ≠ ⊥) :
    ∃ j₁ j₂ : Fin n, ∃ p q : ℕ, p ∈ S j₁ ∧ q ∈ S j₂ ∧ (j₁ ≠ j₂ ∨ p ≠ q) ∧
      evalA P j₁ p = evalA P j₂ q ∧
      ((evalA P j₁ p : ℤ) : WithTop ℤ) = tropEval P S := by
  obtain ⟨j₁, j₂, p, q, hle, hpairSol, hpairEv⟩ := exists_two_monomials_sol_le hSsol hSne
  have hpS : p ∈ S j₁ := singleSol_le_iff.mp (le_sup_left.trans hle)
  have hqS : q ∈ S j₂ := singleSol_le_iff.mp (le_sup_right.trans hle)
  have hno_hyp : ∀ (j : Fin n) (x : ℕ), ¬ IsInHyperplaneA1 (P j) x := fun j x hx ↦ by
    by_cases hxk : x < k j
    · exact (isRegular_iff.mp hreg).1 j ⟨x, Nat.lt_succ_of_lt hxk⟩ hx
    · exact (isRegular_iff.mp hreg).1 j ⟨k j, Nat.lt_succ_self (k j)⟩
        ((isInHyperplaneA1_iff_of_ge (Nat.le_of_not_lt hxk)).mp hx)
  have hne : j₁ ≠ j₂ ∨ p ≠ q := by
    by_contra hsame; push Not at hsame; rcases hsame with ⟨rfl, rfl⟩
    rw [sup_idem] at hpairSol; exact hno_hyp j₁ p (isInHyperplaneA_iff.mp hpairSol)
  have hpairMin : singleSol j₁ p ⊔ singleSol j₂ q ∈ minSolSet P := by
    refine mem_minNonzero_iff.mpr ⟨⟨hpairSol, fun hbot ↦
        singleSol_ne_bot j₁ p (le_bot_iff.mp (le_sup_left.trans hbot.le))⟩,
      fun U hUsol hUne hUle ↦ ?_⟩
    by_cases hpU : p ∈ U j₁ <;> by_cases hqU : q ∈ U j₂
    · exact sup_le (singleSol_le_iff.mpr hpU) (singleSol_le_iff.mpr hqU)
    · have hUeq : U = singleSol j₁ p := by
        funext l; ext x; by_cases hl : l = j₁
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
          intro hxU; have hu := hUle l hxU
          simp only [Pi.sup_apply, Set.mem_union, singleSol_apply, hl, ite_false,
            Set.mem_empty_iff_false, false_or] at hu
          split_ifs at hu with h2
          · subst h2; exact hqU (Set.mem_singleton_iff.mp hu ▸ hxU)
          · exact hu
      rw [hUeq] at hUsol; exact (hno_hyp j₁ p (isInHyperplaneA_iff.mp hUsol)).elim
    · have hUeq : U = singleSol j₂ q := by
        funext l; ext x; by_cases hl : l = j₂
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
          intro hxU; have hu := hUle l hxU
          simp only [Pi.sup_apply, Set.mem_union, singleSol_apply, hl, ite_false,
            Set.mem_empty_iff_false, or_false] at hu
          split_ifs at hu with h1
          · subst h1; exact hpU (Set.mem_singleton_iff.mp hu ▸ hxU)
          · exact hu
      rw [hUeq] at hUsol; exact (hno_hyp j₂ q (isInHyperplaneA_iff.mp hUsol)).elim
    · exfalso; apply hUne; funext l; ext x
      simp only [Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
      intro hxU; have hu := hUle l hxU
      simp only [Pi.sup_apply, Set.mem_union, singleSol_apply] at hu
      rcases hu with h1 | h2
      · split_ifs at h1 with h
        · subst h; exact hpU (Set.mem_singleton_iff.mp h1 ▸ hxU)
        · exact h1
      · split_ifs at h2 with h
        · subst h; exact hqU (Set.mem_singleton_iff.mp h2 ▸ hxU)
        · exact h2
  have heqA := (evalA_eq_of_mem_minSolSet_pair hne hpairMin).2.2
  have hev : ((evalA P j₁ p : ℤ) : WithTop ℤ) = tropEval P S := by
    rw [← hpairEv, tropEval_sup, ← coe_evalA_eq_tropEval_singleSol,
      ← coe_evalA_eq_tropEval_singleSol, heqA, min_self]
  exact ⟨j₁, j₂, p, q, hpS, hqS, hne, heqA, hev⟩

private theorem mem_of_unique_tie' {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    (hreg : IsRegular P) {S T : Fin n → Set ℕ} (hTS : T ≤ S) (hTsol : IsSol P T) (hTne : T ≠ ⊥)
    {ja jb : Fin n} {pa pb : ℕ}
    (huniq : ∀ j₁ j₂ : Fin n, ∀ p q : ℕ, p ∈ S j₁ → q ∈ S j₂ →
      (j₁ ≠ j₂ ∨ p ≠ q) → evalA P j₁ p = evalA P j₂ q →
      (j₁ = ja ∧ p = pa ∧ j₂ = jb ∧ q = pb) ∨ (j₁ = jb ∧ p = pb ∧ j₂ = ja ∧ q = pa)) :
    pa ∈ T ja ∧ pb ∈ T jb := by
  obtain ⟨j₁, j₂, p, q, hpT, hqT, hne, heqA, _⟩ := exists_tie_eq_tropEval_of_isSol hreg hTsol hTne
  rcases huniq j₁ j₂ p q (hTS j₁ hpT) (hTS j₂ hqT) hne heqA with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨hpT, hqT⟩
  · exact ⟨hqT, hpT⟩

end Helpers

/-! ### Discrepancy 7b: Theorem 5.1 under `SysIsGeneric` alone -/

section ErratumThmLower

private def sysLower3 : TLDESystem 3 (fun _ : Fin 3 ↦ 1) :=
  ![ ![ ![10, 6], ![11, 17], ![134, 26] ],
     ![ ![72, 43], ![2, -24], ![20, 23] ],
     ![ ![1, 4], ![28, 12], ![0, -30] ] ]

private def evalALower3 (l j : Fin 3) : ℤ :=
  match l.1, j.1 with
  | 0, 0 => 6 | 0, 1 => 12 | 0, 2 => 26
  | 1, 0 => 43 | 1, 1 => -24 | 1, 2 => 21
  | 2, 0 => 2 | 2, 1 => 12 | 2, 2 => -30
  | _, _ => 0

private theorem evalA_sysLower3_zero (l j : Fin 3) :
    evalA (sysLower3 l) j 0 = sysLower3 l j 0 := by
  simp [evalA_eq_evalA1, evalA1_zero]

private theorem evalA_sysLower3_one (l j : Fin 3) :
    evalA (sysLower3 l) j 1 = evalALower3 l j := by
  rw [evalA_eq_evalA1]
  fin_cases l <;> fin_cases j <;>
    refine le_antisymm ?_ (le_evalA1_iff.mpr fun i _ ↦ by fin_cases i <;> decide)
  all_goals first
    | exact le_trans (evalA1_le _ 0 (by decide)) (by decide)
    | exact le_trans (evalA1_le _ 1 (by decide)) (by decide)

private theorem evalA_sysLower3_of_pos (l j : Fin 3) {q : ℕ} (hq : 1 ≤ q) :
    evalA (sysLower3 l) j q = evalALower3 l j + (q : ℤ) - 1 := by
  rw [evalA_eq_add_sub_of_ge (sysLower3 l) j hq, evalA_sysLower3_one]
  rfl

private theorem sysLower3_isRegular : SysIsRegular sysLower3 := by
  intro l
  rw [isRegular_iff]
  refine ⟨fun j α ↦ ?_, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
  · fin_cases α
    · intro h
      obtain ⟨i₁, i₂, h12, hi₁, hi₂, _, _⟩ := isInHyperplaneA1_iff.mp h
      change i₁.1 ≤ 0 at hi₁
      change i₂.1 ≤ 0 at hi₂
      exact h12 (Fin.ext (by omega))
    · intro h
      obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp h
      have hA1 : evalA1 (sysLower3 l j) 1 = evalALower3 l j := evalA_sysLower3_one l j
      rw [hA1] at h1 h2
      fin_cases l <;> fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
        simp [sysLower3, evalALower3] at h12 h1 h2
  · have hα1 : α₁ = 0 := Subsingleton.elim _ _
    have hα2 : α₂ = 0 := Subsingleton.elim _ _
    subst hα1 hα2
    dsimp only at heq
    rw [Fin.val_zero, evalA_sysLower3_zero, evalA_sysLower3_zero] at heq
    have hj : j₁ = j₂ := by
      fin_cases l <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | (simp [sysLower3] at heq)
    subst hj; rfl

private theorem sysLower3_isGeneric : SysIsGeneric sysLower3 := by
  rw [sysIsGeneric_def]
  refine ⟨?_, ?_⟩
  · intro σ₁ σ₂ hsum
    dsimp only at hsum
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    simp only [evalA_sysLower3_one] at hsum
    have hinj : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3,
        a₁ ≠ b₁ → a₁ ≠ c₁ → b₁ ≠ c₁ → a₂ ≠ b₂ → a₂ ≠ c₂ → b₂ ≠ c₂ →
        evalALower3 0 a₁ + evalALower3 1 b₁ + evalALower3 2 c₁ =
        evalALower3 0 a₂ + evalALower3 1 b₂ + evalALower3 2 c₂ →
        a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by decide
    have h := hinj (σ₁ 0) (σ₁ 1) (σ₁ 2) (σ₂ 0) (σ₂ 1) (σ₂ 2)
      (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide))
      (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide))
      hsum
    ext x
    fin_cases x
    · exact congrArg Fin.val h.1
    · exact congrArg Fin.val h.2.1
    · exact congrArg Fin.val h.2.2
  · intro l₁ l₂ hne j j₁ j₂ α β
    have hα : α = 0 := Subsingleton.elim _ _
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hα hβ
    simp only [Fin.val_zero, evalA_sysLower3_one, evalA_sysLower3_zero]
    revert l₁ l₂ hne j j₁ j₂
    decide

private theorem sysLower3_satisfiesLowerIneqs : SysSatisfiesLowerIneqs sysLower3 := by
  rw [sysSatisfiesLowerIneqs_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi; fin_cases l <;> decide
  · intro l i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi; fin_cases l <;> decide
  · intro l; fin_cases l <;> decide
  · intro l j h1 h2 i
    fin_cases l <;> fin_cases j <;> fin_cases i <;>
      first | exact (h1 rfl).elim | exact (h2 (by decide)).elim | decide

private theorem sysLower3_subSol_isSysSol :
    IsSysSol sysLower3 (![(∅ : Set ℕ), {45}, {0, 31}] : Fin 3 → Set ℕ) := by
  let T : Fin 3 → Set ℕ := ![(∅ : Set ℕ), {45}, {0, 31}]
  have hmemT : ∀ (j : Fin 3) (α : ℕ), α ∈ T j →
      (j = 1 ∧ α = 45) ∨ (j = 2 ∧ α = 0) ∨ (j = 2 ∧ α = 31) := by
    intro j α hα
    fin_cases j <;> dsimp only [T] at hα
    · exact hα.elim
    · exact Or.inl ⟨rfl, Set.mem_singleton_iff.mp hα⟩
    · rcases hα with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  intro l
  fin_cases l <;> dsimp only
  · change IsSol (sysLower3 0) T
    have h1 : evalA (sysLower3 0) 1 45 = 56 := by
      rw [evalA_sysLower3_of_pos 0 1 (by decide : 1 ≤ 45)]; rfl
    have h2 : evalA (sysLower3 0) 2 31 = 56 := by
      rw [evalA_sysLower3_of_pos 0 2 (by decide : 1 ≤ 31)]; rfl
    have h0 : evalA (sysLower3 0) 2 0 = 134 := evalA_sysLower3_zero 0 2
    refine (isSol_and_tropEval_of_sub'
      (T₀ := singleSol (1 : Fin 3) 45 ⊔ singleSol (2 : Fin 3) 31) (m := 56) ?_ ?_ ?_ ?_).1
    · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
        (h1.trans h2.symm) (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) h |>.elim)
    · exact sup_le (singleSol_le_iff.mpr (by simp [T])) (singleSol_le_iff.mpr (by simp [T]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        h1, h2, min_self]
    · intro j α hα
      rcases hmemT j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [h1, h2, h0] <;> omega
  · change IsSol (sysLower3 1) T
    have h1 : evalA (sysLower3 1) 1 45 = 20 := by
      rw [evalA_sysLower3_of_pos 1 1 (by decide : 1 ≤ 45)]; rfl
    have h0 : evalA (sysLower3 1) 2 0 = 20 := evalA_sysLower3_zero 1 2
    have h2 : evalA (sysLower3 1) 2 31 = 51 := by
      rw [evalA_sysLower3_of_pos 1 2 (by decide : 1 ≤ 31)]; rfl
    refine (isSol_and_tropEval_of_sub'
      (T₀ := singleSol (1 : Fin 3) 45 ⊔ singleSol (2 : Fin 3) 0) (m := 20) ?_ ?_ ?_ ?_).1
    · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
        (h1.trans h0.symm) (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) h |>.elim)
    · exact sup_le (singleSol_le_iff.mpr (by simp [T])) (singleSol_le_iff.mpr (by simp [T]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        h1, h0, min_self]
    · intro j α hα
      rcases hmemT j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [h1, h2, h0] <;> omega
  · change IsSol (sysLower3 2) T
    have h0 : evalA (sysLower3 2) 2 0 = 0 := evalA_sysLower3_zero 2 2
    have h2 : evalA (sysLower3 2) 2 31 = 0 := by
      rw [evalA_sysLower3_of_pos 2 2 (by decide : 1 ≤ 31)]; rfl
    have h1 : evalA (sysLower3 2) 1 45 = 56 := by
      rw [evalA_sysLower3_of_pos 2 1 (by decide : 1 ≤ 45)]; rfl
    refine (isSol_and_tropEval_of_sub'
      (T₀ := singleSol (2 : Fin 3) 0 ⊔ singleSol (2 : Fin 3) 31) (m := 0) ?_ ?_ ?_ ?_).1
    · exact isSol_two_monomials_of_evalA_eq (Or.inr (by decide : 0 < 31))
        (h0.trans h2.symm) (fun _ ↦ by decide)
    · exact sup_le (singleSol_le_iff.mpr (by simp [T])) (singleSol_le_iff.mpr (by simp [T]))
    · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
        h0, h2, min_self]
    · intro j α hα
      rcases hmemT j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [h1, h2, h0] <;> omega

/-- Counterexample to Theorem 5.1 under `SysIsRegular`, `SysIsGeneric`, and
`SysSatisfiesLowerIneqs` alone (without `SysIsStronglyGeneric`): for $n = 3$, $\mathbf{k} =
(1, 1, 1)$, and $P = \{2\}$, no tuple of the form $(\{0, q_0\}, \{q_1\}, \{0, q_2\})$ with
$q_0, q_1, q_2 \ge 1$ is a minimal solution, because equations 2 and 1 force $q_2 = 31$ and
$q_1 = 45$, whereupon $(\emptyset, \{45\}, \{0, 31\})$ is a strictly smaller nonzero solution. -/
theorem counterexample_thm_lower_generic :
    let k : Fin 3 → ℕ := fun _ ↦ 1
    let sys : TLDESystem 3 k :=
      ![ ![ ![10, 6], ![11, 17], ![134, 26] ],
         ![ ![72, 43], ![2, -24], ![20, 23] ],
         ![ ![1, 4], ![28, 12], ![0, -30] ] ]
    SysIsRegular sys ∧
    SysIsGeneric sys ∧
    SysSatisfiesLowerIneqs sys ∧
    ¬ ∃ q₀ q₁ q₂ : ℕ, 1 ≤ q₀ ∧ 1 ≤ q₁ ∧ 1 ≤ q₂ ∧
        (![({0, q₀} : Set ℕ), {q₁}, {0, q₂}] : Fin 3 → Set ℕ) ∈ sysMinSolSet sys := by
  refine ⟨sysLower3_isRegular, sysLower3_isGeneric, sysLower3_satisfiesLowerIneqs, ?_⟩
  rintro ⟨q₀, q₁, q₂, hq₀, hq₁, hq₂, hSmin⟩
  set S : Fin 3 → Set ℕ := ![({0, q₀} : Set ℕ), {q₁}, {0, q₂}]
  have hSsol : IsSysSol sysLower3 S := (mem_minNonzero_iff.mp hSmin).1.1
  have hS_ne : S ≠ ⊥ := (mem_minNonzero_iff.mp hSmin).1.2
  have hSmin' := (mem_minNonzero_iff.mp hSmin).2
  have hmemS : ∀ (j : Fin 3) (α : ℕ), α ∈ S j →
      (j = 0 ∧ α = 0) ∨ (j = 0 ∧ α = q₀) ∨ (j = 1 ∧ α = q₁) ∨
      (j = 2 ∧ α = 0) ∨ (j = 2 ∧ α = q₂) := by
    intro j α hα
    fin_cases j <;> dsimp only [S] at hα
    · rcases hα with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Set.mem_singleton_iff.mp hα⟩))
    · rcases hα with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hq₂_eq : q₂ = 31 := by
    have hE00 : evalA (sysLower3 2) 0 0 = 1 := evalA_sysLower3_zero 2 0
    have hE0q : evalA (sysLower3 2) 0 q₀ = 2 + (q₀ : ℤ) - 1 := evalA_sysLower3_of_pos 2 0 hq₀
    have hE1q : evalA (sysLower3 2) 1 q₁ = 12 + (q₁ : ℤ) - 1 := evalA_sysLower3_of_pos 2 1 hq₁
    have hE20 : evalA (sysLower3 2) 2 0 = 0 := evalA_sysLower3_zero 2 2
    have hE2q : evalA (sysLower3 2) 2 q₂ = -30 + (q₂ : ℤ) - 1 := evalA_sysLower3_of_pos 2 2 hq₂
    have hle0 : tropEval (sysLower3 2) S ≤ ((0 : ℤ) : WithTop ℤ) := by
      have h1 := tropEval_le_evalA_of_mem (P := sysLower3 2) (j := 2) (by simp [S] : (0 : ℕ) ∈ S 2)
      rwa [hE20] at h1
    obtain ⟨j₁, j₂, p, q, hpS, hqS, hne, heqA, hev⟩ :=
      exists_tie_eq_tropEval_of_isSol (sysLower3_isRegular 2) (hSsol 2) hS_ne
    have hp_le : evalA (sysLower3 2) j₁ p ≤ 0 := WithTop.coe_le_coe.mp (hev.le.trans hle0)
    rcases hmemS j₁ p hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmemS j₂ q hqS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hE00, hE0q, hE1q, hE20, hE2q] at hp_le heqA <;>
      first | (simp at hne; done) | omega
  subst hq₂_eq
  have hq₁_eq : q₁ = 45 := by
    have hE00 : evalA (sysLower3 1) 0 0 = 72 := evalA_sysLower3_zero 1 0
    have hE0q : evalA (sysLower3 1) 0 q₀ = 43 + (q₀ : ℤ) - 1 := evalA_sysLower3_of_pos 1 0 hq₀
    have hE1q : evalA (sysLower3 1) 1 q₁ = -24 + (q₁ : ℤ) - 1 := evalA_sysLower3_of_pos 1 1 hq₁
    have hE20 : evalA (sysLower3 1) 2 0 = 20 := evalA_sysLower3_zero 1 2
    have hE2q : evalA (sysLower3 1) 2 31 = 51 := by
      rw [evalA_sysLower3_of_pos 1 2 (by decide : 1 ≤ 31)]; rfl
    have hle20 : tropEval (sysLower3 1) S ≤ ((20 : ℤ) : WithTop ℤ) := by
      have h1 := tropEval_le_evalA_of_mem (P := sysLower3 1) (j := 2) (by simp [S] : (0 : ℕ) ∈ S 2)
      rwa [hE20] at h1
    obtain ⟨j₁, j₂, p, q, hpS, hqS, hne, heqA, hev⟩ :=
      exists_tie_eq_tropEval_of_isSol (sysLower3_isRegular 1) (hSsol 1) hS_ne
    have hp_le : evalA (sysLower3 1) j₁ p ≤ 20 := WithTop.coe_le_coe.mp (hev.le.trans hle20)
    rcases hmemS j₁ p hpS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmemS j₂ q hqS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hE00, hE0q, hE1q, hE20, hE2q] at hp_le heqA <;>
      first | (simp at hne; done) | omega
  subst hq₁_eq
  let T : Fin 3 → Set ℕ := ![(∅ : Set ℕ), {45}, {0, 31}]
  have hTne : T ≠ ⊥ := fun hb ↦ by
    have h45 : (45 : ℕ) ∈ T 1 := by simp [T]
    rw [hb] at h45; exact h45
  have hTS : T ≤ S := by
    intro j α hα
    fin_cases j <;> dsimp only [T, S] at hα ⊢
    · exact hα.elim
    · exact hα
    · exact hα
  have hST := hSmin' T sysLower3_subSol_isSysSol hTne hTS
  have h0 : (0 : ℕ) ∈ T 0 := hST 0 (by simp [S])
  exact h0

end ErratumThmLower

/-! ### Discrepancy 8: Remark 5.2 cardinality identity when `i₁ = i₂` -/

section ErratumRemLowerBoundCard

/-- Counterexample to the literal cardinality identity $\sum_{j=1}^n |S_{u_j}| = 2n$ in
Remark 5.2 when $i_{j1} = i_{j2}$: for $n = 3$, $\mathbf{k} = (1, 1, 1)$,
and $P = \{0\}$, the minimal solution constructed by Theorem 5.1 has
$\sum_{j=0}^2 |S_j| = 2 + 2 + 1 = 5 \ne 6$. -/
theorem counterexample_rem_lower_bound_card :
    let k : Fin 3 → ℕ := fun _ ↦ 1
    ∃ sys : TLDESystem 3 k,
      SysIsRegular sys ∧
      SysIsStronglyGeneric sys ∧
      SysSatisfiesLowerIneqs sys ∧
      let P : Finset (Fin 3) := {0}
      IsCyclicIndep P ∧
      ∃ (i1 i2 : (p : Fin 3) → p ∈ P → Fin (k p))
        (ir : (r : Fin 3) → r ∈ lowerFreeSet P → Fin (k r)),
        (∀ p hp, (i1 p hp).1 ≤ (i2 p hp).1) ∧
        lowerSol sys i1 i2 ir ∈ sysMinSolSet sys ∧
        ∑ j : Fin 3, (lowerSol sys i1 i2 ir j).ncard ≠ 2 * 3 := by
  let k : Fin 3 → ℕ := fun _ ↦ 1
  obtain ⟨sys, hreg, hsg, hineq⟩ :=
    exists_sys_regular_stronglyGeneric_lower (n := 3) (by decide) (k := k) (fun _ ↦ le_rfl)
  let P : Finset (Fin 3) := {0}
  have hP : IsCyclicIndep P := by
    rw [isCyclicIndep_def]
    intro p hp
    have hp0 : p = 0 := Finset.mem_singleton.mp hp
    subst hp0
    decide
  let i1 : (p : Fin 3) → p ∈ P → Fin (k p) := fun _ _ ↦ 0
  let i2 : (p : Fin 3) → p ∈ P → Fin (k p) := fun _ _ ↦ 0
  let ir : (r : Fin 3) → r ∈ lowerFreeSet P → Fin (k r) := fun _ _ ↦ 0
  have hmem := lowerSol_mem_sysMinSolSet (by decide : 2 ≤ 3) hreg hsg hineq hP i1 i2
    (fun _ _ ↦ le_rfl) ir
  refine ⟨sys, hreg, hsg, hineq, hP, i1, i2, ir, fun _ _ ↦ le_rfl, hmem, ?_⟩
  have h0P : (0 : Fin 3) ∈ P := Finset.mem_singleton_self 0
  have h1F : (1 : Fin 3) ∈ lowerFreeSet P := by
    rw [mem_lowerFreeSet_iff]; decide
  have h2N : cycNext (2 : Fin 3) ∈ P := by decide
  have hq0 : 1 ≤ lowerHighExp sys i1 i2 ir 0 :=
    le_of_lt (k_lt_lowerHighExp hineq i1 i2 ir 0)
  have hq1 : 1 ≤ lowerHighExp sys i1 i2 ir 1 :=
    le_of_lt (k_lt_lowerHighExp hineq i1 i2 ir 1)
  have hc0 : (lowerSol sys i1 i2 ir 0).ncard = 2 := by
    rw [lowerSol_apply_of_mem h0P]
    have h0val : (i1 0 h0P).1 = 0 := rfl
    rw [h0val, Set.insert_eq_of_mem (Set.mem_insert 0 _)]
    exact Set.ncard_pair (by omega)
  have hc1 : (lowerSol sys i1 i2 ir 1).ncard = 2 := by
    rw [lowerSol_apply_of_mem_free h1F]
    have h1val : (ir 1 h1F).1 = 0 := rfl
    rw [h1val]
    exact Set.ncard_pair (by omega)
  have hc2 : (lowerSol sys i1 i2 ir 2).ncard = 1 := by
    rw [lowerSol_apply_of_cycNext_mem hP h2N]
    exact Set.ncard_singleton _
  rw [Fin.sum_univ_three, hc0, hc1, hc2]
  omega

end ErratumRemLowerBoundCard

/-! ### Discrepancy 7c: Unboundedness of `|μ(Sol(Σ))|` at `n = 4` under `SysIsGeneric` alone -/

section ErratumUpperBoundsUnbounded

private def matB4' (l j : Fin 4) : ℤ :=
  match l.1, j.1 with
  | 0, 0 => 30 | 0, 1 => 100 | 0, 2 => 101 | 0, 3 => 102
  | 1, 0 => 37 | 1, 1 => 200 | 1, 2 => 201 | 1, 3 => 202
  | 2, 0 => 31 | 2, 1 => 300 | 2, 2 => 301 | 2, 3 => 302
  | 3, 0 => 20 | 3, 1 => 400 | 3, 2 => 401 | 3, 3 => 402
  | _, _ => 0

private def matC4Base (l j : Fin 4) : ℤ :=
  match l.1, j.1 with
  | 0, 0 => 0 | 0, 1 => 25 | 0, 2 => 53 | 0, 3 => 66
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 63 | 1, 3 => 56
  | 2, 0 => 18 | 2, 1 => 0 | 2, 2 => 58 | 2, 3 => 56
  | 3, 0 => 4 | 3, 1 => 8 | 3, 2 => -12 | 3, 3 => -13
  | _, _ => 0

private def matC4Shift (M : ℕ) : Fin 4 → Fin 4 → ℤ :=
  fun l j ↦ matC4Base l j - if l = 3 ∧ (j = 2 ∨ j = 3) then (M : ℤ) else 0

private theorem matC4Shift_le_matB4' (M : ℕ) : ∀ l j : Fin 4, matC4Shift M l j ≤ matB4' l j := by
  have hbase : ∀ l j : Fin 4, matC4Base l j ≤ matB4' l j := by decide
  intro l j
  have hb := hbase l j
  dsimp only [matC4Shift]
  split_ifs <;> omega

private theorem matB4'_inj : ∀ l : Fin 4, Function.Injective (matB4' l) := by
  intro l j₁ j₂ h
  fin_cases l <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [matB4'] at h ⊢

private def perms4' : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

private def matC4BaseSum (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  matC4Base 0 p.1 + matC4Base 1 p.2.1 + matC4Base 2 p.2.2.1 + matC4Base 3 p.2.2.2

private theorem mem_perms4'_of_ne : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (a, b, c, d) ∈ perms4' := by
  decide

private theorem matC4BaseSum_bounds :
    ∀ p ∈ perms4', 40 ≤ matC4BaseSum p ∧ matC4BaseSum p ≤ 160 := by
  have h : perms4'.all (fun p ↦ decide (40 ≤ matC4BaseSum p ∧ matC4BaseSum p ≤ 160)) = true := by
    decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem matC4Shift_perm_inj {M : ℕ} (hM : 1000 ≤ M) :
    Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦ ∑ l : Fin 4, matC4Shift M l (σ l)) := by
  have hnd : (perms4'.map matC4BaseSum).Nodup := by decide
  have hlist : ∀ p ∈ perms4', ∀ q ∈ perms4', matC4BaseSum p = matC4BaseSum q → p = q := by
    intro p hp q hq heq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hij : i = j := by
      have hfin : (⟨i, by simpa using hi⟩ : Fin (perms4'.map matC4BaseSum).length) =
          ⟨j, by simpa using hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (by simpa using heq)
      exact congrArg Fin.val hfin
    subst hij; rfl
  intro σ₁ σ₂ hsum
  dsimp only at hsum
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  have hrew : ∀ σ : Equiv.Perm (Fin 4),
      matC4Shift M 0 (σ 0) + matC4Shift M 1 (σ 1) + matC4Shift M 2 (σ 2) +
        matC4Shift M 3 (σ 3) =
      matC4BaseSum (σ 0, σ 1, σ 2, σ 3) -
        if (σ 3 = 2 ∨ σ 3 = 3) then (M : ℤ) else 0 := fun σ ↦ by
    simp only [matC4Shift, matC4BaseSum]
    have h0 : ¬ ((0 : Fin 4) = 3 ∧ (σ 0 = 2 ∨ σ 0 = 3)) :=
      fun h ↦ (by decide : (0 : Fin 4) ≠ 3) h.1
    have h1 : ¬ ((1 : Fin 4) = 3 ∧ (σ 1 = 2 ∨ σ 1 = 3)) :=
      fun h ↦ (by decide : (1 : Fin 4) ≠ 3) h.1
    have h2 : ¬ ((2 : Fin 4) = 3 ∧ (σ 2 = 2 ∨ σ 2 = 3)) :=
      fun h ↦ (by decide : (2 : Fin 4) ≠ 3) h.1
    simp only [h0, h1, h2, ite_false, sub_zero, true_and]
    omega
  rw [hrew σ₁, hrew σ₂] at hsum
  have hp₁ : (σ₁ 0, σ₁ 1, σ₁ 2, σ₁ 3) ∈ perms4' := mem_perms4'_of_ne _ _ _ _
    (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide))
    (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide)) (σ₁.injective.ne (by decide))
  have hp₂ : (σ₂ 0, σ₂ 1, σ₂ 2, σ₂ 3) ∈ perms4' := mem_perms4'_of_ne _ _ _ _
    (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide))
    (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide)) (σ₂.injective.ne (by decide))
  have hb₁ := matC4BaseSum_bounds _ hp₁
  have hb₂ := matC4BaseSum_bounds _ hp₂
  have hbase_eq : matC4BaseSum (σ₁ 0, σ₁ 1, σ₁ 2, σ₁ 3) =
      matC4BaseSum (σ₂ 0, σ₂ 1, σ₂ 2, σ₂ 3) := by
    split_ifs at hsum <;> omega
  have heq := hlist _ hp₁ _ hp₂ hbase_eq
  ext x
  fin_cases x
  · exact congrArg (fun p ↦ p.1.1) heq
  · exact congrArg (fun p ↦ p.2.1.1) heq
  · exact congrArg (fun p ↦ p.2.2.1.1) heq
  · exact congrArg (fun p ↦ p.2.2.2.1) heq

private theorem matC4Shift_generic62 {M : ℕ} (hM : 1000 ≤ M) :
    ∀ ⦃l₁ l₂ : Fin 4⦄, l₁ ≠ l₂ → ∀ j j₁ j₂ : Fin 4,
      matC4Shift M l₁ j - matB4' l₁ j₁ ≠ matC4Shift M l₂ j - matB4' l₂ j₂ := by
  have hbase : ∀ ⦃l₁ l₂ : Fin 4⦄, l₁ ≠ l₂ → ∀ j j₁ j₂ : Fin 4,
      matC4Base l₁ j - matB4' l₁ j₁ ≠ matC4Base l₂ j - matB4' l₂ j₂ := by decide
  have hsep : ∀ (l₁ l₂ j j₁ j₂ : Fin 4),
      (matC4Base l₁ j - matB4' l₁ j₁) - (matC4Base l₂ j - matB4' l₂ j₂) ≤ 500 := by decide
  intro l₁ l₂ hne j j₁ j₂
  have hb := hbase hne j j₁ j₂
  have hs1 := hsep l₁ l₂ j j₁ j₂
  have hs2 := hsep l₂ l₁ j j₂ j₁
  dsimp only [matC4Shift]
  split_ifs with h1 h2 h2
  · exact (hne (h1.1.trans h2.1.symm)).elim
  · omega
  · omega
  · omega

private theorem sol4Shift_minimal {M t : ℕ} (ht4 : 4 ≤ t) (htM : t ≤ M) :
    let sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1) := mkSys1 matB4' (matC4Shift M)
    let S : Fin 4 → Set ℕ := ![({0, 31} : Set ℕ), {32}, {t + 1}, {t + 2}]
    S ∈ sysMinSolSet sys := by
  intro sys S
  have hBC := matC4Shift_le_matB4' M
  have hreg : SysIsRegular sys := sysIsRegular_mkSys1 hBC matB4'_inj
  have hmemS : ∀ (j : Fin 4) (α : ℕ), α ∈ S j →
      (j = 0 ∧ α = 0) ∨ (j = 0 ∧ α = 31) ∨ (j = 1 ∧ α = 32) ∨
      (j = 2 ∧ α = t + 1) ∨ (j = 3 ∧ α = t + 2) := by
    intro j α hα
    fin_cases j <;> dsimp only [S] at hα
    · rcases hα with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Set.mem_singleton_iff.mp hα⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Set.mem_singleton_iff.mp hα⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Set.mem_singleton_iff.mp hα⟩)))
  have hE0_00 : evalA (sys 0) 0 0 = 30 := evalA_mkSys1_zero matB4' (matC4Shift M) 0 0
  have hE0_031 : evalA (sys 0) 0 31 = 30 := by
    rw [evalA_mkSys1_of_pos hBC 0 0 (by decide : 1 ≤ 31)]; simp [matC4Shift, matC4Base]
  have hE0_132 : evalA (sys 0) 1 32 = 56 := by
    rw [evalA_mkSys1_of_pos hBC 0 1 (by decide : 1 ≤ 32)]; simp [matC4Shift, matC4Base]
  have hE0_2 : evalA (sys 0) 2 (t + 1) = 53 + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 0 2 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE0_3 : evalA (sys 0) 3 (t + 2) = 67 + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 0 3 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE1_00 : evalA (sys 1) 0 0 = 37 := evalA_mkSys1_zero matB4' (matC4Shift M) 1 0
  have hE1_031 : evalA (sys 1) 0 31 = 32 := by
    rw [evalA_mkSys1_of_pos hBC 1 0 (by decide : 1 ≤ 31)]; simp [matC4Shift, matC4Base]
  have hE1_132 : evalA (sys 1) 1 32 = 32 := by
    rw [evalA_mkSys1_of_pos hBC 1 1 (by decide : 1 ≤ 32)]; simp [matC4Shift, matC4Base]
  have hE1_2 : evalA (sys 1) 2 (t + 1) = 63 + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 1 2 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE1_3 : evalA (sys 1) 3 (t + 2) = 57 + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 1 3 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE2_00 : evalA (sys 2) 0 0 = 31 := evalA_mkSys1_zero matB4' (matC4Shift M) 2 0
  have hE2_031 : evalA (sys 2) 0 31 = 48 := by
    rw [evalA_mkSys1_of_pos hBC 2 0 (by decide : 1 ≤ 31)]; simp [matC4Shift, matC4Base]
  have hE2_132 : evalA (sys 2) 1 32 = 31 := by
    rw [evalA_mkSys1_of_pos hBC 2 1 (by decide : 1 ≤ 32)]; simp [matC4Shift, matC4Base]
  have hE2_2 : evalA (sys 2) 2 (t + 1) = 58 + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 2 2 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE2_3 : evalA (sys 2) 3 (t + 2) = 57 + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 2 3 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE3_00 : evalA (sys 3) 0 0 = 20 := evalA_mkSys1_zero matB4' (matC4Shift M) 3 0
  have hE3_031 : evalA (sys 3) 0 31 = 34 := by
    rw [evalA_mkSys1_of_pos hBC 3 0 (by decide : 1 ≤ 31)]; simp [matC4Shift, matC4Base]
  have hE3_132 : evalA (sys 3) 1 32 = 39 := by
    rw [evalA_mkSys1_of_pos hBC 3 1 (by decide : 1 ≤ 32)]; simp [matC4Shift, matC4Base]
  have hE3_2 : evalA (sys 3) 2 (t + 1) = -12 - (M : ℤ) + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 3 2 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hE3_3 : evalA (sys 3) 3 (t + 2) = -12 - (M : ℤ) + (t : ℤ) := by
    rw [evalA_mkSys1_of_pos hBC 3 3 (by omega)]; simp [matC4Shift, matC4Base]; omega
  have hSsol : IsSysSol sys S := by
    intro l
    fin_cases l <;> dsimp only
    · change IsSol (sys 0) S
      refine (isSol_and_tropEval_of_sub'
        (T₀ := singleSol (0 : Fin 4) 0 ⊔ singleSol (0 : Fin 4) 31) (m := 30) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inr (by decide : 0 < 31))
          (hE0_00.trans hE0_031.symm) (fun _ ↦ by decide)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hE0_00, hE0_031, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hE0_00, hE0_031, hE0_132, hE0_2, hE0_3] <;> omega
    · change IsSol (sys 1) S
      refine (isSol_and_tropEval_of_sub'
        (T₀ := singleSol (0 : Fin 4) 31 ⊔ singleSol (1 : Fin 4) 32) (m := 32) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
          (hE1_031.trans hE1_132.symm) (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) h |>.elim)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hE1_031, hE1_132, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hE1_00, hE1_031, hE1_132, hE1_2, hE1_3] <;> omega
    · change IsSol (sys 2) S
      refine (isSol_and_tropEval_of_sub'
        (T₀ := singleSol (0 : Fin 4) 0 ⊔ singleSol (1 : Fin 4) 32) (m := 31) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
          (hE2_00.trans hE2_132.symm) (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) h |>.elim)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hE2_00, hE2_132, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hE2_00, hE2_031, hE2_132, hE2_2, hE2_3] <;> omega
    · change IsSol (sys 3) S
      refine (isSol_and_tropEval_of_sub'
        (T₀ := singleSol (2 : Fin 4) (t + 1) ⊔ singleSol (3 : Fin 4) (t + 2))
        (m := -12 - (M : ℤ) + (t : ℤ)) ?_ ?_ ?_ ?_).1
      · exact isSol_two_monomials_of_evalA_eq (Or.inl (by decide))
          (hE3_2.trans hE3_3.symm) (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) h |>.elim)
      · exact sup_le (singleSol_le_iff.mpr (by simp [S])) (singleSol_le_iff.mpr (by simp [S]))
      · rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
          hE3_2, hE3_3, min_self]
      · intro j α hα
        rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hE3_00, hE3_031, hE3_132, hE3_2, hE3_3] <;> omega
  refine mem_minNonzero_iff.mpr ⟨⟨hSsol, fun hbot ↦ by
      have h0 : (0 : ℕ) ∈ S 0 := by simp [S]
      rw [hbot] at h0; exact h0⟩,
    fun T hTsol hTne hTS ↦ ?_⟩
  have h031 : (0 : ℕ) ∈ T 0 ∧ (31 : ℕ) ∈ T 0 :=
    mem_of_unique_tie' (hreg 0) hTS (hTsol 0) hTne fun j₁ j₂ p q hp hq hne heq ↦ by
      rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE0_00, hE0_031, hE0_132, hE0_2, hE0_3] at heq <;>
        first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
              | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega
  have h3132 : (31 : ℕ) ∈ T 0 ∧ (32 : ℕ) ∈ T 1 :=
    mem_of_unique_tie' (hreg 1) hTS (hTsol 1) hTne fun j₁ j₂ p q hp hq hne heq ↦ by
      rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE1_00, hE1_031, hE1_132, hE1_2, hE1_3] at heq <;>
        first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
              | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega
  have h23 : t + 1 ∈ T 2 ∧ t + 2 ∈ T 3 :=
    mem_of_unique_tie' (hreg 3) hTS (hTsol 3) hTne fun j₁ j₂ p q hp hq hne heq ↦ by
      rcases hmemS j₁ p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hmemS j₂ q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hE3_00, hE3_031, hE3_132, hE3_2, hE3_3] at heq <;>
        first | (simp at hne; done) | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
              | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | omega
  intro j α hα
  rcases hmemS j α hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h031.1
  · exact h031.2
  · exact h3132.2
  · exact h23.1
  · exact h23.2

/-- Unboundedness of `|μ(Sol(Σ))|` for regular generic $4 \times 4$ systems of fixed order
$\mathbf{k} = (1, 1, 1, 1)$ without `SysIsStronglyGeneric`: for every $N \in \mathbb{N}$, there
exists a regular generic system $\Sigma$ with $N \le |\mu(\mathrm{Sol}(\Sigma))|$. This directly
refutes both the combinatorial upper bound Eq. (63) and Theorem 6.5 under `SysIsGeneric` alone. -/
theorem counterexample_upper_bounds_unbounded :
    ∀ N : ℕ, ∃ sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1),
      SysIsRegular sys ∧ SysIsGeneric sys ∧ N ≤ (sysMinSolSet sys).ncard := by
  intro N
  let M : ℕ := N + 1000
  let sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1) := mkSys1 matB4' (matC4Shift M)
  have hreg : SysIsRegular sys := sysIsRegular_mkSys1 (matC4Shift_le_matB4' M) matB4'_inj
  have hgen : SysIsGeneric sys :=
    sysIsGeneric_mkSys1 (matC4Shift_le_matB4' M) (matC4Shift_perm_inj (by omega))
      (matC4Shift_generic62 (by omega))
  have hfin : (sysMinSolSet sys).Finite := isHolonomic_of_sysIsRegular_of_sysIsGeneric hreg hgen
  let f : Fin N → (Fin 4 → Set ℕ) :=
    fun i ↦ ![({0, 31} : Set ℕ), {32}, {i.1 + 5}, {i.1 + 6}]
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
    have h2 : f i₁ 2 = f i₂ 2 := congr_fun heq 2
    have hmem : i₁.1 + 5 ∈ f i₂ 2 := h2 ▸ (by simp [f] : i₁.1 + 5 ∈ f i₁ 2)
    simp only [f, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Set.mem_singleton_iff] at hmem
    exact Fin.ext (by omega)
  have hf_sub : Set.range f ⊆ sysMinSolSet sys := by
    rintro _ ⟨i, rfl⟩
    exact sol4Shift_minimal (M := M) (t := i.1 + 4) (by omega) (by omega)
  have hcard : N = (Set.range f).ncard := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
  exact ⟨sys, hreg, hgen, hcard.le.trans (Set.ncard_le_ncard hf_sub hfin)⟩

/-- Direct refutation of Eq. (63) at $n = 4$, $\mathbf{k} = (1, 1, 1, 1)$ under `SysIsRegular` and
`SysIsGeneric` alone (the value of Eq. (63) is $\binom{8}{4} = 70$). -/
theorem counterexample_bound60_generic :
    ∃ sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1),
      SysIsRegular sys ∧ SysIsGeneric sys ∧ 70 < (sysMinSolSet sys).ncard := by
  obtain ⟨sys, hreg, hgen, hcard⟩ := counterexample_upper_bounds_unbounded 71
  exact ⟨sys, hreg, hgen, by omega⟩

/-- Direct refutation of Theorem 6.5 under `SysIsRegular` and `SysIsGeneric` alone:
no constant $C \in \mathbb{R}$ bounds $|\mu(\mathrm{Sol}(\Sigma))|$ over regular generic
$4 \times 4$ systems of order $(1, 1, 1, 1)$. -/
theorem counterexample_upper_improved_generic :
    ∀ C : ℝ, ∃ sys : TLDESystem 4 (fun _ : Fin 4 ↦ 1),
      SysIsRegular sys ∧ SysIsGeneric sys ∧ C < ((sysMinSolSet sys).ncard : ℝ) := by
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨sys, hreg, hgen, hcard⟩ := counterexample_upper_bounds_unbounded N
  exact ⟨sys, hreg, hgen, lt_of_lt_of_le hN (Nat.cast_le.mpr hcard)⟩

end ErratumUpperBoundsUnbounded

end Papers.arxiv_2503_23703
