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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Tropical Linear Polynomials, Minimal-Solution Structure, Regularity, and Genericity

This module builds on `Papers.arxiv_2503_23703.Defs` to establish:

- Finite generation of $\mathrm{Sol}(\Sigma)$ by $\mu(\mathrm{Sol}(\Sigma))$ (Remark 2.9),
  the at-most-two-monomial lemma (Lemma 3.2),
  and exponent bounds and uniqueness (Proposition 3.3).
- Tropical linear polynomials $A_\alpha(P)$ and $A_{\alpha, j}(P)$ (Definitions
  2.11 and 2.12), duality
  `evalA1 P α = tropEval1 P {α}`, shift identities, and tropical hyperplane membership
  $P \in V(A_{\alpha, j})$.
- The decomposition $\mu(\mathrm{Sol}(P)) = F(P) \sqcup \mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$
  (Definition 3.4), support $\mathrm{Supp}(S)$, regularity (Definitions
  3.12 and 3.28), genericity (Definition 4.3),
  and strong (alternating-path) genericity `SysIsStronglyGeneric`.

## Main declarations

* `exists_two_monomials_sol_le`, `exists_finite_sysSol_le`,
  `sysSolSet_eq_upperClosure_minSolSet`, `exists_two_monomials_of_mem_minSolSet`,
  `exists_pair_of_mem_minSolSet1`: generation and minimal-solution cardinality.
* `evalA1`, `evalA`, `coe_evalA1_eq_tropEval1_singleton`, `coe_evalA_eq_tropEval_singleSol`,
  `evalA1_eq_add_sub_of_ge`, `evalA_eq_add_sub_of_ge`, `IsInHyperplaneA1`, `IsInHyperplaneA`,
  `isSol_singleVar_iff`, `isSol_two_monomials_of_evalA_eq`: linear polynomial API.
* `minSol_same_var_lt_order`, `minSol_high_exp_unique`: Proposition 3.3.
* `highPart1`, `finPart1`, `highPart`, `finPart`, `solSupport`, `IsRegular1`, `IsRegular`,
  `SysIsRegular`, `SysIsGeneric`, `SysIsStronglyGeneric`: decomposition, regularity, genericity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Sections 2–4.

## Formalization Notes

- Definition 3.12 (`main.tex:573`) uses the union $\bigcup_{j=0}^k V(A_j)$
  rather than the intersection $\bigcap_{j=0}^k V(A_j)$.
- `SysIsStronglyGeneric` extends the pairwise difference condition of Definition 4.3 to
  alternating paths of length $r \ge 1$, coinciding with `SysIsGeneric` for $n = 2$.
-/

public section

namespace Papers.arxiv_2503_23703

section MinSolAndLinearPolys

/-- Every nonzero solution $S \in \mathrm{Sol}(P)$ contains a two-monomial (or one-monomial)
solution $t_i^p + t_j^q \le S$ attaining the same evaluation $\mathrm{trop}_P(S)$. -/
theorem exists_two_monomials_sol_le {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {S : Fin n → Set ℕ}
    (hS : IsSol P S) (hne : S ≠ ⊥) :
    ∃ (j₁ j₂ : Fin n) (p q : ℕ),
      singleSol j₁ p ⊔ singleSol j₂ q ≤ S ∧
      IsSol P (singleSol j₁ p ⊔ singleSol j₂ q) ∧
      tropEval P (singleSol j₁ p ⊔ singleSol j₂ q) = tropEval P S := by
  have htop : tropEval P S ≠ ⊤ := (tropEval_ne_top_iff P).mpr hne
  rcases isSol_iff.mp hS with h | ⟨idx₁, idx₂, h12, h1, h2⟩
  · exact (htop h).elim
  · have hv₁ : tropVal (S idx₁.1) idx₁.2.1 ≠ ⊤ := by
      intro hv; exact htop (h1.symm.trans (by simp [tldeTerm_def, hv]))
    have hv₂ : tropVal (S idx₂.1) idx₂.2.1 ≠ ⊤ := by
      intro hv; exact htop (h2.symm.trans (by simp [tldeTerm_def, hv]))
    obtain ⟨p, hpS, hle₁, hv1eq, _⟩ := exists_mem_tropVal_eq hv₁
    obtain ⟨q, hqS, hle₂, hv2eq, _⟩ := exists_mem_tropVal_eq hv₂
    let T := singleSol idx₁.1 p ⊔ singleSol idx₂.1 q
    have hTS : T ≤ S := sup_le (singleSol_le_iff.mpr hpS) (singleSol_le_iff.mpr hqS)
    have hge : ∀ idx, tropEval P S ≤ tldeTerm P T idx := fun idx ↦
      le_trans (Finset.inf_le (Finset.mem_univ idx))
        (add_le_add_right (tropVal_anti (hTS idx.1) idx.2.1) _)
    have ht1 : tldeTerm P T idx₁ = tropEval P S := by
      apply le_antisymm _ (hge idx₁)
      rw [← h1, tldeTerm_def, tldeTerm_def, hv1eq]
      exact add_le_add_right
        (tropVal_le_of_mem (singleSol_le_iff.mp (le_sup_left : singleSol idx₁.1 p ≤ T)) hle₁) _
    have ht2 : tldeTerm P T idx₂ = tropEval P S := by
      apply le_antisymm _ (hge idx₂)
      rw [← h2, tldeTerm_def, tldeTerm_def, hv2eq]
      exact add_le_add_right
        (tropVal_le_of_mem (singleSol_le_iff.mp (le_sup_right : singleSol idx₂.1 q ≤ T)) hle₂) _
    have heval : tropEval P T = tropEval P S :=
      le_antisymm (ht1 ▸ Finset.inf_le (Finset.mem_univ idx₁)) (Finset.le_inf fun idx _ ↦ hge idx)
    exact ⟨idx₁.1, idx₂.1, p, q, hTS,
      isSol_iff.mpr (Or.inr ⟨idx₁, idx₂, h12, ht1.trans heval.symm, ht2.trans heval.symm⟩), heval⟩

/-- If `T₀ ≤ T ≤ S`, `IsSol P T₀`, and `tropEval P T₀ = tropEval P S`, then `IsSol P T`. -/
theorem isSol_of_between_of_tropEval_eq {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    {T₀ T S : Fin n → Set ℕ} (hT₀ : IsSol P T₀) (h1 : T₀ ≤ T) (h2 : T ≤ S)
    (heq : tropEval P T₀ = tropEval P S) : IsSol P T := by
  have hge : ∀ idx, tropEval P S ≤ tldeTerm P T idx := fun idx ↦
    le_trans (Finset.inf_le (Finset.mem_univ idx))
      (add_le_add_right (tropVal_anti (h2 idx.1) idx.2.1) _)
  have hle : ∀ idx, tldeTerm P T idx ≤ tldeTerm P T₀ idx := fun idx ↦
    add_le_add_right (tropVal_anti (h1 idx.1) idx.2.1) _
  have hT_eval : tropEval P T = tropEval P S :=
    le_antisymm (le_trans (Finset.inf_mono_fun fun idx _ ↦ hle idx) heq.le)
      (Finset.le_inf fun idx _ ↦ hge idx)
  rw [isSol_iff]
  rcases isSol_iff.mp hT₀ with htop | ⟨i₁, i₂, h12, ht1, ht2⟩
  · exact Or.inl (hT_eval.trans (heq.symm.trans htop))
  · exact Or.inr ⟨i₁, i₂, h12,
      hT_eval ▸ le_antisymm (le_trans (hle i₁) (ht1.trans heq).le) (hge i₁),
      hT_eval ▸ le_antisymm (le_trans (hle i₂) (ht2.trans heq).le) (hge i₂)⟩

/-- Every nonzero solution of a finite system $\Sigma$ lies above a finite nonzero solution of
$\Sigma$ (obtained by taking at most two monomials per equation). -/
theorem exists_finite_sysSol_le {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {S : Fin n → Set ℕ} (hS : IsSysSol sys S) (hne : S ≠ ⊥) :
    ∃ T, IsSysSol sys T ∧ T ≠ ⊥ ∧ T ≤ S ∧ ∀ j, (T j).Finite := by
  classical
  have hex : ∀ l : Fin m, ∃ T_l, T_l ≤ S ∧ IsSol (sys l) T_l ∧ T_l ≠ ⊥ ∧
      tropEval (sys l) T_l = tropEval (sys l) S ∧ ∀ j, (T_l j).Finite := by
    intro l
    obtain ⟨j₁, j₂, p, q, hle, hsol, heval⟩ := exists_two_monomials_sol_le (hS l) hne
    refine ⟨singleSol j₁ p ⊔ singleSol j₂ q, hle, hsol, ?_, heval, fun j ↦
      (singleSol_finite j₁ p j).union (singleSol_finite j₂ q j)⟩
    intro hbot
    exact singleSol_ne_bot j₁ p (le_bot_iff.mp (le_sup_left.trans hbot.le))
  choose f hf_le hf_sol hf_ne hf_eval hf_fin using hex
  by_cases hm : m = 0
  · subst hm
    have hex_j : ∃ j, (S j).Nonempty := by
      by_contra hall
      push Not at hall
      exact hne (funext fun j ↦ hall j)
    obtain ⟨j, p, hp⟩ := hex_j
    exact ⟨singleSol j p, fun l ↦ l.elim0, singleSol_ne_bot j p, singleSol_le_iff.mpr hp,
      singleSol_finite j p⟩
  · let T : Fin n → Set ℕ := fun j ↦ ⋃ l : Fin m, f l j
    have hTS : T ≤ S := fun j ↦ Set.iUnion_subset fun l ↦ hf_le l j
    have hfT : ∀ l, f l ≤ T := fun l j ↦ Set.subset_iUnion (fun l' ↦ f l' j) l
    have hTne : T ≠ ⊥ := by
      have l0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      intro hbot
      exact hf_ne l0 (le_bot_iff.mp ((hfT l0).trans hbot.le))
    have hTfin : ∀ j, (T j).Finite := fun j ↦ Set.finite_iUnion fun l ↦ hf_fin l j
    have hTsol : IsSysSol sys T := fun l ↦
      isSol_of_between_of_tropEval_eq (hf_sol l) (hfT l) hTS (hf_eval l)
    exact ⟨T, hTsol, hTne, hTS, hTfin⟩

/-- Remark 2.9: the $\mathbb{B}$-subsemimodule $\mathrm{Sol}(\Sigma)$ is
order-theoretically generated by $\mu(\mathrm{Sol}(\Sigma))$. -/
theorem sysSolSet_eq_upperClosure_minSolSet {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) :
    sysSolSet sys = upperClosureIn (sysSolSet sys) (sysMinSolSet sys) ∪ {⊥} := by
  have h := subBSemimodule_eq_upperClosure_minNonzero_of_finite_lower
    (sysSolSetSubBSemimodule sys) fun _ hS hne ↦ by
      obtain ⟨T, hT, hne', hle, hfin⟩ :=
        exists_finite_sysSol_le ((mem_sysSolSetSubBSemimodule sys).mp hS) hne
      exact ⟨T, (mem_sysSolSetSubBSemimodule sys).mpr hT, hne', hle, hfin⟩
  have hcoe : (sysSolSetSubBSemimodule sys : Set (Fin n → Set ℕ)) = sysSolSet sys :=
    Set.ext fun _ ↦ mem_sysSolSetSubBSemimodule sys
  rw [hcoe] at h
  exact h

/-- Lemma 3.2: every minimal nonzero solution $S \in \mu(\mathrm{Sol}(P))$
of a single TLDE $P$ has at most two monomials, i.e. $S = t_{j_1}^p + t_{j_2}^q$. -/
theorem exists_two_monomials_of_mem_minSolSet {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    {S : Fin n → Set ℕ} (hS : S ∈ minSolSet P) :
    ∃ (j₁ j₂ : Fin n) (p q : ℕ), S = singleSol j₁ p ⊔ singleSol j₂ q := by
  obtain ⟨⟨hsol, hne⟩, hmin⟩ := mem_minNonzero_iff.mp hS
  obtain ⟨j₁, j₂, p, q, hle, hTsol, _⟩ := exists_two_monomials_sol_le hsol hne
  have hTne : singleSol j₁ p ⊔ singleSol j₂ q ≠ ⊥ := by
    intro hbot
    exact singleSol_ne_bot j₁ p (le_bot_iff.mp (le_sup_left.trans hbot.le))
  exact ⟨j₁, j₂, p, q, le_antisymm (hmin _ hTsol hTne hle) hle⟩

/-- Univariate specialization of `exists_two_monomials_of_mem_minSolSet`: every minimal solution
of a univariate TLDE $P$ has the form $\{p, q\}$ with $p \le q$. -/
theorem exists_pair_of_mem_minSolSet1 {k : ℕ} {P : TLDE1 k} {S : Set ℕ} (hS : S ∈ minSolSet1 P) :
    ∃ p q : ℕ, p ≤ q ∧ S = {p, q} := by
  obtain ⟨⟨hsol, hne⟩, hmin⟩ := hS
  have htop : tropEval1 P S ≠ ⊤ := (tropEval1_ne_top_iff P).mpr (Set.nonempty_iff_ne_empty.mpr hne)
  rcases isSol1_iff.mp hsol with h | ⟨i₁, i₂, h12, h1, h2⟩
  · exact (htop h).elim
  · have hv₁ : tropVal S i₁.1 ≠ ⊤ := by
      intro hv; exact htop (h1.symm.trans (by simp [tlde1Term_def, hv]))
    have hv₂ : tropVal S i₂.1 ≠ ⊤ := by
      intro hv; exact htop (h2.symm.trans (by simp [tlde1Term_def, hv]))
    obtain ⟨p, hpS, hle₁, hv1eq, _⟩ := exists_mem_tropVal_eq hv₁
    obtain ⟨q, hqS, hle₂, hv2eq, _⟩ := exists_mem_tropVal_eq hv₂
    let T : Set ℕ := {p, q}
    have hTS : T ⊆ S := by
      intro x hx; rcases hx with rfl | rfl; exacts [hpS, hqS]
    have hge : ∀ i, tropEval1 P S ≤ tlde1Term P T i := fun i ↦
      le_trans (Finset.inf_le (Finset.mem_univ i)) (add_le_add_right (tropVal_anti hTS i.1) _)
    have ht1 : tlde1Term P T i₁ = tropEval1 P S := by
      apply le_antisymm _ (hge i₁)
      rw [← h1, tlde1Term_def, tlde1Term_def, hv1eq]
      exact add_le_add_right (tropVal_le_of_mem (by simp [T]) hle₁) _
    have ht2 : tlde1Term P T i₂ = tropEval1 P S := by
      apply le_antisymm _ (hge i₂)
      rw [← h2, tlde1Term_def, tlde1Term_def, hv2eq]
      exact add_le_add_right (tropVal_le_of_mem (by simp [T]) hle₂) _
    have heval : tropEval1 P T = tropEval1 P S :=
      le_antisymm (ht1 ▸ Finset.inf_le (Finset.mem_univ i₁)) (Finset.le_inf fun i _ ↦ hge i)
    have hTsol : IsSol1 P T :=
      isSol1_iff.mpr (Or.inr ⟨i₁, i₂, h12, ht1.trans heval.symm, ht2.trans heval.symm⟩)
    have hTne : T ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨p, by simp [T]⟩
    have hSeq : S = T := le_antisymm (hmin ⟨hTsol, hTne⟩ hTS) hTS
    rcases le_total p q with hpq | hqp
    · exact ⟨p, q, hpq, hSeq⟩
    · exact ⟨q, p, hqp, by rw [hSeq, Set.pair_comm]⟩

end MinSolAndLinearPolys

/-! ### Linear polynomials $A_\alpha(P)$, $A_{\alpha, j}(P)$, decomposition, and regularity -/

section LinearPolysAndRegularity

/-- Evaluation $A_\alpha(P) = \min_{0 \le i \le \min(\alpha, k)} \{a_i + \alpha - i\}$
of the tropical linear polynomial $A_\alpha$ at a univariate TLDE `P : TLDE1 k`
(Definitions 2.11 and 3.15). -/
@[expose]
def evalA1 {k : ℕ} (P : TLDE1 k) (α : ℕ) : ℤ :=
  let s : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 ≤ α)
  (s.image (fun i : Fin (k + 1) ↦ P i + (α : ℤ) - (i.1 : ℤ))).min'
    (Finset.Nonempty.image ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.zero_le α⟩⟩ _)

/-- Evaluation $A_{\alpha, j}(P) = A_\alpha(P_j) \in \mathbb{Z}$ for a multivariate TLDE
`P : TLDE k` (Definition 2.12). -/
@[expose]
def evalA {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (j : Fin n) (α : ℕ) : ℤ :=
  evalA1 (P j) α

/-- `evalA P j α = evalA1 (P j) α`. -/
@[simp, grind =]
theorem evalA_eq_evalA1 {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (j : Fin n) (α : ℕ) :
    evalA P j α = evalA1 (P j) α := rfl

/-- `evalA1 P α ≤ P i + α - i` for every `i : Fin (k + 1)` with `i.1 ≤ α`. -/
theorem evalA1_le {k : ℕ} (P : TLDE1 k) {α : ℕ} (i : Fin (k + 1)) (hi : i.1 ≤ α) :
    evalA1 P α ≤ P i + (α : ℤ) - (i.1 : ℤ) := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩

/-- `evalA1 P α` is attained by some `i : Fin (k + 1)` with `i.1 ≤ α`. -/
theorem exists_evalA1_eq {k : ℕ} (P : TLDE1 k) (α : ℕ) :
    ∃ i : Fin (k + 1), i.1 ≤ α ∧ evalA1 P α = P i + (α : ℤ) - (i.1 : ℤ) := by
  have hmem := Finset.min'_mem
    (((Finset.univ : Finset (Fin (k + 1))).filter (fun i ↦ i.1 ≤ α)).image
      (fun i : Fin (k + 1) ↦ P i + (α : ℤ) - (i.1 : ℤ)))
    (Finset.Nonempty.image ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.zero_le α⟩⟩ _)
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨i, (Finset.mem_filter.mp hi).2, heq.symm⟩

/-- Characterization of `z ≤ evalA1 P α`. -/
theorem le_evalA1_iff {k : ℕ} {P : TLDE1 k} {α : ℕ} {z : ℤ} :
    z ≤ evalA1 P α ↔ ∀ i : Fin (k + 1), i.1 ≤ α → z ≤ P i + (α : ℤ) - (i.1 : ℤ) := by
  constructor
  · intro hz i hi; exact le_trans hz (evalA1_le P i hi)
  · intro hall
    obtain ⟨i, hi, heq⟩ := exists_evalA1_eq P α
    rw [heq]; exact hall i hi

/-- `evalA1 P 0 = P 0`. -/
@[simp, grind =]
theorem evalA1_zero {k : ℕ} (P : TLDE1 k) : evalA1 P 0 = P ⟨0, Nat.zero_lt_succ k⟩ := by
  apply le_antisymm
  · simpa using evalA1_le P ⟨0, Nat.zero_lt_succ k⟩ (Nat.zero_le 0)
  · refine le_evalA1_iff.mpr fun i hi ↦ ?_
    have hi0 : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext (Nat.le_zero.mp hi)
    subst hi0; simp

/-- Duality (Eq. (9)): `((evalA1 P α : ℤ) : WithTop ℤ) = tropEval1 P {α}`. -/
@[simp, grind =]
theorem coe_evalA1_eq_tropEval1_singleton {k : ℕ} (P : TLDE1 k) (α : ℕ) :
    ((evalA1 P α : ℤ) : WithTop ℤ) = tropEval1 P {α} := by
  apply le_antisymm
  · refine Finset.le_inf fun i _ ↦ ?_
    simp only [tlde1Term_def]
    by_cases hi : i.1 ≤ α
    · rw [tropVal_singleton_of_le hi, ← WithTop.coe_add, WithTop.coe_le_coe]
      have := evalA1_le P i hi
      omega
    · rw [tropVal_singleton_of_lt (Nat.lt_of_not_ge hi), WithTop.add_top]
      exact le_top
  · obtain ⟨i, hi, heq⟩ := exists_evalA1_eq P α
    have hle : tropEval1 P {α} ≤ tlde1Term P {α} i := Finset.inf_le (Finset.mem_univ i)
    simp only [tlde1Term_def, tropVal_singleton_of_le hi, ← WithTop.coe_add] at hle
    convert hle using 2
    omega

/-- `((evalA P j α : ℤ) : WithTop ℤ) = tropEval P (singleSol j α)`. -/
theorem coe_evalA_eq_tropEval_singleSol {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (j : Fin n) (α : ℕ) :
    ((evalA P j α : ℤ) : WithTop ℤ) = tropEval P (singleSol j α) := by
  rw [tropEval_eq_inf_tropEval1]
  apply le_antisymm
  · refine Finset.le_inf fun l _ ↦ ?_
    by_cases hlj : l = j
    · subst hlj; simp [singleSol_apply]
    · simp [singleSol_apply, hlj]
  · calc Finset.univ.inf (fun l : Fin n ↦ tropEval1 (P l) (singleSol j α l))
        ≤ tropEval1 (P j) (singleSol j α j) := Finset.inf_le (Finset.mem_univ j)
      _ = ((evalA P j α : ℤ) : WithTop ℤ) := by simp [singleSol_apply]

/-- Step inequality: `evalA1 P (α + 1) ≤ evalA1 P α + 1` for all `α`. -/
theorem evalA1_succ_le {k : ℕ} (P : TLDE1 k) (α : ℕ) :
    evalA1 P (α + 1) ≤ evalA1 P α + 1 := by
  obtain ⟨i, hi, heq⟩ := exists_evalA1_eq P α
  have hle := evalA1_le P (α := α + 1) i (by omega)
  omega

/-- Shift identity (Eq. (17)): for `k ≤ α`, `evalA1 P α = evalA1 P k + (α - k)`. -/
theorem evalA1_eq_add_sub_of_ge {k : ℕ} (P : TLDE1 k) {α : ℕ} (hα : k ≤ α) :
    evalA1 P α = evalA1 P k + (α : ℤ) - (k : ℤ) := by
  apply le_antisymm
  · obtain ⟨i, _, heq⟩ := exists_evalA1_eq P k
    have hle := evalA1_le P i (le_trans (Nat.lt_succ_iff.mp i.2) hα)
    omega
  · refine le_evalA1_iff.mpr fun i _ ↦ ?_
    have hle := evalA1_le P i (Nat.lt_succ_iff.mp i.2)
    omega

/-- Multivariate shift identity (Eq. (17)): for `k j ≤ α`,
`evalA P j α = evalA P j (k j) + (α - k j)`. -/
theorem evalA_eq_add_sub_of_ge {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (j : Fin n) {α : ℕ}
    (hα : k j ≤ α) : evalA P j α = evalA P j (k j) + (α : ℤ) - (k j : ℤ) :=
  evalA1_eq_add_sub_of_ge (P j) hα

/-- `tropEval1 P S` is the greatest lower bound of `{evalA1 P s | s ∈ S}` in `WithTop ℤ`. -/
theorem tropEval1_isGLB_evalA1 {k : ℕ} (P : TLDE1 k) (S : Set ℕ) :
    IsGLB ((fun s : ℕ ↦ ((evalA1 P s : ℤ) : WithTop ℤ)) '' S) (tropEval1 P S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [coe_evalA1_eq_tropEval1_singleton]
    exact Finset.inf_mono_fun fun i _ ↦
      add_le_add_right (tropVal_anti (Set.singleton_subset_iff.mpr hs) i.1) _
  · intro z hz
    refine Finset.le_inf fun i _ ↦ ?_
    by_cases hv : tropVal S i.1 = ⊤
    · simp [tlde1Term_def, hv]
    · obtain ⟨s, hs, his, hveq, _⟩ := exists_mem_tropVal_eq hv
      refine le_trans (hz ⟨s, hs, rfl⟩) ?_
      simp only [tlde1Term_def, hveq, ← WithTop.coe_add, WithTop.coe_le_coe]
      have := evalA1_le P i his
      omega

/-- Tropical hyperplane membership $P \in V(A_\alpha)$ for univariate `P : TLDE1 k`. -/
@[expose]
def IsInHyperplaneA1 {k : ℕ} (P : TLDE1 k) (α : ℕ) : Prop :=
  IsSol1 P {α}

/-- Characterization of `IsInHyperplaneA1 P α`: the minimum `evalA1 P α` is attained at two
distinct derivative orders `i₁ ≠ i₂ ≤ α`. -/
theorem isInHyperplaneA1_iff {k : ℕ} {P : TLDE1 k} {α : ℕ} :
    IsInHyperplaneA1 P α ↔
      ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧ i₁.1 ≤ α ∧ i₂.1 ≤ α ∧
        P i₁ + (α : ℤ) - (i₁.1 : ℤ) = evalA1 P α ∧
        P i₂ + (α : ℤ) - (i₂.1 : ℤ) = evalA1 P α := by
  rw [IsInHyperplaneA1, isSol1_iff, ← coe_evalA1_eq_tropEval1_singleton]
  constructor
  · rintro (htop | ⟨i₁, i₂, h12, h1, h2⟩)
    · exact (WithTop.coe_ne_top htop).elim
    · have hi₁ : i₁.1 ≤ α := by
        by_contra hlt
        simp only [tlde1Term_def, tropVal_singleton_of_lt (Nat.lt_of_not_ge hlt),
          WithTop.add_top] at h1
        exact WithTop.coe_ne_top h1.symm
      have hi₂ : i₂.1 ≤ α := by
        by_contra hlt
        simp only [tlde1Term_def, tropVal_singleton_of_lt (Nat.lt_of_not_ge hlt),
          WithTop.add_top] at h2
        exact WithTop.coe_ne_top h2.symm
      simp only [tlde1Term_def, tropVal_singleton_of_le hi₁, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at h1
      simp only [tlde1Term_def, tropVal_singleton_of_le hi₂, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at h2
      exact ⟨i₁, i₂, h12, hi₁, hi₂, by omega, by omega⟩
  · rintro ⟨i₁, i₂, h12, hi₁, hi₂, h1, h2⟩
    refine Or.inr ⟨i₁, i₂, h12, ?_, ?_⟩
    · simp only [tlde1Term_def, tropVal_singleton_of_le hi₁, ← WithTop.coe_add, WithTop.coe_eq_coe]
      omega
    · simp only [tlde1Term_def, tropVal_singleton_of_le hi₂, ← WithTop.coe_add, WithTop.coe_eq_coe]
      omega

/-- Definitional expansion of `IsInHyperplaneA1`. -/
theorem isInHyperplaneA1_def {k : ℕ} (P : TLDE1 k) (α : ℕ) :
    IsInHyperplaneA1 P α ↔ IsSol1 P {α} := Iff.rfl

/-- For `k ≤ α`, `IsInHyperplaneA1 P α ↔ IsInHyperplaneA1 P k`. -/
theorem isInHyperplaneA1_iff_of_ge {k : ℕ} {P : TLDE1 k} {α : ℕ} (hα : k ≤ α) :
    IsInHyperplaneA1 P α ↔ IsInHyperplaneA1 P k := by
  simp only [isInHyperplaneA1_iff, evalA1_eq_add_sub_of_ge P hα]
  constructor
  · rintro ⟨i₁, i₂, h12, _, _, h1, h2⟩
    exact ⟨i₁, i₂, h12, Nat.lt_succ_iff.mp i₁.2, Nat.lt_succ_iff.mp i₂.2, by omega, by omega⟩
  · rintro ⟨i₁, i₂, h12, _, _, h1, h2⟩
    exact ⟨i₁, i₂, h12, le_trans (Nat.lt_succ_iff.mp i₁.2) hα,
      le_trans (Nat.lt_succ_iff.mp i₂.2) hα, by omega, by omega⟩

/-- Tropical hyperplane membership $P \in V(A_{\alpha, j})$ for multivariate `P : TLDE k`. -/
@[expose]
def IsInHyperplaneA {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (j : Fin n) (α : ℕ) : Prop :=
  IsSol P (singleSol j α)

/-- `IsInHyperplaneA P j α ↔ IsInHyperplaneA1 (P j) α`. -/
@[simp, grind =]
theorem isInHyperplaneA_iff {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {j : Fin n} {α : ℕ} :
    IsInHyperplaneA P j α ↔ IsInHyperplaneA1 (P j) α := by
  rw [IsInHyperplaneA, isSol_iff, ← coe_evalA_eq_tropEval_singleSol,
    IsInHyperplaneA1, isSol1_iff, ← coe_evalA1_eq_tropEval1_singleton, evalA_eq_evalA1]
  constructor
  · rintro (htop | ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩, h12, h1, h2⟩)
    · exact (WithTop.coe_ne_top htop).elim
    · have hj1 : j₁ = j := by
        by_contra hne_j
        simp only [tldeTerm_def, singleSol_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne_j), tropVal_empty, WithTop.add_top] at h1
        exact WithTop.coe_ne_top h1.symm
      have hj2 : j₂ = j := by
        by_contra hne_j
        simp only [tldeTerm_def, singleSol_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne_j), tropVal_empty, WithTop.add_top] at h2
        exact WithTop.coe_ne_top h2.symm
      subst hj1; subst hj2
      refine Or.inr ⟨i₁, i₂, fun hi ↦ h12 (by rw [hi]), ?_, ?_⟩
      · simpa [tldeTerm_def, tlde1Term_def, singleSol_apply] using h1
      · simpa [tldeTerm_def, tlde1Term_def, singleSol_apply] using h2
  · rintro (htop | ⟨i₁, i₂, h12, h1, h2⟩)
    · exact (WithTop.coe_ne_top htop).elim
    · refine Or.inr ⟨⟨j, i₁⟩, ⟨j, i₂⟩, fun h ↦ h12 (by cases h; rfl), ?_, ?_⟩
      · simpa [tldeTerm_def, tlde1Term_def, singleSol_apply] using h1
      · simpa [tldeTerm_def, tlde1Term_def, singleSol_apply] using h2

/-- A single-variable solution $S_j$ is a solution of `P : TLDE k` iff it is a solution of `P j`. -/
theorem isSol_singleVar_iff {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {j : Fin n} {S : Set ℕ} :
    IsSol P (fun l ↦ if l = j then S else ∅) ↔ IsSol1 (P j) S := by
  by_cases hS : S = ∅
  · subst hS
    have hbot : (fun l : Fin n ↦ if l = j then (∅ : Set ℕ) else ∅) = ⊥ := by
      ext l x; simp
    rw [hbot]; simp
  · have hne1 : tropEval1 (P j) S ≠ ⊤ :=
      (tropEval1_ne_top_iff (P j)).mpr (Set.nonempty_iff_ne_empty.mpr hS)
    have heval : tropEval P (fun l ↦ if l = j then S else ∅) = tropEval1 (P j) S := by
      rw [tropEval_eq_inf_tropEval1]
      apply le_antisymm
      · exact le_trans (Finset.inf_le (Finset.mem_univ j)) (by simp)
      · refine Finset.le_inf fun l _ ↦ ?_
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj]
    rw [isSol_iff, isSol1_iff, heval]
    constructor
    · rintro (htop | ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩, h12, h1, h2⟩)
      · exact (hne1 htop).elim
      · have hj1 : j₁ = j := by
          by_contra hne_j
          simp only [tldeTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_j),
            tropVal_empty, WithTop.add_top] at h1
          exact hne1 h1.symm
        have hj2 : j₂ = j := by
          by_contra hne_j
          simp only [tldeTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_j),
            tropVal_empty, WithTop.add_top] at h2
          exact hne1 h2.symm
        subst hj1; subst hj2
        refine Or.inr ⟨i₁, i₂, fun h ↦ h12 (by rw [h]), ?_, ?_⟩
        · simpa [tldeTerm_def, tlde1Term_def] using h1
        · simpa [tldeTerm_def, tlde1Term_def] using h2
    · rintro (htop | ⟨i₁, i₂, h12, h1, h2⟩)
      · exact (hne1 htop).elim
      · refine Or.inr ⟨⟨j, i₁⟩, ⟨j, i₂⟩, fun h ↦ h12 (by cases h; rfl), ?_, ?_⟩
        · simpa [tldeTerm_def, tlde1Term_def] using h1
        · simpa [tldeTerm_def, tlde1Term_def] using h2

/-- Criterion for a two-monomial tuple `singleSol j₁ p ⊔ singleSol j₂ q` to be a solution of `P`:
if `(j₁, p) ≠ (j₂, q)` (with `p < k j₁` when `j₁ = j₂`) and `evalA P j₁ p = evalA P j₂ q`,
then `singleSol j₁ p ⊔ singleSol j₂ q` is a solution of `P`. -/
theorem isSol_two_monomials_of_evalA_eq {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    {j₁ j₂ : Fin n} {p q : ℕ} (hne : j₁ ≠ j₂ ∨ p < q)
    (heq : evalA P j₁ p = evalA P j₂ q) (hno : j₁ = j₂ → p < k j₁) :
    IsSol P (singleSol j₁ p ⊔ singleSol j₂ q) := by
  let T := singleSol j₁ p ⊔ singleSol j₂ q
  have hTeval : tropEval P T = ((evalA P j₁ p : ℤ) : WithTop ℤ) := by
    rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
      heq, min_self]
  obtain ⟨i₁, hi₁, hA1⟩ := exists_evalA1_eq (P j₁) p
  obtain ⟨i₂, hi₂, hA2⟩ := exists_evalA1_eq (P j₂) q
  rw [isSol_iff]
  have ht1_eq : tldeTerm P T ⟨j₁, i₁⟩ = tropEval P T := by
    apply le_antisymm _ (Finset.inf_le (Finset.mem_univ _))
    rw [← tropEval_def, hTeval, tldeTerm_def, evalA_eq_evalA1, hA1]
    have hmem : p ∈ T j₁ := by simp [T, singleSol_apply]
    calc (P j₁ i₁ : WithTop ℤ) + tropVal (T j₁) i₁.1
        ≤ (P j₁ i₁ : WithTop ℤ) + (((p : ℤ) - i₁.1 : ℤ) : WithTop ℤ) :=
          add_le_add_right (tropVal_le_of_mem hmem hi₁) _
      _ = (((P j₁ i₁ + (p : ℤ) - (i₁.1 : ℤ) : ℤ) : WithTop ℤ)) := by
          rw [← WithTop.coe_add]; congr 1; omega
  have ht2_eq : tldeTerm P T ⟨j₂, i₂⟩ = tropEval P T := by
    apply le_antisymm _ (Finset.inf_le (Finset.mem_univ _))
    rw [← tropEval_def, hTeval, heq, tldeTerm_def, evalA_eq_evalA1, hA2]
    have hmem : q ∈ T j₂ := by simp [T, singleSol_apply]
    calc (P j₂ i₂ : WithTop ℤ) + tropVal (T j₂) i₂.1
        ≤ (P j₂ i₂ : WithTop ℤ) + (((q : ℤ) - i₂.1 : ℤ) : WithTop ℤ) :=
          add_le_add_right (tropVal_le_of_mem hmem hi₂) _
      _ = (((P j₂ i₂ + (q : ℤ) - (i₂.1 : ℤ) : ℤ) : WithTop ℤ)) := by
          rw [← WithTop.coe_add]; congr 1; omega
  by_cases hj : j₁ = j₂
  · subst hj
    have hpq : p < q := hne.resolve_left (fun h ↦ h rfl)
    have hpk : p < k j₁ := hno rfl
    by_cases hi2p : p < i₂.1
    · have hne_idx : (⟨j₁, i₁⟩ : TermIdx k) ≠ ⟨j₁, i₂⟩ := fun h ↦ by
        have : i₁ = i₂ := by cases h; rfl
        omega
      exact Or.inr ⟨⟨j₁, i₁⟩, ⟨j₁, i₂⟩, hne_idx, ht1_eq, ht2_eq⟩
    · exfalso
      have h1 := evalA1_le (P j₁) i₂ (Nat.le_of_not_lt hi2p)
      rw [evalA_eq_evalA1, evalA_eq_evalA1] at heq
      omega
  · exact Or.inr ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩, fun h ↦ hj (by cases h; rfl), ht1_eq, ht2_eq⟩

/-- Proposition 3.3 (i): if $S = t_j^p + t_j^q \in \mu(\mathrm{Sol}(P))$ with
$p < q$, then $p < k_j$. -/
theorem minSol_same_var_lt_order {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {j : Fin n} {p q : ℕ}
    (hS : singleSol j p ⊔ singleSol j q ∈ minSolSet P) (hpq : p < q) : p < k j := by
  by_contra hge
  have hkp : k j ≤ p := Nat.le_of_not_lt hge
  obtain ⟨⟨hsol, _⟩, hmin⟩ := mem_minNonzero_iff.mp hS
  have heq_term : ∀ idx : TermIdx k,
      tldeTerm P (singleSol j p ⊔ singleSol j q) idx = tldeTerm P (singleSol j p) idx := by
    intro ⟨l, i⟩
    simp only [tldeTerm_def, Pi.sup_apply, singleSol_apply]
    by_cases hlj : l = j
    · subst hlj
      simp only [ite_true, tropVal_union,
        tropVal_singleton_of_le (le_trans (Nat.lt_succ_iff.mp i.2) hkp),
        tropVal_singleton_of_le (le_trans (Nat.lt_succ_iff.mp i.2) (le_trans hkp hpq.le))]
      congr 1
      rw [min_eq_left]
      exact WithTop.coe_le_coe.mpr (by omega)
    · simp [hlj]
  have hsol_p : IsSol P (singleSol j p) := by
    have hsol' : IsSol P (singleSol j p ⊔ singleSol j q) := hsol
    rw [isSol_iff] at hsol' ⊢
    have hinf : tropEval P (singleSol j p ⊔ singleSol j q) = tropEval P (singleSol j p) := by
      simp only [tropEval_def]
      exact Finset.inf_congr rfl fun idx _ ↦ heq_term idx
    rcases hsol' with htop | ⟨i₁, i₂, h12, h1, h2⟩
    · exact Or.inl (hinf.symm.trans htop)
    · exact Or.inr ⟨i₁, i₂, h12,
        (heq_term i₁).symm.trans (h1.trans hinf), (heq_term i₂).symm.trans (h2.trans hinf)⟩
  have hle := hmin (singleSol j p) hsol_p (singleSol_ne_bot j p) le_sup_left
  have hq : q ∈ (singleSol j p) j := hle j (by simp [singleSol_apply])
  simp [singleSol_apply] at hq
  omega

/-- Proposition 3.3 (ii): if $S_1 = t_i^p + t_j^{q_1}$ and $S_2 = t_i^p + t_j^{q_2}$
are minimal solutions of $P$ with $p < k_i$ and $k_j \le q_1, q_2$, then $q_1 = q_2$. -/
theorem minSol_high_exp_unique {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {i j : Fin n}
    {p q₁ q₂ : ℕ} (hS₁ : singleSol i p ⊔ singleSol j q₁ ∈ minSolSet P)
    (hS₂ : singleSol i p ⊔ singleSol j q₂ ∈ minSolSet P)
    (hp : p < k i) (hq₁ : k j ≤ q₁) (hq₂ : k j ≤ q₂) : q₁ = q₂ := by
  have hnot_p : ¬ IsSol P (singleSol i p) := by
    intro hsolp
    have hle := (mem_minNonzero_iff.mp hS₁).2 _ hsolp (singleSol_ne_bot i p) le_sup_left
    have hq1_mem : q₁ ∈ (singleSol i p) j := hle j (by simp [singleSol_apply])
    by_cases hij : i = j
    · subst hij; simp [singleSol_apply] at hq1_mem; omega
    · simp [singleSol_apply, Ne.symm hij] at hq1_mem
  have hnot_q : ∀ q, k j ≤ q → singleSol i p ⊔ singleSol j q ∈ minSolSet P →
      ¬ IsSol P (singleSol j q) := by
    intro q hkq hSq hsolq
    have hle := (mem_minNonzero_iff.mp hSq).2 _ hsolq (singleSol_ne_bot j q) le_sup_right
    have hp_mem : p ∈ (singleSol j q) i := hle i (by simp [singleSol_apply])
    by_cases hij : i = j
    · subst hij; simp [singleSol_apply] at hp_mem; omega
    · simp [singleSol_apply, hij] at hp_mem
  have heq_eval : ∀ q, k j ≤ q → singleSol i p ⊔ singleSol j q ∈ minSolSet P →
      evalA P i p = evalA P j q := by
    intro q hkq hSq
    have hsol := isSol_iff.mp (mem_minNonzero_iff.mp hSq).1.1
    have hnp := hnot_p
    have hnq := hnot_q q hkq hSq
    rcases lt_trichotomy (evalA P i p) (evalA P j q) with hlt | heq | hgt
    · exfalso
      apply hnp
      rw [isSol_iff]
      have heval_eq : tropEval P (singleSol i p ⊔ singleSol j q) =
          ((evalA P i p : ℤ) : WithTop ℤ) := by
        rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol]
        exact min_eq_left (WithTop.coe_le_coe.mpr hlt.le)
      rcases hsol with htop | ⟨idx₁, idx₂, h12, h1, h2⟩
      · exact absurd (heval_eq.symm.trans htop) WithTop.coe_ne_top
      · have hfrom_p : ∀ idx, tldeTerm P (singleSol i p ⊔ singleSol j q) idx =
            ((evalA P i p : ℤ) : WithTop ℤ) →
            tldeTerm P (singleSol i p) idx = ((evalA P i p : ℤ) : WithTop ℤ) := by
          intro idx hidx
          rw [tldeTerm_sup] at hidx
          have hq_gt : ((evalA P i p : ℤ) : WithTop ℤ) < tldeTerm P (singleSol j q) idx := by
            have hle_q : ((evalA P j q : ℤ) : WithTop ℤ) ≤ tldeTerm P (singleSol j q) idx := by
              rw [coe_evalA_eq_tropEval_singleSol]
              exact Finset.inf_le (Finset.mem_univ idx)
            exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hle_q
          rcases min_cases (tldeTerm P (singleSol i p) idx) (tldeTerm P (singleSol j q) idx) with
            ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hm.symm.trans hidx
          · exact absurd (hm.symm.trans hidx) hq_gt.ne'
        refine Or.inr ⟨idx₁, idx₂, h12, ?_, ?_⟩
        · rw [← coe_evalA_eq_tropEval_singleSol]; exact hfrom_p idx₁ (h1.trans heval_eq)
        · rw [← coe_evalA_eq_tropEval_singleSol]; exact hfrom_p idx₂ (h2.trans heval_eq)
    · exact heq
    · exfalso
      apply hnq
      rw [isSol_iff]
      have heval_eq : tropEval P (singleSol i p ⊔ singleSol j q) =
          ((evalA P j q : ℤ) : WithTop ℤ) := by
        rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol]
        exact min_eq_right (WithTop.coe_le_coe.mpr hgt.le)
      rcases hsol with htop | ⟨idx₁, idx₂, h12, h1, h2⟩
      · exact absurd (heval_eq.symm.trans htop) WithTop.coe_ne_top
      · have hfrom_q : ∀ idx, tldeTerm P (singleSol i p ⊔ singleSol j q) idx =
            ((evalA P j q : ℤ) : WithTop ℤ) →
            tldeTerm P (singleSol j q) idx = ((evalA P j q : ℤ) : WithTop ℤ) := by
          intro idx hidx
          rw [tldeTerm_sup] at hidx
          have hp_gt : ((evalA P j q : ℤ) : WithTop ℤ) < tldeTerm P (singleSol i p) idx := by
            have hle_p : ((evalA P i p : ℤ) : WithTop ℤ) ≤ tldeTerm P (singleSol i p) idx := by
              rw [coe_evalA_eq_tropEval_singleSol]
              exact Finset.inf_le (Finset.mem_univ idx)
            exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hgt) hle_p
          rcases min_cases (tldeTerm P (singleSol i p) idx) (tldeTerm P (singleSol j q) idx) with
            ⟨hm, _⟩ | ⟨hm, _⟩
          · exact absurd (hm.symm.trans hidx) hp_gt.ne'
          · exact hm.symm.trans hidx
        refine Or.inr ⟨idx₁, idx₂, h12, ?_, ?_⟩
        · rw [← coe_evalA_eq_tropEval_singleSol]; exact hfrom_q idx₁ (h1.trans heval_eq)
        · rw [← coe_evalA_eq_tropEval_singleSol]; exact hfrom_q idx₂ (h2.trans heval_eq)
  have h1 := heq_eval q₁ hq₁ hS₁
  have h2 := heq_eval q₂ hq₂ hS₂
  rw [evalA_eq_add_sub_of_ge P j hq₁] at h1
  rw [evalA_eq_add_sub_of_ge P j hq₂] at h2
  omega

/-- The high-order part $\mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$ of $\mu(\mathrm{Sol}(P))$ for a
univariate TLDE `P : TLDE1 k` (Definition 3.4). -/
@[expose]
def highPart1 {k : ℕ} (P : TLDE1 k) : Set (Set ℕ) :=
  {S ∈ minSolSet1 P | ((k : ℤ) : WithTop ℤ) ≤ setOrd S}

/-- Membership in `highPart1 P`. -/
@[simp, grind =]
theorem mem_highPart1_iff {k : ℕ} {P : TLDE1 k} {S : Set ℕ} :
    S ∈ highPart1 P ↔ S ∈ minSolSet1 P ∧ ((k : ℤ) : WithTop ℤ) ≤ setOrd S := Iff.rfl

/-- The finite part $F(P) = \mu(\mathrm{Sol}(P)) \setminus \mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$
for a univariate TLDE `P : TLDE1 k`. -/
@[expose]
def finPart1 {k : ℕ} (P : TLDE1 k) : Set (Set ℕ) :=
  minSolSet1 P \ highPart1 P

/-- Membership in `finPart1 P`. -/
@[simp, grind =]
theorem mem_finPart1_iff {k : ℕ} {P : TLDE1 k} {S : Set ℕ} :
    S ∈ finPart1 P ↔ S ∈ minSolSet1 P ∧ ¬ ((k : ℤ) : WithTop ℤ) ≤ setOrd S := by
  simp [finPart1, highPart1]

/-- The high-order part $\mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$ of $\mu(\mathrm{Sol}(P))$ for a
multivariate TLDE `P : TLDE k` (Definition 3.4). -/
@[expose]
def highPart {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : Set (Fin n → Set ℕ) :=
  {S ∈ minSolSet P | ∀ j : Fin n, ((k j : ℤ) : WithTop ℤ) ≤ setOrd (S j)}

/-- Membership in `highPart P`. -/
@[simp, grind =]
theorem mem_highPart_iff {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {S : Fin n → Set ℕ} :
    S ∈ highPart P ↔ S ∈ minSolSet P ∧ ∀ j : Fin n, ((k j : ℤ) : WithTop ℤ) ≤ setOrd (S j) :=
  Iff.rfl

/-- The finite part $F(P) = \mu(\mathrm{Sol}(P)) \setminus \mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$
for a multivariate TLDE `P : TLDE k`. -/
@[expose]
def finPart {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : Set (Fin n → Set ℕ) :=
  minSolSet P \ highPart P

/-- Membership in `finPart P`. -/
@[simp, grind =]
theorem mem_finPart_iff {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {S : Fin n → Set ℕ} :
    S ∈ finPart P ↔
      S ∈ minSolSet P ∧ ∃ j : Fin n, ¬ ((k j : ℤ) : WithTop ℤ) ≤ setOrd (S j) := by
  simp [finPart, highPart]

/-- Decomposition (Eq. (5)): `minSolSet P = finPart P ∪ highPart P` (disjoint). -/
theorem minSolSet_eq_finPart_union_highPart {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) :
    minSolSet P = finPart P ∪ highPart P ∧ Disjoint (finPart P) (highPart P) := by
  have hsub : highPart P ⊆ minSolSet P := fun _ h ↦ h.1
  exact ⟨(Set.sdiff_union_of_subset hsub).symm, Set.disjoint_sdiff_left⟩

/-- Coordinate support $\mathrm{Supp}(S) = \{j \in [n] \mid S_j \ne \emptyset\}$ of a tuple
$S \in \mathcal{P}(\mathbb{Z}_{\ge 0})^n$. -/
@[expose]
def solSupport {n : ℕ} (S : Fin n → Set ℕ) : Set (Fin n) :=
  {j : Fin n | (S j).Nonempty}

/-- Membership in `solSupport S`. -/
@[simp, grind =]
theorem mem_solSupport_iff {n : ℕ} {S : Fin n → Set ℕ} {j : Fin n} :
    j ∈ solSupport S ↔ (S j).Nonempty := Iff.rfl

/-- Regularity for a univariate TLDE `P : TLDE1 k` (repaired Definition 3.12):
$P \notin \bigcup_{j=0}^k V(A_j)$ and $A_0(P) \oplus \dots \oplus A_{k-1}(P)$ does not vanish
weakly. -/
@[expose]
def IsRegular1 {k : ℕ} (P : TLDE1 k) : Prop :=
  (∀ j : Fin (k + 1), ¬ IsInHyperplaneA1 P j.1) ∧
  ¬ WeaklyVanishes (Finset.univ : Finset (Fin k))
      (fun j : Fin k ↦ ((evalA1 P j.1 : ℤ) : WithTop ℤ))

/-- Regularity for a multivariate TLDE `P : TLDE k` (Definition 3.28):
every component $P_j$ is regular and $\bigoplus_j \bigoplus_{\alpha < k_j} A_{\alpha, j}(P)$
does not vanish weakly. -/
@[expose]
def IsRegular {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : Prop :=
  (∀ j : Fin n, IsRegular1 (P j)) ∧
  ¬ WeaklyVanishes (Finset.univ : Finset (Σ j : Fin n, Fin (k j)))
      (fun x ↦ ((evalA P x.1 x.2.1 : ℤ) : WithTop ℤ))

/-- Equivalence of `IsRegular1` with pairwise distinctness of `evalA1 P j` for `j < k`. -/
theorem isRegular1_iff {k : ℕ} {P : TLDE1 k} :
    IsRegular1 P ↔
      (∀ j : Fin (k + 1), ¬ IsInHyperplaneA1 P j.1) ∧
      Function.Injective (fun j : Fin k ↦ evalA1 P j.1) := by
  simp only [IsRegular1, not_weaklyVanishes_iff_injOn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j₁ j₂ heq ↦ h2 ⟨Finset.mem_univ j₁, WithTop.coe_ne_top⟩
      ⟨Finset.mem_univ j₂, WithTop.coe_ne_top⟩ ?_⟩
    dsimp only at heq ⊢; rw [heq]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j₁ _ j₂ _ heq ↦ h2 (WithTop.coe_eq_coe.mp heq)⟩

/-- Equivalence of `IsRegular` with pairwise distinctness of `evalA P j α` over `α < k j`. -/
theorem isRegular_iff {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} :
    IsRegular P ↔
      (∀ j : Fin n, ∀ α : Fin (k j + 1), ¬ IsInHyperplaneA1 (P j) α.1) ∧
      Function.Injective (fun x : Σ j : Fin n, Fin (k j) ↦ evalA P x.1 x.2.1) := by
  simp only [IsRegular, isRegular1_iff, not_weaklyVanishes_iff_injOn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ (h1 j).1, fun x₁ x₂ heq ↦ h2 ⟨Finset.mem_univ x₁, WithTop.coe_ne_top⟩
      ⟨Finset.mem_univ x₂, WithTop.coe_ne_top⟩ ?_⟩
    dsimp only at heq ⊢; rw [heq]
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ⟨h1 j, fun α₁ α₂ heq ↦ ?_⟩, fun x₁ _ x₂ _ heq ↦ h2 (WithTop.coe_eq_coe.mp heq)⟩
    have := h2 (a₁ := ⟨j, α₁⟩) (a₂ := ⟨j, α₂⟩) heq
    cases this; rfl

/-- Regularity of a square system $\Sigma$ of $n$ TLDEs in $n$ unknowns
(Definition 4.3 (1)). -/
@[expose]
def SysIsRegular {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) : Prop :=
  ∀ l : Fin n, IsRegular (sys l)

/-- Definitional expansion of `SysIsRegular`. -/
theorem sysIsRegular_iff {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k} :
    SysIsRegular sys ↔ ∀ l : Fin n, IsRegular (sys l) := Iff.rfl

/-- Genericity of a square system $\Sigma$ of $n$ TLDEs in $n$ unknowns
(Definition 4.3 (2), Eq. (16) and the pairwise difference condition). -/
@[expose]
def SysIsGeneric {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) : Prop :=
  Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      ∑ l : Fin n, evalA (sys l) (σ l) (k (σ l))) ∧
  ∀ ⦃l₁ l₂ : Fin n⦄, l₁ ≠ l₂ →
    ∀ (j j₁ j₂ : Fin n) (α : Fin (k j₁)) (β : Fin (k j₂)),
      evalA (sys l₁) j (k j) - evalA (sys l₁) j₁ α.1 ≠
        evalA (sys l₂) j (k j) - evalA (sys l₂) j₂ β.1

/-- Definitional expansion of `SysIsGeneric`. -/
theorem sysIsGeneric_def {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k} :
    SysIsGeneric sys ↔
      Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
          ∑ l : Fin n, evalA (sys l) (σ l) (k (σ l))) ∧
      ∀ ⦃l₁ l₂ : Fin n⦄, l₁ ≠ l₂ →
        ∀ (j j₁ j₂ : Fin n) (α : Fin (k j₁)) (β : Fin (k j₂)),
          evalA (sys l₁) j (k j) - evalA (sys l₁) j₁ α.1 ≠
            evalA (sys l₂) j (k j) - evalA (sys l₂) j₂ β.1 := Iff.rfl

/-- Strong (alternating-path) genericity of a square system $\Sigma$: Eq. (16)
together with non-vanishing of all alternating-path sums of length $r \ge 1$ between distinct
equations $l_0, \dots, l_r$ via distinct high variables $j_0, \dots, j_{r-1}$ and low pairs
$(j_{\mathrm{start}}, \alpha)$, $(j_{\mathrm{end}}, \beta)$. Coincides with `SysIsGeneric`
when $n = 2$ and repairs Lemma 5.3 and Theorem 6.5
for all $n \ge 3$. -/
@[expose]
def SysIsStronglyGeneric {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) : Prop :=
  Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      ∑ l : Fin n, evalA (sys l) (σ l) (k (σ l))) ∧
  ∀ (r : ℕ), 1 ≤ r →
    ∀ (l : Fin (r + 1) → Fin n), Function.Injective l →
    ∀ (j : Fin r → Fin n), Function.Injective j →
    ∀ (j₁ j₂ : Fin n) (α : Fin (k j₁)) (β : Fin (k j₂)),
      evalA (sys (l 0)) j₁ α.1 - evalA (sys (l (Fin.last r))) j₂ β.1 +
        ∑ t : Fin r, (evalA (sys (l t.succ)) (j t) (k (j t)) -
          evalA (sys (l t.castSucc)) (j t) (k (j t))) ≠ 0

/-- Definitional expansion of `SysIsStronglyGeneric`. -/
theorem sysIsStronglyGeneric_def {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k} :
    SysIsStronglyGeneric sys ↔
      Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
          ∑ l : Fin n, evalA (sys l) (σ l) (k (σ l))) ∧
      ∀ (r : ℕ), 1 ≤ r →
        ∀ (l : Fin (r + 1) → Fin n), Function.Injective l →
        ∀ (j : Fin r → Fin n), Function.Injective j →
        ∀ (j₁ j₂ : Fin n) (α : Fin (k j₁)) (β : Fin (k j₂)),
          evalA (sys (l 0)) j₁ α.1 - evalA (sys (l (Fin.last r))) j₂ β.1 +
            ∑ t : Fin r, (evalA (sys (l t.succ)) (j t) (k (j t)) -
              evalA (sys (l t.castSucc)) (j t) (k (j t))) ≠ 0 := Iff.rfl

/-- `SysIsStronglyGeneric` implies `SysIsGeneric` (specializing to `r = 1`). -/
theorem SysIsStronglyGeneric.toSysIsGeneric {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (h : SysIsStronglyGeneric sys) : SysIsGeneric sys := by
  refine ⟨h.1, fun l₁ l₂ hne j j₁ j₂ α β heq ↦ ?_⟩
  let l : Fin 2 → Fin n := ![l₁, l₂]
  have hl : Function.Injective l := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  have hpath := h.2 1 le_rfl l hl (fun _ ↦ j) (fun a b _ ↦ Subsingleton.elim a b) j₁ j₂ α β
  have hlast : Fin.last 1 = (1 : Fin 2) := rfl
  rw [hlast] at hpath
  simp only [Fin.sum_univ_one, l, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.castSucc_zero] at hpath
  exact hpath (by omega)

/-- For $n = 2$, `SysIsStronglyGeneric` is equivalent to `SysIsGeneric`. -/
theorem sysIsStronglyGeneric_iff_sysIsGeneric_two {k : Fin 2 → ℕ} {sys : TLDESystem 2 k} :
    SysIsStronglyGeneric sys ↔ SysIsGeneric sys := by
  refine ⟨SysIsStronglyGeneric.toSysIsGeneric, fun ⟨h61, h62⟩ ↦ ⟨h61, ?_⟩⟩
  intro r hr l hl j _ j₁ j₂ α β
  have hrle : r + 1 ≤ 2 := by
    have := Fintype.card_le_of_injective l hl
    simpa using this
  have hr1 : r = 1 := by omega
  subst hr1
  have hne : l 0 ≠ l 1 := fun h ↦ by have := hl h; exact absurd this (by decide)
  have hneq := h62 hne (j 0) j₁ j₂ α β
  have hlast : Fin.last 1 = (1 : Fin 2) := rfl
  rw [hlast]
  simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero]
  omega

end LinearPolysAndRegularity

end Papers.arxiv_2503_23703

