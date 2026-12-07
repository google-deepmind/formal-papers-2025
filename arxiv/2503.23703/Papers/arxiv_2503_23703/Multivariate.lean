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

public import Papers.arxiv_2503_23703.LinearPolys
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.IndepAxioms

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Structure of Minimal Solutions of Multivariate TLDEs ($n > 1$)

Formalization of Section 3.2 (`main.tex`, lines 689–862) of
Grigoriev and Garay López, *Minimal solutions of tropical linear differential systems*
(`arXiv:2503.23703v1`), characterizing
$\mu(\mathrm{Sol}(P)) = F(P) \sqcup \mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$ for a single
multivariate TLDE $P = \bigoplus_{j=1}^n P_j(u_j)$.

## Main declarations

* `finPart_finite`, `mem_finPart_support_singleton_iff`, `mem_finPart_support_pair`:
  Theorem 3.21.
* `tupleOrd`, `highPartOrd`, `injOn_tupleOrd_highPart`, `shiftSol`, `top_notMem_highPartOrd`,
  `shiftSol_mem_highPart`, `add_mem_highPartOrd`, `highPart_support_incomparable`,
  `highPartOrd_elimination`: order map and Theorem 3.22.
* `loopSet`, `circuitSupports`, `tldeMatroid`, `circuitSupports_iff`, `tldeMatroid_isCircuit_iff`,
  `tldeMatroid_isLoop_iff`: circuit matroid $M(P)$ (Corollary 3.25).
* `highPart_eq`, `mem_finPart_cases`, `circuitVal`, `baseRep`,
  `existsUnique_shiftSol_baseRep_of_mem_highPart`, `highPart_eq_iUnion_shiftSol_baseRep`:
  Theorem 3.26 and Corollary 3.27.
* `loopSet_eq_empty_of_isRegular`, `isRegular_iff_finPart`, `tropLinearEval`,
  `tropicalDiscriminant`, `not_isRegular_iff_mem_tropicalDiscriminant`: repaired Proposition 3.29
  (adding `loopSet P = ∅`, since loop monomials lie in `highPart P` rather than `finPart P`) and
  Remark 3.30.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Support, order map, and shift action -/

section SupportOrdShift

variable {n : ℕ}

/-- Support of a single-monomial tuple `singleSol j p`. -/
@[simp, grind =]
theorem solSupport_singleSol (j : Fin n) (p : ℕ) : solSupport (singleSol j p) = {j} := by
  ext l; by_cases h : l = j <;> simp [mem_solSupport_iff, singleSol_apply, h]

/-- Support of a join `S ⊔ T` is the union of supports. -/
@[simp, grind =]
theorem solSupport_sup (S T : Fin n → Set ℕ) :
    solSupport (S ⊔ T) = solSupport S ∪ solSupport T := by
  ext l; simp [mem_solSupport_iff, Pi.sup_apply, Set.union_nonempty]

/-- Support of a two-monomial tuple `singleSol i p ⊔ singleSol j q`. -/
@[grind =]
theorem solSupport_singleSol_sup (i j : Fin n) (p q : ℕ) :
    solSupport (singleSol i p ⊔ singleSol j q) = {i, j} := by
  rw [solSupport_sup, solSupport_singleSol, solSupport_singleSol, Set.singleton_union]

/-- Componentwise order map $\mathrm{ord} : \mathcal{P}(\mathbb{Z}_{\ge 0})^n \to
(\mathrm{WithTop}\,\mathbb{Z})^n$. -/
@[expose]
noncomputable def tupleOrd (S : Fin n → Set ℕ) : Fin n → WithTop ℤ := fun j ↦ setOrd (S j)

/-- Evaluation of `tupleOrd S` at coordinate `j`. -/
@[simp, grind =]
theorem tupleOrd_apply (S : Fin n → Set ℕ) (j : Fin n) : tupleOrd S j = setOrd (S j) := rfl

/-- `tupleOrd` turns `⊔` into pointwise `min`. -/
@[simp, grind =]
theorem tupleOrd_sup (S T : Fin n → Set ℕ) :
    tupleOrd (S ⊔ T) = fun j ↦ min (tupleOrd S j) (tupleOrd T j) := by
  ext j; simp [tupleOrd]

/-- `tupleOrd` of a single-monomial tuple `singleSol j p`. -/
@[simp, grind =]
theorem tupleOrd_singleSol (j : Fin n) (p : ℕ) :
    tupleOrd (singleSol j p) = fun l ↦ if l = j then ((p : ℤ) : WithTop ℤ) else ⊤ := by
  ext l; by_cases h : l = j <;> simp [tupleOrd, singleSol_apply, h]

/-- `tupleOrd S j = ⊤` iff `j ∉ solSupport S`. -/
theorem tupleOrd_eq_top_iff {S : Fin n → Set ℕ} {j : Fin n} :
    tupleOrd S j = ⊤ ↔ j ∉ solSupport S := by
  simp [tupleOrd, mem_solSupport_iff, Set.not_nonempty_iff_eq_empty]

/-- Shift action $t^d \cdot S$ of $\mathbb{Z}_{\ge 0}$ on $\mathcal{P}(\mathbb{Z}_{\ge 0})^n$. -/
@[expose]
def shiftSol (d : ℕ) (S : Fin n → Set ℕ) : Fin n → Set ℕ := fun j ↦ (fun x ↦ x + d) '' S j

/-- Evaluation of `shiftSol d S` at coordinate `j`. -/
@[simp, grind =]
theorem shiftSol_apply (d : ℕ) (S : Fin n → Set ℕ) (j : Fin n) :
    shiftSol d S j = (fun x ↦ x + d) '' S j := rfl

/-- Shifting by `0` is the identity. -/
@[simp, grind =]
theorem shiftSol_zero (S : Fin n → Set ℕ) : shiftSol 0 S = S := by
  ext j x; simp [shiftSol]

/-- Shift of a single-monomial tuple `singleSol j p`. -/
@[simp, grind =]
theorem shiftSol_singleSol (d : ℕ) (j : Fin n) (p : ℕ) :
    shiftSol d (singleSol j p) = singleSol j (p + d) := by
  ext l x; by_cases h : l = j <;> simp [shiftSol, singleSol_apply, h]

/-- `shiftSol d` distributes over `⊔`. -/
@[simp, grind =]
theorem shiftSol_sup (d : ℕ) (S T : Fin n → Set ℕ) :
    shiftSol d (S ⊔ T) = shiftSol d S ⊔ shiftSol d T := by
  ext j x; simp [shiftSol, Set.image_union]

/-- `shiftSol d` preserves coordinate supports. -/
@[simp, grind =]
theorem solSupport_shiftSol (d : ℕ) (S : Fin n → Set ℕ) :
    solSupport (shiftSol d S) = solSupport S := by
  ext j; simp [mem_solSupport_iff, shiftSol]

/-- `tupleOrd (shiftSol d S)` shifts every coordinate by `d` in `WithTop ℤ`. -/
theorem tupleOrd_shiftSol (d : ℕ) (S : Fin n → Set ℕ) :
    tupleOrd (shiftSol d S) = fun j ↦ tupleOrd S j + ((d : ℤ) : WithTop ℤ) := by
  ext j; simp only [tupleOrd_apply, shiftSol_apply]
  by_cases hne : (S j).Nonempty
  · obtain ⟨m, hmS, hord, hmin⟩ := exists_mem_setOrd_eq hne
    rw [hord, ← WithTop.coe_add]
    refine le_antisymm (by rw [← Nat.cast_add]; exact setOrd_le_of_mem ⟨m, hmS, rfl⟩)
      (le_setOrd_iff.mpr ?_)
    rintro _ ⟨t, ht, rfl⟩; dsimp only; have := hmin t ht
    exact WithTop.coe_le_coe.mpr (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem le_singleSol_sup_cases {i j : Fin n} {p q : ℕ} {U : Fin n → Set ℕ}
    (hU : U ≤ singleSol i p ⊔ singleSol j q) (hUne : U ≠ ⊥) :
    U = singleSol i p ∨ U = singleSol j q ∨ U = singleSol i p ⊔ singleSol j q := by
  have hmem : ∀ l x, x ∈ U l → (l = i ∧ x = p) ∨ (l = j ∧ x = q) := fun l x hx ↦ by
    have hx' := hU l hx; simp only [Pi.sup_apply, Set.mem_union, singleSol_apply] at hx'
    rcases hx' with h | h <;> split_ifs at h with hl
    · exact Or.inl ⟨hl, h⟩
    · exact h.elim
    · exact Or.inr ⟨hl, h⟩
    · exact h.elim
  by_cases hp : p ∈ U i <;> by_cases hq : q ∈ U j
  · exact Or.inr (Or.inr (le_antisymm hU (sup_le (singleSol_le_iff.mpr hp)
      (singleSol_le_iff.mpr hq))))
  · refine Or.inl (le_antisymm (fun l x hx ↦ ?_) (singleSol_le_iff.mpr hp))
    rcases hmem l x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [singleSol_apply]
    · exact (hq hx).elim
  · refine Or.inr (Or.inl (le_antisymm (fun l x hx ↦ ?_) (singleSol_le_iff.mpr hq)))
    rcases hmem l x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hp hx).elim
    · simp [singleSol_apply]
  · exfalso; refine hUne (funext fun l ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
    rcases hmem l x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hp hx, hq hx]

end SupportOrdShift

/-! ### Minimal-solution characterizations and Theorem 3.21 -/

section FinitePart

variable {n : ℕ} {k : Fin n → ℕ}

private theorem isSol_singleSol_iff {P : TLDE k} {j : Fin n} {p : ℕ} :
    IsSol P (singleSol j p) ↔ IsInHyperplaneA1 (P j) p := isInHyperplaneA_iff

private theorem mem_minSolSet_iff {P : TLDE k} {S : Fin n → Set ℕ} :
    S ∈ minSolSet P ↔ (IsSol P S ∧ S ≠ ⊥) ∧ ∀ T, IsSol P T → T ≠ ⊥ → T ≤ S → S ≤ T :=
  mem_minNonzero_iff

private theorem singleSol_ord_ge {j : Fin n} {p : ℕ} (hp : k j ≤ p) (l : Fin n) :
    ((k l : ℤ) : WithTop ℤ) ≤ setOrd (singleSol j p l) := by
  by_cases h : l = j
  · subst h; simp only [singleSol_apply, ite_true, setOrd_singleton, WithTop.coe_le_coe]
    exact Int.ofNat_le.mpr hp
  · simp [singleSol_apply, h]

private theorem singleSol_sup_ord_ge {i j : Fin n} {p q : ℕ} (hp : k i ≤ p) (hq : k j ≤ q)
    (l : Fin n) : ((k l : ℤ) : WithTop ℤ) ≤ setOrd ((singleSol i p ⊔ singleSol j q) l) := by
  rw [Pi.sup_apply, setOrd_union]; exact le_min (singleSol_ord_ge hp l) (singleSol_ord_ge hq l)

/-- A single-monomial tuple `singleSol j p` belongs to `minSolSet P` iff `P j ∈ V(A_p)`. -/
theorem singleSol_mem_minSolSet_iff {P : TLDE k} {j : Fin n} {p : ℕ} :
    singleSol j p ∈ minSolSet P ↔ IsInHyperplaneA1 (P j) p := by
  rw [mem_minSolSet_iff]
  refine ⟨fun h ↦ isSol_singleSol_iff.mp h.1.1, fun h ↦
    ⟨⟨isSol_singleSol_iff.mpr h, singleSol_ne_bot j p⟩, fun U _ hUne hUle ↦ ?_⟩⟩
  rcases le_singleSol_sup_cases (i := j) (j := j) (p := p) (q := p)
      (by simpa using hUle) hUne with rfl | rfl | rfl <;> simp

private theorem isSol_left_of_evalA_lt {P : TLDE k} {i j : Fin n} {p q : ℕ}
    (hsol : IsSol P (singleSol i p ⊔ singleSol j q)) (hlt : evalA P i p < evalA P j q) :
    IsSol P (singleSol i p) := by
  have heval_eq : tropEval P (singleSol i p ⊔ singleSol j q) =
      ((evalA P i p : ℤ) : WithTop ℤ) := by
    rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol]
    exact min_eq_left (WithTop.coe_le_coe.mpr hlt.le)
  rw [isSol_iff] at hsol ⊢
  rcases hsol with htop | ⟨idx₁, idx₂, h12, h1, h2⟩
  · exact absurd (heval_eq.symm.trans htop) WithTop.coe_ne_top
  · have hfrom : ∀ idx, tldeTerm P (singleSol i p ⊔ singleSol j q) idx =
        ((evalA P i p : ℤ) : WithTop ℤ) →
        tldeTerm P (singleSol i p) idx = ((evalA P i p : ℤ) : WithTop ℤ) := fun idx hidx ↦ by
      rw [tldeTerm_sup] at hidx
      have hq_gt : ((evalA P i p : ℤ) : WithTop ℤ) < tldeTerm P (singleSol j q) idx :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt)
          (coe_evalA_eq_tropEval_singleSol P j q ▸ Finset.inf_le (Finset.mem_univ idx))
      rcases min_cases (tldeTerm P (singleSol i p) idx) (tldeTerm P (singleSol j q) idx) with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · exact hm.symm.trans hidx
      · exact absurd (hm.symm.trans hidx) hq_gt.ne'
    exact Or.inr ⟨idx₁, idx₂, h12,
      (coe_evalA_eq_tropEval_singleSol P i p).symm ▸ hfrom idx₁ (h1.trans heval_eq),
      (coe_evalA_eq_tropEval_singleSol P i p).symm ▸ hfrom idx₂ (h2.trans heval_eq)⟩

/-- Any two-monomial minimal solution with distinct monomials satisfies
`¬ IsInHyperplaneA1 (P i) p`, `¬ IsInHyperplaneA1 (P j) q`, and `evalA P i p = evalA P j q`. -/
theorem evalA_eq_of_mem_minSolSet_pair {P : TLDE k} {i j : Fin n} {p q : ℕ}
    (hne : i ≠ j ∨ p ≠ q) (hS : singleSol i p ⊔ singleSol j q ∈ minSolSet P) :
    ¬ IsInHyperplaneA1 (P i) p ∧ ¬ IsInHyperplaneA1 (P j) q ∧ evalA P i p = evalA P j q := by
  obtain ⟨⟨hsol, _⟩, hmin⟩ := mem_minSolSet_iff.mp hS
  have hnp : ¬ IsSol P (singleSol i p) := fun hsolp ↦ by
    have hq : q ∈ singleSol i p j :=
      hmin (singleSol i p) hsolp (singleSol_ne_bot i p) le_sup_left j (by simp [singleSol_apply])
    by_cases hij : i = j
    · subst hij; simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hq
      exact hne.resolve_left (fun h ↦ h rfl) hq.symm
    · simp [singleSol_apply, Ne.symm hij] at hq
  have hnq : ¬ IsSol P (singleSol j q) := fun hsolq ↦ by
    have hp : p ∈ singleSol j q i :=
      hmin (singleSol j q) hsolq (singleSol_ne_bot j q) le_sup_right i (by simp [singleSol_apply])
    by_cases hij : i = j
    · subst hij; simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hp
      exact hne.resolve_left (fun h ↦ h rfl) hp
    · simp [singleSol_apply, hij] at hp
  refine ⟨fun h ↦ hnp (isSol_singleSol_iff.mpr h), fun h ↦ hnq (isSol_singleSol_iff.mpr h), ?_⟩
  rcases lt_trichotomy (evalA P i p) (evalA P j q) with hlt | heq | hgt
  · exact absurd (isSol_left_of_evalA_lt hsol hlt) hnp
  · exact heq
  · exact absurd (isSol_left_of_evalA_lt (sup_comm (singleSol i p) (singleSol j q) ▸ hsol) hgt) hnq

/-- Exact characterization of two-variable minimal solutions when `i ≠ j`. -/
theorem mem_minSolSet_pair_iff {P : TLDE k} {i j : Fin n} {p q : ℕ} (hij : i ≠ j) :
    singleSol i p ⊔ singleSol j q ∈ minSolSet P ↔
      ¬ IsInHyperplaneA1 (P i) p ∧ ¬ IsInHyperplaneA1 (P j) q ∧ evalA P i p = evalA P j q := by
  refine ⟨evalA_eq_of_mem_minSolSet_pair (Or.inl hij), fun ⟨hi, hj, heq⟩ ↦ ?_⟩
  rw [mem_minSolSet_iff]
  refine ⟨⟨isSol_two_monomials_of_evalA_eq (Or.inl hij) heq (fun h ↦ absurd h hij), fun hbot ↦
    singleSol_ne_bot i p (le_bot_iff.mp (le_sup_left.trans hbot.le))⟩, fun U hUsol hUne hUle ↦ ?_⟩
  rcases le_singleSol_sup_cases hUle hUne with rfl | rfl | rfl
  · exact (hi (isSol_singleSol_iff.mp hUsol)).elim
  · exact (hj (isSol_singleSol_iff.mp hUsol)).elim
  · exact le_rfl

private theorem mem_minSolSet_support_singleton_iff {P : TLDE k} {S : Fin n → Set ℕ} {j : Fin n} :
    S ∈ minSolSet P ∧ solSupport S = {j} ↔
      ∃ T ∈ minSolSet1 (P j), S = fun l ↦ if l = j then T else ∅ := by
  constructor
  · rintro ⟨hS, hsupp⟩
    obtain ⟨⟨hsol, _⟩, hmin⟩ := mem_minSolSet_iff.mp hS
    have hSeq : S = fun l ↦ if l = j then S j else ∅ := by
      ext l x; by_cases hlj : l = j
      · simp [hlj]
      · simp only [hlj, ite_false, Set.mem_empty_iff_false, iff_false]
        intro hx; exact hlj (by simpa [hsupp] using (show l ∈ solSupport S from ⟨x, hx⟩))
    have hjne : S j ≠ ∅ := Set.nonempty_iff_ne_empty.mp
      (by rw [← mem_solSupport_iff, hsupp]; exact Set.mem_singleton j)
    refine ⟨S j, ⟨⟨isSol_singleVar_iff.mp (hSeq ▸ hsol), hjne⟩, fun U ⟨hUsol, hUne⟩ hUle ↦ ?_⟩,
      hSeq⟩
    let U' : Fin n → Set ℕ := fun l ↦ if l = j then U else ∅
    have hU'le : U' ≤ S := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa [U'] using hUle
      · simp [U', hlj]
    simpa [U'] using hmin U' (isSol_singleVar_iff.mpr hUsol)
      (fun hbot ↦ hUne (by simpa [U'] using congr_fun hbot j)) hU'le j
  · rintro ⟨T, ⟨⟨hTsol, hTne⟩, hTmin⟩, rfl⟩
    have hsupp : solSupport (fun l ↦ if l = j then T else ∅) = {j} := by
      ext l; by_cases hlj : l = j <;>
        simp [mem_solSupport_iff, hlj, Set.nonempty_iff_ne_empty.mpr hTne]
    refine ⟨mem_minSolSet_iff.mpr ⟨⟨isSol_singleVar_iff.mpr hTsol,
      fun hbot ↦ hTne (by simpa using congr_fun hbot j)⟩, fun U hUsol hUne hUle ↦ ?_⟩, hsupp⟩
    have hUeq : U = fun l ↦ if l = j then U j else ∅ := by
      ext l x; by_cases hlj : l = j
      · simp [hlj]
      · simp only [hlj, ite_false, Set.mem_empty_iff_false, iff_false]
        intro hx; have := hUle l hx; simp [hlj] at this
    have hUjne : U j ≠ ∅ := fun h ↦ hUne (by
      ext l x; rw [hUeq]; by_cases hlj : l = j <;> simp [hlj, h])
    have hsub : T ⊆ U j := hTmin ⟨isSol_singleVar_iff.mp (hUeq ▸ hUsol), hUjne⟩ (by
      simpa using hUle j)
    intro l; by_cases hlj : l = j
    · subst hlj; simpa using hsub
    · simp [hlj]

/-- Theorem 3.21 (finiteness): the finite part `finPart P` is finite. -/
theorem finPart_finite (P : TLDE k) : (finPart P).Finite := by
  let f₁ : (Σ i : Fin n, Fin (k i)) × (Σ j : Fin n, Fin (k j)) → Fin n → Set ℕ :=
    fun x ↦ singleSol x.1.1 x.1.2.1 ⊔ singleSol x.2.1 x.2.2.1
  let f₂ : (Σ i : Fin n, Fin (k i)) × Fin n → Fin n → Set ℕ :=
    fun x ↦ singleSol x.1.1 x.1.2.1 ⊔
      singleSol x.2 (k x.2 + (evalA P x.1.1 x.1.2.1 - evalA P x.2 (k x.2)).toNat)
  refine ((Set.finite_univ.image f₁).union (Set.finite_univ.image f₂)).subset fun S hS ↦ ?_
  obtain ⟨hSmin, l₀, hl₀⟩ := mem_finPart_iff.mp hS
  obtain ⟨i, j, p, q, hSeq⟩ := exists_two_monomials_of_mem_minSolSet hSmin
  have hlt_one : p < k i ∨ q < k j := by
    by_contra hboth; push Not at hboth
    exact hl₀ (hSeq ▸ singleSol_sup_ord_ge hboth.1 hboth.2 l₀)
  have hmem : ∀ (i' j' : Fin n) (p' q' : ℕ), S = singleSol i' p' ⊔ singleSol j' q' →
      p' < k i' → S ∈ f₁ '' Set.univ ∪ f₂ '' Set.univ := fun i' j' p' q' hEq hp' ↦ by
    by_cases hq' : q' < k j'
    · exact Or.inl ⟨(⟨i', ⟨p', hp'⟩⟩, ⟨j', ⟨q', hq'⟩⟩), Set.mem_univ _, hEq.symm⟩
    · have hkj : k j' ≤ q' := Nat.le_of_not_lt hq'
      have hne : i' ≠ j' ∨ p' ≠ q' := by
        by_cases hij : i' = j'
        · subst hij; exact Or.inr (by omega)
        · exact Or.inl hij
      have heqA := (evalA_eq_of_mem_minSolSet_pair hne (hEq ▸ hSmin)).2.2
      rw [evalA_eq_add_sub_of_ge P j' hkj] at heqA
      have hqeq : k j' + (evalA P i' p' - evalA P j' (k j')).toNat = q' := by omega
      exact Or.inr ⟨(⟨i', ⟨p', hp'⟩⟩, j'), Set.mem_univ _, by simp only [f₂, hqeq, hEq]⟩
  rcases hlt_one with hp | hq
  · exact hmem i j p q hSeq hp
  · exact hmem j i q p (hSeq.trans (sup_comm _ _)) hq

/-- Theorem 3.21 (1): a minimal solution in `finPart P` has singleton
support `{j}` iff it is the embedding of an element of `finPart1 (P j)`. -/
theorem mem_finPart_support_singleton_iff {P : TLDE k} {S : Fin n → Set ℕ} {j : Fin n} :
    S ∈ finPart P ∧ solSupport S = {j} ↔
      ∃ T ∈ finPart1 (P j), S = fun l ↦ if l = j then T else ∅ := by
  constructor
  · rintro ⟨hS, hsupp⟩
    obtain ⟨hSmin, l₀, hl₀⟩ := mem_finPart_iff.mp hS
    obtain ⟨T, hTmin, hSeq⟩ := mem_minSolSet_support_singleton_iff.mp ⟨hSmin, hsupp⟩
    refine ⟨T, mem_finPart1_iff.mpr ⟨hTmin, ?_⟩, hSeq⟩
    by_cases hlj : l₀ = j
    · subst hlj; simpa [hSeq] using hl₀
    · exact absurd (by simp [hSeq, hlj]) hl₀
  · rintro ⟨T, hT, hSeq⟩
    obtain ⟨hTmin, hTord⟩ := mem_finPart1_iff.mp hT
    obtain ⟨hSmin, hsupp⟩ := mem_minSolSet_support_singleton_iff.mpr ⟨T, hTmin, hSeq⟩
    exact ⟨mem_finPart_iff.mpr ⟨hSmin, j, by simpa [hSeq] using hTord⟩, hsupp⟩

/-- Theorem 3.21 (2): a minimal solution in `finPart P` with support
`{i, j}` (`i ≠ j`) has the form `singleSol i p ⊔ singleSol j q` with either both exponents below
order or one below order and the other uniquely determined above order. -/
theorem mem_finPart_support_pair {P : TLDE k} {S : Fin n → Set ℕ} {i j : Fin n} (hij : i ≠ j)
    (hS : S ∈ finPart P) (hsupp : solSupport S = {i, j}) :
    ∃ p q : ℕ, S = singleSol i p ⊔ singleSol j q ∧
      ((p < k i ∧ q < k j) ∨
       (p < k i ∧ k j ≤ q ∧
         ∀ q', k j ≤ q' → singleSol i p ⊔ singleSol j q' ∈ minSolSet P → q' = q) ∨
       (k i ≤ p ∧ q < k j ∧
         ∀ p', k i ≤ p' → singleSol i p' ⊔ singleSol j q ∈ minSolSet P → p' = p)) := by
  obtain ⟨hSmin, l₀, hl₀⟩ := mem_finPart_iff.mp hS
  obtain ⟨a, b, p₁, p₂, hSeq⟩ := exists_two_monomials_of_mem_minSolSet hSmin
  have hsupp_ab : ({a, b} : Set (Fin n)) = {i, j} := by
    rw [← solSupport_singleSol_sup a b p₁ p₂, ← hSeq, hsupp]
  have hpair : ∃ p q : ℕ, S = singleSol i p ⊔ singleSol j q := by
    have ha : a ∈ ({i, j} : Set (Fin n)) := hsupp_ab ▸ Set.mem_insert a {b}
    have hb : b ∈ ({i, j} : Set (Fin n)) :=
      hsupp_ab ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    have hi : i ∈ ({a, b} : Set (Fin n)) := hsupp_ab.symm ▸ Set.mem_insert i {j}
    have hj : j ∈ ({a, b} : Set (Fin n)) :=
      hsupp_ab.symm ▸ Set.mem_insert_of_mem i (Set.mem_singleton j)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hj with h | h <;> exact absurd h.symm hij
    · exact ⟨p₁, p₂, hSeq⟩
    · exact ⟨p₂, p₁, hSeq.trans (sup_comm _ _)⟩
    · rcases hi with h | h <;> exact absurd h hij
  obtain ⟨p, q, hSpq⟩ := hpair
  refine ⟨p, q, hSpq, ?_⟩
  have hnot_both : ¬ (k i ≤ p ∧ k j ≤ q) := fun ⟨hp, hq⟩ ↦
    hl₀ (hSpq ▸ singleSol_sup_ord_ge hp hq l₀)
  by_cases hp : p < k i
  · by_cases hq : q < k j
    · exact Or.inl ⟨hp, hq⟩
    · have hkj : k j ≤ q := Nat.le_of_not_lt hq
      exact Or.inr (Or.inl ⟨hp, hkj, fun q' hq' hS' ↦
        (minSol_high_exp_unique (hSpq ▸ hSmin) hS' hp hkj hq').symm⟩)
  · have hki : k i ≤ p := Nat.le_of_not_lt hp
    have hq : q < k j := Nat.lt_of_not_ge fun hkj ↦ hnot_both ⟨hki, hkj⟩
    exact Or.inr (Or.inr ⟨hki, hq, fun p' hp' hS' ↦
      (minSol_high_exp_unique (sup_comm (singleSol i p) (singleSol j q) ▸ hSpq ▸ hSmin)
        (sup_comm (singleSol i p') (singleSol j q) ▸ hS') hq hki hp').symm⟩)

end FinitePart

/-! ### Loops, order image, Theorem 3.22, and circuit matroid -/

section ValuatedAndCircuitMatroid

variable {n : ℕ} {k : Fin n → ℕ}

/-- The set of loops $L(P) = \{j \in [n] \mid P_j \in V(A_{k_j})\}$ of a multivariate TLDE `P`. -/
@[expose]
def loopSet (P : TLDE k) : Set (Fin n) := {j : Fin n | IsInHyperplaneA1 (P j) (k j)}

/-- Membership characterization of `loopSet P`. -/
@[simp, grind =]
theorem mem_loopSet_iff {P : TLDE k} {j : Fin n} :
    j ∈ loopSet P ↔ IsInHyperplaneA1 (P j) (k j) := Iff.rfl

/-- The image $\mathrm{ord}(\mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)) \subseteq
(\mathrm{WithTop}\,\mathbb{Z})^n$ under `tupleOrd`. -/
@[expose]
noncomputable def highPartOrd (P : TLDE k) : Set (Fin n → WithTop ℤ) := tupleOrd '' highPart P

/-- Membership characterization of `highPartOrd P`. -/
@[simp, grind =]
theorem mem_highPartOrd_iff {P : TLDE k} {s : Fin n → WithTop ℤ} :
    s ∈ highPartOrd P ↔ ∃ S ∈ highPart P, tupleOrd S = s := Iff.rfl

/-- Unified characterization of `highPart P`: either a high monomial on a loop variable or a
two-variable high binomial on distinct non-loop variables with equal `evalA`. -/
theorem highPart_iff_single_or_pair {P : TLDE k} {S : Fin n → Set ℕ} :
    S ∈ highPart P ↔
      (∃ j ∈ loopSet P, ∃ p : ℕ, k j ≤ p ∧ S = singleSol j p) ∨
      (∃ a b : Fin n, ∃ p q : ℕ, a ≠ b ∧ a ∉ loopSet P ∧ b ∉ loopSet P ∧
        k a ≤ p ∧ k b ≤ q ∧ evalA P a p = evalA P b q ∧ S = singleSol a p ⊔ singleSol b q) := by
  constructor
  · intro hS
    obtain ⟨hSmin, hord⟩ := mem_highPart_iff.mp hS
    obtain ⟨i, j, p, q, hSeq⟩ := exists_two_monomials_of_mem_minSolSet hSmin
    have hkp : k i ≤ p := Int.ofNat_le.mp <| WithTop.coe_le_coe.mp <|
      le_trans (hord i) (setOrd_le_of_mem (hSeq ▸ by simp [singleSol_apply]))
    have hkq : k j ≤ q := Int.ofNat_le.mp <| WithTop.coe_le_coe.mp <|
      le_trans (hord j) (setOrd_le_of_mem (hSeq ▸ by simp [singleSol_apply]))
    by_cases hij : i = j
    · subst hij
      have hpq : p = q := by
        rcases lt_trichotomy p q with hlt | heq | hgt
        · exact absurd (minSol_same_var_lt_order (hSeq ▸ hSmin) hlt) (not_lt.mpr hkp)
        · exact heq
        · exact absurd (minSol_same_var_lt_order
            (sup_comm (singleSol i p) (singleSol i q) ▸ hSeq ▸ hSmin) hgt) (not_lt.mpr hkq)
      subst hpq
      have hS1 : S = singleSol i p := by simpa using hSeq
      exact Or.inl ⟨i, (isInHyperplaneA1_iff_of_ge hkp).mp
        (singleSol_mem_minSolSet_iff.mp (hS1 ▸ hSmin)), p, hkp, hS1⟩
    · obtain ⟨hi, hj, heq⟩ := (mem_minSolSet_pair_iff hij).mp (hSeq ▸ hSmin)
      exact Or.inr ⟨i, j, p, q, hij, fun h ↦ hi ((isInHyperplaneA1_iff_of_ge hkp).mpr h),
        fun h ↦ hj ((isInHyperplaneA1_iff_of_ge hkq).mpr h), hkp, hkq, heq, hSeq⟩
  · rintro (⟨j, hj, p, hkp, rfl⟩ | ⟨a, b, p, q, hab, ha, hb, hka, hkb, heq, rfl⟩)
    · exact mem_highPart_iff.mpr ⟨singleSol_mem_minSolSet_iff.mpr
        ((isInHyperplaneA1_iff_of_ge hkp).mpr hj), singleSol_ord_ge hkp⟩
    · exact mem_highPart_iff.mpr ⟨(mem_minSolSet_pair_iff hab).mpr
        ⟨fun h ↦ ha ((isInHyperplaneA1_iff_of_ge hka).mp h),
          fun h ↦ hb ((isInHyperplaneA1_iff_of_ge hkb).mp h), heq⟩, singleSol_sup_ord_ge hka hkb⟩

/-- Every coordinate of `S ∈ highPart P` is a subsingleton, determined by `tupleOrd S`. -/
theorem mem_iff_tupleOrd_eq_of_mem_highPart {P : TLDE k} {S : Fin n → Set ℕ}
    (hS : S ∈ highPart P) (l : Fin n) (x : ℕ) :
    x ∈ S l ↔ tupleOrd S l = ((x : ℤ) : WithTop ℤ) := by
  rcases highPart_iff_single_or_pair.mp hS with
    ⟨j, _, p, _, rfl⟩ | ⟨i, j, p, q, hij, _, _, _, _, _, rfl⟩
  · by_cases h : l = j <;> simp [singleSol_apply, h, eq_comm]
  · by_cases hli : l = i
    · subst hli; simp [singleSol_apply, hij, eq_comm]
    · by_cases hlj : l = j
      · subst hlj; simp [singleSol_apply, Ne.symm hij, eq_comm]
      · simp [singleSol_apply, hli, hlj]

/-- The order map `tupleOrd` is injective on `highPart P` (`main.tex:725-729`). -/
theorem injOn_tupleOrd_highPart (P : TLDE k) : Set.InjOn tupleOrd (highPart P) :=
  fun _ hS _ hT heq ↦ by
    ext l x
    rw [mem_iff_tupleOrd_eq_of_mem_highPart hS, heq, ← mem_iff_tupleOrd_eq_of_mem_highPart hT]

/-- Theorem 3.22 (i): `(⊤, …, ⊤) ∉ highPartOrd P`. -/
theorem top_notMem_highPartOrd (P : TLDE k) :
    (fun _ : Fin n ↦ (⊤ : WithTop ℤ)) ∉ highPartOrd P := by
  rintro ⟨S, hS, htop⟩
  exact (mem_minSolSet_iff.mp (mem_highPart_iff.mp hS).1).1.2
    (funext fun j ↦ setOrd_eq_top_iff.mp (congr_fun htop j))

/-- Theorem 3.22 (ii) on `highPart P`: `highPart P` is closed under
`shiftSol d`. -/
theorem shiftSol_mem_highPart {P : TLDE k} {S : Fin n → Set ℕ} (hS : S ∈ highPart P) (d : ℕ) :
    shiftSol d S ∈ highPart P := by
  rw [highPart_iff_single_or_pair] at hS ⊢
  rcases hS with ⟨j, hj, p, hkp, rfl⟩ | ⟨a, b, p, q, hab, ha, hb, hka, hkb, heq, rfl⟩
  · exact Or.inl ⟨j, hj, p + d, by omega, shiftSol_singleSol d j p⟩
  · refine Or.inr ⟨a, b, p + d, q + d, hab, ha, hb, by omega, by omega, ?_, by simp⟩
    rw [evalA_eq_add_sub_of_ge P a (by omega), evalA_eq_add_sub_of_ge P b (by omega)]
    rw [evalA_eq_add_sub_of_ge P a hka, evalA_eq_add_sub_of_ge P b hkb] at heq; omega

/-- Theorem 3.22 (ii) on `highPartOrd P`: `highPartOrd P` is closed under
coordinatewise tropical scaling `+ (d : ℤ)` for `d : ℕ`. -/
theorem add_mem_highPartOrd {P : TLDE k} {s : Fin n → WithTop ℤ} (hs : s ∈ highPartOrd P) (d : ℕ) :
    (fun j ↦ s j + ((d : ℤ) : WithTop ℤ)) ∈ highPartOrd P := by
  obtain ⟨S, hS, rfl⟩ := hs
  exact ⟨shiftSol d S, shiftSol_mem_highPart hS d, tupleOrd_shiftSol d S⟩

/-- Theorem 3.22 (iii): distinct supports of elements of `highPart P` are
incomparable under inclusion. -/
theorem highPart_support_incomparable {P : TLDE k} {S T : Fin n → Set ℕ}
    (hS : S ∈ highPart P) (hT : T ∈ highPart P) (hne : solSupport S ≠ solSupport T) :
    ¬ solSupport S ⊆ solSupport T := by
  intro hsub
  rcases highPart_iff_single_or_pair.mp hS with
    ⟨i, hi, p, _, rfl⟩ | ⟨i, j, p, q, hij, _, _, _, _, _, rfl⟩ <;>
  rcases highPart_iff_single_or_pair.mp hT with
    ⟨a, _, r, _, rfl⟩ | ⟨a, b, r, s, _, ha, hb, _, _, _, rfl⟩
  · simp only [solSupport_singleSol, Set.singleton_subset_iff, Set.mem_singleton_iff] at hsub
    subst hsub; exact hne (by simp)
  · simp only [solSupport_singleSol, solSupport_singleSol_sup, Set.singleton_subset_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hsub
    rcases hsub with rfl | rfl; exacts [ha hi, hb hi]
  · simp only [solSupport_singleSol_sup, solSupport_singleSol] at hsub
    exact hij ((hsub (Set.mem_insert i {j})).trans
      (hsub (Set.mem_insert_of_mem i (Set.mem_singleton j))).symm)
  · apply hne; simp only [solSupport_singleSol_sup] at hsub ⊢
    rcases hsub (Set.mem_insert i {j}) with rfl | rfl <;>
    rcases hsub (Set.mem_insert_of_mem i (Set.mem_singleton j)) with rfl | rfl
    · exact absurd rfl hij
    · rfl
    · exact Set.pair_comm i j
    · exact absurd rfl hij

/-- Theorem 3.22 (iv): circuit elimination axiom for `highPartOrd P`. -/
theorem highPartOrd_elimination {P : TLDE k} {s t : Fin n → WithTop ℤ}
    (hs : s ∈ highPartOrd P) (ht : t ∈ highPartOrd P)
    {i j : Fin n} (hi_eq : s i = t i) (hi_ne : s i ≠ ⊤) (hj_lt : s j < t j) :
    ∃ u ∈ highPartOrd P, u i = ⊤ ∧ u j = s j ∧ ∀ l, min (s l) (t l) ≤ u l := by
  obtain ⟨S, hS, rfl⟩ := hs; obtain ⟨T, hT, rfl⟩ := ht
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ (hi_eq ▸ hj_lt)
  have hiS : i ∈ solSupport S := by_contra fun h ↦ hi_ne (tupleOrd_eq_top_iff.mpr h)
  have hjS : j ∈ solSupport S := by_contra fun h ↦
    not_top_lt ((tupleOrd_eq_top_iff.mpr h) ▸ hj_lt)
  have hS_pair : ∃ p q : ℕ, i ∉ loopSet P ∧ j ∉ loopSet P ∧ k i ≤ p ∧ k j ≤ q ∧
      evalA P i p = evalA P j q ∧ S = singleSol i p ⊔ singleSol j q := by
    rcases highPart_iff_single_or_pair.mp hS with
      ⟨a, _, p, _, rfl⟩ | ⟨a, b, p, q, _, ha, hb, hap, hbq, heq, rfl⟩
    · simp only [solSupport_singleSol, Set.mem_singleton_iff] at hiS hjS
      exact absurd (hiS.trans hjS.symm) hij
    · simp only [solSupport_singleSol_sup, Set.mem_insert_iff, Set.mem_singleton_iff] at hiS hjS
      rcases hiS with rfl | rfl <;> rcases hjS with rfl | rfl
      · exact absurd rfl hij
      · exact ⟨p, q, ha, hb, hap, hbq, heq, rfl⟩
      · exact ⟨q, p, hb, ha, hbq, hap, heq.symm, sup_comm _ _⟩
      · exact absurd rfl hij
  obtain ⟨p, q, hni, hnj, _, hkq, hAij, rfl⟩ := hS_pair
  have hiT : i ∈ solSupport T := by_contra fun h ↦
    hi_ne (hi_eq.trans (tupleOrd_eq_top_iff.mpr h))
  have hT_pair : ∃ l : Fin n, ∃ p' r : ℕ, i ≠ l ∧ l ∉ loopSet P ∧ k l ≤ r ∧
      evalA P i p' = evalA P l r ∧ T = singleSol i p' ⊔ singleSol l r := by
    rcases highPart_iff_single_or_pair.mp hT with
      ⟨a, ha, _, _, rfl⟩ | ⟨a, b, r, w, hab, ha, hb, har, hbw, heq, rfl⟩
    · simp only [solSupport_singleSol, Set.mem_singleton_iff] at hiT; subst hiT; exact (hni ha).elim
    · simp only [solSupport_singleSol_sup, Set.mem_insert_iff, Set.mem_singleton_iff] at hiT
      rcases hiT with rfl | rfl
      · exact ⟨b, r, w, hab, hb, hbw, heq, rfl⟩
      · exact ⟨a, w, r, hab.symm, ha, har, heq.symm, sup_comm _ _⟩
  obtain ⟨l, p', r, hil, hnl, hlr, hAil, rfl⟩ := hT_pair
  have hp_eq : p' = p := by
    have h1 : tupleOrd (singleSol i p ⊔ singleSol j q) i = ((p : ℤ) : WithTop ℤ) := by simp [hij]
    have h2 : tupleOrd (singleSol i p' ⊔ singleSol l r) i = ((p' : ℤ) : WithTop ℤ) := by simp [hil]
    rw [h1, h2, WithTop.coe_eq_coe, Nat.cast_inj] at hi_eq; exact hi_eq.symm
  rcases hp_eq with rfl
  by_cases hlj : l = j
  · rcases hlj with rfl; exfalso
    have hqr : q < r := by
      have hsj : tupleOrd (singleSol i p' ⊔ singleSol l q) l = ((q : ℤ) : WithTop ℤ) := by
        simp [hij.symm]
      have htj : tupleOrd (singleSol i p' ⊔ singleSol l r) l = ((r : ℤ) : WithTop ℤ) := by
        simp [hij.symm]
      rw [hsj, htj, WithTop.coe_lt_coe, Nat.cast_lt] at hj_lt; exact hj_lt
    have heqA : evalA P l q = evalA P l r := hAij.symm.trans hAil
    rw [evalA_eq_add_sub_of_ge P l hkq, evalA_eq_add_sub_of_ge P l hlr] at heqA; omega
  · have hjl : j ≠ l := Ne.symm hlj
    let U := singleSol j q ⊔ singleSol l r
    have hU : U ∈ highPart P := highPart_iff_single_or_pair.mpr
      (Or.inr ⟨j, l, q, r, hjl, hnj, hnl, hkq, hlr, hAij.symm.trans hAil, rfl⟩)
    refine ⟨tupleOrd U, ⟨U, hU, rfl⟩, by simp [U, hij, hil], by simp [U, hij.symm, hjl],
      fun m ↦ ?_⟩
    by_cases hmj : m = j
    · subst hmj
      rw [show tupleOrd U m = tupleOrd (singleSol i p' ⊔ singleSol m q) m by
        simp [U, hij.symm, hjl]]; exact min_le_left _ _
    · by_cases hml : m = l
      · subst hml
        rw [show tupleOrd U m = tupleOrd (singleSol i p' ⊔ singleSol m r) m by
          simp [U, hil.symm, hlj]]; exact min_le_right _ _
      · rw [show tupleOrd U m = ⊤ by simp [U, hmj, hml]]; exact le_top

/-- The family $\mathcal{C}(P) = \{\mathrm{Supp}(S) \mid
S \in \mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)\}$ of circuit supports. -/
@[expose]
def circuitSupports (P : TLDE k) : Set (Set (Fin n)) := solSupport '' highPart P

/-- Membership characterization of `circuitSupports P`. -/
@[simp, grind =]
theorem mem_circuitSupports_iff {P : TLDE k} {C : Set (Fin n)} :
    C ∈ circuitSupports P ↔ ∃ S ∈ highPart P, solSupport S = C := Iff.rfl

private theorem pairBase_mem_highPart {P : TLDE k} {a b : Fin n}
    (hab : a ≠ b) (ha : a ∉ loopSet P) (hb : b ∉ loopSet P)
    (hle : evalA P b (k b) ≤ evalA P a (k a)) :
    singleSol a (k a) ⊔ singleSol b (k b + (evalA P a (k a) - evalA P b (k b)).toNat) ∈
      highPart P := by
  refine highPart_iff_single_or_pair.mpr (Or.inr ⟨a, b, k a,
    k b + (evalA P a (k a) - evalA P b (k b)).toNat, hab, ha, hb, le_rfl, Nat.le_add_right _ _,
    ?_, rfl⟩)
  rw [evalA_eq_add_sub_of_ge P b (Nat.le_add_right _ _)]; omega

/-- Corollary 3.25 (circuit supports): $\mathcal{C}(P) =
\{\{j\} \mid j \in L(P)\} \cup \binom{[n] \setminus L(P)}{2}$. -/
theorem circuitSupports_iff {P : TLDE k} {C : Set (Fin n)} :
    C ∈ circuitSupports P ↔
      (∃ j ∈ loopSet P, C = {j}) ∨
      (∃ a b : Fin n, a ≠ b ∧ a ∉ loopSet P ∧ b ∉ loopSet P ∧ C = {a, b}) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases highPart_iff_single_or_pair.mp hS with
      ⟨j, hj, p, _, rfl⟩ | ⟨a, b, p, q, hab, ha, hb, _, _, _, rfl⟩
    · exact Or.inl ⟨j, hj, solSupport_singleSol j p⟩
    · exact Or.inr ⟨a, b, hab, ha, hb, solSupport_singleSol_sup a b p q⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨a, b, hab, ha, hb, rfl⟩)
    · exact ⟨singleSol j (k j), highPart_iff_single_or_pair.mpr (Or.inl ⟨j, hj, k j, le_rfl, rfl⟩),
        solSupport_singleSol j (k j)⟩
    · rcases le_total (evalA P b (k b)) (evalA P a (k a)) with hle | hle
      · exact ⟨_, pairBase_mem_highPart hab ha hb hle, solSupport_singleSol_sup _ _ _ _⟩
      · exact ⟨_, pairBase_mem_highPart hab.symm hb ha hle,
          (solSupport_singleSol_sup _ _ _ _).trans (Set.pair_comm b a)⟩

/-- The matroid $M(P)$ on ground set `Fin n` (Corollary 3.25): $I$ is
independent iff $I \subseteq L(P)^c$ and $|I| \le 1$. -/
@[expose]
def tldeMatroid (P : TLDE k) : Matroid (Fin n) :=
  IndepMatroid.matroid
    { E := Set.univ
      Indep := fun I ↦ I ⊆ (loopSet P)ᶜ ∧ I.Subsingleton
      indep_empty := ⟨Set.empty_subset _, Set.subsingleton_empty⟩
      indep_subset := fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.anti hIJ⟩
      indep_aug := by
        intro I B hI hImax hBmax
        have hIempty : I = ∅ := by
          rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
          · rfl
          · exact (hImax ⟨hI, fun J hJ hIJ y hyJ ↦ (hJ.2 hyJ (hIJ hx)).symm ▸ hx⟩).elim
        subst hIempty
        rcases B.eq_empty_or_nonempty with rfl | ⟨x, hxB⟩
        · exact (hImax hBmax).elim
        · exact ⟨x, ⟨hxB, Set.notMem_empty x⟩,
            ⟨Set.insert_subset (hBmax.1.1 hxB) (Set.empty_subset _), by simp⟩⟩
      indep_maximal := by
        intro X _ I hI hIX
        rcases I.eq_empty_or_nonempty with rfl | ⟨x, hxI⟩
        · rcases (X ∩ (loopSet P)ᶜ).eq_empty_or_nonempty with hempty | ⟨y, hyX, hyL⟩
          · refine ⟨∅, Set.Subset.rfl, ⟨hI, Set.empty_subset X⟩, fun J ⟨hJ, hJX⟩ _ z hzJ ↦ ?_⟩
            have hz : z ∈ X ∩ (loopSet P)ᶜ := ⟨hJX hzJ, hJ.1 hzJ⟩
            rw [hempty] at hz; exact hz.elim
          · refine ⟨{y}, Set.empty_subset _, ⟨⟨Set.singleton_subset_iff.mpr hyL,
              Set.subsingleton_singleton⟩, Set.singleton_subset_iff.mpr hyX⟩,
              fun J ⟨hJ, _⟩ hyJ z hzJ ↦ hJ.2 hzJ (hyJ rfl)⟩
        · exact ⟨I, Set.Subset.rfl, ⟨hI, hIX⟩, fun J ⟨hJ, _⟩ hIJ z hzJ ↦
            (hJ.2 hzJ (hIJ hxI)).symm ▸ hxI⟩
      subset_ground := fun _ _ ↦ Set.subset_univ _ }

/-- The ground set of `tldeMatroid P` is `Set.univ`. -/
@[simp, grind =]
theorem tldeMatroid_ground (P : TLDE k) : (tldeMatroid P).E = Set.univ := rfl

/-- Characterization of independent sets in `tldeMatroid P`. -/
@[simp, grind =]
theorem tldeMatroid_indep_iff (P : TLDE k) {I : Set (Fin n)} :
    (tldeMatroid P).Indep I ↔ I ⊆ (loopSet P)ᶜ ∧ I.Subsingleton := Iff.rfl

/-- Corollary 3.25: the circuits of `tldeMatroid P` are precisely the
elements of `circuitSupports P`. -/
theorem tldeMatroid_isCircuit_iff (P : TLDE k) {C : Set (Fin n)} :
    (tldeMatroid P).IsCircuit C ↔ C ∈ circuitSupports P := by
  have hdep_iff : ∀ D : Set (Fin n),
      (tldeMatroid P).Dep D ↔ ¬ (D ⊆ (loopSet P)ᶜ ∧ D.Subsingleton) := fun D ↦ by
    rw [Matroid.dep_iff, tldeMatroid_ground, tldeMatroid_indep_iff]; simp
  rw [circuitSupports_iff]
  constructor
  · intro hC
    by_cases hloop : ∃ j ∈ C, j ∈ loopSet P
    · obtain ⟨j, hjC, hjL⟩ := hloop
      have hdep : (tldeMatroid P).Dep {j} := (hdep_iff {j}).mpr fun h ↦ h.1 rfl hjL
      exact Or.inl ⟨j, hjL, (hC.eq_of_dep_subset hdep (Set.singleton_subset_iff.mpr hjC)).symm⟩
    · push Not at hloop
      have hnotss : ¬ C.Subsingleton := fun hss ↦
        (hdep_iff C).mp hC.dep ⟨fun j hj ↦ hloop j hj, hss⟩
      obtain ⟨a, haC, b, hbC, hab⟩ := Set.not_subsingleton_iff.mp hnotss
      have hdep : (tldeMatroid P).Dep {a, b} :=
        (hdep_iff {a, b}).mpr fun h ↦ hab (h.2 (Set.mem_insert a {b})
          (Set.mem_insert_of_mem a (Set.mem_singleton b)))
      exact Or.inr ⟨a, b, hab, hloop a haC, hloop b hbC,
        (hC.eq_of_dep_subset hdep (Set.pair_subset haC hbC)).symm⟩
  · rintro (⟨j, hjL, rfl⟩ | ⟨a, b, hab, ha, hb, rfl⟩)
    · rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨(hdep_iff {j}).mpr fun h ↦ h.1 rfl hjL, fun e he ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp he, Set.sdiff_self, tldeMatroid_indep_iff]
      exact ⟨Set.empty_subset _, Set.subsingleton_empty⟩
    · rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨(hdep_iff {a, b}).mpr fun h ↦
        hab (h.2 (Set.mem_insert a {b}) (Set.mem_insert_of_mem a (Set.mem_singleton b))),
        fun e he ↦ ?_⟩
      rw [tldeMatroid_indep_iff]
      rcases he with he | he
      · rw [he]
        have hdiff : ({a, b} : Set (Fin n)) \ {a} = {b} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, hx ▸ hab.symm⟩⟩
        rw [hdiff]; exact ⟨Set.singleton_subset_iff.mpr hb, Set.subsingleton_singleton⟩
      · rw [Set.mem_singleton_iff.mp he]
        have hdiff : ({a, b} : Set (Fin n)) \ {b} = {a} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, hx ▸ hab⟩⟩
        rw [hdiff]; exact ⟨Set.singleton_subset_iff.mpr ha, Set.subsingleton_singleton⟩

/-- Corollary 3.25 (loops): `j` is a loop of `tldeMatroid P` iff
`j ∈ loopSet P`. -/
theorem tldeMatroid_isLoop_iff (P : TLDE k) {j : Fin n} :
    (tldeMatroid P).IsLoop j ↔ j ∈ loopSet P := by
  rw [← Matroid.singleton_not_indep (by simp), tldeMatroid_indep_iff]; simp

end ValuatedAndCircuitMatroid

/-! ### Theorem 3.26 and Corollary 3.27 -/

section StructureAndValuation

variable {n : ℕ} {k : Fin n → ℕ}

/-- Theorem 3.26 (i): complete orbit decomposition of `highPart P` under the
shift action of $\mathbb{Z}_{\ge 0}$. -/
theorem highPart_eq {P : TLDE k} {S : Fin n → Set ℕ} :
    S ∈ highPart P ↔
      (∃ j ∈ loopSet P, ∃ d : ℕ, S = shiftSol d (singleSol j (k j))) ∨
      (∃ a b : Fin n, a ≠ b ∧ a ∉ loopSet P ∧ b ∉ loopSet P ∧
        evalA P b (k b) ≤ evalA P a (k a) ∧
        ∃ d : ℕ, S = shiftSol d
          (singleSol a (k a) ⊔ singleSol b (k b + (evalA P a (k a) - evalA P b (k b)).toNat))) := by
  constructor
  · intro hS
    rcases highPart_iff_single_or_pair.mp hS with
      ⟨j, hj, p, hkp, rfl⟩ | ⟨i, j, p, q, hij, hiL, hjL, hkp, hkq, heq, rfl⟩
    · exact Or.inl ⟨j, hj, p - k j, by rw [shiftSol_singleSol, Nat.add_sub_of_le hkp]⟩
    · rw [evalA_eq_add_sub_of_ge P i hkp, evalA_eq_add_sub_of_ge P j hkq] at heq
      rcases le_total (evalA P j (k j)) (evalA P i (k i)) with hle | hle
      · refine Or.inr ⟨i, j, hij, hiL, hjL, hle, p - k i, ?_⟩
        rw [shiftSol_sup, shiftSol_singleSol, shiftSol_singleSol, Nat.add_sub_of_le hkp]
        congr 2; omega
      · refine Or.inr ⟨j, i, hij.symm, hjL, hiL, hle, q - k j, ?_⟩
        rw [shiftSol_sup, shiftSol_singleSol, shiftSol_singleSol, Nat.add_sub_of_le hkq, sup_comm]
        congr 2; omega
  · rintro (⟨j, hj, d, rfl⟩ | ⟨a, b, hab, ha, hb, hle, d, rfl⟩)
    · exact shiftSol_mem_highPart
        (highPart_iff_single_or_pair.mpr (Or.inl ⟨j, hj, k j, le_rfl, rfl⟩)) d
    · exact shiftSol_mem_highPart (pairBase_mem_highPart hab ha hb hle) d

/-- Theorem 3.26 (ii): complete classification of `finPart P`. -/
theorem mem_finPart_cases {P : TLDE k} {S : Fin n → Set ℕ} (hS : S ∈ finPart P) :
    (∃ j : Fin n, ∃ T ∈ finPart1 (P j), S = fun l ↦ if l = j then T else ∅) ∨
    (∃ i j : Fin n, ∃ p q : ℕ, i ≠ j ∧ S = singleSol i p ⊔ singleSol j q ∧
      ((p < k i ∧ q < k j) ∨
       (p < k i ∧ k j ≤ q ∧ j ∉ loopSet P ∧
         ∀ q', k j ≤ q' → singleSol i p ⊔ singleSol j q' ∈ minSolSet P → q' = q) ∨
       (k i ≤ p ∧ q < k j ∧ i ∉ loopSet P ∧
         ∀ p', k i ≤ p' → singleSol i p' ⊔ singleSol j q ∈ minSolSet P → p' = p))) := by
  obtain ⟨i, j, p₀, q₀, hSeq⟩ := exists_two_monomials_of_mem_minSolSet (mem_finPart_iff.mp hS).1
  by_cases hij : i = j
  · subst hij
    obtain ⟨T, hT, hST⟩ := mem_finPart_support_singleton_iff.mp
      ⟨hS, by rw [hSeq, solSupport_singleSol_sup, Set.pair_eq_singleton]⟩
    exact Or.inl ⟨i, T, hT, hST⟩
  · obtain ⟨p, q, hSpq, hcases⟩ :=
      mem_finPart_support_pair hij hS (by rw [hSeq, solSupport_singleSol_sup])
    obtain ⟨hi, hj, _⟩ := (mem_minSolSet_pair_iff hij).mp (hSpq ▸ (mem_finPart_iff.mp hS).1)
    refine Or.inr ⟨i, j, p, q, hij, hSpq, ?_⟩
    rcases hcases with ⟨hp, hq⟩ | ⟨hp, hkq, huniq⟩ | ⟨hkp, hq, huniq⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inl ⟨hp, hkq, fun h ↦ hj ((isInHyperplaneA1_iff_of_ge hkq).mpr h), huniq⟩)
    · exact Or.inr (Or.inr ⟨hkp, hq, fun h ↦ hi ((isInHyperplaneA1_iff_of_ge hkp).mpr h), huniq⟩)

private theorem finset_max'_pair (u v : ℤ) : ({u, v} : Finset ℤ).max' (by simp) = max u v :=
  le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_max_left _ _
    · exact (Finset.mem_singleton.mp hz) ▸ le_max_right _ _)
    (max_le (Finset.le_max' _ u (by simp)) (Finset.le_max' _ v (by simp)))

private theorem finset_min'_pair (u v : ℤ) : ({u, v} : Finset ℤ).min' (by simp) = min u v :=
  le_antisymm (le_min (Finset.min'_le _ u (by simp)) (Finset.min'_le _ v (by simp)))
    (Finset.le_min' _ _ _ fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_left _ _
      · exact (Finset.mem_singleton.mp hz) ▸ min_le_right _ _)

/-- Circuit valuation $\nu : \mathcal{C}(P) \to \mathbb{Z}_{\ge 0}$ (Corollary 3.27):
`k j` on a loop `{j}`, `|A_{k_a,a}(P) - A_{k_b,b}(P)|` on a pair `{a, b}`, and `0` outside
`circuitSupports P`. -/
@[expose]
noncomputable def circuitVal (P : TLDE k) (C : Set (Fin n)) : ℕ :=
  let _ := Classical.dec (C ∈ circuitSupports P)
  if hC : C ∈ circuitSupports P then
    let Sfin := (Set.toFinite C).toFinset
    have hne : Sfin.Nonempty := by
      rcases circuitSupports_iff.mp hC with ⟨j, _, rfl⟩ | ⟨a, _, _, _, _, rfl⟩
      · exact ⟨j, (Set.Finite.mem_toFinset _).mpr rfl⟩
      · exact ⟨a, (Set.Finite.mem_toFinset _).mpr (Or.inl rfl)⟩
    if Sfin.card = 1 then k (Sfin.min' hne)
    else ((Sfin.image (fun j ↦ evalA P j (k j))).max' (hne.image _) -
      (Sfin.image (fun j ↦ evalA P j (k j))).min' (hne.image _)).natAbs
  else 0

/-- `circuitVal P C = 0` outside `circuitSupports P`. -/
theorem circuitVal_of_notMem (P : TLDE k) {C : Set (Fin n)} (hC : C ∉ circuitSupports P) :
    circuitVal P C = 0 := by
  classical simp [circuitVal, hC]

/-- `circuitVal P {j} = k j` for a loop `j ∈ loopSet P`. -/
@[simp]
theorem circuitVal_singleton (P : TLDE k) {j : Fin n} (hj : j ∈ loopSet P) :
    circuitVal P {j} = k j := by
  classical
  have hmem : ({j} : Set (Fin n)) ∈ circuitSupports P :=
    circuitSupports_iff.mpr (Or.inl ⟨j, hj, rfl⟩)
  have hfin : (Set.toFinite ({j} : Set (Fin n))).toFinset = {j} := by ext x; simp
  simp only [circuitVal, hmem, ↓reduceDIte, hfin, Finset.card_singleton, ↓reduceIte,
    Finset.min'_singleton]

/-- `circuitVal P {a, b} = |evalA P a (k a) - evalA P b (k b)|` for distinct non-loops `a, b`. -/
theorem circuitVal_pair (P : TLDE k) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∉ loopSet P) (hb : b ∉ loopSet P) :
    circuitVal P {a, b} = (evalA P a (k a) - evalA P b (k b)).natAbs := by
  classical
  have hmem : ({a, b} : Set (Fin n)) ∈ circuitSupports P :=
    circuitSupports_iff.mpr (Or.inr ⟨a, b, hab, ha, hb, rfl⟩)
  have hfin : (Set.toFinite ({a, b} : Set (Fin n))).toFinset = {a, b} := by ext x; simp
  have hcard : ({a, b} : Finset (Fin n)).card ≠ 1 := by rw [Finset.card_pair hab]; decide
  have himg : ({a, b} : Finset (Fin n)).image (fun j ↦ evalA P j (k j)) =
      {evalA P a (k a), evalA P b (k b)} := by ext z; simp
  simp only [circuitVal, hmem, ↓reduceDIte, hfin, hcard, ↓reduceIte, himg,
    finset_max'_pair, finset_min'_pair]
  rcases le_total (evalA P a (k a)) (evalA P b (k b)) with h | h
  · rw [max_eq_right h, min_eq_left h]; omega
  · rw [max_eq_left h, min_eq_right h]

/-- Canonical base representative in `highPart P` for each circuit support
`C ∈ circuitSupports P` (Corollary 3.27), and `⊥` otherwise. -/
@[expose]
noncomputable def baseRep (P : TLDE k) (C : Set (Fin n)) : Fin n → Set ℕ :=
  let _ := Classical.dec (C ∈ circuitSupports P)
  let _ := Classical.decPred (· ∈ C)
  if hC : C ∈ circuitSupports P then
    let Sfin := (Set.toFinite C).toFinset
    have hne : Sfin.Nonempty := by
      rcases circuitSupports_iff.mp hC with ⟨j, _, rfl⟩ | ⟨a, _, _, _, _, rfl⟩
      · exact ⟨j, (Set.Finite.mem_toFinset _).mpr rfl⟩
      · exact ⟨a, (Set.Finite.mem_toFinset _).mpr (Or.inl rfl)⟩
    let M : ℤ := (Sfin.image (fun j ↦ evalA P j (k j))).max' (hne.image _)
    fun l ↦ if l ∈ C then {k l + (M - evalA P l (k l)).toNat} else ∅
  else ⊥

/-- `baseRep P C = ⊥` outside `circuitSupports P`. -/
theorem baseRep_of_notMem (P : TLDE k) {C : Set (Fin n)} (hC : C ∉ circuitSupports P) :
    baseRep P C = ⊥ := by
  classical simp [baseRep, hC]

/-- `baseRep P {j} = singleSol j (k j)` for a loop `j ∈ loopSet P`. -/
@[simp]
theorem baseRep_singleton (P : TLDE k) {j : Fin n} (hj : j ∈ loopSet P) :
    baseRep P {j} = singleSol j (k j) := by
  classical
  have hmem : ({j} : Set (Fin n)) ∈ circuitSupports P :=
    circuitSupports_iff.mpr (Or.inl ⟨j, hj, rfl⟩)
  have hfin : (Set.toFinite ({j} : Set (Fin n))).toFinset = {j} := by ext x; simp
  ext l x
  simp only [baseRep, hmem, ↓reduceDIte, hfin, Finset.image_singleton, Finset.max'_singleton,
    singleSol_apply, Set.mem_singleton_iff]
  by_cases hlj : l = j <;> simp [hlj]

/-- On a two-element circuit `{a, b}` with `evalA P b (k b) ≤ evalA P a (k a)`, `baseRep P {a, b}`
is determined by `circuitVal P {a, b}`. -/
theorem baseRep_pair (P : TLDE k) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∉ loopSet P) (hb : b ∉ loopSet P) (hle : evalA P b (k b) ≤ evalA P a (k a)) :
    baseRep P {a, b} = singleSol a (k a) ⊔ singleSol b (k b + circuitVal P {a, b}) := by
  classical
  have hmem : ({a, b} : Set (Fin n)) ∈ circuitSupports P :=
    circuitSupports_iff.mpr (Or.inr ⟨a, b, hab, ha, hb, rfl⟩)
  have hfin : (Set.toFinite ({a, b} : Set (Fin n))).toFinset = {a, b} := by ext x; simp
  have himg : ({a, b} : Finset (Fin n)).image (fun j ↦ evalA P j (k j)) =
      {evalA P a (k a), evalA P b (k b)} := by ext z; simp
  rw [circuitVal_pair P hab ha hb]
  have hnat : (evalA1 (P a) (k a) - evalA1 (P b) (k b)).toNat =
      (evalA1 (P a) (k a) - evalA1 (P b) (k b)).natAbs := by
    rw [← evalA_eq_evalA1, ← evalA_eq_evalA1]; omega
  ext l x
  simp only [baseRep, hmem, ↓reduceDIte, hfin, himg, finset_max'_pair, max_eq_left hle,
    Pi.sup_apply, Set.mem_union, singleSol_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hla : l = a
  · subst hla; simp [hab]
  · by_cases hlb : l = b
    · subst hlb; simp [Ne.symm hab, hnat]
    · simp [hla, hlb]

/-- Every circuit support `C ∈ circuitSupports P` has `baseRep P C ∈ highPart P` with support
`C`. -/
theorem baseRep_mem_highPart (P : TLDE k) {C : Set (Fin n)} (hC : C ∈ circuitSupports P) :
    baseRep P C ∈ highPart P ∧ solSupport (baseRep P C) = C := by
  rcases circuitSupports_iff.mp hC with ⟨j, hj, rfl⟩ | ⟨a, b, hab, ha, hb, rfl⟩
  · rw [baseRep_singleton P hj]
    exact ⟨highPart_iff_single_or_pair.mpr (Or.inl ⟨j, hj, k j, le_rfl, rfl⟩),
      solSupport_singleSol j (k j)⟩
  · rcases le_total (evalA P b (k b)) (evalA P a (k a)) with hle | hle
    · rw [baseRep_pair P hab ha hb hle, circuitVal_pair P hab ha hb,
        show (evalA P a (k a) - evalA P b (k b)).natAbs =
          (evalA P a (k a) - evalA P b (k b)).toNat by omega]
      exact ⟨pairBase_mem_highPart hab ha hb hle, solSupport_singleSol_sup _ _ _ _⟩
    · rw [Set.pair_comm a b, baseRep_pair P hab.symm hb ha hle, circuitVal_pair P hab.symm hb ha,
        show (evalA P b (k b) - evalA P a (k a)).natAbs =
          (evalA P b (k b) - evalA P a (k a)).toNat by omega]
      exact ⟨pairBase_mem_highPart hab.symm hb ha hle, solSupport_singleSol_sup _ _ _ _⟩

/-- Corollary 3.27: every `S ∈ highPart P` is uniquely a shift
`shiftSol d (baseRep P (solSupport S))` of the base representative of its circuit support. -/
theorem existsUnique_shiftSol_baseRep_of_mem_highPart {P : TLDE k} {S : Fin n → Set ℕ}
    (hS : S ∈ highPart P) : ∃! d : ℕ, S = shiftSol d (baseRep P (solSupport S)) := by
  have hex : ∃ d : ℕ, S = shiftSol d (baseRep P (solSupport S)) := by
    rcases highPart_eq.mp hS with ⟨j, hj, d, rfl⟩ | ⟨a, b, hab, ha, hb, hle, d, rfl⟩
    · exact ⟨d, by simp [baseRep_singleton P hj]⟩
    · refine ⟨d, ?_⟩
      rw [solSupport_shiftSol, solSupport_singleSol_sup, baseRep_pair P hab ha hb hle,
        circuitVal_pair P hab ha hb, show (evalA P a (k a) - evalA P b (k b)).natAbs =
          (evalA P a (k a) - evalA P b (k b)).toNat by omega]
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, hd, fun d' hd' ↦ ?_⟩
  have hne : baseRep P (solSupport S) ≠ ⊥ :=
    (mem_minSolSet_iff.mp (mem_highPart_iff.mp (baseRep_mem_highPart P ⟨S, hS, rfl⟩).1).1).1.2
  have hex_coord : ∃ j, (baseRep P (solSupport S) j).Nonempty := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hjne⟩ := hex_coord
  obtain ⟨m, _, hm, _⟩ := exists_mem_setOrd_eq hjne
  have heq : tupleOrd (shiftSol d' (baseRep P (solSupport S))) j =
      tupleOrd (shiftSol d (baseRep P (solSupport S))) j :=
    congr_arg (fun X ↦ tupleOrd X j) (hd'.symm.trans hd)
  rw [tupleOrd_shiftSol, tupleOrd_shiftSol] at heq; dsimp only at heq
  rw [tupleOrd_apply, hm, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at heq; omega

/-- Corollary 3.27 (recovery): `highPart P` is the union of the
$\mathbb{Z}_{\ge 0}$-orbits of `baseRep P C` over `C ∈ circuitSupports P`. -/
theorem highPart_eq_iUnion_shiftSol_baseRep (P : TLDE k) :
    highPart P = ⋃ C ∈ circuitSupports P, Set.range (fun d : ℕ ↦ shiftSol d (baseRep P C)) := by
  ext S; simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨fun hS ↦ ?_, fun ⟨C, hC, d, hEq⟩ ↦ hEq ▸ shiftSol_mem_highPart
    (baseRep_mem_highPart P hC).1 d⟩
  obtain ⟨d, hd, _⟩ := existsUnique_shiftSol_baseRep_of_mem_highPart hS
  exact ⟨solSupport S, ⟨S, hS, rfl⟩, d, hd.symm⟩

end StructureAndValuation

/-! ### Repaired Proposition 3.29 and Remark 3.30 -/

section RegularityAndDiscriminant

variable {n : ℕ} {k : Fin n → ℕ}

/-- If `P` is regular, then `P` has no loops (`loopSet P = ∅`). -/
theorem loopSet_eq_empty_of_isRegular {P : TLDE k} (hP : IsRegular P) : loopSet P = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    (isRegular_iff.mp hP).1 j ⟨k j, Nat.lt_succ_self (k j)⟩ hj

/-- Repaired Proposition 3.29: `P` is regular iff `loopSet P = ∅` and every
element of `finPart P` has the form `singleSol i p ⊔ singleSol j q` with `p < k i` and
`k j ≤ q`. -/
theorem isRegular_iff_finPart {P : TLDE k} :
    IsRegular P ↔
      loopSet P = ∅ ∧
      ∀ S ∈ finPart P, ∃ i j : Fin n, ∃ p q : ℕ,
        S = singleSol i p ⊔ singleSol j q ∧ p < k i ∧ k j ≤ q := by
  constructor
  · intro hP
    obtain ⟨hH, hinj⟩ := isRegular_iff.mp hP
    refine ⟨loopSet_eq_empty_of_isRegular hP, fun S hS ↦ ?_⟩
    obtain ⟨hSmin, l₀, hl₀⟩ := mem_finPart_iff.mp hS
    obtain ⟨i, j, p, q, hSeq⟩ := exists_two_monomials_of_mem_minSolSet hSmin
    have hlt_one : p < k i ∨ q < k j := by
      by_contra hboth; push Not at hboth
      exact hl₀ (hSeq ▸ singleSol_sup_ord_ge hboth.1 hboth.2 l₀)
    have hstep : ∀ (i' j' : Fin n) (p' q' : ℕ), S = singleSol i' p' ⊔ singleSol j' q' →
        p' < k i' → k j' ≤ q' := fun i' j' p' q' hEq hp' ↦ by
      by_contra hq'; have hqlt : q' < k j' := Nat.lt_of_not_ge hq'
      by_cases hsame : i' = j' ∧ p' = q'
      · rcases hsame with ⟨rfl, rfl⟩
        exact hH i' ⟨p', Nat.lt_succ_of_lt hp'⟩
          (singleSol_mem_minSolSet_iff.mp (by simpa [hEq] using hSmin))
      · have heqA := (evalA_eq_of_mem_minSolSet_pair (by tauto) (hEq ▸ hSmin)).2.2
        have hinj_eq := hinj (a₁ := ⟨i', ⟨p', hp'⟩⟩) (a₂ := ⟨j', ⟨q', hqlt⟩⟩) heqA
        cases hinj_eq; exact hsame ⟨rfl, rfl⟩
    rcases hlt_one with hp | hq
    · exact ⟨i, j, p, q, hSeq, hp, hstep i j p q hSeq hp⟩
    · exact ⟨j, i, q, p, hSeq.trans (sup_comm _ _), hq,
        hstep j i q p (hSeq.trans (sup_comm _ _)) hq⟩
  · rintro ⟨hL, hF⟩
    rw [isRegular_iff]
    have hH : ∀ j : Fin n, ∀ α : Fin (k j + 1), ¬ IsInHyperplaneA1 (P j) α.1 := fun j α hα ↦ by
      by_cases heq : α.1 = k j
      · rw [heq] at hα; exact (Set.eq_empty_iff_forall_notMem.mp hL j) hα
      · have hlt : α.1 < k j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp α.2) heq
        have hmem : singleSol j α.1 ∈ finPart P :=
          mem_finPart_iff.mpr ⟨singleSol_mem_minSolSet_iff.mpr hα, j, by
            simp [singleSol_apply]; omega⟩
        obtain ⟨_, j', _, q', hEq, _, hkq'⟩ := hF _ hmem
        have hq'mem : q' ∈ singleSol j α.1 j' := hEq ▸ by simp [singleSol_apply]
        by_cases hjj' : j' = j
        · subst hjj'; simp only [singleSol_apply, ite_true, Set.mem_singleton_iff] at hq'mem; omega
        · simp [singleSol_apply, hjj'] at hq'mem
    refine ⟨hH, fun ⟨i, ⟨p, hp⟩⟩ ⟨j, ⟨q, hq⟩⟩ heq ↦ by_contra fun hne ↦ ?_⟩
    have hTmin : singleSol i p ⊔ singleSol j q ∈ minSolSet P := by
      by_cases hij : i = j
      · subst hij
        have hsolT : IsSol P (singleSol i p ⊔ singleSol i q) := by
          rcases lt_or_gt_of_ne (show p ≠ q from fun h ↦ hne (by subst h; rfl)) with hlt | hgt
          · exact isSol_two_monomials_of_evalA_eq (Or.inr hlt) heq (fun _ ↦ hp)
          · rw [sup_comm]; exact isSol_two_monomials_of_evalA_eq (Or.inr hgt) heq.symm (fun _ ↦ hq)
        rw [mem_minSolSet_iff]
        refine ⟨⟨hsolT, fun hbot ↦
          singleSol_ne_bot i p (le_bot_iff.mp (le_sup_left.trans hbot.le))⟩,
          fun U hUsol hUne hUle ↦ ?_⟩
        rcases le_singleSol_sup_cases hUle hUne with rfl | rfl | rfl
        · exact (hH i ⟨p, Nat.lt_succ_of_lt hp⟩ (isSol_singleSol_iff.mp hUsol)).elim
        · exact (hH i ⟨q, Nat.lt_succ_of_lt hq⟩ (isSol_singleSol_iff.mp hUsol)).elim
        · exact le_rfl
      · exact (mem_minSolSet_pair_iff hij).mpr
          ⟨hH i ⟨p, Nat.lt_succ_of_lt hp⟩, hH j ⟨q, Nat.lt_succ_of_lt hq⟩, heq⟩
    have hTfin : singleSol i p ⊔ singleSol j q ∈ finPart P :=
      mem_finPart_iff.mpr ⟨hTmin, i, fun hle ↦ by
        have : k i ≤ p := Int.ofNat_le.mp <| WithTop.coe_le_coe.mp <|
          le_trans hle (setOrd_le_of_mem (by simp [singleSol_apply]))
        omega⟩
    obtain ⟨_, j', _, q', hEq, _, hkq'⟩ := hF _ hTfin
    have hq'mem : q' ∈ (singleSol i p ⊔ singleSol j q) j' := hEq ▸ by simp [singleSol_apply]
    simp only [Pi.sup_apply, Set.mem_union, singleSol_apply] at hq'mem
    rcases hq'mem with hi' | hj'
    · by_cases hji : j' = i
      · subst hji; simp only [ite_true, Set.mem_singleton_iff] at hi'; omega
      · simp [hji] at hi'
    · by_cases hjj : j' = j
      · subst hjj; simp only [ite_true, Set.mem_singleton_iff] at hj'; omega
      · simp [hjj] at hj'

/-- Evaluation of the tropical linear polynomial $A_{\alpha, j}$ on an extended tropical point
$a \in \prod_{j=1}^n (\mathrm{WithTop}\,\mathbb{Z})^{k_j + 1}$. -/
@[expose]
def tropLinearEval (a : (j : Fin n) → Fin (k j + 1) → WithTop ℤ) (j : Fin n) (α : ℕ) :
    WithTop ℤ :=
  (Finset.univ.filter (fun i : Fin (k j + 1) ↦ i.1 ≤ α)).inf
    (fun i ↦ a j i + (((α : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ))

/-- Definitional expansion of `tropLinearEval`. -/
theorem tropLinearEval_def (a : (j : Fin n) → Fin (k j + 1) → WithTop ℤ) (j : Fin n) (α : ℕ) :
    tropLinearEval a j α =
      (Finset.univ.filter (fun i : Fin (k j + 1) ↦ i.1 ≤ α)).inf
        (fun i ↦ a j i + (((α : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ)) := rfl

/-- On an integer TLDE `P : TLDE k`, `tropLinearEval` recovers `evalA P j α`. -/
@[simp]
theorem tropLinearEval_coe (P : TLDE k) (j : Fin n) (α : ℕ) :
    tropLinearEval (fun l i ↦ (P l i : WithTop ℤ)) j α = ((evalA P j α : ℤ) : WithTop ℤ) := by
  rw [tropLinearEval_def]
  apply le_antisymm
  · obtain ⟨i, hi, heq⟩ := exists_evalA1_eq (P j) α
    refine le_trans (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) ?_
    rw [← WithTop.coe_add, evalA_eq_evalA1, heq, WithTop.coe_le_coe]; omega
  · refine Finset.le_inf fun i hi ↦ ?_
    rw [← WithTop.coe_add, evalA_eq_evalA1, WithTop.coe_le_coe]
    have := evalA1_le (P j) i (Finset.mem_filter.mp hi).2; omega

/-- The tropical discriminant $\Delta(\mathbf{k}) \subset
\prod_{j=1}^n (\mathrm{WithTop}\,\mathbb{Z})^{k_j + 1}$ (Remark 3.30):
union of the tropical linear hypersurfaces $V(A_{\alpha, j})$ and pairwise coincidence
hypersurfaces $V(A_{\alpha_1, j_1} \oplus A_{\alpha_2, j_2})$ ($\alpha_r < k_{j_r}$). -/
@[expose]
def tropicalDiscriminant (k : Fin n → ℕ) :
    Set ((j : Fin n) → Fin (k j + 1) → WithTop ℤ) :=
  {a | (∃ (j : Fin n) (α : Fin (k j + 1)),
          TropVanishes (Finset.univ.filter (fun i : Fin (k j + 1) ↦ i.1 ≤ α.1))
            (fun i ↦ a j i + (((α.1 : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ))) ∨
       (∃ x₁ x₂ : (Σ j : Fin n, Fin (k j)), x₁ ≠ x₂ ∧
          TropVanishes ({x₁, x₂} : Finset (Σ j : Fin n, Fin (k j)))
            (fun x ↦ tropLinearEval a x.1 x.2.1))}

/-- Membership characterization of `tropicalDiscriminant k`. -/
theorem mem_tropicalDiscriminant_iff {a : (j : Fin n) → Fin (k j + 1) → WithTop ℤ} :
    a ∈ tropicalDiscriminant k ↔
      (∃ (j : Fin n) (α : Fin (k j + 1)),
          TropVanishes (Finset.univ.filter (fun i : Fin (k j + 1) ↦ i.1 ≤ α.1))
            (fun i ↦ a j i + (((α.1 : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ))) ∨
      (∃ x₁ x₂ : (Σ j : Fin n, Fin (k j)), x₁ ≠ x₂ ∧
          TropVanishes ({x₁, x₂} : Finset (Σ j : Fin n, Fin (k j)))
            (fun x ↦ tropLinearEval a x.1 x.2.1)) := Iff.rfl

/-- Remark 3.30: the intersection of `tropicalDiscriminant k` with
`TLDE k` consists precisely of the non-regular TLDEs. -/
theorem not_isRegular_iff_mem_tropicalDiscriminant (P : TLDE k) :
    ¬ IsRegular P ↔ (fun j i ↦ (P j i : WithTop ℤ)) ∈ tropicalDiscriminant k := by
  rw [isRegular_iff, not_and_or, mem_tropicalDiscriminant_iff]
  apply or_congr
  · push Not
    have hinf : ∀ (j : Fin n) (α : Fin (k j + 1)),
        (Finset.univ.filter (fun i : Fin (k j + 1) ↦ i.1 ≤ α.1)).inf
          (fun i ↦ (P j i : WithTop ℤ) + (((α.1 : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ)) =
          ((evalA1 (P j) α.1 : ℤ) : WithTop ℤ) := fun j α ↦ by
      simpa [tropLinearEval_def, evalA_eq_evalA1] using tropLinearEval_coe P j α.1
    refine ⟨fun ⟨j, α, hα⟩ ↦ ?_, fun ⟨j, α, hv⟩ ↦ ?_⟩
    · obtain ⟨i₁, i₂, h12, hi₁, hi₂, h1, h2⟩ := isInHyperplaneA1_iff.mp hα
      refine ⟨j, α, ?_⟩; rw [tropVanishes_def, hinf j α]
      exact Or.inr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩,
        i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩, h12,
        by rw [← WithTop.coe_add, WithTop.coe_eq_coe]; omega,
        by rw [← WithTop.coe_add, WithTop.coe_eq_coe]; omega⟩
    · rw [tropVanishes_def, hinf j α] at hv
      rcases hv with htop | ⟨i₁, hi₁, i₂, hi₂, h12, h1, h2⟩
      · exact absurd htop WithTop.coe_ne_top
      · rw [← WithTop.coe_add, WithTop.coe_eq_coe] at h1 h2
        exact ⟨j, α, isInHyperplaneA1_iff.mpr ⟨i₁, i₂, h12,
          (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2, by omega, by omega⟩⟩
  · constructor
    · intro hnot
      have hex : ∃ x₁ x₂ : (Σ j : Fin n, Fin (k j)),
          x₁ ≠ x₂ ∧ evalA P x₁.1 x₁.2.1 = evalA P x₂.1 x₂.2.1 := by
        by_contra hall; push Not at hall
        exact hnot fun x₁ x₂ heq ↦ by_contra fun hne ↦ hall x₁ x₂ hne heq
      obtain ⟨x₁, x₂, h12, heq⟩ := hex
      refine ⟨x₁, x₂, h12, ?_⟩; rw [tropVanishes_def]
      have hinf : ({x₁, x₂} : Finset (Σ j : Fin n, Fin (k j))).inf
          (fun x ↦ tropLinearEval (fun j i ↦ (P j i : WithTop ℤ)) x.1 x.2.1) =
          ((evalA P x₁.1 x₁.2.1 : ℤ) : WithTop ℤ) := by
        simp only [Finset.inf_insert, Finset.inf_singleton, tropLinearEval_coe, heq, min_self]
      exact Or.inr ⟨x₁, by simp, x₂, by simp, h12, by rw [hinf, tropLinearEval_coe],
        by rw [hinf, tropLinearEval_coe, heq]⟩
    · rintro ⟨x₁, x₂, _, hv⟩ hinj
      rw [tropVanishes_def] at hv
      have hinf : ({x₁, x₂} : Finset (Σ j : Fin n, Fin (k j))).inf
          (fun x ↦ tropLinearEval (fun j i ↦ (P j i : WithTop ℤ)) x.1 x.2.1) =
          min ((evalA P x₁.1 x₁.2.1 : ℤ) : WithTop ℤ)
              ((evalA P x₂.1 x₂.2.1 : ℤ) : WithTop ℤ) := by
        simp only [Finset.inf_insert, Finset.inf_singleton, tropLinearEval_coe]
      rw [hinf] at hv
      rcases hv with htop | ⟨y₁, _, y₂, _, hyne, h1, h2⟩
      · rw [← WithTop.coe_min] at htop; exact WithTop.coe_ne_top htop
      · rw [tropLinearEval_coe] at h1 h2
        exact hyne (hinj (WithTop.coe_eq_coe.mp (h1.trans h2.symm)))

end RegularityAndDiscriminant

end Papers.arxiv_2503_23703
