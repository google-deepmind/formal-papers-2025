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

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Relation
public import Papers.arxiv_2503_23703.LinearPolys

/-!
# Active Monomials, Elementary Minimal-Solution Structure, and Bipartite Forests

This module develops the structural and graph-theoretic prerequisites for Section 5 of
Grigoriev and Garay López, *Minimal solutions of tropical linear differential systems*
(`arXiv:2503.23703v1`):

- Low/high exponent decomposition (`lowPart`, `lowFinset`, `highPartSet`) and active monomial
  predicates (`activeHigh`, `activeLow`, `activeSlice`, modeling $S_{u_j, l}$).
- Elementary structure of minimal solutions of regular systems: uniqueness of high exponents in
  each coordinate (`minSol_highPartSet_subsingleton`), active-equation witnessing upon deletion
  (`minSol_exists_eq_active_of_erase_ne_bot`), uniqueness of active low monomials per equation
  (`minSol_activeLow_subsingleton`), existence of two distinct active monomials per equation
  (`minSol_exists_two_active_monomials`), and high-degree lower bounds (`minSol_highDeg_ge`).
- Finite acyclic bipartite graphs (`NoAltCycle`): existence of a degree-at-most-one vertex
  (`exists_deg_le_one_of_noAltCycle`), the forest edge bound (`card_edges_le_of_noAltCycle`),
  left-side adjacency (`leftAdj`, `leftAdj_symm`), and extraction of simple alternating paths
  from reachability (`exists_simple_altPath_of_reflTransGen`).

## Main declarations

* `lowPart`, `lowFinset`, `highPartSet`, `activeHigh`, `activeLow`, `activeSlice`: low/high
  decomposition and active-monomial predicates with membership/definitional API.
* `tropEval_anti`, `tropEval_le_evalA_of_mem`: antitonicity of tropical evaluation and pointwise
  lower bound by `evalA`.
* `minSol_highPartSet_subsingleton`, `minSol_exists_eq_active_of_erase_ne_bot`,
  `minSol_activeLow_subsingleton`, `minSol_exists_two_active_monomials`, `minSol_highDeg_ge`:
  elementary structure of minimal solutions.
* `NoAltCycle`, `exists_deg_le_one_of_noAltCycle`, `card_edges_le_of_noAltCycle`, `leftAdj`,
  `leftAdj_symm`, `exists_simple_altPath_of_reflTransGen`: bipartite forest machinery.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 5
preparatory structure for Lemma 5.3.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Low/high decomposition and active monomials -/

section ActiveMonomials

/-- The set of low exponents `(j, α)` with `α < k j` present in a tuple `S : Fin n → Set ℕ`. -/
@[expose]
def lowPart {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) : Set (Σ j : Fin n, Fin (k j)) :=
  {x | x.2.1 ∈ S x.1}

/-- Membership characterization of `lowPart`. -/
@[simp, grind =]
theorem mem_lowPart_iff {n : ℕ} {k : Fin n → ℕ} {S : Fin n → Set ℕ}
    {x : Σ j : Fin n, Fin (k j)} : x ∈ lowPart k S ↔ x.2.1 ∈ S x.1 := Iff.rfl

/-- The finite set of low exponents `(j, α)` with `α < k j` present in `S : Fin n → Set ℕ`. -/
@[expose]
noncomputable def lowFinset {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) :
    Finset (Σ j : Fin n, Fin (k j)) :=
  let _ := Classical.decPred (fun x : Σ j : Fin n, Fin (k j) ↦ x.2.1 ∈ S x.1)
  Finset.univ.filter (fun x ↦ x.2.1 ∈ S x.1)

/-- Membership characterization of `lowFinset`. -/
@[simp, grind =]
theorem mem_lowFinset_iff {n : ℕ} {k : Fin n → ℕ} {S : Fin n → Set ℕ}
    {x : Σ j : Fin n, Fin (k j)} : x ∈ lowFinset k S ↔ x.2.1 ∈ S x.1 := by
  classical
  simp [lowFinset]

/-- Coercion of `lowFinset k S` to a set equals `lowPart k S`. -/
theorem coe_lowFinset {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) :
    (lowFinset k S : Set (Σ j : Fin n, Fin (k j))) = lowPart k S := by
  ext x; simp

/-- Equality of `lowFinset` is equivalent to equality of `lowPart`. -/
theorem lowFinset_eq_iff_lowPart_eq {n : ℕ} {k : Fin n → ℕ} {S S' : Fin n → Set ℕ} :
    lowFinset k S = lowFinset k S' ↔ lowPart k S = lowPart k S' := by
  rw [← Finset.coe_inj, coe_lowFinset, coe_lowFinset]

/-- The set of high exponents `q ≥ k j` belonging to `S j`. -/
@[expose]
def highPartSet {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) (j : Fin n) : Set ℕ :=
  {q ∈ S j | k j ≤ q}

/-- Membership characterization of `highPartSet`. -/
@[simp, grind =]
theorem mem_highPartSet_iff {n : ℕ} {k : Fin n → ℕ} {S : Fin n → Set ℕ} {j : Fin n} {q : ℕ} :
    q ∈ highPartSet k S j ↔ q ∈ S j ∧ k j ≤ q := Iff.rfl

/-- Variable `j` has a high exponent `q ≥ k j` in `S j` attaining `tropEval (sys l) S`. -/
@[expose]
def activeHigh {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (S : Fin n → Set ℕ)
    (l j : Fin n) : Prop :=
  ∃ q ≥ k j, q ∈ S j ∧ ((evalA (sys l) j q : ℤ) : WithTop ℤ) = tropEval (sys l) S

/-- Definitional expansion of `activeHigh`. -/
theorem activeHigh_def {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (S : Fin n → Set ℕ)
    (l j : Fin n) :
    activeHigh sys S l j ↔
      ∃ q ≥ k j, q ∈ S j ∧ ((evalA (sys l) j q : ℤ) : WithTop ℤ) = tropEval (sys l) S :=
  Iff.rfl

/-- Low monomial `x = (j, α)` (`α < k j`) is in `S` and attains `tropEval (sys l) S`. -/
@[expose]
def activeLow {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (S : Fin n → Set ℕ)
    (l : Fin n) (x : Σ j : Fin n, Fin (k j)) : Prop :=
  x.2.1 ∈ S x.1 ∧ ((evalA (sys l) x.1 x.2.1 : ℤ) : WithTop ℤ) = tropEval (sys l) S

/-- Definitional expansion of `activeLow`. -/
theorem activeLow_def {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (S : Fin n → Set ℕ)
    (l : Fin n) (x : Σ j : Fin n, Fin (k j)) :
    activeLow sys S l x ↔
      x.2.1 ∈ S x.1 ∧ ((evalA (sys l) x.1 x.2.1 : ℤ) : WithTop ℤ) = tropEval (sys l) S :=
  Iff.rfl

/-- The active slice $S_{u_j, l} = \{\alpha \in S_j \mid A_{\alpha, j}(P_l) =
\mathrm{trop}_{P_l}(S)\}$ of coordinate `j` in equation `l`. -/
@[expose]
def activeSlice {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) (S : Fin n → Set ℕ)
    (l : Fin m) (j : Fin n) : Set ℕ :=
  {α ∈ S j | ((evalA (sys l) j α : ℤ) : WithTop ℤ) = tropEval (sys l) S}

/-- Membership characterization of `activeSlice`. -/
@[simp, grind =]
theorem mem_activeSlice_iff {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k} {S : Fin n → Set ℕ}
    {l : Fin m} {j : Fin n} {α : ℕ} :
    α ∈ activeSlice sys S l j ↔
      α ∈ S j ∧ ((evalA (sys l) j α : ℤ) : WithTop ℤ) = tropEval (sys l) S :=
  Iff.rfl

/-- Tropical evaluation of a TLDE is antitone in the tuple of exponent sets. -/
theorem tropEval_anti {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {S T : Fin n → Set ℕ}
    (h : T ≤ S) : tropEval P S ≤ tropEval P T := by
  rw [tropEval_def, tropEval_def]
  exact Finset.inf_mono_fun fun idx _ ↦ by
    rw [tldeTerm_def, tldeTerm_def]
    exact add_le_add_right (tropVal_anti (h idx.1) idx.2.1) _

/-- Tropical evaluation at `S` is bounded above by `evalA P j α` for every `α ∈ S j`. -/
theorem tropEval_le_evalA_of_mem {n : ℕ} {k : Fin n → ℕ} {P : TLDE k}
    {S : Fin n → Set ℕ} {j : Fin n} {α : ℕ} (hα : α ∈ S j) :
    tropEval P S ≤ ((evalA P j α : ℤ) : WithTop ℤ) := by
  rw [coe_evalA_eq_tropEval_singleSol]
  exact tropEval_anti (singleSol_le_iff.mpr hα)

end ActiveMonomials

/-! ### Elementary structure of minimal solutions -/

section ElementaryStructure

/-- Every minimal solution `S ∈ sysMinSolSet sys` has at most one high exponent `q ≥ k j`
in each coordinate `j`. -/
theorem minSol_highPartSet_subsingleton {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (j : Fin n) :
    (highPartSet k S j).Subsingleton := by
  intro q₁ hq₁ q₂ hq₂
  by_contra hne
  obtain ⟨⟨hsol, _⟩, hmin⟩ := mem_minNonzero_iff.mp hS
  suffices ∀ a b : ℕ, a ∈ S j → b ∈ S j → k j ≤ a → a < b → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact this q₁ q₂ hq₁.1 hq₂.1 hq₁.2 hlt
    · exact this q₂ q₁ hq₂.1 hq₁.1 hq₂.2 hgt
  intro a b ha hb hka hab
  let T : Fin n → Set ℕ := fun j' ↦ if j' = j then S j \ {b} else S j'
  have hTS : T ≤ S := fun j' ↦ by
    by_cases hj : j' = j
    · subst j'; simp [T]
    · simp [T, hj]
  have hTne : T ≠ ⊥ := by
    intro hbot
    have haT : a ∈ T j := by simp [T, ha, hab.ne]
    rw [hbot] at haT
    exact haT
  have hterm : ∀ (l : Fin m) (idx : TermIdx k),
      tldeTerm (sys l) T idx = tldeTerm (sys l) S idx := by
    intro l ⟨j', i⟩
    simp only [tldeTerm_def]
    by_cases hj : j' = j
    · subst j'
      congr 1
      have hU : S j = (S j \ {b}) ∪ {b} :=
        (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hb)).symm
      have hEq : T j = S j \ {b} := by simp [T]
      rw [hEq]
      conv_rhs => rw [hU, tropVal_union]
      have hi : i.1 ≤ a := le_trans (Nat.lt_succ_iff.mp i.2) hka
      have hle : tropVal (S j \ {b}) i.1 ≤ tropVal {b} i.1 := by
        rw [tropVal_singleton_of_le (le_trans hi hab.le)]
        exact le_trans (tropVal_le_of_mem ⟨ha, hab.ne⟩ hi) (WithTop.coe_le_coe.mpr (by omega))
      exact (min_eq_left hle).symm
    · simp [T, hj]
  have hTsol : IsSysSol sys T := by
    intro l
    have hSl := hsol l
    rw [isSol_iff] at hSl ⊢
    have hinf : tropEval (sys l) T = tropEval (sys l) S := by
      rw [tropEval_def, tropEval_def]
      exact Finset.inf_congr rfl fun idx _ ↦ hterm l idx
    rcases hSl with htop | ⟨i₁, i₂, h12, h1, h2⟩
    · exact Or.inl (hinf.trans htop)
    · exact Or.inr ⟨i₁, i₂, h12, (hterm l i₁).trans (h1.trans hinf.symm),
        (hterm l i₂).trans (h2.trans hinf.symm)⟩
  have hST := hmin T hTsol hTne hTS
  have hbT : b ∈ T j := hST j hb
  simp [T] at hbT

/-- If erasing a single exponent `α ∈ S j` from a minimal solution `S ∈ sysMinSolSet sys` leaves
a nonzero tuple, then `α` must be active in some equation `l : Fin m`. -/
theorem minSol_exists_eq_active_of_erase_ne_bot {m n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem m k} {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) {j : Fin n}
    {α : ℕ} (hα : α ∈ S j)
    (hne : (fun j' : Fin n ↦ if j' = j then S j \ {α} else S j') ≠ ⊥) :
    ∃ l : Fin m, α ∈ activeSlice sys S l j := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨hsol, _⟩, hmin⟩ := mem_minNonzero_iff.mp hS
  let T : Fin n → Set ℕ := fun j' ↦ if j' = j then S j \ {α} else S j'
  have hTS : T ≤ S := fun j' ↦ by
    by_cases hj : j' = j
    · subst j'; simp [T]
    · simp [T, hj]
  have hSsplit : S = T ⊔ singleSol j α := by
    funext j'
    ext x
    by_cases hj : j' = j
    · subst j'
      simp only [Pi.sup_apply, singleSol_apply, ite_true, Set.mem_union, Set.mem_singleton_iff,
        T, Set.mem_sdiff]
      exact ⟨fun hx ↦ by by_cases hxα : x = α; exacts [Or.inr hxα, Or.inl ⟨hx, hxα⟩],
        fun h ↦ h.elim And.left fun hxα ↦ hxα ▸ hα⟩
    · simp [T, singleSol_apply, hj]
  have hTsol : IsSysSol sys T := by
    intro l
    have hlt : tropEval (sys l) S < ((evalA (sys l) j α : ℤ) : WithTop ℤ) :=
      lt_of_le_of_ne (tropEval_le_evalA_of_mem hα) fun heq ↦
        hno l ⟨hα, heq.symm⟩
    have hSl := hsol l
    rw [isSol_iff] at hSl ⊢
    rcases hSl with htop | ⟨i₁, i₂, h12, h1, h2⟩
    · exact Or.inl (top_le_iff.mp (htop ▸ tropEval_anti hTS))
    · have hkeep : ∀ idx : TermIdx k, tldeTerm (sys l) S idx = tropEval (sys l) S →
          tldeTerm (sys l) T idx = tropEval (sys l) S := by
        intro idx hidx
        have hsup : tldeTerm (sys l) S idx =
            min (tldeTerm (sys l) T idx) (tldeTerm (sys l) (singleSol j α) idx) := by
          conv_lhs => rw [hSsplit]
          exact tldeTerm_sup (sys l) T (singleSol j α) idx
        have hgt : tropEval (sys l) S < tldeTerm (sys l) (singleSol j α) idx := by
          refine lt_of_lt_of_le hlt ?_
          rw [coe_evalA_eq_tropEval_singleSol, tropEval_def]
          exact Finset.inf_le (Finset.mem_univ idx)
        rw [hsup] at hidx
        rcases min_cases (tldeTerm (sys l) T idx) (tldeTerm (sys l) (singleSol j α) idx) with
          ⟨hm, _⟩ | ⟨hm, _⟩
        · exact hm.symm.trans hidx
        · exact absurd (hm.symm.trans hidx) hgt.ne'
      have hTeval : tropEval (sys l) T = tropEval (sys l) S := by
        refine le_antisymm ?_ (tropEval_anti hTS)
        rw [← hkeep i₁ h1, tropEval_def]
        exact Finset.inf_le (Finset.mem_univ i₁)
      exact Or.inr ⟨i₁, i₂, h12, (hkeep i₁ h1).trans hTeval.symm,
        (hkeep i₂ h2).trans hTeval.symm⟩
  have hST := hmin T hTsol hne hTS
  have hαT : α ∈ T j := hST j hα
  simp [T] at hαT

/-- Under regularity, each equation `l` has at most one active low monomial. -/
theorem minSol_activeLow_subsingleton {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (S : Fin n → Set ℕ) (l : Fin n) :
    {x : Σ j : Fin n, Fin (k j) | activeLow sys S l x}.Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  have heq : evalA (sys l) x₁.1 x₁.2.1 = evalA (sys l) x₂.1 x₂.2.1 :=
    WithTop.coe_eq_coe.mp (hx₁.2.trans hx₂.2.symm)
  exact (isRegular_iff.mp (sysIsRegular_iff.mp hreg l)).2 heq

/-- In a regular square system, every equation `l` attains `tropEval (sys l) S` at two
distinct monomials `(j₁, α₁) ≠ (j₂, α₂)` of any minimal solution `S`. -/
theorem minSol_exists_two_active_monomials {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (l : Fin n) :
    ∃ (j₁ j₂ : Fin n) (α₁ α₂ : ℕ),
      (j₁, α₁) ≠ (j₂, α₂) ∧ α₁ ∈ activeSlice sys S l j₁ ∧ α₂ ∈ activeSlice sys S l j₂ := by
  obtain ⟨⟨hsol, hne⟩, _⟩ := mem_minNonzero_iff.mp hS
  have htop : tropEval (sys l) S ≠ ⊤ := (tropEval_ne_top_iff (sys l)).mpr hne
  rcases isSol_iff.mp (hsol l) with h | ⟨idx₁, idx₂, h12, h1, h2⟩
  · exact (htop h).elim
  · have hex : ∀ idx : TermIdx k, tldeTerm (sys l) S idx = tropEval (sys l) S →
        ∃ α ∈ S idx.1, idx.2.1 ≤ α ∧
          ((evalA (sys l) idx.1 α : ℤ) : WithTop ℤ) = tropEval (sys l) S ∧
          sys l idx.1 idx.2 + (α : ℤ) - (idx.2.1 : ℤ) = evalA1 (sys l idx.1) α := by
      intro idx hidx
      have hv : tropVal (S idx.1) idx.2.1 ≠ ⊤ := by
        intro hv
        apply htop
        rw [← hidx, tldeTerm_def, hv, WithTop.add_top]
      obtain ⟨α, hαS, hiα, hveq, _⟩ := exists_mem_tropVal_eq hv
      have hterm_eq : tropEval (sys l) S =
          ((sys l idx.1 idx.2 + (α : ℤ) - (idx.2.1 : ℤ) : ℤ) : WithTop ℤ) := by
        rw [← hidx, tldeTerm_def, hveq, ← WithTop.coe_add]
        congr 1; omega
      have hle₁ : tropEval (sys l) S ≤ ((evalA (sys l) idx.1 α : ℤ) : WithTop ℤ) :=
        tropEval_le_evalA_of_mem hαS
      have hle₂ : evalA1 (sys l idx.1) α ≤ sys l idx.1 idx.2 + (α : ℤ) - (idx.2.1 : ℤ) :=
        evalA1_le (sys l idx.1) idx.2 hiα
      have heq_eval : ((evalA (sys l) idx.1 α : ℤ) : WithTop ℤ) = tropEval (sys l) S := by
        refine le_antisymm ?_ hle₁
        rw [hterm_eq, evalA_eq_evalA1]
        exact WithTop.coe_le_coe.mpr hle₂
      have heq_int : sys l idx.1 idx.2 + (α : ℤ) - (idx.2.1 : ℤ) = evalA1 (sys l idx.1) α :=
        WithTop.coe_eq_coe.mp (hterm_eq.symm.trans heq_eval.symm)
      exact ⟨α, hαS, hiα, heq_eval, heq_int⟩
    obtain ⟨α₁, hα₁S, hi₁, hev₁, hA₁⟩ := hex idx₁ h1
    obtain ⟨α₂, hα₂S, hi₂, hev₂, hA₂⟩ := hex idx₂ h2
    refine ⟨idx₁.1, idx₂.1, α₁, α₂, ?_, ⟨hα₁S, hev₁⟩, ⟨hα₂S, hev₂⟩⟩
    intro heq
    obtain ⟨hj, hα⟩ := Prod.mk.inj heq
    rcases idx₁ with ⟨j, i₁⟩
    rcases idx₂ with ⟨j', i₂⟩
    dsimp only at hj hα hi₁ hi₂ hA₁ hA₂
    subst hj; subst hα
    have hi12 : i₁ ≠ i₂ := fun hi ↦ h12 (by rw [hi])
    have hhyp : IsInHyperplaneA1 (sys l j) α₁ :=
      isInHyperplaneA1_iff.mpr ⟨i₁, i₂, hi12, hi₁, hi₂, hA₁, hA₂⟩
    have hreg_j := (isRegular_iff.mp (sysIsRegular_iff.mp hreg l)).1 j
    by_cases hαk : α₁ ≤ k j
    · exact hreg_j ⟨α₁, Nat.lt_succ_of_le hαk⟩ hhyp
    · exact hreg_j ⟨k j, Nat.lt_succ_self (k j)⟩
        ((isInHyperplaneA1_iff_of_ge (le_of_not_ge hαk)).mp hhyp)

/-- In a regular square system, every equation `l` has at least one active high variable, and at
least two active high variables whenever it has no active low monomial. -/
theorem minSol_highDeg_ge {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (l : Fin n)
    [DecidablePred (activeHigh sys S l)] :
    1 ≤ (Finset.univ.filter (activeHigh sys S l)).card ∧
    ((¬ ∃ x, activeLow sys S l x) → 2 ≤ (Finset.univ.filter (activeHigh sys S l)).card) := by
  obtain ⟨j₁, j₂, α₁, α₂, hne, h1, h2⟩ := minSol_exists_two_active_monomials hreg hS l
  refine ⟨?_, fun hnolow ↦ ?_⟩
  · by_cases h1k : k j₁ ≤ α₁
    · exact Finset.one_le_card.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α₁, h1k, h1⟩⟩
    · by_cases h2k : k j₂ ≤ α₂
      · exact Finset.one_le_card.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α₂, h2k, h2⟩⟩
      · exfalso
        let x₁ : Σ j : Fin n, Fin (k j) := ⟨j₁, ⟨α₁, lt_of_not_ge h1k⟩⟩
        let x₂ : Σ j : Fin n, Fin (k j) := ⟨j₂, ⟨α₂, lt_of_not_ge h2k⟩⟩
        have hx₁ : activeLow sys S l x₁ := ⟨h1.1, h1.2⟩
        have hx₂ : activeLow sys S l x₂ := ⟨h2.1, h2.2⟩
        have heq : x₁ = x₂ := minSol_activeLow_subsingleton hreg S l hx₁ hx₂
        have hj : j₁ = j₂ := congr_arg Sigma.fst heq
        subst hj
        have hα : α₁ = α₂ := congr_arg (fun x : Σ j : Fin n, Fin (k j) ↦ x.2.1) heq
        exact hne (by rw [hα])
  · have h1k : k j₁ ≤ α₁ := le_of_not_gt fun hlt ↦ hnolow ⟨⟨j₁, ⟨α₁, hlt⟩⟩, h1.1, h1.2⟩
    have h2k : k j₂ ≤ α₂ := le_of_not_gt fun hlt ↦ hnolow ⟨⟨j₂, ⟨α₂, hlt⟩⟩, h2.1, h2.2⟩
    have hjne : j₁ ≠ j₂ := by
      intro hj; subst hj
      have hαeq := minSol_highPartSet_subsingleton hS j₁ ⟨h1.1, h1k⟩ ⟨h2.1, h2k⟩
      exact hne (by rw [hαeq])
    exact Finset.one_lt_card.mpr
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α₁, h1k, h1⟩,
       j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α₂, h2k, h2⟩, hjne⟩

end ElementaryStructure

/-! ### Acyclic bipartite graphs, forest edge bounds, and alternating paths -/

section BipartiteForest

/-- A bipartite adjacency relation `adj : Fin n → Fin n → Prop` has no simple alternating cycle
of length `2r` (`r ≥ 2`). -/
@[expose]
def NoAltCycle {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ (r : ℕ) (hr : 2 ≤ r) (l j : Fin r → Fin n),
    Function.Injective l → Function.Injective j →
    ¬ ∀ t : Fin r, adj (l t) (j t) ∧ adj (l ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) (j t)

/-- Definitional expansion of `NoAltCycle`. -/
theorem noAltCycle_def {n : ℕ} (adj : Fin n → Fin n → Prop) :
    NoAltCycle adj ↔
      ∀ (r : ℕ) (hr : 2 ≤ r) (l j : Fin r → Fin n),
        Function.Injective l → Function.Injective j →
        ¬ ∀ t : Fin r,
          adj (l t) (j t) ∧ adj (l ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) (j t) :=
  Iff.rfl

/-- Every nonempty induced subgraph of an acyclic bipartite graph has a vertex of degree `≤ 1`. -/
theorem exists_deg_le_one_of_noAltCycle {n : ℕ} {adj : Fin n → Fin n → Prop}
    [DecidableRel adj] (hacyc : NoAltCycle adj) (U V : Finset (Fin n))
    (hne : U.Nonempty ∨ V.Nonempty) :
    (∃ l ∈ U, (V.filter (adj l)).card ≤ 1) ∨
      (∃ j ∈ V, (U.filter (fun l ↦ adj l j)).card ≤ 1) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hUdeg, hVdeg⟩ := hno
  have hU_ne : U.Nonempty := by
    rcases hne with hU | ⟨j₀, hj₀⟩
    · exact hU
    · obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one (hVdeg j₀ hj₀))
      exact ⟨l₀, (Finset.mem_filter.mp hl₀).1⟩
  obtain ⟨l₀, hl₀⟩ := hU_ne
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one (hUdeg l₀ hl₀))
  have stepU : ∀ (l : Fin n), l ∈ U → ∀ (jprev : Fin n),
      ∃ j ∈ V, adj l j ∧ j ≠ jprev := fun l hl jprev ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hUdeg l hl)
    by_cases haj : a = jprev
    · exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, haj ▸ hab.symm⟩
    · exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, haj⟩
  have stepV : ∀ (j : Fin n), j ∈ V → ∀ (lprev : Fin n),
      ∃ l ∈ U, adj l j ∧ l ≠ lprev := fun j hj lprev ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hVdeg j hj)
    by_cases hal : a = lprev
    · exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hal ▸ hab.symm⟩
    · exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hal⟩
  let seq : ℕ → {p : Fin n × Fin n // p.1 ∈ U ∧ p.2 ∈ V ∧ adj p.1 p.2} :=
    Nat.rec
      ⟨(l₀, j₀), hl₀, (Finset.mem_filter.mp hj₀).1, (Finset.mem_filter.mp hj₀).2⟩
      fun _ prev ↦
        let l' := Classical.choose (stepV prev.1.2 prev.2.2.1 prev.1.1)
        let hl' := Classical.choose_spec (stepV prev.1.2 prev.2.2.1 prev.1.1)
        let j' := Classical.choose (stepU l' hl'.1 prev.1.2)
        let hj' := Classical.choose_spec (stepU l' hl'.1 prev.1.2)
        ⟨(l', j'), hl'.1, hj'.1, hj'.2.1⟩
  let L : ℕ → Fin n := fun t ↦ (seq t).1.1
  let J : ℕ → Fin n := fun t ↦ (seq t).1.2
  have hLJ : ∀ t, adj (L t) (J t) := fun t ↦ (seq t).2.2.2
  have hLnext : ∀ t, adj (L (t + 1)) (J t) ∧ L (t + 1) ≠ L t := fun t ↦ by
    have hs := Classical.choose_spec (stepV (seq t).1.2 (seq t).2.2.1 (seq t).1.1)
    exact ⟨hs.2.1, hs.2.2⟩
  have hJnext : ∀ t, J (t + 1) ≠ J t := fun t ↦ by
    have hl' := Classical.choose_spec (stepV (seq t).1.2 (seq t).2.2.1 (seq t).1.1)
    exact (Classical.choose_spec (stepU _ hl'.1 (seq t).1.2)).2.2
  let w : ℕ → Fin n ⊕ Fin n := fun m ↦
    if m % 2 = 0 then Sum.inl (L (m / 2)) else Sum.inr (J (m / 2))
  have hw_step2 : ∀ m, w (m + 2) ≠ w m := fun m ↦ by
    simp only [w, Nat.add_mod_right]
    split_ifs with hm
    · intro h
      have hL := Sum.inl.inj h
      rw [show (m + 2) / 2 = m / 2 + 1 by omega] at hL
      exact (hLnext (m / 2)).2 hL
    · intro h
      have hJ := Sum.inr.inj h
      rw [show (m + 2) / 2 = m / 2 + 1 by omega] at hJ
      exact hJnext (m / 2) hJ
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ a, w a = w (a + d) := by
    obtain ⟨x, y, hxy, heq⟩ := Finite.exists_ne_map_eq_of_infinite w
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨y - x, by omega, x, by rwa [Nat.add_sub_cancel' hlt.le]⟩
    · exact ⟨x - y, by omega, y, by rw [Nat.add_sub_cancel' hgt.le]; exact heq.symm⟩
  let d := Nat.find hex_rep
  obtain ⟨hdpos, a, haeq⟩ := Nat.find_spec hex_rep
  have hmin_d : ∀ p q, a ≤ p → p < q → q < a + d → w p ≠ w q := fun p q _ hpq hqd heq ↦
    Nat.find_min hex_rep (show q - p < d by omega)
      ⟨by omega, p, by rwa [Nat.add_sub_cancel' hpq.le]⟩
  have hd_even : d % 2 = 0 := by
    by_contra hodd
    have haeq' : w a = w (a + d) := haeq
    by_cases h1 : a % 2 = 0 <;> by_cases h2 : (a + d) % 2 = 0
    · omega
    · simp [w, h1, h2] at haeq'
    · simp [w, h1, h2] at haeq'
    · omega
  have hd_ne2 : d ≠ 2 := fun h2 ↦ hw_step2 a (h2 ▸ haeq.symm)
  let r := d / 2
  have hr2 : 2 ≤ r := by omega
  have hdr : d = 2 * r := by omega
  by_cases ha_even : a % 2 = 0
  · let a₀ := a / 2
    have ha0 : a = 2 * a₀ := by omega
    have hLa : L a₀ = L (a₀ + r) := by
      have h1 : w a = Sum.inl (L a₀) := by simp [w, ha_even, a₀]
      have h2 : w (a + d) = Sum.inl (L (a₀ + r)) := by
        simp [w, show (a + d) % 2 = 0 by omega, show (a + d) / 2 = a₀ + r by omega]
      exact Sum.inl.inj (h1.symm.trans (haeq.trans h2))
    let l : Fin r → Fin n := fun t ↦ L (a₀ + t.1)
    let j : Fin r → Fin n := fun t ↦ J (a₀ + t.1)
    have hl_inj : Function.Injective l := fun t₁ t₂ h ↦ by
      by_contra hne
      have hw : w (2 * (a₀ + t₁.1)) = w (2 * (a₀ + t₂.1)) := by
        simpa [w, l] using h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hmin_d _ _ (by omega) (by omega) (by omega) hw
      · exact hmin_d _ _ (by omega) (by omega) (by omega) hw.symm
    have hj_inj : Function.Injective j := fun t₁ t₂ h ↦ by
      by_contra hne
      have hw : w (2 * (a₀ + t₁.1) + 1) = w (2 * (a₀ + t₂.1) + 1) := by
        simpa [w, j, show ∀ u, (2 * u + 1) % 2 = 1 by omega,
          show ∀ u, (2 * u + 1) / 2 = u by omega] using h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hmin_d _ _ (by omega) (by omega) (by omega) hw
      · exact hmin_d _ _ (by omega) (by omega) (by omega) hw.symm
    refine hacyc r hr2 l j hl_inj hj_inj fun t ↦ ⟨hLJ (a₀ + t.1), ?_⟩
    by_cases ht : t.1 + 1 < r
    · simp only [l, j, Nat.mod_eq_of_lt ht]
      simpa [Nat.add_assoc] using (hLnext (a₀ + t.1)).1
    · have htr : t.1 + 1 = r := by omega
      have hmod : (t.1 + 1) % r = 0 := by rw [htr, Nat.mod_self]
      simp only [l, j, hmod, Nat.add_zero]
      rw [hLa]
      simpa [show a₀ + t.1 + 1 = a₀ + r by omega] using (hLnext (a₀ + t.1)).1
  · let a₀ := a / 2
    have ha0 : a = 2 * a₀ + 1 := by omega
    have hJa : J a₀ = J (a₀ + r) := by
      have h1 : w a = Sum.inr (J a₀) := by simp [w, ha_even, a₀]
      have h2 : w (a + d) = Sum.inr (J (a₀ + r)) := by
        simp [w, show (a + d) % 2 ≠ 0 by omega, show (a + d) / 2 = a₀ + r by omega]
      exact Sum.inr.inj (h1.symm.trans (haeq.trans h2))
    let l : Fin r → Fin n := fun t ↦ L (a₀ + 1 + t.1)
    let j : Fin r → Fin n := fun t ↦ J (a₀ + 1 + t.1)
    have hl_inj : Function.Injective l := fun t₁ t₂ h ↦ by
      by_contra hne
      have hw : w (2 * (a₀ + 1 + t₁.1)) = w (2 * (a₀ + 1 + t₂.1)) := by
        simpa [w, l] using h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hmin_d _ _ (by omega) (by omega) (by omega) hw
      · exact hmin_d _ _ (by omega) (by omega) (by omega) hw.symm
    have hj_inj : Function.Injective j := fun t₁ t₂ h ↦ by
      by_contra hne
      have idx_w : ∀ t : Fin r, ∃ m, a ≤ m ∧ m < a + d ∧ w m = Sum.inr (j t) := fun t ↦ by
        by_cases ht : t.1 + 1 < r
        · refine ⟨2 * (a₀ + 1 + t.1) + 1, by omega, by omega, ?_⟩
          simp [w, j, show ∀ u, (2 * u + 1) % 2 = 1 by omega,
            show ∀ u, (2 * u + 1) / 2 = u by omega]
        · refine ⟨a, le_rfl, by omega, ?_⟩
          have htr : a₀ + 1 + t.1 = a₀ + r := by omega
          simp [w, j, ha_even, a₀, htr, hJa]
      have hdiv : ∀ (t : Fin r) (m : ℕ), a ≤ m → m < a + d → w m = Sum.inr (j t) →
          m / 2 = a₀ + (if t.1 + 1 < r then 1 + t.1 else 0) := fun t m hma hmd hwm ↦ by
        by_cases ht : t.1 + 1 < r
        · have hm_eq : m = 2 * (a₀ + 1 + t.1) + 1 := by
            by_contra hne'
            have hw_eq : w m = w (2 * (a₀ + 1 + t.1) + 1) := by
              rw [hwm]
              simp [w, j, show ∀ u, (2 * u + 1) % 2 = 1 by omega,
                show ∀ u, (2 * u + 1) / 2 = u by omega]
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · exact hmin_d _ _ hma hlt (by omega) hw_eq
            · exact hmin_d _ _ (by omega) hgt hmd hw_eq.symm
          simp only [ht, ite_true]
          omega
        · have hm_eq : m = a := by
            by_contra hne'
            have hw_eq : w a = w m := by
              rw [hwm]
              have htr : a₀ + 1 + t.1 = a₀ + r := by omega
              simp [w, j, ha_even, a₀, htr, hJa]
            exact hmin_d _ _ le_rfl (lt_of_le_of_ne hma (Ne.symm hne')) hmd hw_eq
          simp only [ht, ite_false]
          omega
      obtain ⟨m₁, hm₁a, hm₁d, hwm₁⟩ := idx_w t₁
      obtain ⟨m₂, hm₂a, hm₂d, hwm₂⟩ := idx_w t₂
      have hm_ne : m₁ ≠ m₂ := by
        intro hmeq
        have h1 := hdiv t₁ m₁ hm₁a hm₁d hwm₁
        have h2 := hdiv t₂ m₂ hm₂a hm₂d hwm₂
        rw [hmeq] at h1
        have : t₁.1 = t₂.1 := by split_ifs at h1 h2 <;> omega
        exact hne (Fin.ext this)
      have hwm : w m₁ = w m₂ := hwm₁.trans (by rw [h, ← hwm₂])
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · exact hmin_d _ _ hm₁a hlt hm₂d hwm
      · exact hmin_d _ _ hm₂a hgt hm₁d hwm.symm
    refine hacyc r hr2 l j hl_inj hj_inj fun t ↦ ⟨hLJ (a₀ + 1 + t.1), ?_⟩
    by_cases ht : t.1 + 1 < r
    · simp only [l, j, Nat.mod_eq_of_lt ht]
      simpa [Nat.add_assoc] using (hLnext (a₀ + 1 + t.1)).1
    · have htr : t.1 + 1 = r := by omega
      have hmod : (t.1 + 1) % r = 0 := by rw [htr, Nat.mod_self]
      simp only [l, j, hmod, Nat.add_zero]
      rw [show a₀ + 1 + t.1 = a₀ + r by omega, ← hJa]
      exact (hLnext a₀).1

/-- Forest edge bound: in a nonempty induced subgraph of an acyclic bipartite graph on parts
`U` and `V`, the number of edges is at most `U.card + V.card - 1`. -/
theorem card_edges_le_of_noAltCycle {n : ℕ} {adj : Fin n → Fin n → Prop}
    [DecidableRel adj] (hacyc : NoAltCycle adj) (U V : Finset (Fin n))
    (hne : U.Nonempty ∨ V.Nonempty) :
    ((U ×ˢ V).filter (fun p ↦ adj p.1 p.2)).card + 1 ≤ U.card + V.card := by
  classical
  have hmain : ∀ N : ℕ, ∀ U V : Finset (Fin n), U.card + V.card = N →
      (U.Nonempty ∨ V.Nonempty) →
      ((U ×ˢ V).filter (fun p ↦ adj p.1 p.2)).card + 1 ≤ U.card + V.card := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro U V hN hne
      rcases exists_deg_le_one_of_noAltCycle hacyc U V hne with ⟨l, hlU, hdeg⟩ | ⟨j, hjV, hdeg⟩
      · let U' := U.erase l
        have hsplit : ((U ×ˢ V).filter (fun p ↦ adj p.1 p.2)).card =
            ((U' ×ˢ V).filter (fun p ↦ adj p.1 p.2)).card + (V.filter (adj l)).card := by
          have hdisj : Disjoint ((U' ×ˢ V).filter (fun p ↦ adj p.1 p.2))
              ((V.filter (adj l)).map
                ⟨fun j ↦ (l, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hp2
            exact (Finset.mem_erase.mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).1 rfl
          have hunion : (U ×ˢ V).filter (fun p ↦ adj p.1 p.2) =
              (U' ×ˢ V).filter (fun p ↦ adj p.1 p.2) ∪
              (V.filter (adj l)).map ⟨fun j ↦ (l, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_map,
              U', Finset.mem_erase]
            constructor
            · rintro ⟨⟨haU, hbV⟩, hab⟩
              by_cases hal : a = l
              · subst hal
                exact Or.inr ⟨b, ⟨hbV, hab⟩, rfl⟩
              · exact Or.inl ⟨⟨⟨hal, haU⟩, hbV⟩, hab⟩
            · rintro (⟨⟨⟨_, haU⟩, hbV⟩, hab⟩ | ⟨b', ⟨hbV, hlb⟩, h⟩)
              · exact ⟨⟨haU, hbV⟩, hab⟩
              · cases h
                exact ⟨⟨hlU, hbV⟩, hlb⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        have hUcard : U'.card + 1 = U.card := Finset.card_erase_add_one hlU
        by_cases hne' : U'.Nonempty ∨ V.Nonempty
        · have hih := ih (U'.card + V.card) (by omega) U' V rfl hne'
          omega
        · push Not at hne'
          rw [hne'.2, Finset.product_empty, Finset.filter_empty, Finset.card_empty]
          have := Finset.card_pos.mpr ⟨l, hlU⟩
          omega
      · let V' := V.erase j
        have hsplit : ((U ×ˢ V).filter (fun p ↦ adj p.1 p.2)).card =
            ((U ×ˢ V').filter (fun p ↦ adj p.1 p.2)).card +
              (U.filter (fun l ↦ adj l j)).card := by
          have hdisj : Disjoint ((U ×ˢ V').filter (fun p ↦ adj p.1 p.2))
              ((U.filter (fun l ↦ adj l j)).map
                ⟨fun l ↦ (l, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hp2
            exact (Finset.mem_erase.mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2).1 rfl
          have hunion : (U ×ˢ V).filter (fun p ↦ adj p.1 p.2) =
              (U ×ˢ V').filter (fun p ↦ adj p.1 p.2) ∪
              (U.filter (fun l ↦ adj l j)).map
                ⟨fun l ↦ (l, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_map,
              V', Finset.mem_erase]
            constructor
            · rintro ⟨⟨haU, hbV⟩, hab⟩
              by_cases hbj : b = j
              · subst hbj
                exact Or.inr ⟨a, ⟨haU, hab⟩, rfl⟩
              · exact Or.inl ⟨⟨haU, ⟨hbj, hbV⟩⟩, hab⟩
            · rintro (⟨⟨haU, ⟨_, hbV⟩⟩, hab⟩ | ⟨a', ⟨haU, haj⟩, h⟩)
              · exact ⟨⟨haU, hbV⟩, hab⟩
              · cases h
                exact ⟨⟨haU, hjV⟩, haj⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        have hVcard : V'.card + 1 = V.card := Finset.card_erase_add_one hjV
        by_cases hne' : U.Nonempty ∨ V'.Nonempty
        · have hih := ih (U.card + V'.card) (by omega) U V' rfl hne'
          omega
        · push Not at hne'
          rw [hne'.1, Finset.empty_product, Finset.filter_empty, Finset.card_empty]
          have := Finset.card_pos.mpr ⟨j, hjV⟩
          omega
  exact hmain (U.card + V.card) U V rfl hne

/-- Left-side two-step adjacency in a bipartite graph: distinct `l₁, l₂` share a common
right neighbor `j`. -/
@[expose]
def leftAdj {n : ℕ} (adj : Fin n → Fin n → Prop) (l₁ l₂ : Fin n) : Prop :=
  l₁ ≠ l₂ ∧ ∃ j : Fin n, adj l₁ j ∧ adj l₂ j

/-- Definitional expansion of `leftAdj`. -/
theorem leftAdj_def {n : ℕ} (adj : Fin n → Fin n → Prop) (l₁ l₂ : Fin n) :
    leftAdj adj l₁ l₂ ↔ l₁ ≠ l₂ ∧ ∃ j : Fin n, adj l₁ j ∧ adj l₂ j :=
  Iff.rfl

/-- Symmetry of `leftAdj adj`. -/
theorem leftAdj_symm {n : ℕ} {adj : Fin n → Fin n → Prop} :
    Std.Symm (leftAdj adj) :=
  ⟨fun _ _ ⟨hne, j, h1, h2⟩ ↦ ⟨hne.symm, j, h2, h1⟩⟩

/-- Any two distinct left vertices reachable from one another via `leftAdj adj` are connected by
a simple alternating path of length `r ≥ 1` with injective left and right vertex sequences. -/
theorem exists_simple_altPath_of_reflTransGen {n : ℕ} {adj : Fin n → Fin n → Prop}
    {l₁ l₂ : Fin n} (hreach : Relation.ReflTransGen (leftAdj adj) l₁ l₂) (hne : l₁ ≠ l₂) :
    ∃ (r : ℕ), 1 ≤ r ∧
      ∃ (l : Fin (r + 1) → Fin n) (j : Fin r → Fin n),
        Function.Injective l ∧ Function.Injective j ∧
        l 0 = l₁ ∧ l (Fin.last r) = l₂ ∧
        ∀ t : Fin r, adj (l t.castSucc) (j t) ∧ adj (l t.succ) (j t) := by
  have hex_walk : ∃ r : ℕ, ∃ L : Fin (r + 1) → Fin n,
      L 0 = l₁ ∧ L (Fin.last r) = l₂ ∧ ∀ t : Fin r, leftAdj adj (L t.castSucc) (L t.succ) := by
    clear hne
    induction hreach with
    | refl => exact ⟨0, fun _ ↦ l₁, rfl, rfl, fun t ↦ t.elim0⟩
    | tail _ hstep ih =>
      obtain ⟨r, L, h0, hlast, hL⟩ := ih
      refine ⟨r + 1, Fin.snoc L _, ?_, Fin.snoc_last _ _, fun t ↦ ?_⟩
      · rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc from rfl, Fin.snoc_castSucc, h0]
      · refine Fin.lastCases ?_ (fun s ↦ ?_) t
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast]
          exact hstep
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hL s
  classical
  let r := Nat.find hex_walk
  obtain ⟨L, hL0, hLlast, hLstep⟩ := Nat.find_spec hex_walk
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    have hlast0 : Fin.last (Nat.find hex_walk) = 0 :=
      Fin.ext (by rw [Fin.val_last, Fin.val_zero]; exact h0)
    rw [hlast0] at hLlast
    exact hne (hL0.symm.trans hLlast)
  have hLinj : Function.Injective L := by
    intro a b hab
    by_contra hne_ab
    suffices ∀ u v : Fin (r + 1), u.1 < v.1 → L u = L v → False by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · exact this a b hlt hab
      · exact this b a hgt hab.symm
    intro u v huv hLuv
    let r' := u.1 + (r - v.1)
    have hr'lt : r' < r := by omega
    let L' : Fin (r' + 1) → Fin n := fun x ↦
      if hx : x.1 ≤ u.1 then L ⟨x.1, by omega⟩ else L ⟨v.1 + (x.1 - u.1), by omega⟩
    refine Nat.find_min hex_walk hr'lt ⟨L', ?_, ?_, fun t ↦ ?_⟩
    · simp [L', hL0]
    · simp only [L', Fin.val_last]
      split_ifs with hle
      · have hvr : v = Fin.last r :=
          Fin.ext (by simp only [Fin.val_last]; dsimp only [r'] at hle; omega)
        have hru : (⟨r', by omega⟩ : Fin (r + 1)) = u :=
          Fin.ext (by dsimp only [r'] at hle ⊢; omega)
        rw [hru, hLuv, hvr, hLlast]
      · have hlast' : (⟨v.1 + (r' - u.1), by omega⟩ : Fin (r + 1)) = Fin.last r :=
          Fin.ext (by simp only [Fin.val_last, r']; omega)
        rw [hlast', hLlast]
    · simp only [L', Fin.val_castSucc, Fin.val_succ]
      by_cases htu : t.1 < u.1
      · simp only [show t.1 ≤ u.1 by omega, show t.1 + 1 ≤ u.1 by omega, dite_true]
        exact hLstep ⟨t.1, by omega⟩
      · by_cases hteq : t.1 = u.1
        · simp only [show t.1 ≤ u.1 by omega, show ¬ (t.1 + 1 ≤ u.1) by omega, dite_true,
            dite_false]
          have h1 : (⟨t.1, by omega⟩ : Fin (r + 1)) = u := Fin.ext hteq
          have h2 : (⟨v.1 + (t.1 + 1 - u.1), by omega⟩ : Fin (r + 1)) =
              (⟨v.1, by omega⟩ : Fin r).succ :=
            Fin.ext (by simp; omega)
          rw [h1, hLuv, h2]
          exact hLstep ⟨v.1, by omega⟩
        · simp only [show ¬ (t.1 ≤ u.1) by omega, show ¬ (t.1 + 1 ≤ u.1) by omega, dite_false]
          have h2 : (⟨v.1 + (t.1 + 1 - u.1), by omega⟩ : Fin (r + 1)) =
              (⟨v.1 + (t.1 - u.1), by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
          rw [h2]
          exact hLstep ⟨v.1 + (t.1 - u.1), by omega⟩
  choose J hJ1 hJ2 using fun t : Fin r ↦ (hLstep t).2
  have hJinj : Function.Injective J := by
    intro a b hab
    by_contra hne_ab
    suffices ∀ t₁ t₂ : Fin r, t₁.1 < t₂.1 → J t₁ = J t₂ → False by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · exact this a b hlt hab
      · exact this b a hgt hab.symm
    intro t₁ t₂ ht12 hJeq
    let r' := t₁.1 + 1 + (r - (t₂.1 + 1))
    have hr'lt : r' < r := by omega
    let L' : Fin (r' + 1) → Fin n := fun x ↦
      if hx : x.1 ≤ t₁.1 then L ⟨x.1, by omega⟩
      else L ⟨t₂.1 + 1 + (x.1 - (t₁.1 + 1)), by omega⟩
    refine Nat.find_min hex_walk hr'lt ⟨L', ?_, ?_, fun t ↦ ?_⟩
    · simp [L', hL0]
    · simp only [L', Fin.val_last, show ¬ (r' ≤ t₁.1) by omega, dite_false]
      have hlast' : (⟨t₂.1 + 1 + (r' - (t₁.1 + 1)), by omega⟩ : Fin (r + 1)) = Fin.last r :=
        Fin.ext (by simp only [Fin.val_last, r']; omega)
      rw [hlast', hLlast]
    · simp only [L', Fin.val_castSucc, Fin.val_succ]
      by_cases htt : t.1 < t₁.1
      · simp only [show t.1 ≤ t₁.1 by omega, show t.1 + 1 ≤ t₁.1 by omega, dite_true]
        exact hLstep ⟨t.1, by omega⟩
      · by_cases hteq : t.1 = t₁.1
        · simp only [show t.1 ≤ t₁.1 by omega, show ¬ (t.1 + 1 ≤ t₁.1) by omega, dite_true,
            dite_false]
          have h1 : (⟨t.1, by omega⟩ : Fin (r + 1)) = t₁.castSucc := Fin.ext hteq
          have h2 : (⟨t₂.1 + 1 + (t.1 + 1 - (t₁.1 + 1)), by omega⟩ : Fin (r + 1)) = t₂.succ :=
            Fin.ext (by simp; omega)
          rw [h1, h2]
          refine ⟨fun heq ↦ ?_, J t₁, hJ1 t₁, hJeq ▸ hJ2 t₂⟩
          have := hLinj heq
          have : t₁.1 = t₂.1 + 1 := congr_arg Fin.val this
          omega
        · simp only [show ¬ (t.1 ≤ t₁.1) by omega, show ¬ (t.1 + 1 ≤ t₁.1) by omega, dite_false]
          have h2 : (⟨t₂.1 + 1 + (t.1 + 1 - (t₁.1 + 1)), by omega⟩ : Fin (r + 1)) =
              (⟨t₂.1 + 1 + (t.1 - (t₁.1 + 1)), by omega⟩ : Fin r).succ :=
            Fin.ext (by simp; omega)
          rw [h2]
          exact hLstep ⟨t₂.1 + 1 + (t.1 - (t₁.1 + 1)), by omega⟩
  exact ⟨r, hr1, L, J, hLinj, hJinj, hL0, hLlast, fun t ↦ ⟨hJ1 t, hJ2 t⟩⟩

end BipartiteForest

end Papers.arxiv_2503_23703
