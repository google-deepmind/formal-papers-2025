module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02495.ComparativeProb
public import Papers.arxiv_2509_02495.NonmonotonicLogic
public import Papers.arxiv_2509_02495.SelectionGeometry

/-!
# Selection-Induced Comparative Orders and the $t = 1/2$ Representation Theorem

This module formalizes the balanced cancellation property `(Sc)` of Section 3.6, Section 4.3
(the selection-induced dominance order $\succcurlyeq^\ast_\sigma$, soundness of Scott's cancellation
axiom at threshold $t = 1/2$, and the representation theorem for selection structures at $t = 1/2$),
and the core definitions of $t$-balanced sequences and `(Scott[t])` from Section 4.7 of Krzysztof
Mierzewski, *Probabilistically stable revision and comparative probability: a representation
theorem and applications* (`arXiv:2509.02495v1`).

## Main declarations

- `Papers.arxiv_2509_02495.SelSc`, `Papers.arxiv_2509_02495.selSc_stableRevisionOp`: balanced
  state-dominance exchange property `(Sc)` and its soundness at $t = 1/2$.
- `Papers.arxiv_2509_02495.SelDomStrict`, `Papers.arxiv_2509_02495.SelDomWeak`,
  `Papers.arxiv_2509_02495.SelDomStar`: strict, weak, and combined selection-induced dominance
  relations $\succ_\sigma$, $\succeq_\sigma$, and $\succcurlyeq^\ast_\sigma$.
- `Papers.arxiv_2509_02495.notLtOfGe_selDom`, `Papers.arxiv_2509_02495.compA1_selDom`:
  structural properties `(A1)` and `(A2)` of $(\prec_\sigma, \preccurlyeq^\ast_\sigma)$.
- `Papers.arxiv_2509_02495.SatisfiesSelScott`,
  `Papers.arxiv_2509_02495.satisfiesSelScott_stableRevisionOp`: Scott's balanced cancellation
  axiom for $\succcurlyeq^\ast_\sigma$ and its probabilistic soundness at $t = 1/2$.
- `Papers.arxiv_2509_02495.isRegularRepresentableSelection_half_iff`: necessary and sufficient
  conditions `(S1)`--`(S4)` and `(Scott)` for regular representability at $t = 1/2$.
- `Papers.arxiv_2509_02495.IsTBalanced`, `Papers.arxiv_2509_02495.SatisfiesScottT`:
  threshold-weighted $(p, q)$-balanced event sequences and the parametric `(Scott[t])` axiom.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 3.6 (`main.tex:738`), `(Sc)`: `SelSc`, `selSc_stableRevisionOp`.
- Section 4.3 (`main.tex:1032-1117`), Footnote 14 (`main.tex:1084`),
  Theorem 4.4: `SelDomStrict`, `SelDomWeak`, `SelDomStar`, `notLtOfGe_selDom`, `compA1_selDom`,
  `SatisfiesSelScott`, `satisfiesSelScott_stableRevisionOp`, `selM1_of_s1_s2_scott`,
  `selM2_of_s1_s2_scott`, `selM3_of_s1_s2_scott`, `selM4_of_s1_s2_scott`, `selSc_of_s1_s2_scott`,
  `isRegularRepresentableSelection_half_iff`, `selS5_of_s1_s4_scott`,
  `counterexample_s1_s2_scott_not_selS5`.
- Section 4.7 (`main.tex:1379-1403, 1435`), Definition 44: `occStrictA`, `occWeakA`,
  `occStrictB`, `occWeakB`, `IsTBalanced`, `SatisfiesScottT`.

## Formalization Notes

- Section 4.3, Footnote 14 (`main.tex:1084`, `arXiv:2509.02495v1`): `(S1)`, `(S2)`, and `(Scott)` on
  $\succcurlyeq^\ast_\sigma$ entail `(M1)`--`(M4)` and `(Sc)`, which depend only on singleton
  selections $\sigma(X \cup \{\omega\}) = \{\omega\}$, whereas `(S5)` additionally requires `(S3)`
  and `(S4)` (`counterexample_s1_s2_scott_not_selS5` on `Fin 5`; `selS5_of_s1_s4_scott`).
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*}

/-! ### Section 3.6: Balanced State-Dominance Property `(Sc)` -/

/-- Property `(Sc)`: for any balanced pair of event sequences $A \equiv_0 B$ and state sequence
$\omega$, if $\omega_i \succ_\sigma A_i$ for every $i \le m$, then $\omega_i \succ_\sigma B_i$ for
at least one $i \le m$. -/
@[expose]
def SelSc (σ : Set Ω → Set Ω) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (ω : Fin (m + 1) → Ω),
    IsBalancedSeq A B → (∀ i : Fin (m + 1), SelStateDom σ (ω i) (A i)) →
      ∃ i : Fin (m + 1), SelStateDom σ (ω i) (B i)

lemma selSc_def (σ : Set Ω → Set Ω) :
    SelSc σ = ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (ω : Fin (m + 1) → Ω),
      IsBalancedSeq A B → (∀ i : Fin (m + 1), SelStateDom σ (ω i) (A i)) →
        ∃ i : Fin (m + 1), SelStateDom σ (ω i) (B i) := by
  rfl

lemma selSc_iff {σ : Set Ω → Set Ω} :
    SelSc σ ↔ ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (ω : Fin (m + 1) → Ω),
      IsBalancedSeq A B → (∀ i : Fin (m + 1), SelStateDom σ (ω i) (A i)) →
        ∃ i : Fin (m + 1), SelStateDom σ (ω i) (B i) :=
  Iff.rfl

/-- Probabilistic soundness of `(Sc)` for any probability distribution $\mu$ at $t = 1/2$. -/
theorem selSc_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) :
    SelSc (stableRevisionOp μ (1 / 2)) := by
  intro m A B ω hbal hall
  by_contra! hnone
  have hlt : (∑ i : Fin (m + 1), eventProb μ (A i)) < ∑ i : Fin (m + 1), μ (ω i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      ((selStateDom_stableRevisionOp_half_iff hμ (ω i) (A i)).mp (hall i)).2
  have hle : (∑ i : Fin (m + 1), μ (ω i)) ≤ ∑ i : Fin (m + 1), eventProb μ (B i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hmem : ω i ∈ B i
    · exact single_le_eventProb hμ.nonneg hmem
    · have hni := hnone i
      rw [selStateDom_stableRevisionOp_half_iff hμ, not_and] at hni
      exact not_lt.mp (hni hmem)
  linarith [sum_eventProb_eq_of_isBalancedSeq μ hbal]

/-! ### Section 4.3: Selection-Induced Dominance Order $\succcurlyeq^\ast_\sigma$ -/

/-- Set-level strict dominance $A \succ_\sigma B$: $A = \{\omega\}$ for some $\omega \in \Omega$
with $\omega \succ_\sigma B$. -/
@[expose]
def SelDomStrict (σ : Set Ω → Set Ω) (A B : Set Ω) : Prop :=
  ∃ ω : Ω, A = {ω} ∧ SelStateDom σ ω B

lemma selDomStrict_def (σ : Set Ω → Set Ω) (A B : Set Ω) :
    SelDomStrict σ A B = ∃ ω : Ω, A = {ω} ∧ SelStateDom σ ω B := by
  rfl

lemma selDomStrict_iff {σ : Set Ω → Set Ω} {A B : Set Ω} :
    SelDomStrict σ A B ↔ ∃ ω : Ω, A = {ω} ∧ SelStateDom σ ω B :=
  Iff.rfl

@[simp]
lemma selDomStrict_singleton_iff {σ : Set Ω → Set Ω} {ω : Ω} {B : Set Ω} :
    SelDomStrict σ {ω} B ↔ SelStateDom σ ω B :=
  ⟨fun ⟨_, hx, hdom⟩ ↦ (Set.singleton_eq_singleton_iff.mp hx.symm) ▸ hdom,
    fun hdom ↦ ⟨ω, rfl, hdom⟩⟩

/-- Set-level weak non-dominance $A \succeq_\sigma B$: $B = \{\omega\}$ for some $\omega \in \Omega$
such that $\omega \not\succ_\sigma A$. -/
@[expose]
def SelDomWeak (σ : Set Ω → Set Ω) (A B : Set Ω) : Prop :=
  ∃ ω : Ω, B = {ω} ∧ ¬ SelStateDom σ ω A

lemma selDomWeak_def (σ : Set Ω → Set Ω) (A B : Set Ω) :
    SelDomWeak σ A B = ∃ ω : Ω, B = {ω} ∧ ¬ SelStateDom σ ω A := by
  rfl

lemma selDomWeak_iff {σ : Set Ω → Set Ω} {A B : Set Ω} :
    SelDomWeak σ A B ↔ ∃ ω : Ω, B = {ω} ∧ ¬ SelStateDom σ ω A :=
  Iff.rfl

@[simp]
lemma selDomWeak_singleton_iff {σ : Set Ω → Set Ω} {A : Set Ω} {ω : Ω} :
    SelDomWeak σ A {ω} ↔ ¬ SelStateDom σ ω A :=
  ⟨fun ⟨_, hx, hnot⟩ ↦ (Set.singleton_eq_singleton_iff.mp hx.symm) ▸ hnot,
    fun hnot ↦ ⟨ω, rfl, hnot⟩⟩

/-- Combined selection dominance $A \succcurlyeq^\ast_\sigma B \iff A \succ_\sigma B \lor
A \succeq_\sigma B$. -/
@[expose]
def SelDomStar (σ : Set Ω → Set Ω) (A B : Set Ω) : Prop :=
  SelDomStrict σ A B ∨ SelDomWeak σ A B

lemma selDomStar_def (σ : Set Ω → Set Ω) (A B : Set Ω) :
    SelDomStar σ A B = (SelDomStrict σ A B ∨ SelDomWeak σ A B) := by
  rfl

lemma selDomStar_iff {σ : Set Ω → Set Ω} {A B : Set Ω} :
    SelDomStar σ A B ↔ SelDomStrict σ A B ∨ SelDomWeak σ A B :=
  Iff.rfl

lemma selDomStrict_irrefl (σ : Set Ω → Set Ω) (A : Set Ω) : ¬ SelDomStrict σ A A := by
  rintro ⟨ω, rfl, hdom⟩
  exact (selStateDom_iff.mp hdom).1 (Set.mem_singleton ω)

/-- Property `(A1)` for selection dominance: $A \preccurlyeq^\ast_\sigma B \Rightarrow
\neg (A \succ_\sigma B)$. -/
theorem notLtOfGe_selDom (σ : Set Ω → Set Ω) :
    NotLtOfGe (fun A B ↦ SelDomStrict σ B A) (fun A B ↦ SelDomStar σ B A) := by
  rw [notLtOfGe_iff]
  rintro B A hBA ⟨a, rfl, haB⟩
  rcases hBA with ⟨b, rfl, hbA⟩ | ⟨x, hx, hnot⟩
  · have hne : a ≠ b := fun h ↦ (selStateDom_iff.mp haB).1 (h ▸ Set.mem_singleton b)
    have h1 := (selStateDom_iff.mp haB).2
    have h2 := (selStateDom_iff.mp hbA).2
    rw [Set.union_comm] at h2
    have hab : ({a} : Set Ω) = {b} := h1.symm.trans h2
    exact hne (Set.singleton_eq_singleton_iff.mp hab)
  · have hxa : x = a := Set.singleton_eq_singleton_iff.mp hx.symm
    exact hnot (hxa ▸ haB)

/-- Property `(A2)` for selection dominance: $A \prec_\sigma B \Rightarrow
A \preccurlyeq^\ast_\sigma B$. -/
theorem compA1_selDom (σ : Set Ω → Set Ω) :
    CompA1 (fun A B ↦ SelDomStrict σ B A) (fun A B ↦ SelDomStar σ B A) :=
  fun _ _ h ↦ Or.inl h

/-- Scott's balanced cancellation axiom `(Scott)` for $\succcurlyeq^\ast_\sigma$: if $A \equiv_0 B$
and $A_i \succcurlyeq^\ast_\sigma B_i$ for all $i \le m$, then $B_i \succcurlyeq^\ast_\sigma A_i$
for all $i \le m$. -/
@[expose]
def SatisfiesSelScott (σ : Set Ω → Set Ω) : Prop :=
  SatisfiesJointScott (fun A B ↦ SelDomStar σ B A)

lemma satisfiesSelScott_def (σ : Set Ω → Set Ω) :
    SatisfiesSelScott σ = SatisfiesJointScott (fun A B ↦ SelDomStar σ B A) := by
  rfl

lemma satisfiesSelScott_iff {σ : Set Ω → Set Ω} :
    SatisfiesSelScott σ ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
        IsBalancedSeq A B → (∀ i : Fin (m + 1), SelDomStar σ (A i) (B i)) →
          ∀ i : Fin (m + 1), SelDomStar σ (B i) (A i) := by
  rfl

private lemma eventProb_le_of_selDomStar_half [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {A B : Set Ω} (h : SelDomStar (stableRevisionOp μ (1 / 2)) A B) :
    eventProb μ B ≤ eventProb μ A := by
  rcases h with ⟨a, rfl, ha⟩ | ⟨b, rfl, hnot⟩
  · rw [eventProb_singleton]
    exact ((selStateDom_stableRevisionOp_half_iff hμ a B).mp ha).2.le
  · rw [eventProb_singleton]
    by_cases hbA : b ∈ A
    · exact single_le_eventProb hμ.nonneg hbA
    · rw [selStateDom_stableRevisionOp_half_iff hμ, not_and] at hnot
      exact not_lt.mp (hnot hbA)

private lemma sum_indicator_eq_sum_occCount [Fintype Ω] {m : ℕ} (A : Fin (m + 1) → Set Ω)
    [∀ i, DecidablePred (· ∈ A i)] :
    (∑ i : Fin (m + 1), (Finset.univ.filter (· ∈ A i)).card) = ∑ ω : Ω, occCount A ω := by
  have hlhs : ∀ i : Fin (m + 1),
      (Finset.univ.filter (· ∈ A i)).card = ∑ ω : Ω, if ω ∈ A i then 1 else 0 := fun i ↦ by
    rw [Finset.card_filter]
  simp_rw [hlhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [occCount_def]

/-- Probabilistic soundness of `(Scott)` for $\succcurlyeq^\ast_\sigma$ at threshold $t = 1/2$
under any regular probability distribution $\mu$. -/
theorem satisfiesSelScott_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) :
    SatisfiesSelScott (stableRevisionOp μ (1 / 2)) := by
  let σ := stableRevisionOp μ (1 / 2)
  rw [satisfiesSelScott_iff]
  intro m A B hbal hall
  have hsum_eq : (∑ i : Fin (m + 1), eventProb μ (A i)) = ∑ i : Fin (m + 1), eventProb μ (B i) :=
    sum_eventProb_eq_of_isBalancedSeq μ hbal
  have hle_each : ∀ i : Fin (m + 1), eventProb μ (B i) ≤ eventProb μ (A i) :=
    fun i ↦ eventProb_le_of_selDomStar_half hμ.isProbDist (hall i)
  have heq_each : ∀ i : Fin (m + 1), eventProb μ (B i) = eventProb μ (A i) := fun i ↦ by
    by_contra hne
    have hlt_i : eventProb μ (B i) < eventProb μ (A i) := lt_of_le_of_ne (hle_each i) hne
    have hlt_sum : (∑ j : Fin (m + 1), eventProb μ (B j)) < ∑ j : Fin (m + 1), eventProb μ (A j) :=
      Finset.sum_lt_sum (fun j _ ↦ hle_each j) ⟨i, Finset.mem_univ i, hlt_i⟩
    linarith
  have hno_strict : ∀ i : Fin (m + 1), ¬ SelDomStrict σ (A i) (B i) := by
    rintro i ⟨a, ha, hdom⟩
    have hlt := ((selStateDom_stableRevisionOp_half_iff hμ.isProbDist a (B i)).mp hdom).2
    have heq := heq_each i
    rw [ha, eventProb_singleton] at heq
    linarith
  have hB_sing : ∀ i : Fin (m + 1), ∃ b : Ω, B i = {b} := fun i ↦ by
    rcases hall i with hs | ⟨b, hb, _⟩
    · exact False.elim (hno_strict i hs)
    · exact ⟨b, hb⟩
  have hA_ne : ∀ i : Fin (m + 1), (A i).Nonempty := fun i ↦ by
    obtain ⟨b, hb⟩ := hB_sing i
    have heq := heq_each i
    rw [hb, eventProb_singleton] at heq
    exact (eventProb_pos_iff hμ (A i)).mp (heq ▸ hμ.pos b)
  have hA_sing : ∀ i : Fin (m + 1), ∃ a : Ω, A i = {a} := by
    classical
    have hB_card : ∀ i : Fin (m + 1), (Finset.univ.filter (· ∈ B i)).card = 1 := fun i ↦ by
      obtain ⟨b, hb⟩ := hB_sing i
      have hflt : Finset.univ.filter (· ∈ B i) = {b} := by
        ext x
        simp [hb]
      rw [hflt, Finset.card_singleton]
    have hA_ge : ∀ i : Fin (m + 1), 1 ≤ (Finset.univ.filter (· ∈ A i)).card := fun i ↦ by
      obtain ⟨a, ha⟩ := hA_ne i
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hsum_cards :
        (∑ i : Fin (m + 1), (Finset.univ.filter (· ∈ A i)).card) = m + 1 := by
      rw [sum_indicator_eq_sum_occCount A, show (∑ ω : Ω, occCount A ω) = ∑ ω : Ω, occCount B ω from
        Finset.sum_congr rfl fun ω _ ↦ hbal ω, ← sum_indicator_eq_sum_occCount B]
      simp [hB_card]
    intro i
    have hcard1 : (Finset.univ.filter (· ∈ A i)).card = 1 := by
      by_contra hne
      have hgt : 1 < (Finset.univ.filter (· ∈ A i)).card := lt_of_le_of_ne (hA_ge i) (Ne.symm hne)
      have hlt_sum : m + 1 < ∑ j : Fin (m + 1), (Finset.univ.filter (· ∈ A j)).card := by
        calc
          m + 1 = ∑ _j : Fin (m + 1), 1 := by simp
          _ < ∑ j : Fin (m + 1), (Finset.univ.filter (· ∈ A j)).card :=
            Finset.sum_lt_sum (fun j _ ↦ hA_ge j) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨a, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · have hmem : x ∈ Finset.univ.filter (· ∈ A i) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rwa [ha, Finset.mem_singleton] at hmem
    · rw [Set.mem_singleton_iff.mp hx]
      have hmem : a ∈ Finset.univ.filter (· ∈ A i) := by rw [ha]; exact Finset.mem_singleton_self a
      exact (Finset.mem_filter.mp hmem).2
  intro i
  obtain ⟨a, ha⟩ := hA_sing i
  rw [ha]
  refine Or.inr (selDomWeak_singleton_iff.mpr fun hdom ↦ ?_)
  have hlt := ((selStateDom_stableRevisionOp_half_iff hμ.isProbDist a (B i)).mp hdom).2
  have heq := heq_each i
  rw [ha, eventProb_singleton] at heq
  linarith

/-- Any selection function satisfying `(S1)`, `(S2)`, and `(Scott)` on a finite nonempty state space
admits a regular probability distribution agreeing with $\sigma$ on all state-versus-event dominance
comparisons $\omega \succ_\sigma X$. -/
lemma exists_regular_stateDom_rep_of_s1_s2_scott [Fintype Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (hScott : SatisfiesSelScott σ) :
    ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧
      ∀ (ω : Ω) (X : Set Ω), SelStateDom σ ω X ↔ SelStateDom (stableRevisionOp μ (1 / 2)) ω X := by
  have hA0 : AtomPos (fun A B ↦ SelDomStrict σ B A) := fun ω ↦
    selDomStrict_singleton_iff.mpr (selStateDom_empty h1 h2 ω)
  obtain ⟨μ, hμ, hlt, hle⟩ := jointlyRegularlyRepresentable_of_satisfiesJointScott
    hA0 (notLtOfGe_selDom σ) (compA1_selDom σ) hScott
  refine ⟨μ, hμ, fun ω X ↦ ?_⟩
  rw [selStateDom_stableRevisionOp_half_iff hμ.isProbDist]
  refine ⟨fun hdom ↦ ⟨(selStateDom_iff.mp hdom).1, ?_⟩, fun ⟨hωX, hgt⟩ ↦ ?_⟩
  · simpa using hlt X {ω} (selDomStrict_singleton_iff.mpr hdom)
  · by_contra hnot
    have hweak : SelDomStar σ X {ω} := Or.inr (selDomWeak_singleton_iff.mpr hnot)
    have hle_ω : μ ω ≤ eventProb μ X := by simpa using hle {ω} X hweak
    linarith

/-- Any selection function satisfying `(S1)`, `(S2)`, and `(Scott)` on a finite nonempty state space
satisfies `(M1)`. -/
theorem selM1_of_s1_s2_scott [Finite Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (hScott : SatisfiesSelScott σ) : SelM1 σ := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scott h1 h2 hScott
  intro ω X Y hωX hYX
  rw [heq] at hωX ⊢
  exact selM1_stableRevisionOp hμ le_rfl (by norm_num) ω X Y hωX hYX

/-- Any selection function satisfying `(S1)`, `(S2)`, and `(Scott)` on a finite nonempty state space
satisfies `(M2)`. -/
theorem selM2_of_s1_s2_scott [Finite Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (hScott : SatisfiesSelScott σ) : SelM2 σ := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scott h1 h2 hScott
  intro ω v X Y hωX hvX hvY
  rw [heq] at hωX hvY ⊢
  exact selM2_stableRevisionOp hμ le_rfl (by norm_num) ω v X Y hωX hvX hvY

/-- Any selection function satisfying `(S1)`, `(S2)`, and `(Scott)` on a finite nonempty state space
satisfies `(M3)`. -/
theorem selM3_of_s1_s2_scott [Finite Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (hScott : SatisfiesSelScott σ) : SelM3 σ := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scott h1 h2 hScott
  intro ω₁ ω₂ B₁ B₂ hdisj hn1 hn2 ω hω
  rw [heq] at hn1 hn2 hω ⊢
  exact selM3_stableRevisionOp hμ ω₁ ω₂ B₁ B₂ hdisj hn1 hn2 ω hω

/-- Any selection function satisfying `(S1)`, `(S2)`, and `(Scott)` on a finite nonempty state space
satisfies `(M4)`. -/
theorem selM4_of_s1_s2_scott [Finite Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (hScott : SatisfiesSelScott σ) : SelM4 σ := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scott h1 h2 hScott
  rintro v₁ v₂ ⟨X, ω, hv₂X, hn, hd⟩
  rw [heq] at hn hd ⊢
  exact selM4_stableRevisionOp hμ v₁ v₂ ⟨X, ω, hv₂X, hn, hd⟩

/-- Any selection function satisfying `(S1)`, `(S2)`, and `(Scott)` on a finite nonempty state space
satisfies `(Sc)`. -/
theorem selSc_of_s1_s2_scott [Finite Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (hScott : SatisfiesSelScott σ) : SelSc σ := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scott h1 h2 hScott
  intro m A B ω hbal hall
  obtain ⟨i, hi⟩ := selSc_stableRevisionOp hμ.isProbDist m A B ω hbal fun i ↦ (heq _ _).mp (hall i)
  exact ⟨i, (heq _ _).mpr hi⟩

/-- **Representation theorem for selection structures at threshold $t = 1/2$.** On a finite nonempty
state space $\Omega$, a selection function $\sigma : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$ is
regularly representable at threshold $t = 1/2$ if and only if $\sigma$ satisfies `(S1)`, `(S2)`,
`(S3)`, `(S4)`, and `(Scott)` on $\succcurlyeq^\ast_\sigma$. -/
theorem isRegularRepresentableSelection_half_iff [Fintype Ω] [Nonempty Ω] (σ : Set Ω → Set Ω) :
    IsRegularRepresentableSelection (1 / 2) σ ↔
      SelS1 σ ∧ SelS2 σ ∧ SelS3 σ ∧ SelS4 σ ∧ SatisfiesSelScott σ := by
  constructor
  · rintro ⟨μ, hμ, hrep⟩
    have hfun : σ = stableRevisionOp μ (1 / 2) := funext (representsSelection_iff.mp hrep)
    subst hfun
    have ht0 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
    have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
    exact ⟨(selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ,
      selS2_stableRevisionOp hμ.isProbDist ht0 ht1,
      selS3_stableRevisionOp hμ.isProbDist ht0 ht1,
      selS4_stableRevisionOp hμ.isProbDist ht0 ht1,
      satisfiesSelScott_stableRevisionOp hμ⟩
  · rintro ⟨h1, h2, h3, h4, hScott⟩
    obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scott h1 h2 hScott
    have ht0 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
    have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
    let σ' := stableRevisionOp μ (1 / 2)
    have h1' : SelS1 σ' :=
      (selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ
    have h2' : SelS2 σ' := selS2_stableRevisionOp hμ.isProbDist ht0 ht1
    have h3' : SelS3 σ' := selS3_stableRevisionOp hμ.isProbDist ht0 ht1
    have h4' : SelS4 σ' := selS4_stableRevisionOp hμ.isProbDist ht0 ht1
    refine ⟨μ, hμ, representsSelection_iff.mpr fun A ↦ ?_⟩
    have hpair : ∀ (Y : Set Ω) (x : Ω), x ∉ Y → (σ (Y ∪ {x}) = {x} ↔ σ' (Y ∪ {x}) = {x}) := by
      intro Y x hxY
      have hdom := heq x Y
      rwa [selStateDom_iff, selStateDom_iff, and_iff_right hxY, and_iff_right hxY] at hdom
    have hchar := (sel_apply_eq_iff_of_s1_s4 h1 h2 h3 h4 A (σ' A)).mpr ?_
    · exact hchar
    · obtain ⟨hsub, hne, hi, hii⟩ := (sel_apply_eq_iff_of_s1_s4 h1' h2' h3' h4' A (σ' A)).mp rfl
      refine ⟨hsub, hne, fun b hb ↦ ?_, fun X hX hXne ↦ ?_⟩
      · exact (hpair (A \ σ' A) b (fun h ↦ h.2 hb)).mpr (hi b hb)
      · obtain ⟨x, hxX, hxne⟩ := hii X hX hXne
        exact ⟨x, hxX, fun hxeq ↦ hxne ((hpair (A \ X) x (fun h ↦ h.2 hxX)).mp hxeq)⟩

/-- Any selection function satisfying `(S1)`--`(S4)` and `(Scott)` on a finite nonempty state space
satisfies `(S5)` (`main.tex:1084` fn 14). -/
theorem selS5_of_s1_s4_scott [Finite Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (h3 : SelS3 σ) (h4 : SelS4 σ) (hScott : SatisfiesSelScott σ) :
    SelS5 σ := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨μ, hμ, hrep⟩ := (isRegularRepresentableSelection_half_iff σ).mpr ⟨h1, h2, h3, h4, hScott⟩
  have hfun : σ = stableRevisionOp μ (1 / 2) := funext (representsSelection_iff.mp hrep)
  exact hfun ▸ selS5_stableRevisionOp hμ.isProbDist le_rfl (by norm_num)

/-- Counterexample on `Fin 5` showing that `(S1)`, `(S2)`, and `(Scott)` on
$\succcurlyeq^\ast_\sigma$ alone do not entail `(S5)` without `(S3)` and `(S4)` (`main.tex:1084`
fn 14), because $\succcurlyeq^\ast_\sigma$ inspects only singleton selections. -/
theorem counterexample_s1_s2_scott_not_selS5 :
    ∃ σ : Set (Fin 5) → Set (Fin 5),
      SelS1 σ ∧ SelS2 σ ∧ SatisfiesSelScott σ ∧ ¬ SelS5 σ := by
  classical
  let σ : Set (Fin 5) → Set (Fin 5) := fun X ↦
    if X = {0, 1, 2, 3} then {0, 1} else if X = {2, 3, 4} then {2, 3} else X
  let μ : Fin 5 → ℝ := fun _ ↦ 1 / 5
  have hμ : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff]
    exact ⟨⟨fun _ ↦ by norm_num [μ], by simp [μ]⟩, fun _ ↦ by norm_num [μ]⟩
  have h234_ne : ({2, 3, 4} : Set (Fin 5)) ≠ {0, 1, 2, 3} := fun h ↦ by
    have := (Set.ext_iff.mp h 4).mp (by simp); simp at this
  have hdom_iff : ∀ (ω : Fin 5) (Y : Set (Fin 5)),
      SelStateDom σ ω Y ↔ SelStateDom (stableRevisionOp μ (1 / 2)) ω Y := fun ω Y ↦ by
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · have h01 : ({ω} : Set (Fin 5)) ≠ {0, 1, 2, 3} := fun h ↦ by
        have h0 := (Set.ext_iff.mp h 0).mpr (by simp)
        have h1 := (Set.ext_iff.mp h 1).mpr (by simp)
        exact absurd (h0.trans h1.symm) (by decide)
      have h23 : ({ω} : Set (Fin 5)) ≠ {2, 3, 4} := fun h ↦ by
        have h2 := (Set.ext_iff.mp h 2).mpr (by simp)
        have h3 := (Set.ext_iff.mp h 3).mpr (by simp)
        exact absurd (h2.trans h3.symm) (by decide)
      rw [selStateDom_iff, Set.empty_union, selStateDom_stableRevisionOp_half_iff hμ.isProbDist,
        eventProb_empty]
      simp [σ, h01, h23, hμ.pos ω]
    · rw [selStateDom_stableRevisionOp_half_iff hμ.isProbDist]
      refine iff_of_false (fun ⟨hωY, hσ⟩ ↦ ?_) (fun ⟨_, hlt⟩ ↦ ?_)
      · by_cases hA : Y ∪ {ω} = {0, 1, 2, 3}
        · simp only [σ, hA, ↓reduceIte] at hσ
          have h0 : (0 : Fin 5) = ω := Set.mem_singleton_iff.mp (hσ ▸ by simp)
          have h1 : (1 : Fin 5) = ω := Set.mem_singleton_iff.mp (hσ ▸ by simp)
          exact absurd (h0.trans h1.symm) (by decide)
        · by_cases hB : Y ∪ {ω} = {2, 3, 4}
          · simp only [σ, hB, h234_ne, ↓reduceIte] at hσ
            have h2 : (2 : Fin 5) = ω := Set.mem_singleton_iff.mp (hσ ▸ by simp)
            have h3 : (3 : Fin 5) = ω := Set.mem_singleton_iff.mp (hσ ▸ by simp)
            exact absurd (h2.trans h3.symm) (by decide)
          · simp only [σ, hA, hB, ↓reduceIte] at hσ
            have hyω : y = ω := Set.mem_singleton_iff.mp (hσ ▸ Set.mem_union_left _ hy)
            exact hωY (hyω ▸ hy)
      · have hle := single_le_eventProb hμ.nonneg hy
        dsimp [μ] at hle hlt; linarith
  have hstar_eq : SelDomStar σ = SelDomStar (stableRevisionOp μ (1 / 2)) := by
    ext A B; simp only [selDomStar_iff, selDomStrict_iff, selDomWeak_iff, hdom_iff]
  refine ⟨σ, fun X hX ↦ ?_, fun X z hz ↦ ?_, ?_, fun h5 ↦ ?_⟩
  · by_cases hA : X = {0, 1, 2, 3}
    · simp only [σ, hA, ↓reduceIte] at hX
      exact False.elim (Set.notMem_empty (0 : Fin 5) (by rw [← hX]; simp))
    · by_cases hB : X = {2, 3, 4}
      · simp only [σ, hB, h234_ne, ↓reduceIte] at hX
        exact False.elim (Set.notMem_empty (2 : Fin 5) (by rw [← hX]; simp))
      · simpa [σ, hA, hB] using hX
  · by_cases hA : X = {0, 1, 2, 3}
    · subst hA; simp only [σ, ↓reduceIte] at hz; rcases hz with rfl | h1 <;> simp_all
    · by_cases hB : X = {2, 3, 4}
      · subst hB; simp only [σ, h234_ne, ↓reduceIte] at hz; rcases hz with rfl | h3 <;> simp_all
      · simpa [σ, hA, hB] using hz
  · rw [satisfiesSelScott_iff, hstar_eq, ← satisfiesSelScott_iff]
    exact satisfiesSelScott_stableRevisionOp hμ
  · have hAB : ({0, 1} : Set (Fin 5)) ∪ {2, 3} = {0, 1, 2, 3} := by ext z; fin_cases z <;> simp
    have hBC : ({2, 3} : Set (Fin 5)) ∪ {4} = {2, 3, 4} := by ext z; fin_cases z <;> simp
    have hAC : ({0, 1} : Set (Fin 5)) ∪ {4} = {0, 1, 4} := by ext z; fin_cases z <;> simp
    have hdAB : Disjoint ({0, 1} : Set (Fin 5)) {2, 3} := by
      rw [Set.disjoint_left]; intro z hz; rcases hz with rfl | h1 <;> simp_all
    have hdBC : Disjoint ({2, 3} : Set (Fin 5)) {4} := by
      rw [Set.disjoint_left]; intro z hz; rcases hz with rfl | h3 <;> simp_all
    have hdAC : Disjoint ({0, 1} : Set (Fin 5)) {4} := by
      rw [Set.disjoint_left]; intro z hz; rcases hz with rfl | h1 <;> simp_all
    have hsub := h5 {0, 1} {2, 3} {4} hdAB hdBC hdAC
      (by simp [σ, hAB]) (by simp [σ, hBC, h234_ne])
    have hne1 : ({0, 1, 4} : Set (Fin 5)) ≠ {0, 1, 2, 3} := fun h ↦ by
      have := (Set.ext_iff.mp h 4).mp (by simp); simp at this
    have hne2 : ({0, 1, 4} : Set (Fin 5)) ≠ {2, 3, 4} := fun h ↦ by
      have := (Set.ext_iff.mp h 0).mp (by simp); simp at this
    rw [hAC] at hsub; simp only [σ, hne1, hne2, ↓reduceIte] at hsub
    have : (4 : Fin 5) ∈ ({0, 1} : Set (Fin 5)) := hsub (by simp)
    simp at this

/-! ### Section 4.7 Core Definitions: $(p, q)$-Balanced Sequences and `(Scott[t])` -/

/-- Count of indices $i$ with $\omega \in A_i$ and $A_i \succ_\sigma B_i$. -/
@[expose]
noncomputable def occStrictA {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) : ℕ := by
  classical exact ∑ i : Fin n, if ω ∈ A i ∧ SelDomStrict σ (A i) (B i) then 1 else 0

lemma occStrictA_def {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) :
    occStrictA σ A B ω =
      by classical exact ∑ i : Fin n, if ω ∈ A i ∧ SelDomStrict σ (A i) (B i) then 1 else 0 := by
  rfl

/-- Count of indices $i$ with $\omega \in A_i$, $\neg (A_i \succ_\sigma B_i)$, and
$A_i \succeq_\sigma B_i$. -/
@[expose]
noncomputable def occWeakA {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact ∑ i : Fin n,
    if ω ∈ A i ∧ ¬ SelDomStrict σ (A i) (B i) ∧ SelDomWeak σ (A i) (B i) then 1 else 0

lemma occWeakA_def {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) :
    occWeakA σ A B ω = by
      classical
      exact ∑ i : Fin n,
        if ω ∈ A i ∧ ¬ SelDomStrict σ (A i) (B i) ∧ SelDomWeak σ (A i) (B i) then 1 else 0 := by
  rfl

/-- Count of indices $i$ with $\omega \in B_i$ and $A_i \succ_\sigma B_i$. -/
@[expose]
noncomputable def occStrictB {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) : ℕ := by
  classical exact ∑ i : Fin n, if ω ∈ B i ∧ SelDomStrict σ (A i) (B i) then 1 else 0

lemma occStrictB_def {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) :
    occStrictB σ A B ω =
      by classical exact ∑ i : Fin n, if ω ∈ B i ∧ SelDomStrict σ (A i) (B i) then 1 else 0 := by
  rfl

/-- Count of indices $i$ with $\omega \in B_i$, $\neg (A_i \succ_\sigma B_i)$, and
$A_i \succeq_\sigma B_i$. -/
@[expose]
noncomputable def occWeakB {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact ∑ i : Fin n,
    if ω ∈ B i ∧ ¬ SelDomStrict σ (A i) (B i) ∧ SelDomWeak σ (A i) (B i) then 1 else 0

lemma occWeakB_def {n : ℕ} (σ : Set Ω → Set Ω) (A B : Fin n → Set Ω) (ω : Ω) :
    occWeakB σ A B ω = by
      classical
      exact ∑ i : Fin n,
        if ω ∈ B i ∧ ¬ SelDomStrict σ (A i) (B i) ∧ SelDomWeak σ (A i) (B i) then 1 else 0 := by
  rfl

/-- Threshold-adjusted $(p, q)$-balancedness $A \equiv^t_0 B$ for $t = p / (p + q)$: for every
state $\omega \in \Omega$,
$q \cdot [\succ, A](\omega) + p \cdot [\succeq, A](\omega) =
p \cdot [\succ, B](\omega) + q \cdot [\succeq, B](\omega)$. -/
@[expose]
def IsTBalanced {n : ℕ} (σ : Set Ω → Set Ω) (p q : ℕ) (A B : Fin n → Set Ω) : Prop :=
  ∀ ω : Ω,
    q * occStrictA σ A B ω + p * occWeakA σ A B ω =
      p * occStrictB σ A B ω + q * occWeakB σ A B ω

lemma isTBalanced_def {n : ℕ} (σ : Set Ω → Set Ω) (p q : ℕ) (A B : Fin n → Set Ω) :
    IsTBalanced σ p q A B = ∀ ω : Ω,
      q * occStrictA σ A B ω + p * occWeakA σ A B ω =
        p * occStrictB σ A B ω + q * occWeakB σ A B ω := by
  rfl

lemma isTBalanced_iff {n : ℕ} {σ : Set Ω → Set Ω} {p q : ℕ} {A B : Fin n → Set Ω} :
    IsTBalanced σ p q A B ↔ ∀ ω : Ω,
      q * occStrictA σ A B ω + p * occWeakA σ A B ω =
        p * occStrictB σ A B ω + q * occWeakB σ A B ω :=
  Iff.rfl

/-- The parametric cancellation axiom `(Scott[t])` for ratio representation $t = p / (p + q)$: if
$A \equiv^t_0 B$ and $A_i \succcurlyeq^\ast_\sigma B_i$ for all $i < m$, then
$\neg (A_m \succ_\sigma B_m)$. -/
@[expose]
def SatisfiesScottT (σ : Set Ω → Set Ω) (p q : ℕ) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    IsTBalanced σ p q A B →
    (∀ i : Fin (m + 1), i < Fin.last m → SelDomStar σ (A i) (B i)) →
    ¬ SelDomStrict σ (A (Fin.last m)) (B (Fin.last m))

lemma satisfiesScottT_def (σ : Set Ω → Set Ω) (p q : ℕ) :
    SatisfiesScottT σ p q = ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
      IsTBalanced σ p q A B →
      (∀ i : Fin (m + 1), i < Fin.last m → SelDomStar σ (A i) (B i)) →
      ¬ SelDomStrict σ (A (Fin.last m)) (B (Fin.last m)) := by
  rfl

lemma satisfiesScottT_iff {σ : Set Ω → Set Ω} {p q : ℕ} :
    SatisfiesScottT σ p q ↔ ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
      IsTBalanced σ p q A B →
      (∀ i : Fin (m + 1), i < Fin.last m → SelDomStar σ (A i) (B i)) →
      ¬ SelDomStrict σ (A (Fin.last m)) (B (Fin.last m)) :=
  Iff.rfl

end Papers.arxiv_2509_02495
