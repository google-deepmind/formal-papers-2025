module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Weighted $k$-SAT Model, Flippability, and Log-Pseudo-Likelihood Definitions

This module defines the canonical model objects for the weighted $k$-SAT parameter estimation
problem of Galanis, Goldberg, and Zhang (`arXiv:2502.07135`), built on
`BooleanFunction.Literal`, `BooleanFunction.evalClause`, and `BooleanFunction.Term.HasDistinctVars`:

1. **$k$-CNF formulas and bounded-degree classes** (`§1.1`, `§1.4`): `KSATFormula`,
   `KSATFormula.varDegree`, `KSATFormula.InClass` ($\Phi_{n,k,d}$), `KSATFormula.Satisfies`,
   `KSATFormula.IsSatisfiable`, and `KSATFormula.emptyFormula`.
2. **Hamming weight and weighted $k$-SAT Gibbs measure** (`§1.1`, `(eq:model)`): `trueCount`
   ($m(\sigma)$), `falseCount` ($n - m(\sigma)$), `allTrue` ($\sigma^+$), `allFalse` ($\sigma^-$),
   `gibbsWeight`, `gibbsPartition`, `gibbsProb`, `gibbsEventProb`, `gibbsPMF`, and
   `gibbsExpectation`.
3. **Flippability and log-pseudo-likelihood** (`§2.1`, `§2.2`, `(eq:derivative F)`,
   `(eq: derivative F2)`, `(eq: GKK bound 3)`): `flipVar`, `KSATFormula.IsFlippable`,
   `flippableCount`, `flippableTrueCount`, `flippableFalseCount`, `logPseudoLikelihood`
   ($F(\beta; \sigma)$), `mpleGrad`, `mpleEst`, and `HasUniqueMPLE`, with exact derivative
   identities and global optimality.

## Main declarations

- `Papers.arxiv_2502_07135.KSATFormula`, `Papers.arxiv_2502_07135.KSATFormula.InClass`,
  `Papers.arxiv_2502_07135.KSATFormula.Satisfies`,
  `Papers.arxiv_2502_07135.KSATFormula.IsSatisfiable`: bounded-degree $k$-CNF formula class
  $\Phi_{n,k,d}$.
- `Papers.arxiv_2502_07135.trueCount`, `Papers.arxiv_2502_07135.falseCount`,
  `Papers.arxiv_2502_07135.gibbsPartition`, `Papers.arxiv_2502_07135.gibbsProb`,
  `Papers.arxiv_2502_07135.gibbsEventProb`, `Papers.arxiv_2502_07135.gibbsPMF`,
  `Papers.arxiv_2502_07135.gibbsExpectation`: weighted $k$-SAT Gibbs distribution.
- `Papers.arxiv_2502_07135.KSATFormula.IsFlippable`,
  `Papers.arxiv_2502_07135.flippableCount`,
  `Papers.arxiv_2502_07135.logPseudoLikelihood`, `Papers.arxiv_2502_07135.mpleGrad`,
  `Papers.arxiv_2502_07135.mpleEst`: flippable variables and maximum pseudo-likelihood estimator.

## Source correspondence

- `arxiv_sub3.tex`:
  - `§1.1`, `§1.4` (`(eq:model)`): `KSATFormula`, `KSATFormula.InClass`,
    `trueCount`, `gibbsProb`, `gibbsEventProb`, `gibbsPMF`.
  - `§2.1`, `§2.2` (`(eq:derivative F)`, `(eq: derivative F2)`,
    `(eq: GKK bound 3)`): `KSATFormula.IsFlippable`, `logPseudoLikelihood`, `mpleGrad`,
    `mpleGrad_eq_flippable`, `hasDerivAt_logPseudoLikelihood`, `hasDerivAt_mpleGrad`,
    `mpleEst_isGlobalMax`.

## Formalization Notes

- In `(eq: GKK bound 3)` (`arxiv_sub3.tex:402`) and `(eq: GKK bound 2)` (`arxiv_sub3.tex:387`), the
  source omits the minus sign on the second derivative of the concave log-pseudo-likelihood
  function; `hasDerivAt_mpleGrad` establishes the exact signed identity
  $-\frac{e^\beta}{(e^\beta + 1)^2} \sum_v e_v(\sigma)$.
-/

public section

namespace Papers.arxiv_2502_07135

open Finset BooleanFunction

/-! ### 1. $k$-CNF Formulas and Bounded-Degree Formula Class $\Phi_{n,k,d}$ -/

section Formulas

/-- The set of variable indices appearing in a disjunctive clause `c`. -/
def clauseVars {n : ℕ} (c : Finset (Literal n)) : Finset (Fin n) :=
  c.image Literal.var

/-- Definitional unfolding of `clauseVars`. -/
lemma clauseVars_def {n : ℕ} (c : Finset (Literal n)) :
    clauseVars c = c.image Literal.var := by rfl

/-- Membership characterization for `clauseVars`. -/
@[simp, grind =]
lemma mem_clauseVars_iff {n : ℕ} {c : Finset (Literal n)} {v : Fin n} :
    v ∈ clauseVars c ↔ ∃ l ∈ c, l.var = v := by
  rw [clauseVars_def]; exact Finset.mem_image

/-- A $k$-CNF formula $\Phi$ over $n$ Boolean variables (`Fin n`) whose clauses each contain
exact width $k$ and distinct variables (no repeated or complementary variable in a single
clause). -/
@[ext]
structure KSATFormula (n k : ℕ) where
  /-- The finite set of $k$-literal clauses of $\Phi$. -/
  clauses : Finset (Finset (Literal n))
  /-- Every clause in $\Phi$ has exact cardinality $k$. -/
  card_eq : ∀ c ∈ clauses, c.card = k
  /-- Every clause in $\Phi$ uses distinct variable indices. -/
  hasDistinctVars : ∀ c ∈ clauses, Term.HasDistinctVars c

/-- Decidable equality on `KSATFormula n k`. -/
instance instDecidableEqKSATFormula (n k : ℕ) : DecidableEq (KSATFormula n k) :=
  fun Φ₁ Φ₂ ↦
    if h : Φ₁.clauses = Φ₂.clauses then isTrue (KSATFormula.ext h)
    else isFalse (fun heq ↦ h (congrArg KSATFormula.clauses heq))

namespace KSATFormula

variable {n k : ℕ}

/-- Every clause of `Φ : KSATFormula n k` contains `k` distinct variables. -/
lemma card_clauseVars_eq {Φ : KSATFormula n k} {c : Finset (Literal n)} (hc : c ∈ Φ.clauses) :
    (clauseVars c).card = k := by
  rw [clauseVars_def, (Term.hasDistinctVars_iff_card_image_var c).mp (Φ.hasDistinctVars c hc),
    Φ.card_eq c hc]

/-- Satisfaction of `Φ : KSATFormula n k` by an assignment `σ : Fin n → Bool`. -/
def Satisfies (Φ : KSATFormula n k) (σ : Fin n → Bool) : Prop :=
  ∀ c ∈ Φ.clauses, evalClause c σ = true

/-- Definitional unfolding of `KSATFormula.Satisfies`. -/
lemma satisfies_def (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    Φ.Satisfies σ = ∀ c ∈ Φ.clauses, evalClause c σ = true := by rfl

/-- Characterization of `KSATFormula.Satisfies`. -/
@[simp, grind =]
lemma satisfies_iff {Φ : KSATFormula n k} {σ : Fin n → Bool} :
    Φ.Satisfies σ ↔ ∀ c ∈ Φ.clauses, evalClause c σ = true := by
  rw [satisfies_def]

/-- Decidability of `KSATFormula.Satisfies`. -/
instance instDecidableSatisfies (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    Decidable (Φ.Satisfies σ) :=
  decidable_of_iff (∀ c ∈ Φ.clauses, evalClause c σ = true) satisfies_iff.symm

/-- Satisfiability of `Φ : KSATFormula n k`. -/
def IsSatisfiable (Φ : KSATFormula n k) : Prop :=
  ∃ σ : Fin n → Bool, Φ.Satisfies σ

/-- Definitional unfolding of `KSATFormula.IsSatisfiable`. -/
lemma isSatisfiable_def (Φ : KSATFormula n k) :
    Φ.IsSatisfiable = ∃ σ : Fin n → Bool, Φ.Satisfies σ := by rfl

/-- Characterization of `KSATFormula.IsSatisfiable`. -/
@[simp, grind =]
lemma isSatisfiable_iff {Φ : KSATFormula n k} :
    Φ.IsSatisfiable ↔ ∃ σ : Fin n → Bool, Φ.Satisfies σ := by
  rw [isSatisfiable_def]

/-- Decidability of `KSATFormula.IsSatisfiable`. -/
instance instDecidableIsSatisfiable (Φ : KSATFormula n k) : Decidable Φ.IsSatisfiable :=
  decidable_of_iff (∃ σ : Fin n → Bool, Φ.Satisfies σ) isSatisfiable_iff.symm

/-- The degree of variable `v` in `Φ`, i.e. the number of clauses in `Φ` in which `v` appears
(positively or negated). -/
def varDegree (Φ : KSATFormula n k) (v : Fin n) : ℕ :=
  (Φ.clauses.filter (fun c ↦ v ∈ clauseVars c)).card

/-- Definitional unfolding of `KSATFormula.varDegree`. -/
lemma varDegree_def (Φ : KSATFormula n k) (v : Fin n) :
    Φ.varDegree v = (Φ.clauses.filter (fun c ↦ v ∈ clauseVars c)).card := by rfl

/-- Membership in the bounded-degree formula class $\Phi_{n,k,d}$: every variable appears in at
most `d` clauses of `Φ`. -/
def InClass (Φ : KSATFormula n k) (d : ℕ) : Prop :=
  ∀ v : Fin n, Φ.varDegree v ≤ d

/-- Definitional unfolding of `KSATFormula.InClass`. -/
lemma inClass_def (Φ : KSATFormula n k) (d : ℕ) :
    Φ.InClass d = ∀ v : Fin n, Φ.varDegree v ≤ d := by rfl

/-- Characterization of `KSATFormula.InClass`. -/
@[simp, grind =]
lemma inClass_iff {Φ : KSATFormula n k} {d : ℕ} :
    Φ.InClass d ↔ ∀ v : Fin n, Φ.varDegree v ≤ d := by
  rw [inClass_def]

/-- Monotonicity of `KSATFormula.InClass` in the degree bound `d`. -/
lemma InClass.mono {Φ : KSATFormula n k} {d₁ d₂ : ℕ} (h : Φ.InClass d₁) (hle : d₁ ≤ d₂) :
    Φ.InClass d₂ :=
  fun v ↦ (inClass_iff.mp h v).trans hle

/-- Double counting on variable incidences gives `k * Φ.clauses.card ≤ n * d` whenever
`Φ.InClass d`. -/
lemma mul_card_clauses_le {Φ : KSATFormula n k} {d : ℕ} (hd : Φ.InClass d) :
    k * Φ.clauses.card ≤ n * d := by
  have h1 : k * Φ.clauses.card = ∑ c ∈ Φ.clauses, (clauseVars c).card := by
    rw [Finset.sum_congr rfl fun c hc ↦ card_clauseVars_eq hc, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h2 : ∑ c ∈ Φ.clauses, (clauseVars c).card = ∑ v : Fin n, Φ.varDegree v := by
    simp_rw [varDegree_def, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp
  have h3 : ∑ v : Fin n, Φ.varDegree v ≤ n * d := by
    calc ∑ v : Fin n, Φ.varDegree v
      _ ≤ ∑ _v : Fin n, d := Finset.sum_le_sum fun v _ ↦ inClass_iff.mp hd v
      _ = n * d := by simp
  omega

/-- For any `Φ : KSATFormula n k` with `n < k`, `Φ` has no clauses. -/
lemma clauses_eq_empty_of_lt {Φ : KSATFormula n k} (hnk : n < k) : Φ.clauses = ∅ := by
  by_contra hne
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hle : (clauseVars c).card ≤ n :=
    (clauseVars c).card_le_univ.trans_eq (Fintype.card_fin n)
  rw [card_clauseVars_eq hc] at hle
  omega

/-- The empty $k$-CNF formula on `n` variables, with zero clauses. -/
def emptyFormula (n k : ℕ) : KSATFormula n k where
  clauses := ∅
  card_eq _ h := False.elim (Finset.notMem_empty _ h)
  hasDistinctVars _ h := False.elim (Finset.notMem_empty _ h)

/-- `emptyFormula` has `clauses = ∅`. -/
@[simp]
lemma emptyFormula_clauses (n k : ℕ) : (emptyFormula n k).clauses = ∅ := by rfl

/-- Every assignment satisfies `emptyFormula`. -/
lemma satisfies_emptyFormula (σ : Fin n → Bool) : (emptyFormula n k).Satisfies σ :=
  satisfies_iff.mpr fun _ hc ↦
    False.elim (by rw [emptyFormula_clauses] at hc; exact Finset.notMem_empty _ hc)

/-- `emptyFormula` is satisfiable for all `n, k`. -/
lemma isSatisfiable_emptyFormula (n k : ℕ) : (emptyFormula n k).IsSatisfiable :=
  isSatisfiable_iff.mpr ⟨fun _ ↦ true, satisfies_emptyFormula _⟩

/-- `emptyFormula` has variable degree `0` at every variable. -/
@[simp]
lemma varDegree_emptyFormula (v : Fin n) : (emptyFormula n k).varDegree v = 0 := by
  rw [varDegree_def, emptyFormula_clauses, Finset.filter_empty, Finset.card_empty]

/-- `emptyFormula` belongs to $\Phi_{n,k,d}$ for every degree bound `d`. -/
lemma emptyFormula_inClass (n k d : ℕ) : (emptyFormula n k).InClass d :=
  inClass_iff.mpr fun v ↦ by rw [varDegree_emptyFormula]; exact Nat.zero_le d

/-- Non-vacuity: for all `n, k, d`, there exists a satisfiable formula in $\Phi_{n,k,d}$. -/
theorem exists_isSatisfiable_inClass (n k d : ℕ) :
    ∃ Φ : KSATFormula n k, Φ.IsSatisfiable ∧ Φ.InClass d :=
  ⟨emptyFormula n k, isSatisfiable_emptyFormula n k, emptyFormula_inClass n k d⟩

end KSATFormula

end Formulas

/-! ### 2. Hamming Weights and Weighted $k$-SAT Gibbs Distribution -/

section GibbsModel

variable {n k : ℕ}

/-- The number $m(\sigma)$ of variables assigned `true` by $\sigma : \mathrm{Fin}\,n \to
\mathrm{Bool}$. -/
def trueCount (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ σ i = true)).card

/-- Definitional unfolding of `trueCount`. -/
lemma trueCount_def (σ : Fin n → Bool) :
    trueCount σ = (Finset.univ.filter (fun i : Fin n ↦ σ i = true)).card := by rfl

/-- The number $n - m(\sigma)$ of variables assigned `false` by $\sigma$. -/
def falseCount (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card

/-- Definitional unfolding of `falseCount`. -/
lemma falseCount_def (σ : Fin n → Bool) :
    falseCount σ = (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card := by rfl

/-- The all-true assignment $\sigma^+ : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def allTrue (n : ℕ) : Fin n → Bool := fun _ ↦ true

/-- Definitional unfolding of `allTrue`. -/
lemma allTrue_def (n : ℕ) : allTrue n = fun _ ↦ true := by rfl

/-- Pointwise evaluation of `allTrue`. -/
@[simp, grind =]
lemma allTrue_apply (n : ℕ) (i : Fin n) : allTrue n i = true := by rw [allTrue_def]

/-- The all-false assignment $\sigma^- : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def allFalse (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional unfolding of `allFalse`. -/
lemma allFalse_def (n : ℕ) : allFalse n = fun _ ↦ false := by rfl

/-- Pointwise evaluation of `allFalse`. -/
@[simp, grind =]
lemma allFalse_apply (n : ℕ) (i : Fin n) : allFalse n i = false := by rw [allFalse_def]

/-- `trueCount σ + falseCount σ = n`. -/
@[simp]
lemma trueCount_add_falseCount (σ : Fin n → Bool) : trueCount σ + falseCount σ = n := by
  rw [trueCount_def, falseCount_def]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ σ i = true))
      (Finset.univ.filter (fun i : Fin n ↦ σ i = false)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact Bool.false_ne_true (h2.symm.trans h1)
  have hunion : Finset.univ.filter (fun i : Fin n ↦ σ i = true) ∪
      Finset.univ.filter (fun i : Fin n ↦ σ i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases σ i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- `trueCount σ ≤ n`. -/
lemma trueCount_le (σ : Fin n → Bool) : trueCount σ ≤ n := by
  have := trueCount_add_falseCount σ; omega

/-- `falseCount σ ≤ n`. -/
lemma falseCount_le (σ : Fin n → Bool) : falseCount σ ≤ n := by
  have := trueCount_add_falseCount σ; omega

/-- `falseCount σ = n - trueCount σ`. -/
lemma falseCount_eq (σ : Fin n → Bool) : falseCount σ = n - trueCount σ := by
  have := trueCount_add_falseCount σ; omega

/-- `trueCount (allTrue n) = n`. -/
@[simp]
lemma trueCount_allTrue (n : ℕ) : trueCount (allTrue n) = n := by
  simp [trueCount_def]

/-- `falseCount (allTrue n) = 0`. -/
@[simp]
lemma falseCount_allTrue (n : ℕ) : falseCount (allTrue n) = 0 := by
  simp [falseCount_eq]

/-- `falseCount (allFalse n) = n`. -/
@[simp]
lemma falseCount_allFalse (n : ℕ) : falseCount (allFalse n) = n := by
  simp [falseCount_def]

/-- `trueCount (allFalse n) = 0`. -/
@[simp]
lemma trueCount_allFalse (n : ℕ) : trueCount (allFalse n) = 0 := by
  have h := trueCount_add_falseCount (allFalse n)
  rw [falseCount_allFalse] at h
  omega

/-- `trueCount σ = n` iff `σ = allTrue n`. -/
@[simp]
lemma trueCount_eq_iff_allTrue {σ : Fin n → Bool} : trueCount σ = n ↔ σ = allTrue n := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ trueCount_allTrue n⟩
  have hsub : Finset.univ.filter (fun j : Fin n ↦ σ j = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← trueCount_def, h, Fintype.card_fin])
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ σ j = true) := by
    rw [hsub]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- `falseCount σ = n` iff `σ = allFalse n`. -/
@[simp]
lemma falseCount_eq_iff_allFalse {σ : Fin n → Bool} : falseCount σ = n ↔ σ = allFalse n := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ falseCount_allFalse n⟩
  have hsub : Finset.univ.filter (fun j : Fin n ↦ σ j = false) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← falseCount_def, h, Fintype.card_fin])
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ σ j = false) := by
    rw [hsub]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- If `σ ≠ allTrue n`, then `falseCount σ ≥ 1`. -/
lemma one_le_falseCount_of_ne_allTrue {σ : Fin n → Bool} (h : σ ≠ allTrue n) :
    1 ≤ falseCount σ := by
  have hlt : trueCount σ < n :=
    lt_of_le_of_ne (trueCount_le σ) (fun heq ↦ h (trueCount_eq_iff_allTrue.mp heq))
  rw [falseCount_eq]; omega

/-- If `σ ≠ allFalse n`, then `trueCount σ ≥ 1`. -/
lemma one_le_trueCount_of_ne_allFalse {σ : Fin n → Bool} (h : σ ≠ allFalse n) :
    1 ≤ trueCount σ := by
  have hlt : falseCount σ < n :=
    lt_of_le_of_ne (falseCount_le σ) (fun heq ↦ h (falseCount_eq_iff_allFalse.mp heq))
  have := trueCount_add_falseCount σ; omega

/-- Complementing every Boolean coordinate swaps `trueCount` and `falseCount`. -/
@[simp]
lemma trueCount_comp_not (σ : Fin n → Bool) : trueCount (fun i ↦ !σ i) = falseCount σ := by
  simp [trueCount_def, falseCount_def]

/-- Complementing every Boolean coordinate swaps `falseCount` and `trueCount`. -/
@[simp]
lemma falseCount_comp_not (σ : Fin n → Bool) : falseCount (fun i ↦ !σ i) = trueCount σ := by
  simp [trueCount_def, falseCount_def]

/-- Unnormalized Gibbs weight $e^{\beta m(\sigma)}$ of an assignment $\sigma$. -/
noncomputable def gibbsWeight (β : ℝ) (σ : Fin n → Bool) : ℝ :=
  Real.exp (β * (trueCount σ : ℝ))

/-- Definitional unfolding of `gibbsWeight`. -/
lemma gibbsWeight_def (β : ℝ) (σ : Fin n → Bool) :
    gibbsWeight β σ = Real.exp (β * (trueCount σ : ℝ)) := by rfl

/-- `gibbsWeight β σ` is strictly positive. -/
@[simp]
lemma gibbsWeight_pos (β : ℝ) (σ : Fin n → Bool) : 0 < gibbsWeight β σ := by
  rw [gibbsWeight_def]; exact Real.exp_pos _

/-- Partition function $Z(\beta; \Phi) := \sum_{\sigma \models \Phi} e^{\beta m(\sigma)}$. -/
noncomputable def gibbsPartition (Φ : KSATFormula n k) (β : ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, if Φ.Satisfies σ then gibbsWeight β σ else 0

/-- Definitional unfolding of `gibbsPartition`. -/
lemma gibbsPartition_def (Φ : KSATFormula n k) (β : ℝ) :
    gibbsPartition Φ β = ∑ σ : Fin n → Bool, if Φ.Satisfies σ then gibbsWeight β σ else 0 := by
  rfl

/-- `gibbsPartition Φ β` is nonnegative. -/
lemma gibbsPartition_nonneg (Φ : KSATFormula n k) (β : ℝ) : 0 ≤ gibbsPartition Φ β := by
  rw [gibbsPartition_def]
  exact Finset.sum_nonneg fun σ _ ↦ by split_ifs <;> [exact (gibbsWeight_pos β σ).le; exact le_rfl]

/-- `gibbsPartition Φ β` is strictly positive whenever `Φ.IsSatisfiable`. -/
lemma gibbsPartition_pos_of_isSatisfiable {Φ : KSATFormula n k} (hSat : Φ.IsSatisfiable)
    (β : ℝ) : 0 < gibbsPartition Φ β := by
  obtain ⟨σ₀, hσ₀⟩ := KSATFormula.isSatisfiable_iff.mp hSat
  rw [gibbsPartition_def]
  refine Finset.sum_pos' (fun σ _ ↦ by
      split_ifs <;> [exact (gibbsWeight_pos β σ).le; exact le_rfl])
    ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hσ₀)]
  exact gibbsWeight_pos β σ₀

/-- Gibbs probability $\Pr_{\Phi, \beta}[\sigma]$ of an assignment $\sigma$. -/
noncomputable def gibbsProb (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) : ℝ :=
  (if Φ.Satisfies σ then gibbsWeight β σ else 0) / gibbsPartition Φ β

/-- Definitional unfolding of `gibbsProb`. -/
lemma gibbsProb_def (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    gibbsProb Φ β σ = (if Φ.Satisfies σ then gibbsWeight β σ else 0) / gibbsPartition Φ β := by
  rfl

/-- `gibbsProb Φ β σ` is nonnegative. -/
lemma gibbsProb_nonneg (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    0 ≤ gibbsProb Φ β σ := by
  rw [gibbsProb_def]
  refine div_nonneg ?_ (gibbsPartition_nonneg Φ β)
  split_ifs <;> [exact (gibbsWeight_pos β σ).le; exact le_rfl]

/-- An assignment that does not satisfy `Φ` has zero Gibbs probability. -/
lemma gibbsProb_of_not_satisfies {Φ : KSATFormula n k} {β : ℝ} {σ : Fin n → Bool}
    (h : ¬ Φ.Satisfies σ) : gibbsProb Φ β σ = 0 := by
  rw [gibbsProb_def, ite_eq_right_of_eq_false _ _ (eq_false h), zero_div]

/-- Value of `gibbsProb Φ β σ` when `Φ.Satisfies σ`. -/
lemma gibbsProb_of_satisfies {Φ : KSATFormula n k} {β : ℝ} {σ : Fin n → Bool}
    (h : Φ.Satisfies σ) : gibbsProb Φ β σ = gibbsWeight β σ / gibbsPartition Φ β := by
  rw [gibbsProb_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Total Gibbs probability over all assignments equals `1` when `Φ.IsSatisfiable`. -/
lemma sum_gibbsProb_eq_one {Φ : KSATFormula n k} (hSat : Φ.IsSatisfiable) (β : ℝ) :
    ∑ σ : Fin n → Bool, gibbsProb Φ β σ = 1 := by
  have hZ : gibbsPartition Φ β ≠ 0 := (gibbsPartition_pos_of_isSatisfiable hSat β).ne'
  simp_rw [gibbsProb_def, ← Finset.sum_div, ← gibbsPartition_def]
  exact div_self hZ

/-- `gibbsProb Φ β σ ≤ 1` always holds. -/
lemma gibbsProb_le_one (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    gibbsProb Φ β σ ≤ 1 := by
  by_cases hSat : Φ.IsSatisfiable
  · calc gibbsProb Φ β σ
      _ ≤ ∑ τ : Fin n → Bool, gibbsProb Φ β τ :=
        Finset.single_le_sum (fun τ _ ↦ gibbsProb_nonneg Φ β τ) (Finset.mem_univ σ)
      _ = 1 := sum_gibbsProb_eq_one hSat β
  · have hns : ¬ Φ.Satisfies σ := fun h ↦ hSat (KSATFormula.isSatisfiable_iff.mpr ⟨σ, h⟩)
    rw [gibbsProb_of_not_satisfies hns]; exact zero_le_one

/-- Gibbs probability $\Pr_{\Phi, \beta}[E]$ of an event `E : Set (Fin n → Bool)`. -/
noncomputable def gibbsEventProb (Φ : KSATFormula n k) (β : ℝ) (E : Set (Fin n → Bool)) : ℝ :=
  by
    classical
    exact ∑ σ : Fin n → Bool, if σ ∈ E then gibbsProb Φ β σ else 0

/-- Definitional unfolding of `gibbsEventProb`. -/
lemma gibbsEventProb_def (Φ : KSATFormula n k) (β : ℝ) (E : Set (Fin n → Bool)) :
    gibbsEventProb Φ β E =
      @Finset.sum (Fin n → Bool) ℝ _ Finset.univ
        (fun σ ↦ @ite ℝ (σ ∈ E) (Classical.propDecidable _) (gibbsProb Φ β σ) 0) := by rfl

/-- `gibbsEventProb` of a singleton `{σ}` equals `gibbsProb Φ β σ`. -/
@[simp]
lemma gibbsEventProb_singleton (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    gibbsEventProb Φ β {σ} = gibbsProb Φ β σ := by
  classical
  rw [gibbsEventProb_def]
  have hcongr : (∑ τ : Fin n → Bool,
      @ite ℝ (τ ∈ ({σ} : Set (Fin n → Bool))) (Classical.propDecidable _)
        (gibbsProb Φ β τ) 0) =
      ∑ τ : Fin n → Bool, if τ = σ then gibbsProb Φ β τ else 0 := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h : τ = σ
    · subst h; simp [Set.mem_singleton_iff]
    · have hm : ¬ τ ∈ ({σ} : Set (Fin n → Bool)) := by simpa [Set.mem_singleton_iff] using h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false h)]
  rw [hcongr]
  simp

/-- `gibbsEventProb` is nonnegative. -/
lemma gibbsEventProb_nonneg (Φ : KSATFormula n k) (β : ℝ) (E : Set (Fin n → Bool)) :
    0 ≤ gibbsEventProb Φ β E := by
  classical
  rw [gibbsEventProb_def]
  exact Finset.sum_nonneg fun σ _ ↦ by split_ifs <;> [exact gibbsProb_nonneg Φ β σ; exact le_rfl]

/-- `gibbsEventProb` is monotone with respect to set inclusion. -/
lemma gibbsEventProb_mono {Φ : KSATFormula n k} {β : ℝ} {E₁ E₂ : Set (Fin n → Bool)}
    (h : E₁ ⊆ E₂) : gibbsEventProb Φ β E₁ ≤ gibbsEventProb Φ β E₂ := by
  classical
  rw [gibbsEventProb_def, gibbsEventProb_def]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  by_cases h1 : σ ∈ E₁
  · have h2 : σ ∈ E₂ := h h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    split_ifs <;> [exact gibbsProb_nonneg Φ β σ; exact le_rfl]

/-- `gibbsEventProb Φ β E ≤ 1`. -/
lemma gibbsEventProb_le_one (Φ : KSATFormula n k) (β : ℝ) (E : Set (Fin n → Bool)) :
    gibbsEventProb Φ β E ≤ 1 := by
  classical
  by_cases hSat : Φ.IsSatisfiable
  · rw [gibbsEventProb_def]
    calc (∑ σ : Fin n → Bool, @ite ℝ (σ ∈ E) (Classical.propDecidable _) (gibbsProb Φ β σ) 0)
      _ ≤ ∑ σ : Fin n → Bool, gibbsProb Φ β σ :=
        Finset.sum_le_sum fun σ _ ↦ by split_ifs <;> [exact le_rfl; exact gibbsProb_nonneg Φ β σ]
      _ = 1 := sum_gibbsProb_eq_one hSat β
  · have hzero : gibbsEventProb Φ β E = 0 := by
      rw [gibbsEventProb_def]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hns : ¬ Φ.Satisfies σ := fun h ↦ hSat (KSATFormula.isSatisfiable_iff.mpr ⟨σ, h⟩)
      rw [gibbsProb_of_not_satisfies hns]
      split_ifs <;> rfl
    linarith

/-- Complement rule for `gibbsEventProb` when `Φ.IsSatisfiable`. -/
lemma gibbsEventProb_compl {Φ : KSATFormula n k} (hSat : Φ.IsSatisfiable) (β : ℝ)
    (E : Set (Fin n → Bool)) :
    gibbsEventProb Φ β Eᶜ = 1 - gibbsEventProb Φ β E := by
  classical
  have hsum : gibbsEventProb Φ β E + gibbsEventProb Φ β Eᶜ = 1 := by
    simp only [gibbsEventProb_def, ← Finset.sum_add_distrib]
    rw [← sum_gibbsProb_eq_one hSat β]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ ∈ E
    · have hc : ¬ σ ∈ Eᶜ := not_not_intro hσ
      rw [ite_eq_left_of_eq_true _ _ (eq_true hσ),
        ite_eq_right_of_eq_false _ _ (eq_false hc), add_zero]
    · have hc : σ ∈ Eᶜ := hσ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hσ),
        ite_eq_left_of_eq_true _ _ (eq_true hc), zero_add]
  linarith

/-- Finite union bound for `gibbsEventProb`. -/
lemma gibbsEventProb_union_le (Φ : KSATFormula n k) (β : ℝ) (E₁ E₂ : Set (Fin n → Bool)) :
    gibbsEventProb Φ β (E₁ ∪ E₂) ≤ gibbsEventProb Φ β E₁ + gibbsEventProb Φ β E₂ := by
  classical
  simp only [gibbsEventProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hnn := gibbsProb_nonneg Φ β σ
  by_cases h1 : σ ∈ E₁ <;> by_cases h2 : σ ∈ E₂
  · have hu : σ ∈ E₁ ∪ E₂ := Or.inl h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2)]
    linarith
  · have hu : σ ∈ E₁ ∪ E₂ := Or.inl h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]
  · have hu : σ ∈ E₁ ∪ E₂ := Or.inr h2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), zero_add]
  · have hu : ¬ σ ∈ E₁ ∪ E₂ := by rintro (h | h) <;> contradiction
    rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]

/-- The Gibbs probability distribution as a canonical Mathlib `PMF (Fin n → Bool)`. -/
noncomputable def gibbsPMF (Φ : KSATFormula n k) (β : ℝ) (hSat : Φ.IsSatisfiable) :
    PMF (Fin n → Bool) :=
  PMF.ofFintype (fun σ ↦ ENNReal.ofReal (gibbsProb Φ β σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ gibbsProb_nonneg Φ β σ),
      sum_gibbsProb_eq_one hSat β, ENNReal.ofReal_one])

/-- Pointwise evaluation of `gibbsPMF`. -/
@[simp]
lemma gibbsPMF_apply (Φ : KSATFormula n k) (β : ℝ) (hSat : Φ.IsSatisfiable)
    (σ : Fin n → Bool) :
    gibbsPMF Φ β hSat σ = ENNReal.ofReal (gibbsProb Φ β σ) := by
  rw [gibbsPMF]; exact PMF.ofFintype_apply _ σ

/-- Real probability of an event under `(gibbsPMF Φ β hSat).toMeasure` equals `gibbsEventProb`. -/
lemma gibbsPMF_toMeasure_real (Φ : KSATFormula n k) (β : ℝ) (hSat : Φ.IsSatisfiable)
    (E : Set (Fin n → Bool)) :
    (gibbsPMF Φ β hSat).toMeasure.real E = gibbsEventProb Φ β E := by
  classical
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · rw [gibbsEventProb_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ ∈ E
    · rw [Set.indicator_of_mem hσ, gibbsPMF_apply,
        ENNReal.toReal_ofReal (gibbsProb_nonneg Φ β σ),
        ite_eq_left_of_eq_true _ _ (eq_true hσ)]
    · rw [Set.indicator_of_notMem hσ, ENNReal.toReal_zero,
        ite_eq_right_of_eq_false _ _ (eq_false hσ)]
  · intro σ _
    by_cases hσ : σ ∈ E
    · rw [Set.indicator_of_mem hσ, gibbsPMF_apply]; exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hσ]; exact ENNReal.zero_ne_top

/-- Expectation $\mathbb{E}_{\Phi, \beta}[f]$ of a real-valued observable `f`. -/
noncomputable def gibbsExpectation (Φ : KSATFormula n k) (β : ℝ)
    (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, gibbsProb Φ β σ * f σ

/-- Definitional unfolding of `gibbsExpectation`. -/
lemma gibbsExpectation_def (Φ : KSATFormula n k) (β : ℝ) (f : (Fin n → Bool) → ℝ) :
    gibbsExpectation Φ β f = ∑ σ : Fin n → Bool, gibbsProb Φ β σ * f σ := by rfl

/-- `gibbsExpectation` is nonnegative for nonnegative functions. -/
lemma gibbsExpectation_nonneg {Φ : KSATFormula n k} {β : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ gibbsExpectation Φ β f := by
  rw [gibbsExpectation_def]
  exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (gibbsProb_nonneg Φ β σ) (hf σ)

/-- Monotonicity of `gibbsExpectation`. -/
lemma gibbsExpectation_le_gibbsExpectation {Φ : KSATFormula n k} {β : ℝ}
    {f g : (Fin n → Bool) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    gibbsExpectation Φ β f ≤ gibbsExpectation Φ β g := by
  rw [gibbsExpectation_def, gibbsExpectation_def]
  exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hfg σ) (gibbsProb_nonneg Φ β σ)

/-- Linearity of `gibbsExpectation` on sums. -/
lemma gibbsExpectation_add (Φ : KSATFormula n k) (β : ℝ) (f g : (Fin n → Bool) → ℝ) :
    gibbsExpectation Φ β (fun σ ↦ f σ + g σ) =
      gibbsExpectation Φ β f + gibbsExpectation Φ β g := by
  simp only [gibbsExpectation_def, mul_add, Finset.sum_add_distrib]

/-- Markov's inequality for `gibbsExpectation` of a nonnegative function. -/
lemma gibbsEventProb_ge_le_gibbsExpectation_div {Φ : KSATFormula n k} {β : ℝ}
    {f : (Fin n → Bool) → ℝ} (hf : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : 0 < t) :
    gibbsEventProb Φ β {σ | t ≤ f σ} ≤ gibbsExpectation Φ β f / t := by
  classical
  rw [le_div_iff₀ ht, gibbsEventProb_def, Finset.sum_mul, gibbsExpectation_def]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  by_cases hσ : t ≤ f σ
  · have hm : σ ∈ {σ | t ≤ f σ} := Set.mem_ofPred_eq.mpr hσ
    rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
    exact mul_le_mul_of_nonneg_left hσ (gibbsProb_nonneg Φ β σ)
  · have hm : ¬ σ ∈ {σ | t ≤ f σ} := fun h ↦ hσ (Set.mem_ofPred_eq.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hm), zero_mul]
    exact mul_nonneg (gibbsProb_nonneg Φ β σ) (hf σ)

end GibbsModel

/-! ### 3. Flippability, Log-Pseudo-Likelihood, and MPLE -/

section PseudoLikelihood

variable {n k : ℕ}

/-- Flipping coordinate `v` of an assignment `σ : Fin n → Bool`. -/
def flipVar (σ : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  Function.update σ v (!σ v)

/-- Definitional unfolding of `flipVar`. -/
lemma flipVar_def (σ : Fin n → Bool) (v : Fin n) :
    flipVar σ v = Function.update σ v (!σ v) := by rfl

/-- Evaluating `flipVar σ v` at `v` yields `!σ v`. -/
@[simp, grind =]
lemma flipVar_same (σ : Fin n → Bool) (v : Fin n) : flipVar σ v v = !σ v := by
  rw [flipVar_def, Function.update_self]

/-- Evaluating `flipVar σ v` at `w ≠ v` yields `σ w`. -/
@[simp, grind =]
lemma flipVar_of_ne (σ : Fin n → Bool) {v w : Fin n} (h : w ≠ v) : flipVar σ v w = σ w := by
  rw [flipVar_def, Function.update_of_ne h]

/-- Flipping coordinate `v` twice recovers `σ`. -/
@[simp]
lemma flipVar_flipVar (σ : Fin n → Bool) (v : Fin n) : flipVar (flipVar σ v) v = σ := by
  ext w
  by_cases h : w = v
  · subst h; simp
  · simp [h]

namespace KSATFormula

/-- Variable `v` is **flippable** in `σ` for `Φ` if both `σ` and `flipVar σ v` satisfy `Φ`. -/
def IsFlippable (Φ : KSATFormula n k) (σ : Fin n → Bool) (v : Fin n) : Prop :=
  Φ.Satisfies σ ∧ Φ.Satisfies (flipVar σ v)

/-- Definitional unfolding of `KSATFormula.IsFlippable`. -/
lemma isFlippable_def (Φ : KSATFormula n k) (σ : Fin n → Bool) (v : Fin n) :
    Φ.IsFlippable σ v = (Φ.Satisfies σ ∧ Φ.Satisfies (flipVar σ v)) := by rfl

/-- Characterization of `KSATFormula.IsFlippable`. -/
@[simp, grind =]
lemma isFlippable_iff {Φ : KSATFormula n k} {σ : Fin n → Bool} {v : Fin n} :
    Φ.IsFlippable σ v ↔ Φ.Satisfies σ ∧ Φ.Satisfies (flipVar σ v) := by
  rw [isFlippable_def]

/-- Decidability of `KSATFormula.IsFlippable`. -/
instance instDecidableIsFlippable (Φ : KSATFormula n k) (σ : Fin n → Bool) (v : Fin n) :
    Decidable (Φ.IsFlippable σ v) :=
  decidable_of_iff (Φ.Satisfies σ ∧ Φ.Satisfies (flipVar σ v)) isFlippable_iff.symm

/-- `KSATFormula.IsFlippable` is symmetric under flipping variable `v`. -/
lemma isFlippable_flipVar_iff {Φ : KSATFormula n k} {σ : Fin n → Bool} {v : Fin n} :
    Φ.IsFlippable (flipVar σ v) v ↔ Φ.IsFlippable σ v := by
  simp [and_comm]

end KSATFormula

/-- Number of flippable variables $\sum_{v \in V} e_v(\sigma)$ of `σ` in `Φ`. -/
def flippableCount (Φ : KSATFormula n k) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v)).card

/-- Definitional unfolding of `flippableCount`. -/
lemma flippableCount_def (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    flippableCount Φ σ = (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v)).card := by
  rfl

/-- Number of flippable variables set to `true` in `σ`. -/
def flippableTrueCount (Φ : KSATFormula n k) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = true)).card

/-- Definitional unfolding of `flippableTrueCount`. -/
lemma flippableTrueCount_def (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    flippableTrueCount Φ σ =
      (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = true)).card := by rfl

/-- Number of flippable variables set to `false` in `σ`. -/
def flippableFalseCount (Φ : KSATFormula n k) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = false)).card

/-- Definitional unfolding of `flippableFalseCount`. -/
lemma flippableFalseCount_def (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    flippableFalseCount Φ σ =
      (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = false)).card := by rfl

/-- `flippableTrueCount Φ σ + flippableFalseCount Φ σ = flippableCount Φ σ`. -/
@[simp]
lemma flippableTrueCount_add_flippableFalseCount (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    flippableTrueCount Φ σ + flippableFalseCount Φ σ = flippableCount Φ σ := by
  rw [flippableTrueCount_def, flippableFalseCount_def, flippableCount_def]
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = true))
      (Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = false)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact Bool.false_ne_true (h2.2.symm.trans h1.2)
  have hunion : Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = true) ∪
      Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v ∧ σ v = false) =
      Finset.univ.filter (fun v : Fin n ↦ Φ.IsFlippable σ v) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases σ v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- `flippableCount Φ σ ≤ n`. -/
lemma flippableCount_le (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    flippableCount Φ σ ≤ n := by
  rw [flippableCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Indicator `1` if updating variable `i` to `b` satisfies `Φ`, else `0`. -/
noncomputable def coordSatInd (Φ : KSATFormula n k) (σ : Fin n → Bool) (i : Fin n)
    (b : Bool) : ℝ :=
  if Φ.Satisfies (Function.update σ i b) then 1 else 0

/-- Definitional unfolding of `coordSatInd`. -/
lemma coordSatInd_def (Φ : KSATFormula n k) (σ : Fin n → Bool) (i : Fin n) (b : Bool) :
    coordSatInd Φ σ i b = if Φ.Satisfies (Function.update σ i b) then 1 else 0 := by rfl

/-- When `Φ.Satisfies σ`, updating `i` to `σ i` satisfies `Φ`, so at least one of
`coordSatInd Φ σ i true` and `coordSatInd Φ σ i false` is `1`. -/
lemma coordSatInd_pos {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (β : ℝ) (i : Fin n) :
    0 < Real.exp β * coordSatInd Φ σ i true + coordSatInd Φ σ i false := by
  have hi : Function.update σ i (σ i) = σ := Function.update_eq_self i σ
  have hsat : Φ.Satisfies (Function.update σ i (σ i)) := by rw [hi]; exact hσ
  have ht0 : 0 ≤ coordSatInd Φ σ i true := by rw [coordSatInd_def]; split_ifs <;> norm_num
  have hf0 : 0 ≤ coordSatInd Φ σ i false := by rw [coordSatInd_def]; split_ifs <;> norm_num
  cases hsi : σ i
  · rw [hsi] at hsat
    have h1 : coordSatInd Φ σ i false = 1 := by
      rw [coordSatInd_def, ite_eq_left_of_eq_true _ _ (eq_true hsat)]
    have hmul : 0 ≤ Real.exp β * coordSatInd Φ σ i true := mul_nonneg (Real.exp_pos β).le ht0
    linarith
  · rw [hsi] at hsat
    have h1 : coordSatInd Φ σ i true = 1 := by
      rw [coordSatInd_def, ite_eq_left_of_eq_true _ _ (eq_true hsat)]
    have hmul : 0 < Real.exp β * coordSatInd Φ σ i true := by
      rw [h1, mul_one]; exact Real.exp_pos β
    linarith

/-- Log-pseudo-likelihood function $F(\beta; \sigma)$ (`arxiv_sub3.tex:309`). -/
noncomputable def logPseudoLikelihood (Φ : KSATFormula n k) (β : ℝ)
    (σ : Fin n → Bool) : ℝ :=
  β * (trueCount σ : ℝ) -
    ∑ i : Fin n, Real.log (Real.exp β * coordSatInd Φ σ i true + coordSatInd Φ σ i false)

/-- Definitional unfolding of `logPseudoLikelihood`. -/
lemma logPseudoLikelihood_def (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    logPseudoLikelihood Φ β σ =
      β * (trueCount σ : ℝ) -
        ∑ i : Fin n, Real.log (Real.exp β * coordSatInd Φ σ i true + coordSatInd Φ σ i false) := by
  rfl

/-- Coordinate summand $S_i(\beta)$ in the derivative of the log-pseudo-likelihood
(`arxiv_sub3.tex:325`). -/
noncomputable def mpleGradSummand (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool)
    (i : Fin n) : ℝ :=
  (Real.exp β * coordSatInd Φ σ i true) /
    (Real.exp β * coordSatInd Φ σ i true + coordSatInd Φ σ i false)

/-- Definitional unfolding of `mpleGradSummand`. -/
lemma mpleGradSummand_def (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) (i : Fin n) :
    mpleGradSummand Φ β σ i =
      (Real.exp β * coordSatInd Φ σ i true) /
        (Real.exp β * coordSatInd Φ σ i true + coordSatInd Φ σ i false) := by rfl

/-- First derivative $\partial F(\beta; \sigma)/\partial \beta$ (`eq:derivative F`). -/
noncomputable def mpleGrad (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) : ℝ :=
  (trueCount σ : ℝ) - ∑ i : Fin n, mpleGradSummand Φ β σ i

/-- Definitional unfolding of `mpleGrad`. -/
lemma mpleGrad_def (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    mpleGrad Φ β σ = (trueCount σ : ℝ) - ∑ i : Fin n, mpleGradSummand Φ β σ i := by rfl

/-- For a satisfying assignment `σ`, `mpleGradSummand Φ β σ i` lies in `[0, 1]`. -/
lemma mpleGradSummand_mem_Icc {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (β : ℝ) (i : Fin n) :
    mpleGradSummand Φ β σ i ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := coordSatInd_pos hσ β i
  have ht0 : 0 ≤ coordSatInd Φ σ i true := by rw [coordSatInd_def]; split_ifs <;> norm_num
  have hf0 : 0 ≤ coordSatInd Φ σ i false := by rw [coordSatInd_def]; split_ifs <;> norm_num
  have hnum0 : 0 ≤ Real.exp β * coordSatInd Φ σ i true := mul_nonneg (Real.exp_pos β).le ht0
  rw [mpleGradSummand_def]
  exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Each variable `i` contributes `(if σ i then 1 else 0) - mpleGradSummand Φ β σ i` to
`mpleGrad Φ β σ`. -/
lemma mpleGrad_eq_sum (Φ : KSATFormula n k) (β : ℝ) (σ : Fin n → Bool) :
    mpleGrad Φ β σ =
      ∑ i : Fin n, ((if σ i = true then (1 : ℝ) else 0) - mpleGradSummand Φ β σ i) := by
  rw [mpleGrad_def, Finset.sum_sub_distrib, trueCount_def, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases σ i <;> simp

/-- Classification of `mpleGradSummand Φ β σ i` into `{0, 1, e^β/(1 + e^β)}` when
`Φ.Satisfies σ` (`eq: derivative F2`). -/
lemma mpleGrad_eq_flippable {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (β : ℝ) :
    mpleGrad Φ β σ =
      (flippableTrueCount Φ σ : ℝ) -
        (flippableCount Φ σ : ℝ) * (Real.exp β / (Real.exp β + 1)) := by
  rw [mpleGrad_eq_sum]
  have hterm : ∀ i : Fin n,
      (if σ i = true then (1 : ℝ) else 0) - mpleGradSummand Φ β σ i =
        (if Φ.IsFlippable σ i ∧ σ i = true then (1 : ℝ) else 0) -
          (if Φ.IsFlippable σ i then Real.exp β / (Real.exp β + 1) else 0) := by
    intro i
    have hself : Φ.Satisfies (Function.update σ i (σ i)) := by
      rw [Function.update_eq_self]; exact hσ
    by_cases hfl : Φ.IsFlippable σ i
    · have hflip := (KSATFormula.isFlippable_iff.mp hfl).2
      rw [flipVar_def] at hflip
      have ht : Φ.Satisfies (Function.update σ i true) := by
        cases hsi : σ i
        · rw [hsi] at hflip; exact hflip
        · rw [hsi] at hself; exact hself
      have hf : Φ.Satisfies (Function.update σ i false) := by
        cases hsi : σ i
        · rw [hsi] at hself; exact hself
        · rw [hsi] at hflip; exact hflip
      have hsum : mpleGradSummand Φ β σ i = Real.exp β / (Real.exp β + 1) := by
        rw [mpleGradSummand_def, coordSatInd_def, coordSatInd_def,
          ite_eq_left_of_eq_true _ _ (eq_true ht),
          ite_eq_left_of_eq_true _ _ (eq_true hf), mul_one]
      rw [hsum, ite_eq_left_of_eq_true _ _ (eq_true hfl)]
      cases σ i
      · have hn : ¬ (Φ.IsFlippable σ i ∧ false = true) := fun h ↦ Bool.false_ne_true h.2
        rw [ite_eq_right_of_eq_false _ _ (by decide), ite_eq_right_of_eq_false _ _ (eq_false hn)]
      · have hy : Φ.IsFlippable σ i ∧ true = true := ⟨hfl, rfl⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hy)]
    · have hnflip : ¬ Φ.Satisfies (Function.update σ i (!σ i)) :=
        fun h ↦ hfl (KSATFormula.isFlippable_iff.mpr ⟨hσ, by rw [flipVar_def]; exact h⟩)
      have hn1 : ¬ (Φ.IsFlippable σ i ∧ σ i = true) := fun h ↦ hfl h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hfl)]
      cases hsi : σ i
      · have hnt : ¬ Φ.Satisfies (Function.update σ i true) := by
          rw [hsi] at hnflip; exact hnflip
        have hsf : Φ.Satisfies (Function.update σ i false) := by
          rw [hsi] at hself; exact hself
        have ht0 : coordSatInd Φ σ i true = 0 := by
          rw [coordSatInd_def, ite_eq_right_of_eq_false _ _ (eq_false hnt)]
        have hf1 : coordSatInd Φ σ i false = 1 := by
          rw [coordSatInd_def, ite_eq_left_of_eq_true _ _ (eq_true hsf)]
        rw [mpleGradSummand_def, ht0, hf1, ite_eq_right_of_eq_false _ _ (by decide)]
        norm_num
      · have hst : Φ.Satisfies (Function.update σ i true) := by
          rw [hsi] at hself; exact hself
        have hnf : ¬ Φ.Satisfies (Function.update σ i false) := by
          rw [hsi] at hnflip; exact hnflip
        have ht1 : coordSatInd Φ σ i true = 1 := by
          rw [coordSatInd_def, ite_eq_left_of_eq_true _ _ (eq_true hst)]
        have hf0 : coordSatInd Φ σ i false = 0 := by
          rw [coordSatInd_def, ite_eq_right_of_eq_false _ _ (eq_false hnf)]
        have hpos : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
        rw [mpleGradSummand_def, ht1, hf0, mul_one, add_zero, div_self hpos,
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_boole, flippableTrueCount_def]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, flippableCount_def]

/-- Exact derivative of `logPseudoLikelihood Φ · σ` at `β` when `Φ.Satisfies σ`. -/
lemma hasDerivAt_logPseudoLikelihood {Φ : KSATFormula n k} {σ : Fin n → Bool}
    (hσ : Φ.Satisfies σ) (β : ℝ) :
    HasDerivAt (fun b ↦ logPseudoLikelihood Φ b σ) (mpleGrad Φ β σ) β := by
  have h1 : HasDerivAt (fun b : ℝ ↦ b * (trueCount σ : ℝ)) (trueCount σ : ℝ) β := by
    simpa using (hasDerivAt_id β).mul_const (trueCount σ : ℝ)
  have hsum : HasDerivAt
      (fun b : ℝ ↦ ∑ i : Fin n,
        Real.log (Real.exp b * coordSatInd Φ σ i true + coordSatInd Φ σ i false))
      (∑ i : Fin n, mpleGradSummand Φ β σ i) β := by
    have hpt : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun b : ℝ ↦
          Real.log (Real.exp b * coordSatInd Φ σ i true + coordSatInd Φ σ i false))
          (mpleGradSummand Φ β σ i) β := by
      intro i _
      have hd : HasDerivAt
          (fun b : ℝ ↦ Real.exp b * coordSatInd Φ σ i true + coordSatInd Φ σ i false)
          (Real.exp β * coordSatInd Φ σ i true) β :=
        ((Real.hasDerivAt_exp β).mul_const (coordSatInd Φ σ i true)).add_const
          (coordSatInd Φ σ i false)
      simpa [mpleGradSummand_def] using hd.log (coordSatInd_pos hσ β i).ne'
    simpa using HasDerivAt.fun_sum hpt
  have hlog_eq : (fun b ↦ logPseudoLikelihood Φ b σ) =
      fun b ↦ b * (trueCount σ : ℝ) -
        ∑ i : Fin n, Real.log (Real.exp b * coordSatInd Φ σ i true + coordSatInd Φ σ i false) := by
    ext b; exact logPseudoLikelihood_def Φ b σ
  rw [hlog_eq, mpleGrad_def]
  exact h1.sub hsum

/-- Exact derivative of `mpleGrad Φ · σ` at `β` (`-(e^β / (e^β + 1)^2) * ∑_v e_v(σ)`),
correcting the missing minus sign in `(eq: GKK bound 3)`. -/
lemma hasDerivAt_mpleGrad {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (β : ℝ) :
    HasDerivAt (fun b ↦ mpleGrad Φ b σ)
      (-(Real.exp β / (Real.exp β + 1) ^ 2) * (flippableCount Φ σ : ℝ)) β := by
  have heq : (fun b ↦ mpleGrad Φ b σ) =
      fun b ↦ (flippableTrueCount Φ σ : ℝ) -
        (flippableCount Φ σ : ℝ) * (Real.exp b / (Real.exp b + 1)) := by
    ext b; exact mpleGrad_eq_flippable hσ b
  rw [heq]
  have hden : Real.exp β + 1 ≠ 0 := by positivity
  have hfrac : HasDerivAt (fun b : ℝ ↦ Real.exp b / (Real.exp b + 1))
      (Real.exp β / (Real.exp β + 1) ^ 2) β := by
    have hd := (Real.hasDerivAt_exp β).div ((Real.hasDerivAt_exp β).add_const 1) hden
    convert hd using 1
    ring
  have hmul : HasDerivAt (fun b : ℝ ↦ (flippableCount Φ σ : ℝ) * (Real.exp b / (Real.exp b + 1)))
      ((flippableCount Φ σ : ℝ) * (Real.exp β / (Real.exp β + 1) ^ 2)) β :=
    hfrac.const_mul _
  convert (hasDerivAt_const β (flippableTrueCount Φ σ : ℝ)).sub hmul using 1
  ring

/-- Predicate asserting that `σ` has both `true`-valued and `false`-valued flippable
variables in `Φ`, ensuring `mpleGrad Φ · σ = 0` has a unique finite solution. -/
def HasUniqueMPLE (Φ : KSATFormula n k) (σ : Fin n → Bool) : Prop :=
  0 < flippableTrueCount Φ σ ∧ 0 < flippableFalseCount Φ σ

/-- Definitional unfolding of `HasUniqueMPLE`. -/
lemma hasUniqueMPLE_def (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    HasUniqueMPLE Φ σ = (0 < flippableTrueCount Φ σ ∧ 0 < flippableFalseCount Φ σ) := by rfl

/-- Characterization of `HasUniqueMPLE`. -/
@[simp, grind =]
lemma hasUniqueMPLE_iff {Φ : KSATFormula n k} {σ : Fin n → Bool} :
    HasUniqueMPLE Φ σ ↔ 0 < flippableTrueCount Φ σ ∧ 0 < flippableFalseCount Φ σ := by
  rw [hasUniqueMPLE_def]

/-- Maximum pseudo-likelihood estimator $\hat{\beta}_{\mathrm{MPLE}}(\sigma)$
(`arxiv_sub3.tex:291`), equal to $\ln(n_T / n_F)$ when `HasUniqueMPLE Φ σ` holds (and `0`
outside that interior locus). -/
noncomputable def mpleEst (Φ : KSATFormula n k) (σ : Fin n → Bool) : ℝ :=
  if 0 < flippableTrueCount Φ σ ∧ 0 < flippableFalseCount Φ σ then
    Real.log ((flippableTrueCount Φ σ : ℝ) / (flippableFalseCount Φ σ : ℝ))
  else 0

/-- Definitional unfolding of `mpleEst`. -/
lemma mpleEst_def (Φ : KSATFormula n k) (σ : Fin n → Bool) :
    mpleEst Φ σ =
      if 0 < flippableTrueCount Φ σ ∧ 0 < flippableFalseCount Φ σ then
        Real.log ((flippableTrueCount Φ σ : ℝ) / (flippableFalseCount Φ σ : ℝ))
      else 0 := by rfl

/-- Value of `mpleEst Φ σ` under `HasUniqueMPLE Φ σ`. -/
lemma mpleEst_of_hasUniqueMPLE {Φ : KSATFormula n k} {σ : Fin n → Bool}
    (h : HasUniqueMPLE Φ σ) :
    mpleEst Φ σ = Real.log ((flippableTrueCount Φ σ : ℝ) / (flippableFalseCount Φ σ : ℝ)) := by
  rw [mpleEst_def, ite_eq_left_of_eq_true _ _ (eq_true (hasUniqueMPLE_iff.mp h))]

/-- `mpleEst Φ σ` satisfies `mpleGrad Φ (mpleEst Φ σ) σ = 0` when `Φ.Satisfies σ` and
`HasUniqueMPLE Φ σ`. -/
lemma mpleGrad_mpleEst_eq_zero {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (hu : HasUniqueMPLE Φ σ) :
    mpleGrad Φ (mpleEst Φ σ) σ = 0 := by
  rw [mpleGrad_eq_flippable hσ, mpleEst_of_hasUniqueMPLE hu]
  have hu' := hasUniqueMPLE_iff.mp hu
  have ht : (0 : ℝ) < flippableTrueCount Φ σ := Nat.cast_pos.mpr hu'.1
  have hf : (0 : ℝ) < flippableFalseCount Φ σ := Nat.cast_pos.mpr hu'.2
  have hsum : (flippableCount Φ σ : ℝ) =
      (flippableTrueCount Φ σ : ℝ) + (flippableFalseCount Φ σ : ℝ) := by
    exact_mod_cast (flippableTrueCount_add_flippableFalseCount Φ σ).symm
  rw [Real.exp_log (div_pos ht hf), hsum]
  have hden : (flippableTrueCount Φ σ : ℝ) / (flippableFalseCount Φ σ : ℝ) + 1 ≠ 0 := by
    positivity
  field_simp [hf.ne', hden]
  ring

/-- `mpleGrad Φ β σ` is strictly decreasing in `β` when `0 < flippableCount Φ σ` and
`Φ.Satisfies σ`. -/
lemma mpleGrad_strictAnti {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (hpos : 0 < flippableCount Φ σ) :
    StrictAnti (fun b ↦ mpleGrad Φ b σ) := by
  refine strictAnti_of_deriv_neg fun b ↦ ?_
  rw [(hasDerivAt_mpleGrad hσ b).deriv]
  have hfc : (0 : ℝ) < flippableCount Φ σ := Nat.cast_pos.mpr hpos
  have hq : 0 < Real.exp b / (Real.exp b + 1) ^ 2 := by positivity
  nlinarith

/-- `mpleEst Φ σ` is the unique global maximizer of `logPseudoLikelihood Φ · σ` whenever
`Φ.Satisfies σ` and `HasUniqueMPLE Φ σ`. -/
theorem mpleEst_isGlobalMax {Φ : KSATFormula n k} {σ : Fin n → Bool} (hσ : Φ.Satisfies σ)
    (hu : HasUniqueMPLE Φ σ) (β : ℝ) :
    logPseudoLikelihood Φ β σ ≤ logPseudoLikelihood Φ (mpleEst Φ σ) σ := by
  have hu' := hasUniqueMPLE_iff.mp hu
  have hpos : 0 < flippableCount Φ σ := by
    rw [← flippableTrueCount_add_flippableFalseCount Φ σ]; omega
  have hanti := mpleGrad_strictAnti hσ hpos
  have hzero := mpleGrad_mpleEst_eq_zero hσ hu
  rcases le_total β (mpleEst Φ σ) with hle | hle
  · refine monotoneOn_of_deriv_nonneg (convex_Iic (mpleEst Φ σ))
      (fun x _ ↦ (hasDerivAt_logPseudoLikelihood hσ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_logPseudoLikelihood hσ x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) (Set.mem_Iic.mpr hle) (Set.mem_Iic.mpr le_rfl) hle
    rw [(hasDerivAt_logPseudoLikelihood hσ x).deriv]
    rcases eq_or_lt_of_le (interior_subset hx : x ≤ mpleEst Φ σ) with rfl | hlt
    · exact hzero.ge
    · have hlt' : mpleGrad Φ (mpleEst Φ σ) σ < mpleGrad Φ x σ := hanti hlt
      linarith
  · refine antitoneOn_of_deriv_nonpos (convex_Ici (mpleEst Φ σ))
      (fun x _ ↦ (hasDerivAt_logPseudoLikelihood hσ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_logPseudoLikelihood hσ x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle
    rw [(hasDerivAt_logPseudoLikelihood hσ x).deriv]
    rcases eq_or_lt_of_le (interior_subset hx : mpleEst Φ σ ≤ x) with heq | hlt
    · rw [← heq]; exact hzero.le
    · have hlt' : mpleGrad Φ x σ < mpleGrad Φ (mpleEst Φ σ) σ := hanti hlt
      linarith

end PseudoLikelihood

end Papers.arxiv_2502_07135
