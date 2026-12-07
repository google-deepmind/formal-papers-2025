module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Tian, Y. Zheng, Xiaoting Wang, Ching-Yi
   Lai, "Enhancing Fault-Tolerant Surface Code Decoding with Iterative Lattice Reweighting",
   arXiv:2509.06756 (v2), https://arxiv.org/abs/2509.06756. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Circuit-Level Depolarizing Noise Model and Conditional Reweighting Probabilities

Formalizes the single-qubit and two-qubit CNOT depolarizing fault joint probability distributions
(Tables I and II), the six correlated primal-dual matching event classes `(a)`–`(f)` on 3D
space-time surface-code decoding lattices, the standalone and conditional probability identities
(Eq. (1) and Table III), and the symmetric Bayesian log-likelihood weight update rule.

## Main declarations

- `Papers.arxiv_2509_06756.singleQubitDepolarizingProb`,
  `Papers.arxiv_2509_06756.sum_singleQubitDepolarizingProb`,
  `Papers.arxiv_2509_06756.singleQubitCondProb_eq_half`.
- `Papers.arxiv_2509_06756.twoQubitDepolarizingProb`,
  `Papers.arxiv_2509_06756.sum_twoQubitDepolarizingProb`,
  `Papers.arxiv_2509_06756.twoQubitMarginalX_eq`,
  `Papers.arxiv_2509_06756.twoQubitMarginalZ_eq`,
  `Papers.arxiv_2509_06756.twoQubitCondProb_eq_quarter`.
- `Papers.arxiv_2509_06756.PrimalEdgeType`, `Papers.arxiv_2509_06756.DualCorrelatedLabel`,
  `Papers.arxiv_2509_06756.isCorrelatedPair`, `Papers.arxiv_2509_06756.standaloneProbA`,
  `Papers.arxiv_2509_06756.standaloneProbA_eq`, `Papers.arxiv_2509_06756.standaloneEdgeProb`,
  `Papers.arxiv_2509_06756.standaloneEdgeProb_a_eq`,
  `Papers.arxiv_2509_06756.standaloneEdgeProb_d_eq`, `Papers.arxiv_2509_06756.dualEdgeBaseType`,
  `Papers.arxiv_2509_06756.dualMirrorLabel`, `Papers.arxiv_2509_06756.jointProbAD1`,
  `Papers.arxiv_2509_06756.condProbD1GivenA_eq`, `Papers.arxiv_2509_06756.table3CondProb`,
  `Papers.arxiv_2509_06756.table3CondProb_pos_and_lt_one`,
  `Papers.arxiv_2509_06756.reweightedLogWeight_pos`,
  `Papers.arxiv_2509_06756.table3_bayes_reciprocity`,
  `Papers.arxiv_2509_06756.table3_reweight_decreases_weight`.
- `Papers.arxiv_2509_06756.bayesianEdgeWeight`,
  `Papers.arxiv_2509_06756.bayesianCouplingDiscount`,
  `Papers.arxiv_2509_06756.bayesian_reweight_symm`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`): single-qubit and two-qubit depolarizing distributions,
  six-class
  fault-path correlation classification, and Table III conditional reweighting probabilities.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

/-! ### 1. Single-Qubit and Two-Qubit Depolarizing Distributions (Tables I and II) -/

section DepolarizingTables

/-- Joint probability distribution $\Pr(X^a Z^b)$ for single-qubit depolarizing faults with
error rate $p$ (Table I). -/
noncomputable def singleQubitDepolarizingProb (p : ℝ) (a b : Bool) : ℝ :=
  if !a && !b then 1 - p else p / 3

lemma singleQubitDepolarizingProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : Bool) :
    0 ≤ singleQubitDepolarizingProb p a b := by
  cases a <;> cases b <;> simp [singleQubitDepolarizingProb] <;> linarith

/-- The four entries of Table I sum to `1`. -/
theorem sum_singleQubitDepolarizingProb (p : ℝ) :
    (∑ a : Bool, ∑ b : Bool, singleQubitDepolarizingProb p a b) = 1 := by
  simp [singleQubitDepolarizingProb]
  ring

/-- Marginal probability $\Pr(X^1) = \sum_{b \in \{0,1\}} \Pr(X^1 Z^b) = 2p/3$. -/
theorem singleQubitMarginalX_eq (p : ℝ) :
    (∑ b : Bool, singleQubitDepolarizingProb p true b) = 2 * p / 3 := by
  simp [singleQubitDepolarizingProb]
  ring

/-- Marginal probability $\Pr(Z^1) = \sum_{a \in \{0,1\}} \Pr(X^a Z^1) = 2p/3$. -/
theorem singleQubitMarginalZ_eq (p : ℝ) :
    (∑ a : Bool, singleQubitDepolarizingProb p a true) = 2 * p / 3 := by
  simp [singleQubitDepolarizingProb]
  ring

/-- Conditional probability $\Pr(X^1 \mid Z^1) = \Pr(Z^1 \mid X^1) = 1/2$ for $p \neq 0$. -/
theorem singleQubitCondProb_eq_half {p : ℝ} (hp : p ≠ 0) :
    singleQubitDepolarizingProb p true true /
        (∑ a : Bool, singleQubitDepolarizingProb p a true) = 1 / 2 ∧
      singleQubitDepolarizingProb p true true /
        (∑ b : Bool, singleQubitDepolarizingProb p true b) = 1 / 2 := by
  rw [singleQubitMarginalZ_eq, singleQubitMarginalX_eq]
  simp only [singleQubitDepolarizingProb, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  constructor <;> field_simp [hp]

/-- Joint probability distribution $\Pr(X^{a_1 a_2} Z^{b_1 b_2})$ for two-qubit CNOT
depolarizing faults with error rate $p$ (Table II). -/
noncomputable def twoQubitDepolarizingProb (p : ℝ) (a₁ a₂ b₁ b₂ : Bool) : ℝ :=
  if !a₁ && !a₂ && !b₁ && !b₂ then 1 - p else p / 15

lemma twoQubitDepolarizingProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ a₂ b₁ b₂ : Bool) :
    0 ≤ twoQubitDepolarizingProb p a₁ a₂ b₁ b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [twoQubitDepolarizingProb] <;> linarith

/-- All `16` entries of Table II sum to `1`. -/
theorem sum_twoQubitDepolarizingProb (p : ℝ) :
    (∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      twoQubitDepolarizingProb p a₁ a₂ b₁ b₂) = 1 := by
  simp [twoQubitDepolarizingProb]
  ring

/-- Marginal probability $\Pr(X^{a_1 a_2}) = 4p/15$ for $(a_1, a_2) \neq (0, 0)$. -/
theorem twoQubitMarginalX_eq (p : ℝ) {a₁ a₂ : Bool} (ha : a₁ || a₂) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, twoQubitDepolarizingProb p a₁ a₂ b₁ b₂) = 4 * p / 15 := by
  cases a₁ <;> cases a₂ <;> simp_all [twoQubitDepolarizingProb] <;> ring

/-- Marginal probability $\Pr(Z^{b_1 b_2}) = 4p/15$ for $(b_1, b_2) \neq (0, 0)$. -/
theorem twoQubitMarginalZ_eq (p : ℝ) {b₁ b₂ : Bool} (hb : b₁ || b₂) :
    (∑ a₁ : Bool, ∑ a₂ : Bool, twoQubitDepolarizingProb p a₁ a₂ b₁ b₂) = 4 * p / 15 := by
  cases b₁ <;> cases b₂ <;> simp_all [twoQubitDepolarizingProb] <;> ring

/-- Conditional probability $\Pr(X^{a_1 a_2} \mid Z^{b_1 b_2}) = 1/4$ for nontrivial CNOT
Pauli pairs when $p \neq 0$. -/
theorem twoQubitCondProb_eq_quarter {p : ℝ} (hp : p ≠ 0) {a₁ a₂ b₁ b₂ : Bool}
    (ha : a₁ || a₂) (hb : b₁ || b₂) :
    twoQubitDepolarizingProb p a₁ a₂ b₁ b₂ /
      (∑ a₁' : Bool, ∑ a₂' : Bool, twoQubitDepolarizingProb p a₁' a₂' b₁ b₂) = 1 / 4 := by
  rw [twoQubitMarginalZ_eq p hb]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp_all [twoQubitDepolarizingProb] <;> field_simp [hp]

end DepolarizingTables

/-! ### 2. Six Correlated Fault Classes and Table III Conditional Probabilities -/

section ReweightingTable

/-- The six basic matching edge classes `a`–`f` on the primal 3D space-time decoding lattice
(Fig. 5). -/
inductive PrimalEdgeType
  | a
  | b
  | c
  | d
  | e
  | f
  deriving DecidableEq, Repr

instance : Fintype PrimalEdgeType where
  elems := {.a, .b, .c, .d, .e, .f}
  complete x := by cases x <;> simp

/-- Labels of correlated matching edges on the dual 3D space-time decoding lattice (Fig. 5 and
Table III). -/
inductive DualCorrelatedLabel
  | a0
  | a1
  | b0
  | c1
  | c2
  | d1
  | d2
  | e1
  | e2
  | f1
  | f2
  deriving DecidableEq, Repr

instance : Fintype DualCorrelatedLabel where
  elems := {.a0, .a1, .b0, .c1, .c2, .d1, .d2, .e1, .e2, .f1, .f2}
  complete x := by cases x <;> simp

/-- Incidence predicate identifying the `32` correlated primal-dual pairs in Fig. 5 and
Table III. -/
def isCorrelatedPair : PrimalEdgeType → DualCorrelatedLabel → Bool
  | .a, .c1 | .a, .c2 | .a, .d1 | .a, .d2 | .a, .f1 => true
  | .b, .d1 => true
  | .c, .a0 | .c, .a1 | .c, .d1 | .c, .d2 | .c, .e1 => true
  | .d, .a0 | .d, .a1 | .d, .b0 | .d, .c1 | .d, .c2 | .d, .d1 | .d, .d2
  | .d, .e1 | .d, .e2 | .d, .f1 | .d, .f2 => true
  | .e, .c1 | .e, .d1 | .e, .d2 | .e, .f1 | .e, .f2 => true
  | .f, .a0 | .f, .d1 | .f, .d2 | .f, .e1 | .f, .e2 => true
  | _, _ => false

/-- Exact count of the `32` correlated primal-dual pairs in Table III. -/
theorem card_correlated_pairs :
    (Finset.univ.filter fun p : PrimalEdgeType × DualCorrelatedLabel ↦
      isCorrelatedPair p.1 p.2).card = 32 := by
  decide

/-- Standalone occurrence probability $P(\mathrm{a}) = 4 \cdot \frac{4p}{15} + p = \frac{31p}{15}$
from Eq. (1). -/
noncomputable def standaloneProbA (p : ℝ) : ℝ :=
  4 * (4 * p / 15) + p

theorem standaloneProbA_eq (p : ℝ) : standaloneProbA p = 31 * p / 15 := by
  unfold standaloneProbA
  ring

/-- Standalone occurrence probabilities $P(e)$ for the six basic primal matching edge classes
`a`–`f` under low physical error rate $p$ (Section IV.B.2, Eq. (1) and text following). -/
noncomputable def standaloneEdgeProb (t : PrimalEdgeType) (p : ℝ) : ℝ :=
  match t with
  | .a => 31 * p / 15
  | .b => 18 * p / 15
  | .c => 16 * p / 15
  | .d => 42 * p / 15
  | .e => 8 * p / 15
  | .f => 8 * p / 15

theorem standaloneEdgeProb_a_eq (p : ℝ) : standaloneEdgeProb .a p = standaloneProbA p :=
  (standaloneProbA_eq p).symm

theorem standaloneEdgeProb_d_eq (p : ℝ) : standaloneEdgeProb .d p = 42 * p / 15 :=
  rfl

lemma standaloneEdgeProb_pos (t : PrimalEdgeType) {p : ℝ} (hp0 : 0 < p) :
    0 < standaloneEdgeProb t p := by
  cases t <;> simp only [standaloneEdgeProb] <;> linarith

/-- Underlying basic edge class `a`–`f` of a correlated dual-lattice edge label. -/
def dualEdgeBaseType : DualCorrelatedLabel → PrimalEdgeType
  | .a0 | .a1 => .a
  | .b0 => .b
  | .c1 | .c2 => .c
  | .d1 | .d2 => .d
  | .e1 | .e2 => .e
  | .f1 | .f2 => .f

/-- Symmetric dual-lattice counterpart label $l'$ on `dualEdgeBaseType l` for each correlated
primal-dual pair `(t, l)` in Table III. -/
def dualMirrorLabel : PrimalEdgeType → DualCorrelatedLabel → DualCorrelatedLabel
  | .a, .c1 => .a0
  | .a, .c2 => .a1
  | .a, .d1 => .a0
  | .a, .d2 => .a1
  | .a, .f1 => .a0
  | .b, .d1 => .b0
  | .c, .a0 => .c1
  | .c, .a1 => .c2
  | .c, .d1 => .c1
  | .c, .d2 => .c2
  | .c, .e1 => .c1
  | .d, .a0 => .d1
  | .d, .a1 => .d2
  | .d, .b0 => .d1
  | .d, .c1 => .d1
  | .d, .c2 => .d2
  | .d, .d1 => .d1
  | .d, .d2 => .d2
  | .d, .e1 => .d1
  | .d, .e2 => .d2
  | .d, .f1 => .d1
  | .d, .f2 => .d2
  | .e, .c1 => .e1
  | .e, .d1 => .e1
  | .e, .d2 => .e2
  | .e, .f1 => .e1
  | .e, .f2 => .e2
  | .f, .a0 => .f1
  | .f, .d1 => .f1
  | .f, .d2 => .f2
  | .f, .e1 => .f1
  | .f, .e2 => .f2
  | _, l => l

/-- Mirroring preserves Table III correlation incidence and is involutive on correlated pairs. -/
theorem isCorrelatedPair_dualMirrorLabel (t : PrimalEdgeType) (l : DualCorrelatedLabel)
    (h : isCorrelatedPair t l = true) :
    isCorrelatedPair (dualEdgeBaseType l) (dualMirrorLabel t l) = true ∧
      dualEdgeBaseType (dualMirrorLabel t l) = t ∧
      dualMirrorLabel (dualEdgeBaseType l) (dualMirrorLabel t l) = l := by
  cases t <;> cases l <;> simp_all [isCorrelatedPair, dualEdgeBaseType, dualMirrorLabel]

/-- Joint occurrence probability $P(\mathrm{a}, \mathrm{d}_1) = 3p / 15$ arising from the three
contributing CNOT fault mechanisms. -/
noncomputable def jointProbAD1 (p : ℝ) : ℝ :=
  3 * p / 15

/-- Conditional probability $P(\mathrm{d}_1 \mid \mathrm{a}) = P(\mathrm{a}, \mathrm{d}_1) /
P(\mathrm{a}) = 3 / 31$ for $p \neq 0$. -/
theorem condProbD1GivenA_eq {p : ℝ} (hp : p ≠ 0) :
    jointProbAD1 p / standaloneProbA p = 3 / 31 := by
  rw [jointProbAD1, standaloneProbA_eq]
  field_simp [hp]

/-- Conditional probabilities $P(\text{dual} \mid \text{primal})$ from Table III (`1` if
uncorrelated). -/
noncomputable def table3CondProb : PrimalEdgeType → DualCorrelatedLabel → ℝ
  | .a, .c1 => 1 / 31
  | .a, .c2 => 1 / 31
  | .a, .d1 => 3 / 31
  | .a, .d2 => 3 / 31
  | .a, .f1 => 2 / 31
  | .b, .d1 => 1 / 2
  | .c, .a0 => 1 / 16
  | .c, .a1 => 1 / 16
  | .c, .d1 => 3 / 16
  | .c, .d2 => 3 / 16
  | .c, .e1 => 1 / 8
  | .d, .a0 => 1 / 14
  | .d, .a1 => 1 / 14
  | .d, .b0 => 3 / 14
  | .d, .c1 => 1 / 14
  | .d, .c2 => 1 / 14
  | .d, .d1 => 1 / 21
  | .d, .d2 => 1 / 21
  | .d, .e1 => 1 / 42
  | .d, .e2 => 1 / 42
  | .d, .f1 => 1 / 42
  | .d, .f2 => 1 / 42
  | .e, .c1 => 1 / 4
  | .e, .d1 => 1 / 8
  | .e, .d2 => 1 / 8
  | .e, .f1 => 1 / 8
  | .e, .f2 => 1 / 8
  | .f, .a0 => 1 / 4
  | .f, .d1 => 1 / 8
  | .f, .d2 => 1 / 8
  | .f, .e1 => 1 / 8
  | .f, .e2 => 1 / 8
  | _, _ => 1

/-- Every correlated entry in Table III lies strictly between `0` and `1`. -/
theorem table3CondProb_pos_and_lt_one (t : PrimalEdgeType) (l : DualCorrelatedLabel)
    (h : isCorrelatedPair t l = true) :
    0 < table3CondProb t l ∧ table3CondProb t l < 1 := by
  cases t <;> cases l <;> simp_all [isCorrelatedPair, table3CondProb] <;> norm_num

/-- Every correlated pair in Table III yields a strictly positive reweighted edge weight
$-\ln P(\text{dual} \mid \text{primal}) > 0$. -/
theorem reweightedLogWeight_pos (t : PrimalEdgeType) (l : DualCorrelatedLabel)
    (h : isCorrelatedPair t l = true) :
    0 < -Real.log (table3CondProb t l) := by
  obtain ⟨hpos, hlt⟩ := table3CondProb_pos_and_lt_one t l h
  exact Right.neg_pos_iff.mpr (Real.log_neg hpos hlt)

/-- Exact Bayes joint-probability reciprocity $P(t)\,P(l \mid t) = P(l)\,P(t \mid l)$ across
all `32` correlated primal-dual pairs in Table III. -/
theorem table3_bayes_reciprocity (t : PrimalEdgeType) (l : DualCorrelatedLabel)
    (h : isCorrelatedPair t l = true) (p : ℝ) :
    standaloneEdgeProb t p * table3CondProb t l =
      standaloneEdgeProb (dualEdgeBaseType l) p *
        table3CondProb (dualEdgeBaseType l) (dualMirrorLabel t l) := by
  cases t <;> cases l <;>
    simp_all [isCorrelatedPair, standaloneEdgeProb, table3CondProb, dualEdgeBaseType,
      dualMirrorLabel] <;> ring

/-- In the low-error-rate regime $0 < p < 15 / 882$, conditioning on a correlated primal edge
strictly decreases the log-likelihood edge weight $-\ln P(\text{dual} \mid \text{primal}) <
-\ln P(\text{dual})$ for every one of the `32` correlated pairs in Table III. -/
theorem table3_reweight_decreases_weight (t : PrimalEdgeType) (l : DualCorrelatedLabel)
    (h : isCorrelatedPair t l = true) {p : ℝ} (hp0 : 0 < p) (hp : p < 15 / 882) :
    -Real.log (table3CondProb t l) < -Real.log (standaloneEdgeProb (dualEdgeBaseType l) p) := by
  have hpos : 0 < standaloneEdgeProb (dualEdgeBaseType l) p :=
    standaloneEdgeProb_pos (dualEdgeBaseType l) hp0
  have hlt : standaloneEdgeProb (dualEdgeBaseType l) p < table3CondProb t l := by
    cases t <;> cases l <;>
      simp_all [isCorrelatedPair, standaloneEdgeProb, table3CondProb, dualEdgeBaseType] <;>
      linarith
  exact neg_lt_neg (Real.log_lt_log hpos hlt)

end ReweightingTable

/-! ### 3. Symmetric Bayesian Log-Likelihood Reweighting -/

section BayesianSymmetry

/-- Log-likelihood edge weight $-\ln P$. -/
noncomputable def bayesianEdgeWeight (prob : ℝ) : ℝ :=
  -Real.log prob

/-- Pointwise mutual information discount $\ln \frac{P(e_X, e_Z)}{P(e_X) P(e_Z)}$. -/
noncomputable def bayesianCouplingDiscount (pX pZ pXZ : ℝ) : ℝ :=
  Real.log (pXZ / (pX * pZ))

/-- Bayesian reweighting shifts $X$- and $Z$-lattice log-likelihood weights by the exact same
symmetric pointwise mutual information discount. -/
theorem bayesian_reweight_symm {pX pZ pXZ : ℝ} (hpX : 0 < pX) (hpZ : 0 < pZ) (hpXZ : 0 < pXZ) :
    bayesianEdgeWeight pZ - bayesianEdgeWeight (pXZ / pX) =
        bayesianCouplingDiscount pX pZ pXZ ∧
      bayesianEdgeWeight pX - bayesianEdgeWeight (pXZ / pZ) =
        bayesianCouplingDiscount pX pZ pXZ := by
  have h1 : pXZ / pX / pZ = pXZ / (pX * pZ) := div_div pXZ pX pZ
  have h2 : pXZ / pZ / pX = pXZ / (pX * pZ) := by
    rw [div_div, mul_comm]
  constructor
  · simp only [bayesianEdgeWeight, bayesianCouplingDiscount]
    rw [sub_neg_eq_add, neg_add_eq_sub, ← Real.log_div (div_ne_zero hpXZ.ne' hpX.ne') hpZ.ne', h1]
  · simp only [bayesianEdgeWeight, bayesianCouplingDiscount]
    rw [sub_neg_eq_add, neg_add_eq_sub, ← Real.log_div (div_ne_zero hpXZ.ne' hpZ.ne') hpX.ne', h2]

end BayesianSymmetry

end Papers.arxiv_2509_06756
