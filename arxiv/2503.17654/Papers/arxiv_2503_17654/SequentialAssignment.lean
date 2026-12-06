module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Ding, Abhiram Gorle, Sagnik
   Bhattacharya, Divija Hasteer, Naomi Sagan, Tsachy Weissman, "LZMidi: Compression-Based
   Symbolic Music Generation", arXiv:2503.17654 (v1), https://arxiv.org/abs/2503.17654v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17654.TreeParsing
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# LZ78 Sequential Probability Assignment, Log Loss, and Discrete KL Divergence

This module formalizes the node-wise sequential probability assignment (SPA), Dirichlet-smoothed
LZ78 probability assignment, induced sequence probability model $Q^m_{X^n}$, log loss $L(x^n)$,
and discrete Kullback-Leibler divergence bridge for probability mass functions from Connor Ding,
Abhiram Gorle, Sagnik Bhattacharya, Divija Hasteer, Naomi Sagan, and Tsachy Weissman,
*LZMidi: Compression-Based Symbolic Music Generation* (`arXiv:2503.17654v1`), proved under
standard Lean axioms.

## Main declarations

- `NodeSPA`, `NodeSPA.prob`, `NodeSPA.prob_nonneg`, `NodeSPA.prob_le_one`,
  `NodeSPA.sum_prob_eq_one`, `IsAsymptoticallyConsistent`: node-level sequential probability
  assignment mapping an observed node symbol history `s : List α` to a `PMF α`, together with
  asymptotic empirical-frequency consistency along individual sequences.
- `dirichletWeight`, `dirichletWeight_pos`, `dirichletWeight_nonneg`,
  `sum_dirichletWeight_eq_one`, `dirichletNodeSPA`, `dirichletNodeSPA_prob`,
  `dirichletNodeSPA_prob_pos`, `dirichletNodeSPA_isAsymptoticallyConsistent`: Dirichlet-smoothed
  LZ78 node SPA with parameter $\gamma > 0$, positivity, normalization, and asymptotic
  consistency.
- `lz78SeqWeight`, `lz78SeqWeight_nonneg`, `sum_lz78SeqWeight_eq_one`, `lz78SeqPMF`,
  `lz78SeqPMF_apply_toReal`, `lz78SeqPMF_pos_of_prob_pos`, `neg_log_lz78SeqPMF_eq_sum`:
  induced sequence probability model $Q^m_{X^n}$ on `Fin n → α` obtained by multiplying node SPA
  predictions along the LZ78 traversal `st.traceNode y t`, and log-likelihood decomposition.
- `lz78LogLoss`, `lz78LogLoss_nonneg`, `mul_lz78LogLoss_eq_neg_log`: normalized negative
  log-likelihood $L(x^n) = -\frac{1}{n} \sum_{t=1}^n \log q_t(x_t \mid x^{t-1})$ and its
  nonnegativity and relation to `lz78SeqPMF`.
- `klDiv_pmf_eq_ofReal_sum`, `klDiv_pmf_ne_top`, `sum_pmf_mul_log_div_nonneg`: discrete
  Kullback-Leibler divergence bridge expressing `InformationTheory.klDiv` between `PMF` measures
  on a finite discrete measurable space as `ENNReal.ofReal` of the finite relative-entropy sum.

## Source correspondence

- `Mathematical_Background.tex`: `dirichletWeight`, `dirichletNodeSPA`.
- `Appendix.tex` (Appendix A, Definition B.1, Theorem B.4):
  `NodeSPA`, `IsAsymptoticallyConsistent`, `dirichletNodeSPA_isAsymptoticallyConsistent`,
  `lz78SeqPMF`, `neg_log_lz78SeqPMF_eq_sum`, `lz78LogLoss`, and `klDiv_pmf_eq_ofReal_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17654

open Filter Topology MeasureTheory ENNReal

/-! ### Node-Wise Sequential Probability Assignment -/

/-- A node-wise sequential probability assignment over a finite alphabet `α` maps the finite
sequence `s : List α` of symbols previously observed at a prefix-tree node to a probability mass
function on `α` (including `[]` for an unseen node). -/
@[ext]
structure NodeSPA (α : Type*) [Fintype α] where
  /-- Conditional probability mass function assigned to next symbols given node history `s`. -/
  assign : List α → PMF α

attribute [nolint defsWithUnderscore] NodeSPA.assign

/-- Real-valued probability assigned to symbol `a` given node symbol history `s`. -/
@[nolint defsWithUnderscore]
noncomputable def NodeSPA.prob {α : Type*} [Fintype α]
    (q : NodeSPA α) (s : List α) (a : α) : ℝ :=
  (q.assign s a).toReal

theorem NodeSPA.prob_def {α : Type*} [Fintype α]
    (q : NodeSPA α) (s : List α) (a : α) :
    q.prob s a = (q.assign s a).toReal := by rfl

/-- Node SPA probabilities are nonnegative. -/
theorem NodeSPA.prob_nonneg {α : Type*} [Fintype α]
    (q : NodeSPA α) (s : List α) (a : α) :
    0 ≤ q.prob s a :=
  ENNReal.toReal_nonneg

/-- Node SPA probabilities are at most `1`. -/
theorem NodeSPA.prob_le_one {α : Type*} [Fintype α]
    (q : NodeSPA α) (s : List α) (a : α) :
    q.prob s a ≤ 1 := by
  have hle : q.assign s a ≤ 1 := PMF.coe_le_one (q.assign s) a
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Node SPA probabilities sum to `1` over the finite alphabet `α`. -/
theorem NodeSPA.sum_prob_eq_one {α : Type*} [Fintype α]
    (q : NodeSPA α) (s : List α) :
    ∑ a : α, q.prob s a = 1 := by
  have hsum : ∑ a : α, q.assign s a = 1 :=
    (tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha).symm.trans (q.assign s).tsum_coe
  have hfin : ∀ a ∈ (Finset.univ : Finset α), q.assign s a ≠ ⊤ :=
    fun a _ ↦ (q.assign s).apply_ne_top a
  simp only [NodeSPA.prob]
  rw [← ENNReal.toReal_sum hfin, hsum, ENNReal.toReal_one]

/-- A node SPA is asymptotically consistent if for every individual sequence `y : ℕ → α` and every
symbol `a : α`, $q(a \mid y^m) - \frac{\mathcal{C}(a \mid y^m)}{m} \to 0$ as $m \to \infty$
(Theorem B.4). -/
@[expose, nolint defsWithUnderscore]
def IsAsymptoticallyConsistent {α : Type*} [Fintype α] [DecidableEq α]
    (q : NodeSPA α) : Prop :=
  ∀ (y : ℕ → α) (a : α),
    Tendsto (fun m : ℕ ↦
      q.prob (seqPrefix y m) a - (symbolCount a (seqPrefix y m) : ℝ) / (m : ℝ))
      atTop (nhds 0)

theorem IsAsymptoticallyConsistent.tendsto {α : Type*} [Fintype α] [DecidableEq α]
    {q : NodeSPA α} (hq : IsAsymptoticallyConsistent q) (y : ℕ → α) (a : α) :
    Tendsto (fun m : ℕ ↦
      q.prob (seqPrefix y m) a - (symbolCount a (seqPrefix y m) : ℝ) / (m : ℝ))
      atTop (nhds 0) :=
  hq y a

/-! ### Dirichlet-Smoothed LZ78 Probability Assignment -/

/-- Dirichlet-smoothed conditional probability weight
$\frac{N(a \mid u) + \gamma}{\sum_{a' \in \mathcal{A}} N(a' \mid u) + \gamma |\mathcal{A}|}$
with prior parameter `γ`. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletWeight {α : Type*} [Fintype α] (γ : ℝ) (c : α → ℕ) (a : α) : ℝ :=
  ((c a : ℝ) + γ) / ((∑ a' : α, (c a' : ℝ)) + γ * (Fintype.card α : ℝ))

theorem dirichletWeight_def {α : Type*} [Fintype α] (γ : ℝ) (c : α → ℕ) (a : α) :
    dirichletWeight γ c a =
      ((c a : ℝ) + γ) / ((∑ a' : α, (c a' : ℝ)) + γ * (Fintype.card α : ℝ)) := by rfl

private lemma dirichlet_denom_pos {α : Type*} [Fintype α] [Nonempty α]
    {γ : ℝ} (hγ : 0 < γ) (c : α → ℕ) :
    0 < (∑ a' : α, (c a' : ℝ)) + γ * (Fintype.card α : ℝ) := by
  have hsum_nonneg : 0 ≤ ∑ a' : α, (c a' : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hprior_pos : 0 < γ * (Fintype.card α : ℝ) :=
    mul_pos hγ hcard_pos
  linarith

/-- For a nonempty finite alphabet and `γ > 0`, every Dirichlet-smoothed weight is strictly
positive. -/
theorem dirichletWeight_pos {α : Type*} [Fintype α] [Nonempty α]
    {γ : ℝ} (hγ : 0 < γ) (c : α → ℕ) (a : α) :
    0 < dirichletWeight γ c a := by
  have hnum_pos : 0 < (c a : ℝ) + γ := by
    linarith [Nat.cast_nonneg (α := ℝ) (c a)]
  exact div_pos hnum_pos (dirichlet_denom_pos hγ c)

/-- For a nonempty finite alphabet and `γ > 0`, every Dirichlet-smoothed weight is
nonnegative. -/
theorem dirichletWeight_nonneg {α : Type*} [Fintype α] [Nonempty α]
    {γ : ℝ} (hγ : 0 < γ) (c : α → ℕ) (a : α) :
    0 ≤ dirichletWeight γ c a :=
  (dirichletWeight_pos hγ c a).le

/-- Dirichlet-smoothed weights sum to `1` over the alphabet `α`. -/
theorem sum_dirichletWeight_eq_one {α : Type*} [Fintype α] [Nonempty α]
    {γ : ℝ} (hγ : 0 < γ) (c : α → ℕ) :
    ∑ a : α, dirichletWeight γ c a = 1 := by
  have hden_ne : (∑ a' : α, (c a' : ℝ)) + γ * (Fintype.card α : ℝ) ≠ 0 :=
    (dirichlet_denom_pos hγ c).ne'
  simp only [dirichletWeight, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card α : ℝ) γ]
  exact div_self hden_ne

/-- Node-wise sequential probability assignment induced by a Dirichlet prior with parameter
`γ > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletNodeSPA {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (γ : ℝ) (hγ : 0 < γ) : NodeSPA α where
  assign s := PMF.ofFintype
    (fun a ↦ ENNReal.ofReal (dirichletWeight γ (fun b ↦ symbolCount b s) a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun a _ ↦ dirichletWeight_nonneg hγ (fun b ↦ symbolCount b s) a),
        sum_dirichletWeight_eq_one hγ (fun b ↦ symbolCount b s), ENNReal.ofReal_one])

/-- Evaluating `dirichletNodeSPA` yields the rational Dirichlet-smoothed weight. -/
theorem dirichletNodeSPA_prob {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (γ : ℝ) (hγ : 0 < γ) (s : List α) (a : α) :
    (dirichletNodeSPA γ hγ).prob s a = dirichletWeight γ (fun b ↦ symbolCount b s) a := by
  simp only [NodeSPA.prob, dirichletNodeSPA, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (dirichletWeight_nonneg hγ (fun b ↦ symbolCount b s) a)

/-- Every symbol receives strictly positive probability under `dirichletNodeSPA`. -/
theorem dirichletNodeSPA_prob_pos {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (γ : ℝ) (hγ : 0 < γ) (s : List α) (a : α) :
    0 < (dirichletNodeSPA γ hγ).prob s a := by
  rw [dirichletNodeSPA_prob]
  exact dirichletWeight_pos hγ (fun b ↦ symbolCount b s) a

/-- The Dirichlet-smoothed LZ78 node SPA is asymptotically consistent for every `γ > 0`. -/
theorem dirichletNodeSPA_isAsymptoticallyConsistent {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (γ : ℝ) (hγ : 0 < γ) :
    IsAsymptoticallyConsistent (dirichletNodeSPA (α := α) γ hγ) := by
  intro y a
  have hsum_eq : ∀ m : ℕ, (∑ b : α, (symbolCount b (seqPrefix y m) : ℝ)) = (m : ℝ) := by
    intro m
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_symbolCount_eq_length (seqPrefix y m)).trans (seqPrefix_length y m)
  have hbound : ∀ m : ℕ, 1 ≤ m →
      |(dirichletNodeSPA γ hγ).prob (seqPrefix y m) a -
          (symbolCount a (seqPrefix y m) : ℝ) / (m : ℝ)| ≤
        (γ * (Fintype.card α : ℝ)) / ((m : ℝ) + γ * (Fintype.card α : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : (0 : ℝ) < (m : ℝ) + γ * (Fintype.card α : ℝ) := by positivity
    rw [dirichletNodeSPA_prob, dirichletWeight, hsum_eq m]
    have hdiff : ((symbolCount a (seqPrefix y m) : ℝ) + γ) /
          ((m : ℝ) + γ * (Fintype.card α : ℝ)) -
          (symbolCount a (seqPrefix y m) : ℝ) / (m : ℝ) =
        γ * ((m : ℝ) - (Fintype.card α : ℝ) * (symbolCount a (seqPrefix y m) : ℝ)) /
          ((m : ℝ) * ((m : ℝ) + γ * (Fintype.card α : ℝ))) := by
      field_simp [hm_pos.ne', hden_pos.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos hden_pos), abs_mul, abs_of_pos hγ]
    have hcnt_le : (symbolCount a (seqPrefix y m) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (symbolCount_le_length a (seqPrefix y m)).trans_eq (seqPrefix_length y m)
    have hcnt_nonneg : (0 : ℝ) ≤ (symbolCount a (seqPrefix y m) : ℝ) := Nat.cast_nonneg _
    have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α)
    have habs : |(m : ℝ) - (Fintype.card α : ℝ) * (symbolCount a (seqPrefix y m) : ℝ)| ≤
        (Fintype.card α : ℝ) * (m : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    have hnum_le : γ * |(m : ℝ) - (Fintype.card α : ℝ) * (symbolCount a (seqPrefix y m) : ℝ)| ≤
        γ * ((Fintype.card α : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left habs hγ.le
    calc
      γ * |(m : ℝ) - (Fintype.card α : ℝ) * (symbolCount a (seqPrefix y m) : ℝ)| /
          ((m : ℝ) * ((m : ℝ) + γ * (Fintype.card α : ℝ)))
          ≤ (γ * ((Fintype.card α : ℝ) * (m : ℝ))) /
              ((m : ℝ) * ((m : ℝ) + γ * (Fintype.card α : ℝ))) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hm_pos hden_pos).le
      _ = (γ * (Fintype.card α : ℝ)) / ((m : ℝ) + γ * (Fintype.card α : ℝ)) := by
            field_simp [hm_pos.ne', hden_pos.ne']
  have hden_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + γ * (Fintype.card α : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hbound_zero : Tendsto (fun m : ℕ ↦
      (γ * (Fintype.card α : ℝ)) / ((m : ℝ) + γ * (Fintype.card α : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_top
  rw [Metric.tendsto_atTop] at hbound_zero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbound_zero ε hε
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
  have hmN : N ≤ m := le_trans (le_max_left N 1) hm
  have hNm := hN m hmN
  rw [Real.dist_eq, sub_zero] at hNm ⊢
  have hpos : 0 ≤ (γ * (Fintype.card α : ℝ)) / ((m : ℝ) + γ * (Fintype.card α : ℝ)) := by
    positivity
  rw [abs_of_nonneg hpos] at hNm
  exact lt_of_le_of_lt (hbound m hm1) hNm

/-! ### Induced Sequence Probability Model and Log Loss -/

private theorem traceNode_eq {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (y : Fin n → α) (t : Fin n) :
    st.traceNode y t = st.traceList [] (prefixList y t.val) :=
  st.traceNode_def y t

private lemma prefixList_snoc_of_le {α : Type*} {n : ℕ}
    (y : Fin n → α) (a : α) {k : ℕ} (hk : k ≤ n) :
    prefixList (Fin.snoc y a) k = prefixList y k := by
  apply List.ext_getElem
  · simp [hk, Nat.le_succ_of_le hk]
  · intro i hi1 _
    have hik : i < k := by
      simpa [Nat.le_succ_of_le hk] using hi1
    have hin : i < n := Nat.lt_of_lt_of_le hik hk
    simp only [prefixList_def, List.getElem_take, List.getElem_ofFn]
    have hcast : (⟨i, Nat.lt_of_lt_of_le hik (Nat.le_succ_of_le hk)⟩ : Fin (n + 1)) =
        Fin.castSucc ⟨i, hin⟩ := rfl
    rw [hcast]
    simp only [Fin.snoc_castSucc]

private lemma traceNode_snoc_castSucc {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (y : Fin n → α) (a : α) (i : Fin n) :
    st.traceNode (Fin.snoc y a) i.castSucc = st.traceNode y i := by
  rw [traceNode_eq, traceNode_eq, Fin.val_castSucc,
    prefixList_snoc_of_le y a (Nat.le_of_lt i.isLt)]

private lemma traceNode_snoc_last {α : Type*} [DecidableEq α] {n : ℕ}
    (st : LZ78State α) (y : Fin n → α) (a : α) :
    st.traceNode (Fin.snoc y a) (Fin.last n) = st.traceList [] (prefixList y n) := by
  rw [traceNode_eq, Fin.val_last, prefixList_snoc_of_le y a le_rfl]

/-- Sequential product weight $Q^m_{X^n}(y^n) = \prod_{t=1}^n q(y_t \mid \mathcal{S}(z_t^m))$
induced by an LZ78 prefix-tree state `st` and a node-wise SPA `q`. -/
@[nolint defsWithUnderscore]
noncomputable def lz78SeqWeight {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α) : ℝ :=
  ∏ t : Fin n, q.prob (st.history (st.traceNode y t)) (y t)

theorem lz78SeqWeight_def {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α) :
    lz78SeqWeight st q y = ∏ t : Fin n, q.prob (st.history (st.traceNode y t)) (y t) := by rfl

/-- Sequential LZ78 weights are nonnegative. -/
theorem lz78SeqWeight_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α) :
    0 ≤ lz78SeqWeight st q y :=
  Finset.prod_nonneg fun t _ ↦ q.prob_nonneg (st.history (st.traceNode y t)) (y t)

private lemma lz78SeqWeight_snoc {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α) (a : α) :
    lz78SeqWeight st q (Fin.snoc y a) =
      lz78SeqWeight st q y * q.prob (st.history (st.traceList [] (prefixList y n))) a := by
  simp only [lz78SeqWeight, Fin.prod_univ_castSucc, traceNode_snoc_castSucc,
    traceNode_snoc_last, Fin.snoc_castSucc, Fin.snoc_last]

/-- Sequential LZ78 weights sum to `1` over all sequences `y : Fin n → α`. -/
theorem sum_lz78SeqWeight_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) (n : ℕ) :
    ∑ y : Fin n → α, lz78SeqWeight st q y = 1 := by
  induction n with
  | zero =>
    simp [lz78SeqWeight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + 1) ↦ α), Fintype.sum_prod_type_right]
    simp only [Fin.snocEquiv_apply, lz78SeqWeight_snoc st q, ← Finset.mul_sum,
      q.sum_prob_eq_one, mul_one]
    exact ih

/-- Induced sequence probability mass function $Q^m_{X^n}$ on `Fin n → α` defined by an LZ78
state `st` and node SPA `q`. -/
@[nolint defsWithUnderscore]
noncomputable def lz78SeqPMF {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) (n : ℕ) : PMF (Fin n → α) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (lz78SeqWeight st q y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ lz78SeqWeight_nonneg st q y),
      sum_lz78SeqWeight_eq_one st q n, ENNReal.ofReal_one])

/-- Evaluating `lz78SeqPMF` yields the sequential product weight `lz78SeqWeight`. -/
theorem lz78SeqPMF_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α) :
    ((lz78SeqPMF st q n) y).toReal = lz78SeqWeight st q y := by
  simp only [lz78SeqPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (lz78SeqWeight_nonneg st q y)

/-- If every step probability along the LZ78 traversal of `y` is positive, then `y` has strictly
positive probability under `lz78SeqPMF`. -/
theorem lz78SeqPMF_pos_of_prob_pos {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α)
    (hpos : ∀ t : Fin n, 0 < q.prob (st.history (st.traceNode y t)) (y t)) :
    0 < ((lz78SeqPMF st q n) y).toReal := by
  rw [lz78SeqPMF_apply_toReal st q y]
  exact Finset.prod_pos fun t _ ↦ hpos t

/-- Negative log-probability under `lz78SeqPMF` decomposes as the sum of step-wise negative
log-probabilities along the LZ78 traversal. -/
theorem neg_log_lz78SeqPMF_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (y : Fin n → α)
    (hpos : ∀ t : Fin n, 0 < q.prob (st.history (st.traceNode y t)) (y t)) :
    -Real.log (((lz78SeqPMF st q n) y).toReal) =
      ∑ t : Fin n, -Real.log (q.prob (st.history (st.traceNode y t)) (y t)) := by
  rw [lz78SeqPMF_apply_toReal st q y, lz78SeqWeight,
    Real.log_prod (fun t _ ↦ (hpos t).ne'), Finset.sum_neg_distrib]

/-- Normalized log loss $L(x^n) = -\frac{1}{n} \sum_{t=1}^n \log q_t(x_t \mid x^{t-1})$ of a
sequence `x : Fin n → α` under an LZ78 sequential probability assignment. -/
@[nolint defsWithUnderscore]
noncomputable def lz78LogLoss {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (x : Fin n → α) : ℝ :=
  -((n : ℝ)⁻¹) * ∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t))

theorem lz78LogLoss_def {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (x : Fin n → α) :
    lz78LogLoss st q x =
      -((n : ℝ)⁻¹) * ∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t)) := by rfl

/-- Log loss under any node SPA is nonnegative. -/
theorem lz78LogLoss_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (x : Fin n → α) :
    0 ≤ lz78LogLoss st q x := by
  have hsum_nonpos :
      ∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t)) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ Real.log_nonpos (q.prob_nonneg _ _) (q.prob_le_one _ _)
  have hinv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hneg_nonneg :
      0 ≤ -∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t)) :=
    neg_nonneg.mpr hsum_nonpos
  calc
    0 ≤ (n : ℝ)⁻¹ * (-∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t))) :=
      mul_nonneg hinv_nonneg hneg_nonneg
    _ = lz78LogLoss st q x := by
      rw [lz78LogLoss]
      ring

/-- Multiplying the normalized log loss by sequence length `n` recovers the negative
log-likelihood under `lz78SeqPMF`. -/
theorem mul_lz78LogLoss_eq_neg_log {α : Type*} [Fintype α] [DecidableEq α]
    (st : LZ78State α) (q : NodeSPA α) {n : ℕ} (x : Fin n → α)
    (hpos : ∀ t : Fin n, 0 < q.prob (st.history (st.traceNode x t)) (x t)) :
    (n : ℝ) * lz78LogLoss st q x = -Real.log (((lz78SeqPMF st q n) x).toReal) := by
  rw [neg_log_lz78SeqPMF_eq_sum st q x hpos, lz78LogLoss, Finset.sum_neg_distrib]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    calc
      (n : ℝ) * (-((n : ℝ)⁻¹) *
          ∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t)))
          = ((n : ℝ) * (n : ℝ)⁻¹) *
              (-∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t))) := by ring
      _ = 1 * (-∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t))) := by
          rw [mul_inv_cancel₀ hn_ne]
      _ = -∑ t : Fin n, Real.log (q.prob (st.history (st.traceNode x t)) (x t)) := one_mul _

/-! ### Discrete Kullback-Leibler Divergence Bridge on `PMF` -/

private lemma pmf_toMeasure_ac_of_support {β : Type*} [Finite β]
    {mβ : MeasurableSpace β} [DiscreteMeasurableSpace β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    P.toMeasure ≪ Q.toMeasure := by
  let _ : Fintype β := Fintype.ofFinite β
  refine Measure.AbsolutelyContinuous.mk fun s _ ↦ ?_
  rw [PMF.toMeasure_apply_fintype, Finset.sum_eq_zero_iff]
  intro hs
  rw [PMF.toMeasure_apply_fintype, Finset.sum_eq_zero_iff]
  intro y hy
  have hQy : s.indicator Q y = 0 := hs y hy
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem hys] at hQy
    have hPy : P y = 0 := by
      by_contra hne
      exact hsupp y hne hQy
    exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hPy
  · exact Set.indicator_of_notMem hys P

private lemma pmf_integral_llr_eq_sum {β : Type*} [Fintype β]
    {mβ : MeasurableSpace β} [DiscreteMeasurableSpace β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    ∫ y, llr P.toMeasure Q.toMeasure y ∂P.toMeasure +
      Q.toMeasure.real Set.univ - P.toMeasure.real Set.univ =
      ∑ y : β, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal) := by
  have h_ac := pmf_toMeasure_ac_of_support P Q hsupp
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hPy : P y = 0
  · simp [hPy]
  · congr 1
    have hQy : Q y ≠ 0 := hsupp y hPy
    have hwd : Q.toMeasure.withDensity (P.toMeasure.rnDeriv Q.toMeasure) = P.toMeasure :=
      Measure.withDensity_rnDeriv_eq P.toMeasure Q.toMeasure h_ac
    have hsing : P.toMeasure {y} = Q.toMeasure {y} * P.toMeasure.rnDeriv Q.toMeasure y := by
      have h1 : P.toMeasure {y} =
          (Q.toMeasure.withDensity (P.toMeasure.rnDeriv Q.toMeasure)) {y} := by
        rw [hwd]
      rw [h1, withDensity_apply _ (MeasurableSet.singleton y), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [PMF.toMeasure_apply_singleton P y (MeasurableSet.singleton y),
      PMF.toMeasure_apply_singleton Q y (MeasurableSet.singleton y)] at hsing
    have hrn : P.toMeasure.rnDeriv Q.toMeasure y = P y / Q y :=
      (ENNReal.eq_div_iff hQy (Q.apply_ne_top y)).mpr hsing.symm
    change Real.log (P.toMeasure.rnDeriv Q.toMeasure y).toReal =
      Real.log ((P y).toReal / (Q y).toReal)
    rw [hrn, ENNReal.toReal_div]

private lemma discrete_klDiv_pmf_eq {β : Type*} [Fintype β]
    {mβ : MeasurableSpace β} [DiscreteMeasurableSpace β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    InformationTheory.klDiv P.toMeasure Q.toMeasure =
      ENNReal.ofReal (∑ y : β, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal)) := by
  have h_ac := pmf_toMeasure_ac_of_support P Q hsupp
  have h_int : Integrable (llr P.toMeasure Q.toMeasure) P.toMeasure := Integrable.of_finite
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac h_int, pmf_integral_llr_eq_sum P Q hsupp]

private lemma discrete_sum_pmf_mul_log_div_nonneg {β : Type*} [Fintype β]
    {mβ : MeasurableSpace β} [DiscreteMeasurableSpace β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    0 ≤ ∑ y : β, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal) := by
  have h_ac := pmf_toMeasure_ac_of_support P Q hsupp
  have h_int : Integrable (llr P.toMeasure Q.toMeasure) P.toMeasure := Integrable.of_finite
  rw [← pmf_integral_llr_eq_sum P Q hsupp]
  exact InformationTheory.integral_llr_add_sub_measure_univ_nonneg h_ac h_int

/-- On a finite type equipped with the discrete measurable space `⊤`, the Kullback-Leibler
divergence `InformationTheory.klDiv` between two `PMF`s with `supp(P) ⊆ supp(Q)` equals
`ENNReal.ofReal` of the finite relative-entropy sum. -/
theorem klDiv_pmf_eq_ofReal_sum {β : Type*} [Fintype β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    InformationTheory.klDiv (@PMF.toMeasure β ⊤ P) (@PMF.toMeasure β ⊤ Q) =
      ENNReal.ofReal (∑ y : β, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal)) :=
  @discrete_klDiv_pmf_eq β _ ⊤ (@DiscreteMeasurableSpace.mk β ⊤ fun _ ↦ trivial) P Q hsupp

/-- Under `supp(P) ⊆ supp(Q)` on a finite discrete space, `InformationTheory.klDiv` between
`PMF` measures is finite (`≠ ⊤`). -/
theorem klDiv_pmf_ne_top {β : Type*} [Finite β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    InformationTheory.klDiv (@PMF.toMeasure β ⊤ P) (@PMF.toMeasure β ⊤ Q) ≠ ⊤ := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [klDiv_pmf_eq_ofReal_sum P Q hsupp]
  exact ENNReal.ofReal_ne_top

/-- Nonnegativity of the discrete Kullback-Leibler divergence sum (Gibbs' inequality) for any
two `PMF`s on a finite type with `supp(P) ⊆ supp(Q)`. -/
theorem sum_pmf_mul_log_div_nonneg {β : Type*} [Fintype β] (P Q : PMF β)
    (hsupp : ∀ y : β, P y ≠ 0 → Q y ≠ 0) :
    0 ≤ ∑ y : β, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal) :=
  @discrete_sum_pmf_mul_log_div_nonneg β _ ⊤
    (@DiscreteMeasurableSpace.mk β ⊤ fun _ ↦ trivial) P Q hsupp

end Papers.arxiv_2503_17654
end
