module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2501_11419.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Solution of the Lightning Network Fee Recurrence Relation

Formalizes **Appendix A** (`main.tex:395-457`) of `arXiv:2501.11419`:

- Forward first-order linear non-homogeneous recurrence with variable coefficients
  (Eqs. (7)–(9), `main.tex:407-421`).
- **Appendix Theorem** (`eq:recurrence_relation_solution`, `main.tex:398-433`): closed-form
  solution of the backward LN recurrence relation Eq. (2) (`eq:recurrence_relation`,
  `main.tex:122`) with terminal condition `a_{n+1} = a`.
- Path-aligned 0-indexed form matching both `lnRequiredAmount N.linearFee p a` on an `ArrowWalk`
  and the paper's Python verification script (`main.tex:437-457`).
-/

public section

namespace Papers.arxiv_2501_11419

open Finset TauCeti

/-- Algebraic step lemma for first-order linear non-homogeneous recurrences with variable
coefficients. -/
private theorem affine_prod_step (P r b S : ℝ) (hne : (1 + r) * P ≠ 0) :
    (1 + r) * (P * S) + b = ((1 + r) * P) * (b / ((1 + r) * P) + S) := by
  rw [mul_add, mul_div_cancel₀ b hne]
  ring

/-- Forward first-order linear non-homogeneous recurrence solution (Eqs. (7)–(9),
`main.tex:407-421`, citing Charalambides Theorem 7.1): if `a' (k + 1) = (1 + r' k) * a' k + b' k`
for all `k ≥ 1` and `1 + r' k ≠ 0`, then for every `i ≥ 1`,
`a' i = (∏ k ∈ Icc 1 (i - 1), (1 + r' k)) *`
`(a' 1 + ∑ m ∈ Icc 1 (i - 1), b' m / ∏ k ∈ Icc 1 m, (1 + r' k))`. -/
theorem forward_recurrence_solution (b' r' a' : ℕ → ℝ)
    (hrec : ∀ k, 1 ≤ k → a' (k + 1) = (1 + r' k) * a' k + b' k)
    (hnonzero : ∀ k, 1 ≤ k → 1 + r' k ≠ 0) :
    ∀ i, 1 ≤ i →
      a' i =
        (∏ k ∈ Icc 1 (i - 1), (1 + r' k)) *
          (a' 1 + ∑ m ∈ Icc 1 (i - 1), b' m / ∏ k ∈ Icc 1 m, (1 + r' k)) := by
  intro i hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have hstep := hrec (1 + d) h1
    have hprev := ih h1
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, hstep, hprev]
    have hsub1 : 1 + d - 1 = d := by omega
    have hsub2 : 1 + d + 1 - 1 = d + 1 := by omega
    rw [hsub1, hsub2]
    have hIcc : Icc 1 (d + 1) = insert (d + 1) (Icc 1 d) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : d + 1 ∉ Icc 1 d := by
      simp only [mem_Icc]
      omega
    have hprod_ne : ∏ k ∈ Icc 1 (d + 1), (1 + r' k) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k hk => hnonzero k (mem_Icc.mp hk).1
    have hprod_eq : ∏ k ∈ Icc 1 (d + 1), (1 + r' k) =
        (1 + r' (d + 1)) * ∏ k ∈ Icc 1 d, (1 + r' k) := by
      rw [hIcc, prod_insert hnotmem]
    rw [hIcc, prod_insert hnotmem, sum_insert hnotmem, hprod_eq]
    rw [show 1 + d = d + 1 by omega]
    rw [hprod_eq] at hprod_ne
    have hstep' := affine_prod_step (∏ k ∈ Icc 1 d, (1 + r' k)) (r' (d + 1)) (b' (d + 1))
      (a' 1 + ∑ m ∈ Icc 1 d, b' m / ∏ k ∈ Icc 1 m, (1 + r' k)) hprod_ne
    linarith [hstep']

/-- **Appendix Theorem** (`eq:recurrence_relation_solution`, `main.tex:398-433`):
for `n : ℕ`, arc base fees `fb`, arc fee rates `fr` with `1 + fr k ≠ 0`, and sequence `seq`
satisfying Equation (2) (`seq (k - 1) = seq k + (fb k + fr k * seq k)`) for `1 ≤ k ≤ n + 1`
with terminal condition `seq (n + 1) = a`, every term `seq i` (`i ≤ n + 1`) satisfies the
closed-form expression in Equation (6). -/
theorem recurrence_relation_solution (n : ℕ) (a : ℝ) (fb fr seq : ℕ → ℝ)
    (hterm : seq (n + 1) = a)
    (hrec : ∀ k, 1 ≤ k → k ≤ n + 1 → seq (k - 1) = seq k + (fb k + fr k * seq k))
    (hnonzero : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 + fr k ≠ 0) :
    ∀ i, i ≤ n + 1 →
      seq i =
        (∏ k ∈ Icc (i + 1) (n + 1), (1 + fr k)) *
          (a + ∑ m ∈ Icc (i + 1) (n + 1), fb m / ∏ k ∈ Icc m (n + 1), (1 + fr k)) := by
  intro i hi
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing i with
  | zero =>
    have heq : i = n + 1 := by omega
    subst heq
    simp [hterm]
  | succ d ih =>
    have hi_lt : i + 1 ≤ n + 1 := by omega
    have hstep := hrec (i + 1) (by omega) hi_lt
    simp only [Nat.add_sub_cancel] at hstep
    have hnext := ih (i + 1) hi_lt (by omega)
    rw [hstep, hnext]
    have hIcc : Icc (i + 1) (n + 1) = insert (i + 1) (Icc (i + 2) (n + 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : i + 1 ∉ Icc (i + 2) (n + 1) := by
      simp only [mem_Icc]
      omega
    have hprod_ne : ∏ k ∈ Icc (i + 1) (n + 1), (1 + fr k) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun k hk => ?_
      have hk' := mem_Icc.mp hk
      exact hnonzero k (by omega) hk'.2
    have hprod_eq : ∏ k ∈ Icc (i + 1) (n + 1), (1 + fr k) =
        (1 + fr (i + 1)) * ∏ k ∈ Icc (i + 2) (n + 1), (1 + fr k) := by
      rw [hIcc, prod_insert hnotmem]
    rw [hIcc, prod_insert hnotmem, sum_insert hnotmem, hprod_eq]
    rw [hprod_eq] at hprod_ne
    have hstep' := affine_prod_step (∏ k ∈ Icc (i + 2) (n + 1), (1 + fr k)) (fr (i + 1))
      (fb (i + 1))
      (a + ∑ m ∈ Icc (i + 2) (n + 1), fb m / ∏ k ∈ Icc m (n + 1), (1 + fr k)) hprod_ne
    linarith [hstep']

/-- Corollary of `recurrence_relation_solution` under the paper's standing nonnegativity
hypothesis `0 ≤ fr k` (from `f_r : E → ℝ^≥`, `main.tex:94`), which automatically ensures
`1 + fr k ≠ 0`. -/
theorem recurrence_relation_solution_of_nonneg (n : ℕ) (a : ℝ) (fb fr seq : ℕ → ℝ)
    (hterm : seq (n + 1) = a)
    (hrec : ∀ k, 1 ≤ k → k ≤ n + 1 → seq (k - 1) = seq k + (fb k + fr k * seq k))
    (hfr : ∀ k, 1 ≤ k → k ≤ n + 1 → 0 ≤ fr k) :
    ∀ i, i ≤ n + 1 →
      seq i =
        (∏ k ∈ Icc (i + 1) (n + 1), (1 + fr k)) *
          (a + ∑ m ∈ Icc (i + 1) (n + 1), fb m / ∏ k ∈ Icc m (n + 1), (1 + fr k)) :=
  recurrence_relation_solution n a fb fr seq hterm hrec fun k hk1 hk2 => by
    linarith [hfr k hk1 hk2]

/-- 0-indexed backward recurrence solution matching an `n`-arc LN path `e_0, …, e_{n-1}` and
the paper's Python verification script (`main.tex:437-457`): if `seq n = a` and
`seq k = seq (k + 1) + (fb k + fr k * seq (k + 1))` for `k < n`, then for all `i ≤ n`,
`seq i = (∏ k ∈ Ico i n, (1 + fr k)) * (a + ∑ m ∈ Ico i n, fb m / ∏ k ∈ Ico m n, (1 + fr k))`. -/
theorem recurrence_zero_indexed (n : ℕ) (a : ℝ) (fb fr seq : ℕ → ℝ)
    (hterm : seq n = a)
    (hrec : ∀ k, k < n → seq k = seq (k + 1) + (fb k + fr k * seq (k + 1)))
    (hnonzero : ∀ k, k < n → 1 + fr k ≠ 0) :
    ∀ i, i ≤ n →
      seq i =
        (∏ k ∈ Ico i n, (1 + fr k)) *
          (a + ∑ m ∈ Ico i n, fb m / ∏ k ∈ Ico m n, (1 + fr k)) := by
  intro i hi
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing i with
  | zero =>
    have heq : i = n := by omega
    subst heq
    simp [hterm]
  | succ d ih =>
    have hi_lt : i < n := by omega
    have hstep := hrec i hi_lt
    have hnext := ih (i + 1) (by omega) (by omega)
    rw [hstep, hnext]
    have hIco : Ico i n = insert i (Ico (i + 1) n) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    have hnotmem : i ∉ Ico (i + 1) n := by
      simp only [mem_Ico]
      omega
    have hprod_ne : ∏ k ∈ Ico i n, (1 + fr k) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k hk => hnonzero k (mem_Ico.mp hk).2
    have hprod_eq : ∏ k ∈ Ico i n, (1 + fr k) =
        (1 + fr i) * ∏ k ∈ Ico (i + 1) n, (1 + fr k) := by
      rw [hIco, prod_insert hnotmem]
    rw [hIco, prod_insert hnotmem, sum_insert hnotmem, hprod_eq]
    rw [hprod_eq] at hprod_ne
    have hstep' := affine_prod_step (∏ k ∈ Ico (i + 1) n, (1 + fr k)) (fr i) (fb i)
      (a + ∑ m ∈ Ico (i + 1) n, fb m / ∏ k ∈ Ico m n, (1 + fr k)) hprod_ne
    linarith [hstep']

/-- List-level backward LN required amount along a list of `(baseFee, feeRate)` pairs. -/
@[nolint defsWithUnderscore]
def listRequiredAmount (arcs : List (ℝ × ℝ)) (a : ℝ) : ℝ :=
  arcs.foldr (fun e acc => acc + (e.1 + e.2 * acc)) a

@[simp]
theorem listRequiredAmount_nil (a : ℝ) : listRequiredAmount [] a = a := by
  rfl

@[simp]
theorem listRequiredAmount_cons (e : ℝ × ℝ) (es : List (ℝ × ℝ)) (a : ℝ) :
    listRequiredAmount (e :: es) a =
      listRequiredAmount es a + (e.1 + e.2 * listRequiredAmount es a) := by
  rfl

/-- Append law for `listRequiredAmount`. -/
theorem listRequiredAmount_append (es₁ es₂ : List (ℝ × ℝ)) (a : ℝ) :
    listRequiredAmount (es₁ ++ es₂) a =
      listRequiredAmount es₁ (listRequiredAmount es₂ a) := by
  induction es₁ with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, listRequiredAmount_cons, ih]

/-- Closed-form evaluation of `listRequiredAmount` for any list of arcs with `1 + r_k ≠ 0`. -/
theorem listRequiredAmount_closed_form (arcs : List (ℝ × ℝ)) (a : ℝ)
    (hnonzero : ∀ k (hk : k < arcs.length), 1 + (arcs[k]'hk).2 ≠ 0) :
    listRequiredAmount arcs a =
      (∏ k ∈ Ico 0 arcs.length, (1 + (arcs.getD k (0, 0)).2)) *
        (a + ∑ m ∈ Ico 0 arcs.length,
          (arcs.getD m (0, 0)).1 / ∏ k ∈ Ico m arcs.length, (1 + (arcs.getD k (0, 0)).2)) := by
  let seq : ℕ → ℝ := fun i => listRequiredAmount (arcs.drop i) a
  have hterm : seq arcs.length = a := by simp [seq]
  have hrec : ∀ k, k < arcs.length →
      seq k = seq (k + 1) + ((arcs.getD k (0, 0)).1 + (arcs.getD k (0, 0)).2 * seq (k + 1)) := by
    intro k hk
    dsimp only [seq]
    rw [List.drop_eq_getElem_cons hk, listRequiredAmount_cons, List.getD_eq_getElem _ _ hk]
  have hnz : ∀ k, k < arcs.length → 1 + (arcs.getD k (0, 0)).2 ≠ 0 := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]
    exact hnonzero k hk
  have h0 := recurrence_zero_indexed arcs.length a
    (fun k => (arcs.getD k (0, 0)).1) (fun k => (arcs.getD k (0, 0)).2) seq
    hterm hrec hnz 0 (Nat.zero_le _)
  simpa [seq] using h0

/-- Extract the list of real `(baseFee, feeRate)` pairs along an `ArrowWalk` in an `LNNetwork`. -/
@[nolint defsWithUnderscore]
def walkFeeParams {V : Type*} (N : LNNetwork V) {s : V} :
    ∀ {t : V}, ArrowWalk N.graph.AdjHom s t → List (ℝ × ℝ)
  | _, @Quiver.Path.nil _ .(_) .(s) => []
  | _, @Quiver.Path.cons _ .(_) .(s) u v p _ =>
    walkFeeParams N p ++ [((N.baseFee u v : ℝ), (N.feeRate u v : ℝ))]

@[simp]
theorem walkFeeParams_nil {V : Type*} (N : LNNetwork V) (s : V) :
    walkFeeParams N (ArrowWalk.nil s : ArrowWalk N.graph.AdjHom s s) = [] := by rfl

@[simp]
theorem walkFeeParams_cons {V : Type*} (N : LNNetwork V) {s u v : V}
    (p : ArrowWalk N.graph.AdjHom s u) (e : N.graph.AdjHom u v) :
    walkFeeParams N (p.cons e) =
      walkFeeParams N p ++ [((N.baseFee u v : ℝ), (N.feeRate u v : ℝ))] := by rfl

/-- The real coercion of `lnRequiredAmount N.linearFee p a` equals `listRequiredAmount` on the
walk's fee parameters. -/
theorem coe_lnRequiredAmount_eq_listRequiredAmount {V : Type*} (N : LNNetwork V)
    {s t : V} (p : ArrowWalk N.graph.AdjHom s t) (a : NNReal) :
    ((lnRequiredAmount (W := NNReal) N.linearFee p a : NNReal) : ℝ) =
      listRequiredAmount (walkFeeParams N p) (a : ℝ) := by
  induction p generalizing a with
  | nil =>
    change ((lnRequiredAmount (W := NNReal) N.linearFee (ArrowWalk.nil s) a : NNReal) : ℝ) =
      listRequiredAmount (walkFeeParams N (ArrowWalk.nil s)) (a : ℝ)
    rw [lnRequiredAmount_nil, walkFeeParams_nil, listRequiredAmount_nil]
  | cons p e ih =>
    change ((lnRequiredAmount (W := NNReal) N.linearFee (ArrowWalk.cons p e) a : NNReal) : ℝ) =
      listRequiredAmount (walkFeeParams N (ArrowWalk.cons p e)) (a : ℝ)
    simp only [lnRequiredAmount_cons, walkFeeParams_cons, listRequiredAmount_append,
      listRequiredAmount_cons, listRequiredAmount_nil]
    rw [ih, NNReal.coe_add, LNNetwork.coe_linearFee]

/-- Closed-form expression for `lnRequiredAmount N.linearFee p a` along any walk `p` in an
`LNNetwork` (directly connecting **Appendix A** to **Section 3**). -/
theorem lnWalk_requiredAmount_closed_form {V : Type*} (N : LNNetwork V)
    {s t : V} (p : ArrowWalk N.graph.AdjHom s t) (a : NNReal) :
    let arcs := walkFeeParams N p
    ((lnRequiredAmount (W := NNReal) N.linearFee p a : NNReal) : ℝ) =
      (∏ k ∈ Ico 0 arcs.length, (1 + (arcs.getD k (0, 0)).2)) *
        ((a : ℝ) + ∑ m ∈ Ico 0 arcs.length,
          (arcs.getD m (0, 0)).1 / ∏ k ∈ Ico m arcs.length, (1 + (arcs.getD k (0, 0)).2)) := by
  have hnonneg : ∀ e ∈ walkFeeParams N p, 0 ≤ e.2 := by
    induction p with
    | nil => simp
    | cons p e ih =>
      intro x hx
      change x ∈ walkFeeParams N (ArrowWalk.cons p e) at hx
      rw [walkFeeParams_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih x hx
      · exact NNReal.coe_nonneg _
  rw [coe_lnRequiredAmount_eq_listRequiredAmount]
  exact listRequiredAmount_closed_form (walkFeeParams N p) (a : ℝ) fun k hk => by
    have h0 := hnonneg _ (List.getElem_mem hk)
    linarith

/-- Concrete verification of the Appendix A Python listing (`main.tex:437-457`) with
`a = 102`, `b = [10, 5, 3.4, 11, 7]`, `r = [0.1, 0.211, 0.15, 0.12, 0.11]`:
the recursive and closed-form values coincide. -/
theorem appendix_python_example_exact :
    let arcs : List (ℝ × ℝ) :=
      [(10, 1 / 10), (5, 211 / 1000), (34 / 10, 15 / 100), (11, 12 / 100), (7, 11 / 100)]
    listRequiredAmount arcs 102 =
      (∏ k ∈ Ico 0 arcs.length, (1 + (arcs.getD k (0, 0)).2)) *
        (102 + ∑ m ∈ Ico 0 arcs.length,
          (arcs.getD m (0, 0)).1 / ∏ k ∈ Ico m arcs.length, (1 + (arcs.getD k (0, 0)).2)) := by
  intro arcs
  apply listRequiredAmount_closed_form
  intro k hk
  simp only [arcs, List.length_cons, List.length_nil] at hk
  interval_cases k <;> norm_num [arcs]

end Papers.arxiv_2501_11419
