module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann, "Solving the Paint Shop Problem
with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking",
arXiv:2504.02644 (v2), https://arxiv.org/abs/2504.02644v2 (DOI: 10.1016/j.ejor.2025.12.017).
Original paper copyright (c) 2026 Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2504_02644.ILP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Plastria Normal-Form Linearization and Source Formulation Counterexamples

Formalization of the Plastria normal-form linearization of logical implication constraints
(Section 3.1, Equations (21)--(24)) and non-degenerate multi-lane counterexamples documenting
literal discrepancies in the printed ILP constraints (Equations (13), (14), (18)--(20)) and
upstream storage pseudocode (Algorithm 1) of Stappert, Lutz, Brammer, and Neumann
(`arXiv:2504.02644v2`).

## Main declarations

- **Plastria normal-form linearization**: `plastria_normalForm_iff`, `plastria_eq23_24_iff`
  (in `namespace Papers.arxiv_2504_02644`).
- **Literal ILP and storage-loop counterexamples**: `literalObjective`, `IsLiteralILP`,
  `exists_isLiteralILP_zero_colorChanges`, `literalColorChange_penalizes_first_car`,
  `exists_isLiteralILP_first_car_penalized`, `literalILP_first_car_penalizes_all`,
  `alg1LiteralShift`, `alg1LiteralShift_counterexample`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 3.1 (Equations (21)--(24) Plastria normal-form linearization, and literal Equations
  (1)--(20));
- Section 4.3 (Algorithm 1 `alg:transition_storage`, lines 573--576).

## Formalization Notes

- In Equation (13) (`eqn: Buffer_Update_x_rightmost2`), the RHS writes `B_{t+1,i,W} = B_{t+1,i,W}`
  instead of `B_{t+1,i,W} = B_{t,i,W}`; in Equation (14) (`eqn: Buffer_Update_x_4`), the guard
  `B_{t,i,j} ≠ 0 ∧ B_{t,i,j+1} = 0` omits empty slots left of the insertion slot; in Equations
  (18)--(19) (`eqn: currentcolor_update0`, `eqn: currentcolor_update1`), `t` is restricted to
  `2, ..., N`, allowing `p_t = 0` and `z_t = 0` on multi-color instances
  (`exists_isLiteralILP_zero_colorChanges`); and in Equation (20) (`eqn: Definition_colorchange`),
  `|p_{t+1} - p_t| ≤ C z_t` omits `p_t ≠ 0`, forcing a spurious penalty on the first retrieved car
  (`literalColorChange_penalizes_first_car`, `literalILP_first_car_penalizes_all`).
- In Algorithm 1 (`alg:transition_storage`, lines 573--576), the loop writes `e_{t+1,n} = e_{t,n}`
  for `n = 2, ..., N` and `e_{t+1,N} = 0` without shifting index `n` left by one
  (`alg1LiteralShift_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### Plastria normal-form linearization -/

private lemma finset_sum_nonneg_int {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have ih0 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    omega

private lemma finset_single_le_sum_int {α : Type*} {s : Finset α} (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) {a : α} (ha : a ∈ s) : f a ≤ ∑ b ∈ s, f b := by
  classical
  rw [← Finset.add_sum_erase s f ha]
  have hrest := finset_sum_nonneg_int (s.erase a) f fun b hb ↦ hf b (Finset.mem_of_mem_erase hb)
  omega

/-- Normal-form linearization of logical implications: for binary variables `a` and bounded integer
expressions `b` satisfying `L j ≤ b j ≤ U j` with `L j ≤ 0 ≤ U j`, the implication
`(∀ i, a i = 0) → ∀ j, b j = 0` holds if and only if the linear inequalities
`L j * (∑ i, a i) ≤ b j ≤ U j * (∑ i, a i)` hold for every `j`. -/
theorem plastria_normalForm_iff {n m : ℕ} (a : Fin n → ℤ) (b L U : Fin m → ℤ)
    (ha : ∀ i : Fin n, a i = 0 ∨ a i = 1)
    (hb : ∀ j : Fin m, L j ≤ b j ∧ b j ≤ U j)
    (hLU : ∀ j : Fin m, L j ≤ 0 ∧ 0 ≤ U j) :
    ((∀ i : Fin n, a i = 0) → ∀ j : Fin m, b j = 0) ↔
      ∀ j : Fin m, L j * (∑ i : Fin n, a i) ≤ b j ∧ b j ≤ U j * (∑ i : Fin n, a i) := by
  have ha0 : ∀ i : Fin n, 0 ≤ a i := fun i ↦ by rcases ha i with h | h <;> omega
  constructor
  · intro himp j
    by_cases hall : ∀ i : Fin n, a i = 0
    · have hsum0 : ∑ i : Fin n, a i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      rw [himp hall j, hsum0, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hi1 : a i0 = 1 := by rcases ha i0 with h | h <;> omega
      have hsum_ge : 1 ≤ ∑ i : Fin n, a i := by
        have hle := finset_single_le_sum_int a (fun i _ ↦ ha0 i) (Finset.mem_univ i0)
        omega
      have hLj : L j * (∑ i : Fin n, a i) ≤ L j := by nlinarith [(hLU j).1]
      have hUj : U j ≤ U j * (∑ i : Fin n, a i) := by nlinarith [(hLU j).2]
      exact ⟨le_trans hLj (hb j).1, le_trans (hb j).2 hUj⟩
  · intro hlin hall j
    have hsum0 : ∑ i : Fin n, a i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    have hj := hlin j
    rw [hsum0, mul_zero, mul_zero] at hj
    omega

/-- Equivalence between the linearized upstream-shift inequalities and the conditional upstream
left-shift implication at step `t` whenever `0 ≤ sol.e ≤ C` and `∑ i, sol.x t i ∈ {0, 1}`. -/
theorem plastria_eq23_24_iff {C L W N : ℕ} (sol : PaintShopILP C L W N) (t : Fin (2 * N))
    (he : ∀ s n, 0 ≤ sol.e s n ∧ sol.e s n ≤ (C : ℤ))
    (hx : (∑ i : Fin L, sol.x t i) = 0 ∨ (∑ i : Fin L, sol.x t i) = 1) :
    ((∑ i : Fin L, sol.x t i) = 1 →
      (∀ n : Fin N, ∀ hn : n.val + 1 < N,
        sol.e t.succ n = sol.e t.castSucc ⟨n.val + 1, hn⟩) ∧
      (∀ hN : 0 < N, sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0)) ↔
    ((∀ n : Fin N, ∀ hn : n.val + 1 < N,
        -(C : ℤ) * (1 - ∑ i : Fin L, sol.x t i) ≤
          sol.e t.succ n - sol.e t.castSucc ⟨n.val + 1, hn⟩ ∧
        sol.e t.succ n - sol.e t.castSucc ⟨n.val + 1, hn⟩ ≤
          (C : ℤ) * (1 - ∑ i : Fin L, sol.x t i)) ∧
     (∀ hN : 0 < N,
        0 ≤ sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
        sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ≤
          (C : ℤ) * (1 - ∑ i : Fin L, sol.x t i))) := by
  let a : Fin 1 → ℤ := fun _ ↦ 1 - ∑ i : Fin L, sol.x t i
  let b : Fin N → ℤ := fun n ↦
    if hn : n.val + 1 < N then sol.e t.succ n - sol.e t.castSucc ⟨n.val + 1, hn⟩
    else sol.e t.succ n
  let Lb : Fin N → ℤ := fun n ↦ if n.val + 1 < N then -(C : ℤ) else 0
  let Ub : Fin N → ℤ := fun _ ↦ (C : ℤ)
  have ha : ∀ i : Fin 1, a i = 0 ∨ a i = 1 := fun _ ↦ by
    dsimp only [a]; rcases hx with h0 | h1 <;> omega
  have hb : ∀ n : Fin N, Lb n ≤ b n ∧ b n ≤ Ub n := fun n ↦ by
    dsimp only [Lb, b, Ub]
    split_ifs with hn
    · have h1 := he t.succ n
      have h2 := he t.castSucc ⟨n.val + 1, hn⟩
      omega
    · exact he t.succ n
  have hLU : ∀ n : Fin N, Lb n ≤ 0 ∧ 0 ≤ Ub n := fun n ↦ by
    dsimp only [Lb, Ub]
    split_ifs <;> omega
  have hnf := plastria_normalForm_iff a b Lb Ub ha hb hLU
  have hsum_a : ∑ i : Fin 1, a i = 1 - ∑ i : Fin L, sol.x t i := by simp [a]
  have ha_iff : (∀ i : Fin 1, a i = 0) ↔ (∑ i : Fin L, sol.x t i) = 1 := by
    simp only [Fin.forall_fin_one, a]
    omega
  have hb_iff : (∀ n : Fin N, b n = 0) ↔
      (∀ n : Fin N, ∀ hn : n.val + 1 < N, sol.e t.succ n = sol.e t.castSucc ⟨n.val + 1, hn⟩) ∧
      (∀ hN : 0 < N, sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0) := by
    constructor
    · intro h
      refine ⟨fun n hn ↦ ?_, fun hN ↦ ?_⟩
      · have hn_eq := h n; simp only [b, hn, ↓reduceDIte, sub_eq_zero] at hn_eq; exact hn_eq
      · have hlast := h ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
        have hnot : ¬ (N - 1 + 1 < N) := by omega
        simp only [b, hnot, ↓reduceDIte] at hlast; exact hlast
    · rintro ⟨h1, h2⟩ n; dsimp only [b]
      split_ifs with hn
      · exact sub_eq_zero.mpr (h1 n hn)
      · have hN : 0 < N := by omega
        have hn_last : n = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by ext; dsimp only; omega
        rw [hn_last]; exact h2 hN
  have hlin_iff :
      (∀ n : Fin N, Lb n * (∑ i : Fin 1, a i) ≤ b n ∧ b n ≤ Ub n * (∑ i : Fin 1, a i)) ↔
        ((∀ n : Fin N, ∀ hn : n.val + 1 < N,
            -(C : ℤ) * (1 - ∑ i : Fin L, sol.x t i) ≤
              sol.e t.succ n - sol.e t.castSucc ⟨n.val + 1, hn⟩ ∧
            sol.e t.succ n - sol.e t.castSucc ⟨n.val + 1, hn⟩ ≤
              (C : ℤ) * (1 - ∑ i : Fin L, sol.x t i)) ∧
         (∀ hN : 0 < N,
            0 ≤ sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ∧
            sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ ≤
              (C : ℤ) * (1 - ∑ i : Fin L, sol.x t i))) := by
    rw [hsum_a]; constructor
    · intro h
      refine ⟨fun n hn ↦ ?_, fun hN ↦ ?_⟩
      · simpa only [Lb, Ub, b, hn, ↓reduceDIte, ↓reduceIte] using h n
      · have hnot : ¬ (N - 1 + 1 < N) := by omega
        simpa only [Lb, Ub, b, hnot, ↓reduceDIte, ↓reduceIte, zero_mul] using
          h ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    · rintro ⟨h1, h2⟩ n; dsimp only [Lb, Ub, b]
      split_ifs with hn
      · exact h1 n hn
      · have hN : 0 < N := by omega
        have hn_last : n = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by ext; dsimp only; omega
        rw [hn_last, zero_mul]; exact h2 hN
  rw [← ha_iff, ← hb_iff, ← hlin_iff]; exact hnf

/-! ### Literal source formalization and counterexamples -/

/-- Truncated sum `∑_{t=0}^{2N-2} z_t` over the first `2 * N - 1` color-change indicators. -/
def literalObjective {C L W N : ℕ} (sol : PaintShopILP C L W N) : ℤ :=
  ∑ t : Fin (2 * N - 1), if h : t.val < 2 * N then sol.z ⟨t.val, h⟩ else 0

lemma literalObjective_def {C L W N : ℕ} (sol : PaintShopILP C L W N) :
    literalObjective sol =
      ∑ t : Fin (2 * N - 1), if h : t.val < 2 * N then sol.z ⟨t.val, h⟩ else 0 := rfl

/-- Literal transcription of the printed ILP constraints: includes the tautological rightmost-slot
identity `B_{t+1,i,W} = B_{t+1,i,W}`, the conjunctive guard `B_{t,i,j} ≠ 0 ∧ B_{t,i,j+1} = 0`,
current-color updates restricted to `1 ≤ t < N`, and unguarded `|p_{t+1} - p_t| ≤ C * z_t`. -/
def IsLiteralILP {C L W N : ℕ} (c : Fin N → Fin C) (sol : PaintShopILP C L W N) : Prop :=
  (∀ t i j, 0 ≤ sol.B t i j ∧ sol.B t i j ≤ (C : ℤ)) ∧
  (∀ t n, 0 ≤ sol.e t n ∧ sol.e t n ≤ (C : ℤ)) ∧ (∀ t, 0 ≤ sol.p t ∧ sol.p t ≤ (C : ℤ)) ∧
  (∀ t i, sol.x t i = 0 ∨ sol.x t i = 1) ∧ (∀ t i, sol.y t i = 0 ∨ sol.y t i = 1) ∧
  (∀ t, sol.z t = 0 ∨ sol.z t = 1) ∧
  (∀ t : Fin (2 * N), ∑ i : Fin L, (sol.x t i + sol.y t i) = 1) ∧
  (∀ n : Fin N, sol.e 0 n = ((c n).succ.val : ℤ)) ∧
  (∀ i : Fin L, ∀ j : Fin W, sol.B 0 i j = 0) ∧ sol.p 0 = 0 ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → (∑ i : Fin L, sol.x t i) = 1 →
    (∀ n : Fin N, ∀ hn : n.val + 1 < N, sol.e t.succ n = sol.e t.castSucc ⟨n.val + 1, hn⟩) ∧
    (∀ hN : 0 < N, sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0)) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → (∑ i : Fin L, sol.x t i) = 0 →
    ∀ n : Fin N, sol.e t.succ n = sol.e t.castSucc n) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hN : 0 < N, sol.e t.castSucc ⟨0, hN⟩ = 0 → sol.x t i = 0) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ j : Fin W,
    sol.x t i + sol.y t i = 0 → sol.B t.succ i j = sol.B t.castSucc i j) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ hW : 0 < W, ∀ hN : 0 < N,
    sol.x t i = 1 → sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0 →
    sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = sol.e t.castSucc ⟨0, hN⟩) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W,
    ∀ hN : 0 < N, sol.x t i = 1 → sol.B t.castSucc i j = 0 →
    sol.B t.castSucc i ⟨j.val + 1, hj⟩ ≠ 0 → sol.B t.succ i j = sol.e t.castSucc ⟨0, hN⟩) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ hW : 0 < W, sol.x t i = 1 →
    sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0 →
    sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ =
      sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W,
    sol.x t i = 1 → sol.B t.castSucc i j ≠ 0 → sol.B t.castSucc i ⟨j.val + 1, hj⟩ = 0 →
    sol.B t.succ i j = sol.B t.castSucc i j) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, sol.y t i = 1 →
    (∀ hW : 0 < W, sol.B t.succ i ⟨0, hW⟩ = 0) ∧
    (∀ j : Fin W, ∀ hj : j.val + 1 < W, sol.B t.succ i ⟨j.val + 1, hj⟩ = sol.B t.castSucc i j)) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W, sol.x t i = 1 → sol.B t.castSucc i ⟨0, hW⟩ = 0) ∧
  (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W,
    sol.y t i = 1 → sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0) ∧
  (∀ t : Fin (2 * N), 1 ≤ t.val → t.val < N →
    (∑ i : Fin L, sol.y t i) = 0 → sol.p t.castSucc = sol.p ⟨t.val - 1, by omega⟩) ∧
  (∀ t : Fin (2 * N), 1 ≤ t.val → t.val < N → ∀ i : Fin L, ∀ hW : 0 < W,
    sol.y t i = 1 → sol.p t.castSucc = sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
  (∀ t : Fin (2 * N), t.val + 1 < 2 * N →
    |sol.p t.succ - sol.p t.castSucc| ≤ (C : ℤ) * sol.z t)

lemma isLiteralILP_def {C L W N : ℕ} (c : Fin N → Fin C) (sol : PaintShopILP C L W N) :
    IsLiteralILP c sol =
      ((∀ t i j, 0 ≤ sol.B t i j ∧ sol.B t i j ≤ (C : ℤ)) ∧
       (∀ t n, 0 ≤ sol.e t n ∧ sol.e t n ≤ (C : ℤ)) ∧ (∀ t, 0 ≤ sol.p t ∧ sol.p t ≤ (C : ℤ)) ∧
       (∀ t i, sol.x t i = 0 ∨ sol.x t i = 1) ∧ (∀ t i, sol.y t i = 0 ∨ sol.y t i = 1) ∧
       (∀ t, sol.z t = 0 ∨ sol.z t = 1) ∧
       (∀ t : Fin (2 * N), ∑ i : Fin L, (sol.x t i + sol.y t i) = 1) ∧
       (∀ n : Fin N, sol.e 0 n = ((c n).succ.val : ℤ)) ∧
       (∀ i : Fin L, ∀ j : Fin W, sol.B 0 i j = 0) ∧ sol.p 0 = 0 ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → (∑ i : Fin L, sol.x t i) = 1 →
         (∀ n : Fin N, ∀ hn : n.val + 1 < N,
           sol.e t.succ n = sol.e t.castSucc ⟨n.val + 1, hn⟩) ∧
         (∀ hN : 0 < N, sol.e t.succ ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0)) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → (∑ i : Fin L, sol.x t i) = 0 →
         ∀ n : Fin N, sol.e t.succ n = sol.e t.castSucc n) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hN : 0 < N,
         sol.e t.castSucc ⟨0, hN⟩ = 0 → sol.x t i = 0) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ j : Fin W,
         sol.x t i + sol.y t i = 0 → sol.B t.succ i j = sol.B t.castSucc i j) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ hW : 0 < W, ∀ hN : 0 < N,
         sol.x t i = 1 → sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0 →
         sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = sol.e t.castSucc ⟨0, hN⟩) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W,
         ∀ hN : 0 < N, sol.x t i = 1 → sol.B t.castSucc i j = 0 →
         sol.B t.castSucc i ⟨j.val + 1, hj⟩ ≠ 0 → sol.B t.succ i j = sol.e t.castSucc ⟨0, hN⟩) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ hW : 0 < W, sol.x t i = 1 →
         sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0 →
         sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ =
           sol.B t.succ i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, ∀ j : Fin W, ∀ hj : j.val + 1 < W,
         sol.x t i = 1 → sol.B t.castSucc i j ≠ 0 → sol.B t.castSucc i ⟨j.val + 1, hj⟩ = 0 →
         sol.B t.succ i j = sol.B t.castSucc i j) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N → ∀ i : Fin L, sol.y t i = 1 →
         (∀ hW : 0 < W, sol.B t.succ i ⟨0, hW⟩ = 0) ∧
         (∀ j : Fin W, ∀ hj : j.val + 1 < W,
           sol.B t.succ i ⟨j.val + 1, hj⟩ = sol.B t.castSucc i j)) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W,
         sol.x t i = 1 → sol.B t.castSucc i ⟨0, hW⟩ = 0) ∧
       (∀ t : Fin (2 * N), ∀ i : Fin L, ∀ hW : 0 < W,
         sol.y t i = 1 → sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ ≠ 0) ∧
       (∀ t : Fin (2 * N), 1 ≤ t.val → t.val < N →
         (∑ i : Fin L, sol.y t i) = 0 → sol.p t.castSucc = sol.p ⟨t.val - 1, by omega⟩) ∧
       (∀ t : Fin (2 * N), 1 ≤ t.val → t.val < N → ∀ i : Fin L, ∀ hW : 0 < W,
         sol.y t i = 1 →
         sol.p t.castSucc = sol.B t.castSucc i ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩) ∧
       (∀ t : Fin (2 * N), t.val + 1 < 2 * N →
         |sol.p t.succ - sol.p t.castSucc| ≤ (C : ℤ) * sol.z t)) := rfl

private lemma isLiteralILP_of_isFeasibleILP_zero_pz {C L W N : ℕ} {c : Fin N → Fin C}
    {sol : PaintShopILP C L W N} (hfeas : IsFeasibleILP c sol)
    (hno_ret : ∀ t : Fin (2 * N), 1 ≤ t.val → t.val < N → ∀ i : Fin L, sol.y t i = 0) :
    IsLiteralILP c { sol with p := fun _ ↦ 0, z := fun _ ↦ 0 } := by
  rw [isFeasibleILP_def] at hfeas
  rcases hfeas with ⟨hB, he, _, hx, hy, _, hsum, he0, hB0, _, he_shift, he_stay, hno_st,
    hB_stay, hB_last0, hB_mid0, _, hB_mid_keep, hB_ret, hval_st, hval_ret, _, _, _⟩
  rw [isLiteralILP_def]
  refine ⟨hB, he, fun _ ↦ ⟨le_rfl, Int.natCast_nonneg C⟩, hx, hy, fun _ ↦ Or.inl rfl, hsum,
    he0, hB0, rfl, fun t _ ↦ he_shift t, fun t _ ↦ he_stay t, hno_st,
    fun t _ ↦ hB_stay t, fun t _ ↦ hB_last0 t, fun t _ ↦ hB_mid0 t,
    fun _ _ _ _ _ _ ↦ rfl,
    fun t _ i j hj hxi hnz _ ↦ hB_mid_keep t i j hj hxi (Or.inl hnz),
    fun t _ ↦ hB_ret t,
    fun t i _ hxi ↦ by obtain ⟨hW', hB0'⟩ := hval_st t i hxi; exact hB0',
    fun t i _ hyi ↦ by obtain ⟨hW', hBnz⟩ := hval_ret t i hyi; exact hBnz,
    fun _ _ _ _ ↦ rfl,
    fun t ht1 htN i _ hyi ↦ absurd hyi (by rw [hno_ret t ht1 htN i]; decide),
    fun _ _ ↦ by simp⟩

private def isValidScheduleBool {C L W N : ℕ} (s : PaintShopState C L W N) :
    List (Action L) → Bool
  | [] => true
  | Action.store i :: as =>
    decide (isValidStore s i) && isValidScheduleBool (step s (Action.store i)) as
  | Action.retrieve i :: as =>
    decide (isValidRetrieve s i) && isValidScheduleBool (step s (Action.retrieve i)) as

private lemma isValidSchedule_of_bool {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (h : isValidScheduleBool s acts = true) :
    IsValidSchedule s acts := by
  induction acts generalizing s with
  | nil => exact trivial
  | cons a as ih =>
    rw [isValidSchedule_cons]
    cases a with
    | store i =>
      simp only [isValidScheduleBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, ih h.2⟩
    | retrieve i =>
      simp only [isValidScheduleBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, ih h.2⟩

/-- On the non-degenerate multi-lane instance `C = 3, L = 2, W = 2, N = 4` with
`c = ![0, 1, 2, 0]`, `IsLiteralILP c` admits a solution with `literalObjective = 0` and
`ilpColorChanges = 0`, whereas every complete valid episode incurs at least `1` color change. -/
theorem exists_isLiteralILP_zero_colorChanges :
    let c : Fin 4 → Fin 3 := ![0, 1, 2, 0]
    (∃ sol : PaintShopILP 3 2 2 4,
      IsLiteralILP c sol ∧ literalObjective sol = 0 ∧ ilpColorChanges sol = 0) ∧
    (∀ acts : List (Action 2), IsCompleteEpisode (initState 3 2 2 4 c) acts →
      1 ≤ colorChanges (downstreamSeq (initState 3 2 2 4 c) acts)) := by
  let c : Fin 4 → Fin 3 := ![0, 1, 2, 0]
  let acts : List (Action 2) :=
    [.store 0, .store 1, .store 0, .store 1, .retrieve 0, .retrieve 0, .retrieve 1, .retrieve 1]
  have hv : IsValidSchedule (initState 3 2 2 4 c) acts := isValidSchedule_of_bool (by decide)
  have hcomp : IsCompleteEpisode (initState 3 2 2 4 c) acts :=
    isCompleteEpisode_of_length_eq_two_mul c hv (by simp [acts])
  let base := ilpOfSchedule 3 2 2 4 c acts
  have hfeas : IsFeasibleILP c base := (isFeasibleILP_ilpOfSchedule c hcomp).1
  have hno_ret : ∀ t : Fin 8, 1 ≤ t.val → t.val < 4 → ∀ i : Fin 2, base.y t i = 0 := by
    intro t ht1 ht4 i; fin_cases t <;> simp_all [base, acts]
  refine ⟨⟨{ base with p := fun _ ↦ 0, z := fun _ ↦ 0 },
    isLiteralILP_of_isFeasibleILP_zero_pz hfeas hno_ret,
    by simp [literalObjective_def], by simp [ilpColorChanges_def]⟩, fun acts' hc' ↦ ?_⟩
  have hms := multiset_downstreamSeq_of_isCompleteEpisode c hc'
  have h1_ds : (1 : Fin 4) ∈ downstreamSeq (initState 3 2 2 4 c) acts' := by
    rw [← Multiset.mem_coe, hms, Multiset.mem_coe, upstreamList_def, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨0, List.mem_finRange 0, by simp [initState_upstream, c]⟩, by decide⟩
  have h2_ds : (2 : Fin 4) ∈ downstreamSeq (initState 3 2 2 4 c) acts' := by
    rw [← Multiset.mem_coe, hms, Multiset.mem_coe, upstreamList_def, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨1, List.mem_finRange 1, by simp [initState_upstream, c]⟩, by decide⟩
  exact one_le_colorChanges_of_ne h1_ds h2_ds (by decide)

private lemma colorChanges_eq_zero_of_forall_eq {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, (∀ x ∈ l, x = a) → colorChanges l = 0
  | [], _ => colorChanges_nil
  | [x], _ => colorChanges_singleton x
  | x :: y :: t, h => by
    have hx : x = a := h x List.mem_cons_self
    have hy : y = a := h y (List.mem_cons_of_mem _ List.mem_cons_self)
    have htail := colorChanges_eq_zero_of_forall_eq a (y :: t) fun z hz ↦
      h z (List.mem_cons_of_mem _ hz)
    rw [colorChanges_cons_cons, htail, hx, hy]; simp

private lemma z_eq_zero_of_literalObjective_lt_one {C L W N : ℕ} {sol : PaintShopILP C L W N}
    (hz : ∀ t : Fin (2 * N), sol.z t = 0 ∨ sol.z t = 1) (hlt : ¬ 1 ≤ literalObjective sol)
    (t : Fin (2 * N)) (ht : t.val + 1 < 2 * N) : sol.z t = 0 := by
  let f : Fin (2 * N - 1) → ℤ := fun s ↦ if h : s.val < 2 * N then sol.z ⟨s.val, h⟩ else 0
  have hf_nn : ∀ s : Fin (2 * N - 1), 0 ≤ f s := fun s ↦ by
    dsimp only [f]
    split_ifs with hs
    · rcases hz ⟨s.val, hs⟩ with h | h <;> omega
    · omega
  have hmem := finset_single_le_sum_int f (fun s _ ↦ hf_nn s) (Finset.mem_univ ⟨t.val, by omega⟩)
  have hsum : ∑ b : Fin (2 * N - 1), f b = literalObjective sol := rfl
  rw [hsum] at hmem
  have ht_lt : t.val < 2 * N := t.isLt
  have hft : f ⟨t.val, by omega⟩ = sol.z t := by simp [f, ht_lt]
  rw [hft] at hmem
  rcases hz t with h | h <;> omega

/-- On the non-degenerate monochromatic instance `C = 3, L = 2, W = 2, N = 4` with
`c = ![0, 0, 0, 0]`, any feasible assignment satisfying the unguarded inequality
`|p_{t+1} - p_t| ≤ 3 * z_t` for `t < 7` incurs `1 ≤ literalObjective sol` and
`1 ≤ ilpColorChanges sol`, whereas every complete valid episode has `0` color changes. -/
theorem literalColorChange_penalizes_first_car (sol : PaintShopILP 3 2 2 4)
    (hfeas : IsFeasibleILP ![0, 0, 0, 0] sol)
    (heq20 : ∀ t : Fin 8, t.val + 1 < 8 → |sol.p t.succ - sol.p t.castSucc| ≤ (3 : ℤ) * sol.z t) :
    1 ≤ literalObjective sol ∧ 1 ≤ ilpColorChanges sol ∧
      ∀ acts : List (Action 2), IsCompleteEpisode (initState 3 2 2 4 ![0, 0, 0, 0]) acts →
        colorChanges (downstreamSeq (initState 3 2 2 4 ![0, 0, 0, 0]) acts) = 0 := by
  have hfeas' := hfeas
  rw [isFeasibleILP_def] at hfeas'
  rcases hfeas' with ⟨_, _, _, _, hy, hz, hsum, _, _, hp0, he_shift, _, hno_st, _, _, _, _,
    _, _, _, hval_ret, _, hp_ret, _⟩
  have hlit_pos : 1 ≤ literalObjective sol := by
    by_contra hlt
    have hp_eq : ∀ t : Fin 8, t.val + 1 < 8 → sol.p t.succ = sol.p t.castSucc := by
      intro t ht
      have h := heq20 t ht
      rw [z_eq_zero_of_literalObjective_lt_one hz hlt t ht, mul_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have hp_zero : ∀ k : ℕ, (hk : k ≤ 7) → sol.p ⟨k, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hp0
      | succ k ih =>
        intro hk
        have hstep := hp_eq ⟨k, by omega⟩ (by dsimp only; omega)
        simpa [Fin.succ, Fin.castSucc, ih (by omega)] using hstep
    have hy0 : ∀ t : Fin 8, t.val ≤ 4 → ∀ i : Fin 2, sol.y t i = 0 := by
      intro t ht i
      rcases hy t i with h0 | h1
      · exact h0
      · obtain ⟨hW, hBnz⟩ := hval_ret t i h1
        have hp_succ := hp_ret t i h1 hW
        have hp_z : sol.p t.succ = 0 := hp_zero (t.val + 1) (by omega)
        omega
    have hx_sum1 : ∀ t : Fin 8, t.val ≤ 4 → ∑ i : Fin 2, sol.x t i = 1 := by
      intro t ht
      have hs := hsum t
      rw [Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ ↦ hy0 t ht i, add_zero] at hs
      exact hs
    have he1 : sol.e 1 3 = 0 := (he_shift 0 (hx_sum1 0 (by omega))).2 (by omega)
    have he2 : sol.e 2 2 = sol.e 1 3 := (he_shift 1 (hx_sum1 1 (by omega))).1 2 (by decide)
    have he3 : sol.e 3 1 = sol.e 2 2 := (he_shift 2 (hx_sum1 2 (by omega))).1 1 (by decide)
    have he4 : sol.e 4 0 = sol.e 3 1 := (he_shift 3 (hx_sum1 3 (by omega))).1 0 (by decide)
    have he4_zero : sol.e 4 0 = 0 := by omega
    have hx4_0 : sol.x 4 0 = 0 := hno_st 4 0 (by omega) he4_zero
    have hx4_1 : sol.x 4 1 = 0 := hno_st 4 1 (by omega) he4_zero
    have hs4 := hx_sum1 4 le_rfl
    rw [Fin.sum_univ_two, hx4_0, hx4_1] at hs4
    omega
  have hilp_pos : 1 ≤ ilpColorChanges sol := by
    have hle : literalObjective sol ≤ ilpColorChanges sol := by
      rw [literalObjective_def, ilpColorChanges_def, Fin.sum_univ_seven, Fin.sum_univ_eight]
      have h0 : (if h : (0 : Fin 7).val < 8 then sol.z ⟨(0 : Fin 7).val, h⟩ else 0) = sol.z 0 := rfl
      have h1 : (if h : (1 : Fin 7).val < 8 then sol.z ⟨(1 : Fin 7).val, h⟩ else 0) = sol.z 1 := rfl
      have h2 : (if h : (2 : Fin 7).val < 8 then sol.z ⟨(2 : Fin 7).val, h⟩ else 0) = sol.z 2 := rfl
      have h3 : (if h : (3 : Fin 7).val < 8 then sol.z ⟨(3 : Fin 7).val, h⟩ else 0) = sol.z 3 := rfl
      have h4 : (if h : (4 : Fin 7).val < 8 then sol.z ⟨(4 : Fin 7).val, h⟩ else 0) = sol.z 4 := rfl
      have h5 : (if h : (5 : Fin 7).val < 8 then sol.z ⟨(5 : Fin 7).val, h⟩ else 0) = sol.z 5 := rfl
      have h6 : (if h : (6 : Fin 7).val < 8 then sol.z ⟨(6 : Fin 7).val, h⟩ else 0) = sol.z 6 := rfl
      rw [h0, h1, h2, h3, h4, h5, h6]
      rcases hz 7 with hz7 | hz7 <;> omega
    omega
  refine ⟨hlit_pos, hilp_pos, fun acts hc ↦ ?_⟩
  have hms := multiset_downstreamSeq_of_isCompleteEpisode (![0, 0, 0, 0] : Fin 4 → Fin 3) hc
  refine colorChanges_eq_zero_of_forall_eq (1 : Fin 4) _ fun x hx' ↦ ?_
  have hmem : x ∈ upstreamList (initState 3 2 2 4 ![0, 0, 0, 0]).upstream := by
    rw [← Multiset.mem_coe, ← hms, Multiset.mem_coe]; exact hx'
  rw [upstreamList_def, List.mem_filter] at hmem
  rcases List.mem_map.mp hmem.1 with ⟨n, _, rfl⟩
  simp only [initState_upstream]; fin_cases n <;> rfl

/-- Non-vacuity of `IsLiteralILP ![0, 0, 0, 0, 0]` on the non-degenerate multi-lane setting
`C = 3, L = 2, W = 2, N = 5`. -/
theorem exists_isLiteralILP_first_car_penalized :
    ∃ sol : PaintShopILP 3 2 2 5, IsLiteralILP ![0, 0, 0, 0, 0] sol :=
  ⟨{ ilpOfSchedule 3 2 2 5 ![0, 0, 0, 0, 0] (trivialCompleteEpisode 2 5 (by simp)) with
    p := ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], z := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
    by rw [isLiteralILP_def]; split_ands <;> decide⟩

/-- On the non-degenerate monochromatic instance `C = 3, L = 2, W = 2, N = 5` with
`c = ![0, 0, 0, 0, 0]`, every solution to `IsLiteralILP` satisfies `1 ≤ literalObjective sol`,
whereas every complete valid episode incurs `0` color changes. -/
theorem literalILP_first_car_penalizes_all (sol : PaintShopILP 3 2 2 5)
    (hlit : IsLiteralILP ![0, 0, 0, 0, 0] sol) :
    1 ≤ literalObjective sol ∧
      ∀ acts : List (Action 2), IsCompleteEpisode (initState 3 2 2 5 ![0, 0, 0, 0, 0]) acts →
        colorChanges (downstreamSeq (initState 3 2 2 5 ![0, 0, 0, 0, 0]) acts) = 0 := by
  refine ⟨?_, fun acts hc ↦ ?_⟩
  · rcases (isLiteralILP_def _ _).mp hlit with ⟨_, _, _, hx, hy, hz, hs, he0, hB0, hp0, he_sh,
      _, _, hB_stay, hB_last, hB_mid, _, _, _, hvs, hvr, _, hpr, h20⟩
    by_contra hlt
    have hp_zero : ∀ k : ℕ, (hk : k ≤ 9) → sol.p ⟨k, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hp0
      | succ k ih =>
        intro hk
        have hstep := h20 ⟨k, by omega⟩ (by dsimp only; omega)
        rw [z_eq_zero_of_literalObjective_lt_one hz hlt ⟨k, by omega⟩ (by dsimp only; omega),
          mul_zero] at hstep
        have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hstep)
        exact heq.trans (ih (by omega))
    have hy0 : ∀ t : Fin 10, t.val ≤ 4 → ∀ i : Fin 2, sol.y t i = 0 := by
      intro t ht i
      rcases hy t i with h0 | h1
      · exact h0
      · by_cases ht0 : t.val = 0
        · have ht_eq : t = 0 := Fin.ext ht0
          subst ht_eq
          exact absurd (hB0 i 1) (hvr 0 i (by decide) h1)
        · have h1_le : 1 ≤ t.val := by omega
          have ht_lt5 : t.val < 5 := by omega
          have hp_eq := hpr t h1_le ht_lt5 i (by decide) h1
          have hnz := hvr t i (by decide) h1
          have hpz : sol.p t.castSucc = 0 := hp_zero t.val (by omega)
          omega
    have hx_sum1 : ∀ t : Fin 10, t.val ≤ 4 → sol.x t 0 + sol.x t 1 = 1 := by
      intro t ht
      have hst := hs t
      rw [Fin.sum_univ_two, hy0 t ht 0, hy0 t ht 1] at hst
      omega
    have he_pos : ∀ (k : ℕ) (hk : k ≤ 4) (n : Fin 5), n.val + k ≤ 4 →
        sol.e ⟨k, by omega⟩ n = 1 := by
      intro k
      induction k with
      | zero =>
        intro _ n _
        have hn := he0 n
        fin_cases n <;> simpa using hn
      | succ k ih =>
        intro hk n hnk
        let tk : Fin 10 := ⟨k, by omega⟩
        have hx_k : ∑ i : Fin 2, sol.x tk i = 1 := by
          rw [Fin.sum_univ_two]; exact hx_sum1 tk (by dsimp only [tk]; omega)
        have hsh := (he_sh tk (by dsimp only [tk]; omega) hx_k).1 n (by omega)
        exact hsh.trans (ih (by omega) ⟨n.val + 1, by omega⟩ (by dsimp only; omega))
    let idx : Fin 6 → Fin 11 := fun s ↦ ⟨s.val, by omega⟩
    let pot : Fin 6 → Fin 2 → ℤ := fun s i ↦
      if sol.B (idx s) i 0 ≠ 0 then 2
      else if sol.B (idx s) i 1 ≠ 0 then 1 else 0
    have hpot0 : ∀ i : Fin 2, pot 0 i = 0 := fun i ↦ by
      have h0 : idx 0 = 0 := rfl
      dsimp only [pot]
      rw [h0, hB0 i 0, hB0 i 1]
      simp
    have hpot5 : ∀ i : Fin 2, pot 5 i ≤ 2 := fun i ↦ by
      dsimp only [pot]; split_ifs <;> omega
    have hstep_pot : ∀ (s : Fin 5) (i : Fin 2),
        sol.x ⟨s.val, by omega⟩ i ≤ pot s.succ i - pot s.castSucc i := by
      intro s i
      let tk : Fin 10 := ⟨s.val, by omega⟩
      have hsucc : tk.succ = idx s.succ := rfl
      have hcast : tk.castSucc = idx s.castSucc := rfl
      have hs_le : s.val ≤ 4 := by omega
      have hy_ki : sol.y tk i = 0 := hy0 tk hs_le i
      rcases hx tk i with hx0 | hx1
      · have hb0 := hB_stay tk (by dsimp only [tk]; omega) i 0 (by omega)
        have hb1 := hB_stay tk (by dsimp only [tk]; omega) i 1 (by omega)
        rw [hsucc, hcast] at hb0 hb1
        change sol.x tk i ≤ pot s.succ i - pot s.castSucc i
        dsimp only [pot]
        rw [hx0, hb0, hb1]; omega
      · have hb0_z : sol.B tk.castSucc i 0 = 0 := hvs tk i (by decide) hx1
        have he_k0 : sol.e tk.castSucc ⟨0, by decide⟩ = 1 :=
          he_pos s.val hs_le ⟨0, by decide⟩ (by dsimp only; omega)
        by_cases hb1_z : sol.B tk.castSucc i 1 = 0
        · have hb1_next : sol.B tk.succ i 1 = sol.e tk.castSucc ⟨0, by decide⟩ :=
            hB_last tk (by dsimp only [tk]; omega) i (by decide) (by decide) hx1 hb1_z
          rw [he_k0, hsucc] at hb1_next
          rw [hcast] at hb0_z hb1_z
          change sol.x tk i ≤ pot s.succ i - pot s.castSucc i
          dsimp only [pot]
          rw [hx1, hb0_z, hb1_z, hb1_next]
          split_ifs <;> omega
        · have hb0_next : sol.B tk.succ i 0 = sol.e tk.castSucc ⟨0, by decide⟩ :=
            hB_mid tk (by dsimp only [tk]; omega) i 0 (by decide) (by decide) hx1 hb0_z hb1_z
          rw [he_k0, hsucc] at hb0_next
          rw [hcast] at hb0_z hb1_z
          change sol.x tk i ≤ pot s.succ i - pot s.castSucc i
          dsimp only [pot]
          rw [hx1, hb0_z, hb0_next]
          simp [hb1_z]
    have htel : ∀ i : Fin 2,
        sol.x 0 i + sol.x 1 i + sol.x 2 i + sol.x 3 i + sol.x 4 i ≤ 2 := by
      intro i
      have s0 : sol.x 0 i ≤ pot 1 i - pot 0 i := hstep_pot 0 i
      have s1 : sol.x 1 i ≤ pot 2 i - pot 1 i := hstep_pot 1 i
      have s2 : sol.x 2 i ≤ pot 3 i - pot 2 i := hstep_pot 2 i
      have s3 : sol.x 3 i ≤ pot 4 i - pot 3 i := hstep_pot 3 i
      have s4 : sol.x 4 i ≤ pot 5 i - pot 4 i := hstep_pot 4 i
      have p0 := hpot0 i
      have p5 := hpot5 i
      linarith
    have h0 := htel 0
    have h1 := htel 1
    have c0 := hx_sum1 0 (by omega)
    have c1 := hx_sum1 1 (by omega)
    have c2 := hx_sum1 2 (by omega)
    have c3 := hx_sum1 3 (by omega)
    have c4 := hx_sum1 4 (by omega)
    linarith
  · have hms := multiset_downstreamSeq_of_isCompleteEpisode (![0, 0, 0, 0, 0] : Fin 5 → Fin 3) hc
    refine colorChanges_eq_zero_of_forall_eq (1 : Fin 4) _ fun x hx' ↦ ?_
    have hmem : x ∈ upstreamList (initState 3 2 2 5 ![0, 0, 0, 0, 0]).upstream := by
      rw [← Multiset.mem_coe, ← hms, Multiset.mem_coe]; exact hx'
    rw [upstreamList_def, List.mem_filter] at hmem
    rcases List.mem_map.mp hmem.1 with ⟨n, _, rfl⟩
    simp only [initState_upstream]; fin_cases n <;> rfl

/-- Unshifted upstream-array update leaving positions `n < N - 1` unchanged (`e_{t+1,n} = e_{t,n}`)
and clearing position `N - 1` to `0`. -/
def alg1LiteralShift {C N : ℕ} (u : Fin N → Fin (C + 1)) : Fin N → Fin (C + 1) :=
  fun n ↦ if n.val + 1 = N then 0 else u n

lemma alg1LiteralShift_def {C N : ℕ} (u : Fin N → Fin (C + 1)) :
    alg1LiteralShift u = fun n ↦ if n.val + 1 = N then 0 else u n := rfl

@[simp, grind =]
lemma alg1LiteralShift_apply {C N : ℕ} (u : Fin N → Fin (C + 1)) (n : Fin N) :
    alg1LiteralShift u n = if n.val + 1 = N then 0 else u n := rfl

/-- On `C = 3, N = 3` and `u = ![1, 2, 3]`, the unshifted update `alg1LiteralShift u` fails to
advance cars `2` and `3` into positions `0` and `1` and overwrites car `3` with `0`, whereas
`shiftUpstream u` shifts `[1, 2, 3]` to `[2, 3, 0]`. -/
theorem alg1LiteralShift_counterexample :
    let u : Fin 3 → Fin 4 := ![1, 2, 3]
    alg1LiteralShift u 0 ≠ 2 ∧ alg1LiteralShift u 1 ≠ 3 ∧ alg1LiteralShift u 2 = 0 ∧
      shiftUpstream u 0 = 2 ∧ shiftUpstream u 1 = 3 ∧ shiftUpstream u 2 = 0 := by
  dsimp only
  simp only [alg1LiteralShift_apply, shiftUpstream_apply]
  decide

end Papers.arxiv_2504_02644
