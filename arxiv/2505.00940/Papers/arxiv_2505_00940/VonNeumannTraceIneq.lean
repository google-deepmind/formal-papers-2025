module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.Fantope

/-!
# Symmetric von Neumann Trace Inequality and Co-Monotone Rigidity

This module formalizes the real symmetric von Neumann trace inequality
(`\label{lemma: trace inequality}`, Appendix B.1) from Wang, Liu, Lei, Bach, and Guo
(`arXiv:2505.00940v3`):

1. **Symmetric von Neumann trace bounds**: `trace_mul_le_sum_mul_eigenvalues`,
   `traceInner_le_sum_mul_eigenvalues`, and `sum_mul_rev_eigenvalues_le_trace_mul` via doubly
   stochastic Abel-summation reduction.
2. **Co-monotone and anti-monotone equality characterizations and rigidity**:
   `trace_mul_eq_sum_mul_eigenvalues_of_same_basis`, `trace_mul_eq_sum_mul_eigenvalues_iff`,
   `sum_mul_rev_eigenvalues_eq_trace_mul_iff`, and
   `exists_sign_diag_of_trace_mul_eq_of_strictAnti`.

## Main declarations

- `Papers.«arxiv-2505.00940».trace_mul_le_sum_mul_eigenvalues`,
  `Papers.«arxiv-2505.00940».sum_mul_rev_eigenvalues_le_trace_mul`: signed symmetric von Neumann
  trace bounds for sorted eigendecompositions.
- `Papers.«arxiv-2505.00940».traceInner_le_sum_mul_eigenvalues`: `traceInner` form of the upper
  bound.
- `Papers.«arxiv-2505.00940».trace_mul_eq_sum_mul_eigenvalues_iff`,
  `Papers.«arxiv-2505.00940».sum_mul_rev_eigenvalues_eq_trace_mul_iff`: full co-monotone and
  anti-monotone simultaneous-diagonalization characterizations without eigenvalue separation.
- `Papers.«arxiv-2505.00940».trace_mul_eq_sum_mul_eigenvalues_of_same_basis`,
  `Papers.«arxiv-2505.00940».exists_sign_diag_of_trace_mul_eq_of_strictAnti`: co-monotone
  simultaneous diagonalization attainment and rigidity under strict eigenvalue separation.

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Appendix B.1 (`\label{lemma: trace inequality}`, lines 1878–1890): all declarations in this
    module.

## Formalization notes

In `\label{lemma: trace inequality}` (`main.tex:1888`), the
equality clause states that equality holds if and only if $A$ and $B$ are simultaneously
diagonalizable. Simultaneous orthogonal diagonalizability (commutativity) alone does not force
equality when the eigenbases do not share a co-monotone eigenvalue ordering (see
`erratum_vonNeumann_trace_eq_comm_counterexample` in `WitnessesAndErrata.lean` and
`## Formalization Notes` in `Papers/arxiv-2505.00940/README.md`). Accordingly, this module proves
the sharp lower and upper bounds, the full co-monotone and anti-monotone simultaneous-basis
characterizations (`trace_mul_eq_sum_mul_eigenvalues_iff` and
`sum_mul_rev_eigenvalues_eq_trace_mul_iff`), co-monotone attainment, and co-monotone orthogonal
rigidity under strict eigenvalue separation.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset
open scoped BigOperators Matrix

/-! ### Symmetric von Neumann Trace Inequality (`\label{lemma: trace inequality}`) -/

section SymmetricVonNeumann

private lemma sq_transpose_mul_row_sum_eq_one {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) :
    ∑ j : Fin d, ((Uᵀ * V) i j) ^ 2 = 1 := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hVVt : V * Vᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hV
  have hprod : (Uᵀ * V) * (Uᵀ * V)ᵀ = 1 := by
    calc (Uᵀ * V) * (Uᵀ * V)ᵀ
      _ = Uᵀ * (V * Vᵀ) * U := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hVVt, Matrix.mul_one]
      _ = 1 := hUtU
  have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i i) hprod
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  convert hdiag using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, sq]

private lemma sq_transpose_mul_col_sum_eq_one {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (j : Fin d) :
    ∑ i : Fin d, ((Uᵀ * V) i j) ^ 2 = 1 := by
  have h1 : ∀ i : Fin d, ((Uᵀ * V) i j) ^ 2 = ((Vᵀ * U) j i) ^ 2 := fun i ↦ by
    have htr : (Uᵀ * V) i j = (Vᵀ * U) j i := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i)
        (show (Uᵀ * V)ᵀ = Vᵀ * U by simp [Matrix.transpose_mul])
      simpa [Matrix.transpose_apply] using h
    rw [htr]
  simp_rw [h1]
  exact sq_transpose_mul_row_sum_eq_one hV hU j

private def abelDiff {d : ℕ} (σ : Fin d → ℝ) (k : Fin d) : ℝ :=
  if h : k.1 + 1 < d then σ k - σ ⟨k.1 + 1, h⟩ else σ k

private lemma abelDiff_nonneg {d : ℕ} {σ : Fin d → ℝ} (hnn : ∀ i, 0 ≤ σ i)
    (hanti : Antitone σ) (k : Fin d) : 0 ≤ abelDiff σ k := by
  dsimp [abelDiff]
  split_ifs with h
  · exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))
  · exact hnn k

private lemma abelDiff_pos {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    (hstrict : StrictAnti σ) (k : Fin d) : 0 < abelDiff σ k := by
  dsimp [abelDiff]
  split_ifs with h
  · exact sub_pos.mpr (hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)))
  · exact hpos k

private lemma card_filter_le_fin {d : ℕ} (p : Fin d) :
    (Finset.univ.filter (fun i : Fin d ↦ i ≤ p)).card = p.1 + 1 := by
  rw [show Finset.univ.filter (· ≤ p) = Finset.univ.filter (fun i : Fin d ↦ i.1 < p.1 + 1) by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rfl, Fin.card_filter_val_lt]
  omega

private lemma sum_abelDiff_eq {d : ℕ} (σ : Fin d → ℝ) (i : Fin d) :
    (∑ k : Fin d, if i ≤ k then abelDiff σ k else 0) = σ i := by
  let f : ℕ → ℝ := fun k ↦ if h : k < d then σ ⟨k, h⟩ else 0
  have htel : ∀ n : ℕ, ∑ m ∈ Finset.range n, (f (i.1 + m) - f (i.1 + m + 1)) =
      f i.1 - f (i.1 + n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.add_assoc]; ring
  rw [← Finset.sum_filter, show ∑ k ∈ Finset.univ.filter (i ≤ ·), abelDiff σ k =
      ∑ m ∈ Finset.range (d - i.1), (f (i.1 + m) - f (i.1 + m + 1)) by
    refine Finset.sum_nbij (fun k ↦ k.1 - i.1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · have : i.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · have : i.1 ≤ a.1 := (Finset.mem_filter.mp ha).2
      have : i.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
      dsimp at h
      exact Fin.ext (by omega)
    · have hm' := Finset.mem_range.mp hm
      exact ⟨⟨i.1 + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change i.1 ≤ i.1 + m; omega⟩, by dsimp; omega⟩
    · have hi : i.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hkeq : i.1 + (k.1 - i.1) = k.1 := by omega
      simp only [abelDiff, f, hkeq, k.2, ↓reduceDIte]
      split_ifs <;> simp, htel (d - i.1)]
  simp [f, i.2]

private lemma abel_gap_identity {d : ℕ} (σ γ : Fin d → ℝ) (W : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, σ i * γ i) - (∑ i : Fin d, ∑ j : Fin d, σ i * γ j * W i j) =
      ∑ p : Fin d, ∑ q : Fin d, abelDiff σ p * abelDiff γ q *
        (min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
          ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j) := by
  have hdiag : ∑ i : Fin d, σ i * γ i =
      ∑ p : Fin d, ∑ q : Fin d, abelDiff σ p * abelDiff γ q *
        min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) := by
    have hpt : ∀ i : Fin d, σ i * γ i = ∑ p : Fin d, ∑ q : Fin d,
        (if i ≤ p then abelDiff σ p else 0) * (if i ≤ q then abelDiff γ q else 0) := fun i ↦ by
      rw [← sum_abelDiff_eq σ i, ← sum_abelDiff_eq γ i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hterm : ∀ i : Fin d,
        (if i ≤ p then abelDiff σ p else 0) * (if i ≤ q then abelDiff γ q else 0) =
          if i.1 < min (p.1 + 1) (q.1 + 1) then abelDiff σ p * abelDiff γ q else 0 := fun i ↦ by
      by_cases hp : i ≤ p <;> by_cases hq : i ≤ q <;> simp [hp, hq]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
    rw [min_eq_right (min_le_of_left_le (Nat.succ_le_of_lt p.2)), mul_comm]
    push_cast [Nat.cast_min]
    rfl
  have hbilin : ∑ i : Fin d, ∑ j : Fin d, σ i * γ j * W i j =
      ∑ p : Fin d, ∑ q : Fin d, abelDiff σ p * abelDiff γ q *
        ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j := by
    let g : Fin d → Fin d → Fin d → Fin d → ℝ := fun i j p q ↦
      (if i ≤ p then abelDiff σ p else 0) * (if j ≤ q then abelDiff γ q else 0) * W i j
    have hpt : ∀ i j : Fin d, σ i * γ j * W i j = ∑ p : Fin d, ∑ q : Fin d, g i j p q := by
      intro i j
      rw [← sum_abelDiff_eq σ i, ← sum_abelDiff_eq γ j, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hpt]
    rw [show (∑ i, ∑ j, ∑ p, ∑ q, g i j p q) = ∑ p, ∑ q, ∑ i, ∑ j, g i j p q by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hip : i ≤ p
    · simp only [g, hip, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjq : j ≤ q <;> simp [hjq, mul_assoc]
    · simp [g, hip]
  rw [hdiag, hbilin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma block_sum_le_min {d : ℕ} {W : Fin d → Fin d → ℝ}
    (hW_nn : ∀ i j : Fin d, 0 ≤ W i j) (hrow : ∀ i : Fin d, ∑ j : Fin d, W i j = 1)
    (hcol : ∀ j : Fin d, ∑ i : Fin d, W i j = 1) (p q : Fin d) :
    ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j ≤
      min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) := by
  refine le_min ?_ ?_
  · have h1 : ∀ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≤ q), W i j ≤ 1 := fun i ↦
      (Finset.sum_le_univ_sum_of_nonneg (hW_nn i)).trans_eq (hrow i)
    calc ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j
      _ ≤ ∑ _i ∈ Finset.univ.filter (· ≤ p), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = ((Finset.univ.filter (· ≤ p)).card : ℝ) := by simp
      _ = (p.1 + 1 : ℝ) := by rw [card_filter_le_fin]; push_cast; rfl
  · rw [Finset.sum_comm]
    have h1 : ∀ j : Fin d, ∑ i ∈ Finset.univ.filter (· ≤ p), W i j ≤ 1 := fun j ↦
      (Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hW_nn i j)).trans_eq (hcol j)
    calc ∑ j ∈ Finset.univ.filter (· ≤ q), ∑ i ∈ Finset.univ.filter (· ≤ p), W i j
      _ ≤ ∑ _j ∈ Finset.univ.filter (· ≤ q), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ h1 j
      _ = ((Finset.univ.filter (· ≤ q)).card : ℝ) := by simp
      _ = (q.1 + 1 : ℝ) := by rw [card_filter_le_fin]; push_cast; rfl

private lemma sum_mul_mul_le_of_doublyStochastic {d : ℕ} {σ γ : Fin d → ℝ}
    (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ)
    {W : Fin d → Fin d → ℝ} (hW_nn : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1) :
    ∑ i : Fin d, ∑ j : Fin d, σ i * γ j * W i j ≤ ∑ i : Fin d, σ i * γ i := by
  rw [← sub_nonneg, abel_gap_identity]
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
  refine mul_nonneg (mul_nonneg (abelDiff_nonneg hσ_nn hσ p) (abelDiff_nonneg hγ_nn hγ q)) ?_
  linarith [block_sum_le_min hW_nn hrow hcol p q]

private lemma eq_ite_one_zero_of_sum_mul_mul_eq {d : ℕ} {σ γ : Fin d → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ : StrictAnti σ) (hγ_pos : ∀ j, 0 < γ j) (hγ : StrictAnti γ)
    {W : Fin d → Fin d → ℝ} (hW_nn : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1)
    (heq : ∑ i : Fin d, ∑ j : Fin d, σ i * γ j * W i j = ∑ i : Fin d, σ i * γ i)
    (i j : Fin d) :
    W i j = if i = j then 1 else 0 := by
  have hterm_nn : ∀ p q : Fin d, 0 ≤ abelDiff σ p * abelDiff γ q *
      (min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
        ∑ r ∈ Finset.univ.filter (· ≤ p), ∑ s ∈ Finset.univ.filter (· ≤ q), W r s) :=
    fun p q ↦ mul_nonneg
      (mul_nonneg (abelDiff_nonneg (fun k ↦ (hσ_pos k).le) hσ.antitone p)
        (abelDiff_nonneg (fun k ↦ (hγ_pos k).le) hγ.antitone q))
      (sub_nonneg.mpr (block_sum_le_min hW_nn hrow hcol p q))
  have hgap : ∑ p : Fin d, ∑ q : Fin d, abelDiff σ p * abelDiff γ q *
      (min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
        ∑ r ∈ Finset.univ.filter (· ≤ p), ∑ s ∈ Finset.univ.filter (· ≤ q), W r s) = 0 := by
    rw [← abel_gap_identity, heq, sub_self]
  have hblk : ∀ p : Fin d,
      ∑ r ∈ Finset.univ.filter (· ≤ p), ∑ s ∈ Finset.univ.filter (· ≤ p), W r s =
        (p.1 + 1 : ℝ) := fun p ↦ by
    have hp0 : ∑ q : Fin d, abelDiff σ p * abelDiff γ q *
        (min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
          ∑ r ∈ Finset.univ.filter (· ≤ p), ∑ s ∈ Finset.univ.filter (· ≤ q), W r s) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ hterm_nn x y).mp hgap p (Finset.mem_univ p)
    have hpp0 : abelDiff σ p * abelDiff γ p *
        (min (p.1 + 1 : ℝ) (p.1 + 1 : ℝ) -
          ∑ r ∈ Finset.univ.filter (· ≤ p), ∑ s ∈ Finset.univ.filter (· ≤ p), W r s) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn p y).mp hp0 p (Finset.mem_univ p)
    have hpos_prod : 0 < abelDiff σ p * abelDiff γ p :=
      mul_pos (abelDiff_pos hσ_pos hσ p) (abelDiff_pos hγ_pos hγ p)
    rcases mul_eq_zero.mp hpp0 with h | h
    · linarith
    · rw [min_self] at h
      linarith
  have hrow_le_sum_eq : ∀ {A : Fin d → Fin d → ℝ}, (∀ r s, 0 ≤ A r s) →
      (∀ r, ∑ s, A r s = 1) →
      (∀ p, ∑ r ∈ Finset.univ.filter (· ≤ p), ∑ s ∈ Finset.univ.filter (· ≤ p), A r s =
        (p.1 + 1 : ℝ)) →
      ∀ r s : Fin d, r < s → A r s = 0 := by
    intro A hAnn hArow hAblk r s hrs
    have hrow_r_le : ∀ x ∈ Finset.univ.filter (· ≤ r),
        ∑ y ∈ Finset.univ.filter (· ≤ r), A x y ≤ 1 := fun x _ ↦
      (Finset.sum_le_univ_sum_of_nonneg (hAnn x)).trans_eq (hArow x)
    have hr_prefix : ∑ y ∈ Finset.univ.filter (· ≤ r), A r y = 1 := by
      by_contra hne
      have hlt : ∑ y ∈ Finset.univ.filter (· ≤ r), A r y < 1 :=
        lt_of_le_of_ne (hrow_r_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩)) hne
      have hsum_lt : ∑ x ∈ Finset.univ.filter (· ≤ r),
          ∑ y ∈ Finset.univ.filter (· ≤ r), A x y <
            ∑ _x ∈ Finset.univ.filter (· ≤ r), (1 : ℝ) :=
        Finset.sum_lt_sum hrow_r_le ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩, hlt⟩
      rw [hAblk r] at hsum_lt
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_le_fin] at hsum_lt
      push_cast at hsum_lt
      linarith
    have hle := (Finset.sum_le_univ_sum_of_nonneg (s := insert s (Finset.univ.filter (· ≤ r)))
      (hAnn r)).trans_eq (hArow r)
    rw [Finset.sum_insert (by simp [not_le.mpr hrs]), hr_prefix] at hle
    linarith [hAnn r s]
  have hcol_blk : ∀ p : Fin d,
      ∑ s ∈ Finset.univ.filter (· ≤ p), ∑ r ∈ Finset.univ.filter (· ≤ p), W r s =
        (p.1 + 1 : ℝ) := fun p ↦ by
    rw [Finset.sum_comm]
    exact hblk p
  have hoff_lt : ∀ r s : Fin d, r < s → W r s = 0 := hrow_le_sum_eq hW_nn hrow hblk
  have hoff_gt : ∀ r s : Fin d, s < r → W r s = 0 := fun r s hsr ↦
    hrow_le_sum_eq (A := fun x y ↦ W y x) (fun x y ↦ hW_nn y x) hcol hcol_blk s r hsr
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hoff_lt i j hij]
  · simp only [↓reduceIte]
    have hdiag : ∑ k : Fin d, W i k = W i i := Finset.sum_eq_single i
      (fun k _ hki ↦ by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact hoff_gt i k hlt
        · exact hoff_lt i k hgt)
      (by simp)
    linarith [hrow i]
  · simp [hji.ne', hoff_gt i j hji]

private lemma trace_mul_eq_sum_eigenvalues_sq_overlap {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    (A * B).trace = ∑ i : Fin d, ∑ j : Fin d, lamA i * lamB j * ((Uᵀ * V) i j) ^ 2 := by
  have hA : A = U * Matrix.diagonal lamA * Uᵀ := (Matrix.isSortedEigenDecomp_iff.mp heigA).2.2
  have hB : B = V * Matrix.diagonal lamB * Vᵀ := (Matrix.isSortedEigenDecomp_iff.mp heigB).2.2
  have htr : (A * B).trace =
      ((Matrix.diagonal lamA * (Uᵀ * V)) * (Matrix.diagonal lamB * (Vᵀ * U))).trace := by
    conv_lhs => rw [hA, hB]
    have hassoc1 : (U * Matrix.diagonal lamA * Uᵀ) * (V * Matrix.diagonal lamB * Vᵀ) =
        U * (Matrix.diagonal lamA * (Uᵀ * V) * Matrix.diagonal lamB * Vᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, Matrix.trace_mul_comm U]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : (Vᵀ * U) j i = (Uᵀ * V) i j := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i)
      (show (Uᵀ * V)ᵀ = Vᵀ * U by simp [Matrix.transpose_mul])
    simpa [Matrix.transpose_apply] using h.symm
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, hsym]
  ring

private lemma trace_mul_shift_identity {d : ℕ}
    {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (lamA lamB : Fin d → ℝ) (cA cB : ℝ) :
    (∑ i : Fin d, lamA i * lamB i) -
        (∑ i : Fin d, ∑ j : Fin d, lamA i * lamB j * ((Uᵀ * V) i j) ^ 2) =
      (∑ i : Fin d, (lamA i - cA) * (lamB i - cB)) -
        ∑ i : Fin d, ∑ j : Fin d, (lamA i - cA) * (lamB j - cB) * ((Uᵀ * V) i j) ^ 2 := by
  let W : Fin d → Fin d → ℝ := fun i j ↦ ((Uᵀ * V) i j) ^ 2
  have hrow : ∀ i : Fin d, ∑ j : Fin d, W i j = 1 := sq_transpose_mul_row_sum_eq_one hU hV
  have hcol : ∀ j : Fin d, ∑ i : Fin d, W i j = 1 := sq_transpose_mul_col_sum_eq_one hU hV
  have hsplit :
      ∑ i : Fin d, ∑ j : Fin d, (lamA i - cA) * (lamB j - cB) * W i j =
        (∑ i : Fin d, ∑ j : Fin d, lamA i * lamB j * W i j) -
          cB * (∑ i : Fin d, lamA i) - cA * (∑ j : Fin d, lamB j) +
          (d : ℝ) * (cA * cB) := by
    have hpt : ∀ i j : Fin d, (lamA i - cA) * (lamB j - cB) * W i j =
        lamA i * lamB j * W i j - cB * (lamA i * W i j) - cA * (lamB j * W i j) +
          (cA * cB) * W i j := by
      intro i j
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin d, lamA i * ∑ j : Fin d, W i j = ∑ i : Fin d, lamA i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrow i, mul_one]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, lamB j * W i j = ∑ j : Fin d, lamB j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, hcol j, mul_one]
    have h3 : ∑ i : Fin d, ∑ j : Fin d, W i j = (d : ℝ) := by
      have h1r : ∀ i : Fin d, ∑ j : Fin d, W i j = (1 : ℝ) := hrow
      simp [h1r]
    rw [h1, h2, h3]
    ring
  have hdiag :
      ∑ i : Fin d, (lamA i - cA) * (lamB i - cB) =
        (∑ i : Fin d, lamA i * lamB i) - cB * (∑ i : Fin d, lamA i) - cA * (∑ i : Fin d, lamB i) +
          (d : ℝ) * (cA * cB) := by
    have hpt : ∀ i : Fin d, (lamA i - cA) * (lamB i - cB) =
        lamA i * lamB i - cB * lamA i - cA * lamB i + cA * cB := by
      intro i
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- **Symmetric von Neumann trace inequality (upper bound, `\label{lemma: trace inequality}`)**:
for real symmetric matrices `A, B` with sorted eigendecompositions `(lamA, U)` and `(lamB, V)`,
$\mathrm{Tr}(AB) \le \sum_{j=1}^d \lambda_j(A) \lambda_j(B)$. -/
theorem trace_mul_le_sum_mul_eigenvalues {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    (A * B).trace ≤ ∑ i : Fin d, lamA i * lamB i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, hantiA, _⟩
  rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨hV, hantiB, _⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let cA : ℝ := lamA last
  let cB : ℝ := lamB last
  let σ : Fin d → ℝ := fun i ↦ lamA i - cA
  let γ : Fin d → ℝ := fun j ↦ lamB j - cB
  have hσ_nn : ∀ i : Fin d, 0 ≤ σ i := fun i ↦
    sub_nonneg.mpr (hantiA (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))
  have hγ_nn : ∀ j : Fin d, 0 ≤ γ j := fun j ↦
    sub_nonneg.mpr (hantiB (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2)))
  have hσ_anti : Antitone σ := fun _ _ hij ↦ sub_le_sub_right (hantiA hij) cA
  have hγ_anti : Antitone γ := fun _ _ hij ↦ sub_le_sub_right (hantiB hij) cB
  have hvn := sum_mul_mul_le_of_doublyStochastic hσ_nn hσ_anti hγ_nn hγ_anti
    (fun _ _ ↦ sq_nonneg _) (sq_transpose_mul_row_sum_eq_one hU hV)
    (sq_transpose_mul_col_sum_eq_one hU hV)
  have hshift := trace_mul_shift_identity hU hV lamA lamB cA cB
  rw [trace_mul_eq_sum_eigenvalues_sq_overlap heigA heigB]
  linarith

/-- Symmetric `traceInner` form of the von Neumann upper bound:
$\langle A, B\rangle \le \sum_{j=1}^d \lambda_j(A) \lambda_j(B)$. -/
theorem traceInner_le_sum_mul_eigenvalues {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    traceInner A B ≤ ∑ i : Fin d, lamA i * lamB i := by
  rw [traceInner_eq_trace_mul_of_isSymm (isSymm_of_isSortedEigenDecomp heigA) B]
  exact trace_mul_le_sum_mul_eigenvalues heigA heigB

private lemma isSortedEigenDecomp_neg_rev {d : ℕ}
    {B V : Matrix (Fin d) (Fin d) ℝ} {lamB : Fin d → ℝ}
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    Matrix.IsSortedEigenDecomp (-B) (fun i ↦ -lamB (Fin.rev i)) (V.submatrix id Fin.rev) := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨hV, hantiB, hB⟩
  have hVVt : V * Vᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hV
  let Vrev : Matrix (Fin d) (Fin d) ℝ := V.submatrix id Fin.rev
  have hVrev : Vrev ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hVVt
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Vrev]
      at h ⊢
    have hsum : (∑ k : Fin d, V i (Fin.rev k) * V j (Fin.rev k)) = ∑ k : Fin d, V i k * V j k :=
      Equiv.sum_comp Fin.revPerm (fun k ↦ V i k * V j k)
    rw [hsum, h]
  refine ⟨hVrev, ?_, ?_⟩
  · intro i j hij
    exact neg_le_neg (hantiB (Fin.rev_le_rev.mpr hij))
  · ext i j
    rw [Matrix.neg_apply, hB, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have hsum : (∑ r : Fin d, V i r * lamB r * V j r) =
        ∑ r : Fin d, V i (Fin.rev r) * lamB (Fin.rev r) * V j (Fin.rev r) :=
      (Equiv.sum_comp Fin.revPerm (fun r ↦ V i r * lamB r * V j r)).symm
    rw [hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change -(V i (Fin.rev r) * lamB (Fin.rev r) * V j (Fin.rev r)) =
      (V i (Fin.rev r) * -lamB (Fin.rev r)) * V j (Fin.rev r)
    ring

/-- **Symmetric von Neumann trace inequality (lower bound, `\label{lemma: trace inequality}`)**:
for real symmetric matrices `A, B` with sorted eigendecompositions `(lamA, U)` and `(lamB, V)`,
$\sum_{j=1}^d \lambda_j(A) \lambda_{d+1-j}(B) \le \mathrm{Tr}(AB)$. -/
theorem sum_mul_rev_eigenvalues_le_trace_mul {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    ∑ i : Fin d, lamA i * lamB (Fin.rev i) ≤ (A * B).trace := by
  have hneg := trace_mul_le_sum_mul_eigenvalues heigA (isSortedEigenDecomp_neg_rev heigB)
  rw [Matrix.mul_neg, Matrix.trace_neg] at hneg
  simp only [mul_neg, Finset.sum_neg_distrib] at hneg
  linarith

/-- Symmetric matrices sharing a sorted eigenbasis `U` attain the von Neumann upper bound
$\mathrm{Tr}(AB) = \sum_{j=1}^d \lambda_j(A) \lambda_j(B)$. -/
theorem trace_mul_eq_sum_mul_eigenvalues_of_same_basis {d : ℕ}
    {A B U : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB U) :
    (A * B).trace = ∑ i : Fin d, lamA i * lamB i := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heigA).1
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  rw [trace_mul_eq_sum_eigenvalues_sq_overlap heigA heigB, hUtU]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji
    simp [Matrix.one_apply_ne hji.symm]
  · simp

/-- **Co-monotone simultaneous diagonalization rigidity**: if `A, B` have strictly decreasing
sorted eigenvalues `lamA, lamB` and attain $\mathrm{Tr}(AB) = \sum_i \lambda_i(A)\lambda_i(B)$,
then their eigenbases agree up to column signs ($V = U \mathrm{Diag}(\varepsilon)$ with
$\varepsilon_i \in \{\pm 1\}$), so `U` is a sorted eigenbasis for both `A` and `B`. -/
theorem exists_sign_diag_of_trace_mul_eq_of_strictAnti {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V)
    (hstrictA : StrictAnti lamA) (hstrictB : StrictAnti lamB)
    (heq : (A * B).trace = ∑ i : Fin d, lamA i * lamB i) :
    ∃ ε : Fin d → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      V = U * Matrix.diagonal ε ∧ Matrix.IsSortedEigenDecomp B lamB U := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
    · ext i
      exact i.elim0
    · rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, _, _⟩
      refine ⟨hU, hstrictB.antitone, ?_⟩
      ext i
      exact i.elim0
  rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, _, _⟩
  rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨hV, hantiB, hB⟩
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let cA : ℝ := lamA last - 1
  let cB : ℝ := lamB last - 1
  let σ : Fin d → ℝ := fun i ↦ lamA i - cA
  let γ : Fin d → ℝ := fun j ↦ lamB j - cB
  have hσ_pos : ∀ i : Fin d, 0 < σ i := fun i ↦ by
    have hle : lamA last ≤ lamA i :=
      hstrictA.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
    dsimp [σ, cA]
    linarith
  have hγ_pos : ∀ j : Fin d, 0 < γ j := fun j ↦ by
    have hle : lamB last ≤ lamB j :=
      hstrictB.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))
    dsimp [γ, cB]
    linarith
  have hσ_strict : StrictAnti σ := fun _ _ hij ↦ sub_lt_sub_right (hstrictA hij) cA
  have hγ_strict : StrictAnti γ := fun _ _ hij ↦ sub_lt_sub_right (hstrictB hij) cB
  have hshift := trace_mul_shift_identity hU hV lamA lamB cA cB
  rw [← trace_mul_eq_sum_eigenvalues_sq_overlap heigA heigB, heq, sub_self] at hshift
  have hW_eq : ∀ i j : Fin d, ((Uᵀ * V) i j) ^ 2 = if i = j then 1 else 0 :=
    eq_ite_one_zero_of_sum_mul_mul_eq hσ_pos hσ_strict hγ_pos hγ_strict
      (fun _ _ ↦ sq_nonneg _) (sq_transpose_mul_row_sum_eq_one hU hV)
      (sq_transpose_mul_col_sum_eq_one hU hV) (by linarith)
  let ε : Fin d → ℝ := fun i ↦ (Uᵀ * V) i i
  have hε : ∀ i : Fin d, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    have h1 := hW_eq i i
    simp only [↓reduceIte] at h1
    exact sq_eq_one_iff.mp h1
  have hUV_diag : Uᵀ * V = Matrix.diagonal ε := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [ε]
    · have h0 := hW_eq i j
      simp only [hij, ↓reduceIte, sq_eq_zero_iff] at h0
      simp [Matrix.diagonal_apply_ne _ hij, h0]
  have hVU_eq : V = U * Matrix.diagonal ε := by
    calc V
      _ = (U * Uᵀ) * V := by rw [hUUt, Matrix.one_mul]
      _ = U * (Uᵀ * V) := Matrix.mul_assoc U Uᵀ V
      _ = U * Matrix.diagonal ε := by rw [hUV_diag]
  have heigB_U : Matrix.IsSortedEigenDecomp B lamB U := by
    refine ⟨hU, hantiB, ?_⟩
    rw [hB, hVU_eq]
    have hdiag_sq : Matrix.diagonal ε * Matrix.diagonal lamB * (Matrix.diagonal ε)ᵀ =
        Matrix.diagonal lamB := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      rcases hε i with h | h <;> simp [h]
    calc (U * Matrix.diagonal ε) * Matrix.diagonal lamB * (U * Matrix.diagonal ε)ᵀ
      _ = U * (Matrix.diagonal ε * Matrix.diagonal lamB * (Matrix.diagonal ε)ᵀ) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * Matrix.diagonal lamB * Uᵀ := by rw [hdiag_sq]
  exact ⟨ε, hε, hVU_eq, heigB_U⟩

private lemma exists_jump_of_antitone_lt {d : ℕ} {f : Fin d → ℝ} (hf : Antitone f)
    {a b : Fin d} (hab : f b < f a) :
    ∃ (k : Fin d) (hk : k.1 + 1 < d), a ≤ k ∧ k < b ∧ f ⟨k.1 + 1, hk⟩ < f k := by
  have hab_lt : a < b := lt_of_not_ge fun hba ↦ not_lt_of_ge (hf hba) hab
  have haux : ∀ (n : ℕ) (a' b' : Fin d), b'.1 = a'.1 + n + 1 → f b' < f a' →
      ∃ (k : Fin d) (hk : k.1 + 1 < d), a' ≤ k ∧ k < b' ∧ f ⟨k.1 + 1, hk⟩ < f k := by
    intro n
    induction n with
    | zero =>
      intro a' b' hbn hlt
      have hb' : b'.1 < d := b'.2
      have hk : a'.1 + 1 < d := by omega
      have hsucc : (⟨a'.1 + 1, hk⟩ : Fin d) = b' := Fin.ext (by dsimp; omega)
      refine ⟨a', hk, le_rfl, Fin.mk_lt_mk.mpr (by omega), ?_⟩
      rwa [hsucc]
    | succ n ih =>
      intro a' b' hbn hlt
      have hb' : b'.1 < d := b'.2
      let m : Fin d := ⟨a'.1 + n + 1, by omega⟩
      have hm_le : m.1 ≤ b'.1 := by dsimp [m]; omega
      have hle_mb : f b' ≤ f m := hf (Fin.mk_le_mk.mpr hm_le)
      by_cases hmb : f b' < f m
      · have hk : m.1 + 1 < d := by dsimp [m]; omega
        have hsucc : (⟨m.1 + 1, hk⟩ : Fin d) = b' := Fin.ext (by dsimp [m]; omega)
        refine ⟨m, hk, Fin.mk_le_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), ?_⟩
        rwa [hsucc]
      · have hfm_lt : f m < f a' := lt_of_le_of_lt (le_of_not_gt hmb) hlt
        obtain ⟨k, hk, hak, hkm, hjump⟩ := ih a' m rfl hfm_lt
        exact ⟨k, hk, hak, lt_trans hkm (Fin.mk_lt_mk.mpr (by omega)), hjump⟩
  have ha : a.1 < b.1 := hab_lt
  exact haux (b.1 - a.1 - 1) a b (by omega) hab

private lemma block_vanish_of_trace_mul_eq {d : ℕ} (hd : 0 < d)
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V)
    (heq : (A * B).trace = ∑ i : Fin d, lamA i * lamB i)
    {k : Fin d} (hk : k.1 + 1 < d) (hjumpA : lamA ⟨k.1 + 1, hk⟩ < lamA k)
    {s : Fin d} (hs : s.1 + 1 < d) (hjumpB : lamB ⟨s.1 + 1, hs⟩ < lamB s) :
    (s ≤ k → ∀ i j : Fin d, k < i → j ≤ s → (Uᵀ * V) i j = 0) ∧
      (k ≤ s → ∀ i j : Fin d, i ≤ k → s < j → (Uᵀ * V) i j = 0) := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, hantiA, _⟩
  rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨hV, hantiB, _⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let cA : ℝ := lamA last
  let cB : ℝ := lamB last
  let σ : Fin d → ℝ := fun i ↦ lamA i - cA
  let γ : Fin d → ℝ := fun j ↦ lamB j - cB
  let W : Fin d → Fin d → ℝ := fun i j ↦ ((Uᵀ * V) i j) ^ 2
  have hW_nn : ∀ i j, 0 ≤ W i j := fun _ _ ↦ sq_nonneg _
  have hrow : ∀ i, ∑ j, W i j = 1 := sq_transpose_mul_row_sum_eq_one hU hV
  have hcol : ∀ j, ∑ i, W i j = 1 := sq_transpose_mul_col_sum_eq_one hU hV
  have hσ_nn : ∀ i : Fin d, 0 ≤ σ i := fun i ↦
    sub_nonneg.mpr (hantiA (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))
  have hγ_nn : ∀ j : Fin d, 0 ≤ γ j := fun j ↦
    sub_nonneg.mpr (hantiB (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2)))
  have hσ_anti : Antitone σ := fun _ _ hij ↦ sub_le_sub_right (hantiA hij) cA
  have hγ_anti : Antitone γ := fun _ _ hij ↦ sub_le_sub_right (hantiB hij) cB
  have hterm_nn : ∀ p q : Fin d, 0 ≤ abelDiff σ p * abelDiff γ q *
      (min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
        ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j) :=
    fun p q ↦ mul_nonneg (mul_nonneg (abelDiff_nonneg hσ_nn hσ_anti p)
      (abelDiff_nonneg hγ_nn hγ_anti q)) (sub_nonneg.mpr (block_sum_le_min hW_nn hrow hcol p q))
  have hgap : ∑ p : Fin d, ∑ q : Fin d, abelDiff σ p * abelDiff γ q *
      (min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
        ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j) = 0 := by
    have hshift := trace_mul_shift_identity hU hV lamA lamB cA cB
    rw [← trace_mul_eq_sum_eigenvalues_sq_overlap heigA heigB, heq, sub_self] at hshift
    rw [← abel_gap_identity]
    linarith
  have hk0 : ∑ q : Fin d, abelDiff σ k * abelDiff γ q *
      (min (k.1 + 1 : ℝ) (q.1 + 1 : ℝ) -
        ∑ i ∈ Finset.univ.filter (· ≤ k), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
      Finset.sum_nonneg fun q _ ↦ hterm_nn p q).mp hgap k (Finset.mem_univ k)
  have hks0 : abelDiff σ k * abelDiff γ s *
      (min (k.1 + 1 : ℝ) (s.1 + 1 : ℝ) -
        ∑ i ∈ Finset.univ.filter (· ≤ k), ∑ j ∈ Finset.univ.filter (· ≤ s), W i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hterm_nn k q).mp hk0 s (Finset.mem_univ s)
  have hpos_σ : 0 < abelDiff σ k := by
    dsimp [abelDiff, σ]
    simp only [hk, ↓reduceDIte]
    linarith
  have hpos_γ : 0 < abelDiff γ s := by
    dsimp [abelDiff, γ]
    simp only [hs, ↓reduceDIte]
    linarith
  have hblk : ∑ i ∈ Finset.univ.filter (· ≤ k), ∑ j ∈ Finset.univ.filter (· ≤ s), W i j =
      min (k.1 + 1 : ℝ) (s.1 + 1 : ℝ) := by
    rcases mul_eq_zero.mp hks0 with h | h
    · linarith [mul_pos hpos_σ hpos_γ]
    · linarith
  constructor
  · intro hsk i j hki hjs
    have hmin : min (k.1 + 1 : ℝ) (s.1 + 1 : ℝ) = (s.1 + 1 : ℝ) :=
      min_eq_right (by exact_mod_cast Nat.add_le_add_right (Fin.le_def.mp hsk) 1)
    rw [hmin, Finset.sum_comm] at hblk
    have hdiff_nn : ∀ q ∈ Finset.univ.filter (· ≤ s),
        0 ≤ (1 : ℝ) - ∑ r ∈ Finset.univ.filter (· ≤ k), W r q := fun q _ ↦
      sub_nonneg.mpr ((Finset.sum_le_univ_sum_of_nonneg fun r ↦ hW_nn r q).trans_eq (hcol q))
    have hsum_zero : ∑ q ∈ Finset.univ.filter (· ≤ s),
        ((1 : ℝ) - ∑ r ∈ Finset.univ.filter (· ≤ k), W r q) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_le_fin, hblk]
      push_cast
      ring
    have hj_one : ∑ r ∈ Finset.univ.filter (· ≤ k), W r j = 1 := by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_zero j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjs⟩)
      linarith
    have hsplit := Finset.sum_add_sum_compl (Finset.univ.filter (· ≤ k)) (fun r ↦ W r j)
    rw [hj_one, hcol j] at hsplit
    have hcompl : ∑ r ∈ (Finset.univ.filter (· ≤ k))ᶜ, W r j = 0 := by linarith
    have hiW : W i j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hW_nn r j).mp
      hcompl i (Finset.mem_compl.mpr (by simp [not_le.mpr hki]))
    exact sq_eq_zero_iff.mp hiW
  · intro hks i j hik hsj
    have hmin : min (k.1 + 1 : ℝ) (s.1 + 1 : ℝ) = (k.1 + 1 : ℝ) :=
      min_eq_left (by exact_mod_cast Nat.add_le_add_right (Fin.le_def.mp hks) 1)
    rw [hmin] at hblk
    have hdiff_nn : ∀ r ∈ Finset.univ.filter (· ≤ k),
        0 ≤ (1 : ℝ) - ∑ q ∈ Finset.univ.filter (· ≤ s), W r q := fun r _ ↦
      sub_nonneg.mpr ((Finset.sum_le_univ_sum_of_nonneg (hW_nn r)).trans_eq (hrow r))
    have hsum_zero : ∑ r ∈ Finset.univ.filter (· ≤ k),
        ((1 : ℝ) - ∑ q ∈ Finset.univ.filter (· ≤ s), W r q) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_le_fin, hblk]
      push_cast
      ring
    have hi_one : ∑ q ∈ Finset.univ.filter (· ≤ s), W i q = 1 := by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_zero i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)
      linarith
    have hsplit := Finset.sum_add_sum_compl (Finset.univ.filter (· ≤ s)) (fun q ↦ W i q)
    rw [hi_one, hrow i] at hsplit
    have hcompl : ∑ q ∈ (Finset.univ.filter (· ≤ s))ᶜ, W i q = 0 := by linarith
    have hjW : W i j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hW_nn i q).mp
      hcompl j (Finset.mem_compl.mpr (by simp [not_le.mpr hsj]))
    exact sq_eq_zero_iff.mp hjW

private lemma transpose_mul_eq_zero_of_le_jump_of_lt_lamB {d : ℕ} (hd : 0 < d)
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V)
    (heq : (A * B).trace = ∑ i : Fin d, lamA i * lamB i)
    {k : Fin d} (hk : k.1 + 1 < d) (hjumpA : lamA ⟨k.1 + 1, hk⟩ < lamA k)
    {i j : Fin d} (hik : i ≤ k) (hB : lamB j < lamB k) :
    (Uᵀ * V) i j = 0 := by
  have hantiB : Antitone lamB := (Matrix.isSortedEigenDecomp_iff.mp heigB).2.1
  obtain ⟨s, hs, hks, hsj, hjumpB⟩ := exists_jump_of_antitone_lt hantiB hB
  exact (block_vanish_of_trace_mul_eq hd heigA heigB heq hk hjumpA hs hjumpB).2 hks i j hik hsj

private lemma transpose_mul_eq_zero_of_jump_lt_of_lamB_lt {d : ℕ} (hd : 0 < d)
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V)
    (heq : (A * B).trace = ∑ i : Fin d, lamA i * lamB i)
    {k : Fin d} (hk : k.1 + 1 < d) (hjumpA : lamA ⟨k.1 + 1, hk⟩ < lamA k)
    {i j : Fin d} (hki : k < i) (hB : lamB k < lamB j) :
    (Uᵀ * V) i j = 0 := by
  have hantiB : Antitone lamB := (Matrix.isSortedEigenDecomp_iff.mp heigB).2.1
  obtain ⟨s, hs, hjs, hsk, hjumpB⟩ := exists_jump_of_antitone_lt hantiB hB
  exact (block_vanish_of_trace_mul_eq hd heigA heigB heq hk hjumpA hs hjumpB).1 hsk.le i j hki hjs

private lemma conj_B_eq_zero_of_ne {d : ℕ} (hd : 0 < d)
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V)
    (heq : (A * B).trace = ∑ i : Fin d, lamA i * lamB i)
    {i₁ i₂ : Fin d} (hne : lamA i₁ ≠ lamA i₂) :
    (Uᵀ * B * U) i₁ i₂ = 0 := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, hantiA, _⟩
  rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨hV, _, hB⟩
  let Q : Matrix (Fin d) (Fin d) ℝ := Uᵀ * V
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa only [Matrix.transpose_transpose] using hUUt
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hUt hV
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hC_eq : Uᵀ * B * U = Q * Matrix.diagonal lamB * Qᵀ := by
    rw [hB]
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hC_symm : (Uᵀ * B * U).IsSymm := by
    rw [hC_eq, Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hlt_case : ∀ {a b : Fin d}, lamA b < lamA a → (Uᵀ * B * U) a b = 0 := by
    intro a b hba
    obtain ⟨k, hk, hak, hkb, hjumpA⟩ := exists_jump_of_antitone_lt hantiA hba
    have hab_ne : a ≠ b := (lt_of_le_of_lt hak hkb).ne
    have hterm : ∀ j : Fin d, Q a j * lamB j * Q b j = lamB k * (Q a j * Q b j) := by
      intro j
      rcases lt_trichotomy (lamB j) (lamB k) with hjk | hjk | hkj
      · have h0 := transpose_mul_eq_zero_of_le_jump_of_lt_lamB hd heigA heigB heq hk hjumpA hak hjk
        simp [Q, h0]
      · rw [hjk]
        ring
      · have h0 := transpose_mul_eq_zero_of_jump_lt_of_lamB_lt hd heigA heigB heq hk hjumpA hkb hkj
        simp [Q, h0]
    rw [hC_eq, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    calc ∑ j : Fin d, Q a j * lamB j * Q b j
      _ = ∑ j : Fin d, lamB k * (Q a j * Q b j) := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = lamB k * ∑ j : Fin d, Q a j * Qᵀ j b := by rw [← Finset.mul_sum]; rfl
      _ = lamB k * (Q * Qᵀ) a b := by rw [← Matrix.mul_apply]
      _ = 0 := by rw [hQQt, Matrix.one_apply_ne hab_ne, mul_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← hC_symm.apply i₁ i₂]
    exact hlt_case hlt
  · exact hlt_case hgt

private lemma quad_form_conj_diagonal {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQQt : Q * Qᵀ = 1) (lamB x : Fin d → ℝ) :
    (∑ i₁ : Fin d, ∑ i₂ : Fin d, x i₁ * (Q * Matrix.diagonal lamB * Qᵀ) i₁ i₂ * x i₂ =
      ∑ j : Fin d, lamB j * (∑ i : Fin d, Q i j * x i) ^ 2) ∧
    (∑ j : Fin d, (∑ i : Fin d, Q i j * x i) ^ 2 = ∑ i : Fin d, (x i) ^ 2) := by
  constructor
  · have hexp : ∀ i₁ i₂ : Fin d,
        x i₁ * (Q * Matrix.diagonal lamB * Qᵀ) i₁ i₂ * x i₂ =
          ∑ j : Fin d, lamB j * ((Q i₁ j * x i₁) * (Q i₂ j * x i₂)) := by
      intro i₁ i₂
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  · calc ∑ j : Fin d, (∑ i : Fin d, Q i j * x i) ^ 2
      _ = ∑ j : Fin d, ∑ i₁ : Fin d, ∑ i₂ : Fin d, (Q i₁ j * x i₁) * (Q i₂ j * x i₂) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i₁ : Fin d, ∑ i₂ : Fin d, x i₁ * (Q * Qᵀ) i₁ i₂ * x i₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin d, (x i) ^ 2 := by
        rw [hQQt]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_eq_single i₁]
        · simp [Matrix.one_apply_eq, sq]
        · intro i₂ _ hne
          simp [Matrix.one_apply_ne hne.symm]
        · simp

private lemma exists_sortedEigenDecomp_same_basis_of_trace_mul_eq {d : ℕ} (hd : 0 < d)
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V)
    (heq : (A * B).trace = ∑ i : Fin d, lamA i * lamB i) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ,
      A.IsSortedEigenDecomp lamA W ∧ B.IsSortedEigenDecomp lamB W := by
  classical
  rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, hantiA, hA⟩
  rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨hV, _, hB⟩
  let Q : Matrix (Fin d) (Fin d) ℝ := Uᵀ * V
  let C : Matrix (Fin d) (Fin d) ℝ := Uᵀ * B * U
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa only [Matrix.transpose_transpose] using hUUt
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hUt hV
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hC_eq : C = Q * Matrix.diagonal lamB * Qᵀ := by
    change Uᵀ * B * U = _
    rw [hB]
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hC_symm : C.IsSymm := by
    rw [hC_eq, Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hC_zero : ∀ {i₁ i₂ : Fin d}, lamA i₁ ≠ lamA i₂ → C i₁ i₂ = 0 :=
    fun hne ↦ conj_B_eq_zero_of_ne hd heigA heigB heq hne
  let S (α : ℝ) := {i : Fin d // lamA i = α}
  let iso (α : ℝ) : Fin (Fintype.card (S α)) ≃o S α :=
    Fintype.orderIsoFinOfCardEq (S α) rfl
  let Cα (α : ℝ) : Matrix (Fin (Fintype.card (S α))) (Fin (Fintype.card (S α))) ℝ :=
    C.submatrix (fun a ↦ (iso α a).1) (fun b ↦ (iso α b).1)
  have hCα_herm : ∀ α : ℝ, (Cα α).IsHermitian := fun α ↦ by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    exact hC_symm.apply (iso α a).1 (iso α b).1
  let μα (α : ℝ) : Fin (Fintype.card (S α)) → ℝ :=
    (hCα_herm α).exists_isSortedEigenDecomp.choose
  let Oα (α : ℝ) : Matrix (Fin (Fintype.card (S α))) (Fin (Fintype.card (S α))) ℝ :=
    (hCα_herm α).exists_isSortedEigenDecomp.choose_spec.choose
  have heigα : ∀ α : ℝ, Matrix.IsSortedEigenDecomp (Cα α) (μα α) (Oα α) := fun α ↦
    (hCα_herm α).exists_isSortedEigenDecomp.choose_spec.choose_spec
  let O : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
    if h : lamA i = lamA j then
      Oα (lamA i) ((iso (lamA i)).symm ⟨i, rfl⟩) ((iso (lamA i)).symm ⟨j, h.symm⟩)
    else 0
  let μ : Fin d → ℝ := fun i ↦ μα (lamA i) ((iso (lamA i)).symm ⟨i, rfl⟩)
  have hO_eq : ∀ (α : ℝ) (i j : Fin d) (hi : lamA i = α) (hj : lamA j = α),
      O i j = Oα α ((iso α).symm ⟨i, hi⟩) ((iso α).symm ⟨j, hj⟩) := by
    intro α i j hi hj
    subst hi
    simp only [O, hj.symm, ↓reduceDIte]
  have hO_ne : ∀ {i j : Fin d}, lamA i ≠ lamA j → O i j = 0 := fun h ↦ by
    simp [O, h]
  have hμ_eq : ∀ (α : ℝ) (i : Fin d) (hi : lamA i = α),
      μ i = μα α ((iso α).symm ⟨i, hi⟩) := by
    intro α i hi
    subst hi
    rfl
  have hsum_fiber : ∀ (α : ℝ) (f : Fin d → ℝ), (∀ i : Fin d, lamA i ≠ α → f i = 0) →
      ∑ i : Fin d, f i = ∑ a : Fin (Fintype.card (S α)), f (iso α a).1 := by
    intro α f hf
    calc ∑ i : Fin d, f i
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ lamA i = α), f i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        exact hf i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      _ = ∑ a : Fin (Fintype.card (S α)), f (iso α a).1 := by
        symm
        refine Finset.sum_bij (fun a _ ↦ (iso α a).1)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso α a).2⟩)
          (fun a _ b _ hab ↦ (iso α).injective (Subtype.ext hab))
          (fun i hi ↦ ⟨(iso α).symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by
            simp⟩)
          (fun _ _ ↦ rfl)
  have hOtO : Oᵀ * O = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases hlam : lamA j₁ = lamA j₂
    · let α := lamA j₁
      have hsub : ∑ i : Fin d, O i j₁ * O i j₂ =
          ∑ a : Fin (Fintype.card (S α)), O (iso α a).1 j₁ * O (iso α a).1 j₂ := by
        refine hsum_fiber α (fun i ↦ O i j₁ * O i j₂) fun i hi ↦ ?_
        rw [hO_ne hi, zero_mul]
      rw [hsub]
      have hrewrite : ∑ a : Fin (Fintype.card (S α)), O (iso α a).1 j₁ * O (iso α a).1 j₂ =
          ((Oα α)ᵀ * Oα α) ((iso α).symm ⟨j₁, rfl⟩) ((iso α).symm ⟨j₂, hlam.symm⟩) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.transpose_apply, hO_eq α _ j₁ (iso α a).2 rfl,
          hO_eq α _ j₂ (iso α a).2 hlam.symm, (iso α).symm_apply_apply a]
      have hOα_orth : (Oα α)ᵀ * Oα α = 1 := by
        have h := (Matrix.isSortedEigenDecomp_iff.mp (heigα α)).1
        rwa [Matrix.mem_orthogonalGroup_iff'] at h
      rw [hrewrite, hOα_orth]
      by_cases hj : j₁ = j₂
      · subst hj
        simp [Matrix.one_apply_eq]
      · have hne_idx : (iso α).symm ⟨j₁, rfl⟩ ≠ (iso α).symm ⟨j₂, hlam.symm⟩ := fun heq_idx ↦
          hj (congrArg Subtype.val ((iso α).symm.injective heq_idx))
        rw [Matrix.one_apply_ne hne_idx, Matrix.one_apply_ne hj]
    · have hj : j₁ ≠ j₂ := fun heq_j ↦ hlam (congrArg lamA heq_j)
      rw [Matrix.one_apply_ne hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi1 : lamA i = lamA j₁
      · have hi2 : lamA i ≠ lamA j₂ := fun h2 ↦ hlam (hi1.symm.trans h2)
        rw [hO_ne hi2, mul_zero]
      · rw [hO_ne hi1, zero_mul]
  have hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    exact hOtO
  have hOOt : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  have hO_lamA : Oᵀ * Matrix.diagonal lamA * O = Matrix.diagonal lamA := by
    ext j₁ j₂
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hpt : ∀ i : Fin d, O i j₁ * lamA i * O i j₂ = lamA j₁ * (O i j₁ * O i j₂) := fun i ↦ by
      by_cases hi : lamA i = lamA j₁
      · rw [hi]
        ring
      · rw [hO_ne hi, zero_mul, zero_mul, mul_zero]
    calc ∑ i : Fin d, O i j₁ * lamA i * O i j₂
      _ = ∑ i : Fin d, lamA j₁ * (O i j₁ * O i j₂) := Finset.sum_congr rfl fun i _ ↦ hpt i
      _ = lamA j₁ * (Oᵀ * O) j₁ j₂ := by
        rw [← Finset.mul_sum, Matrix.mul_apply]
        rfl
      _ = (Matrix.diagonal lamA) j₁ j₂ := by
        rw [hOtO]
        by_cases hj : j₁ = j₂
        · subst hj
          simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hj, hj]
  have hO_C : Oᵀ * C * O = Matrix.diagonal μ := by
    ext j₁ j₂
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    by_cases hlam : lamA j₁ = lamA j₂
    · let α := lamA j₁
      have hinner : ∀ i₂ : Fin d,
          ∑ i₁ : Fin d, O i₁ j₁ * C i₁ i₂ * O i₂ j₂ =
            ∑ a : Fin (Fintype.card (S α)), O (iso α a).1 j₁ * C (iso α a).1 i₂ * O i₂ j₂ := by
        intro i₂
        refine hsum_fiber α (fun i₁ ↦ O i₁ j₁ * C i₁ i₂ * O i₂ j₂) fun i₁ hi₁ ↦ ?_
        rw [hO_ne hi₁, zero_mul, zero_mul]
      simp_rw [hinner]
      have houter : ∑ i₂ : Fin d,
            ∑ a : Fin (Fintype.card (S α)), O (iso α a).1 j₁ * C (iso α a).1 i₂ * O i₂ j₂ =
          ∑ b : Fin (Fintype.card (S α)),
            ∑ a : Fin (Fintype.card (S α)),
              O (iso α a).1 j₁ * C (iso α a).1 (iso α b).1 * O (iso α b).1 j₂ := by
        refine hsum_fiber α
          (fun i₂ ↦ ∑ a, O (iso α a).1 j₁ * C (iso α a).1 i₂ * O i₂ j₂) fun i₂ hi₂ ↦ ?_
        have hi2' : lamA i₂ ≠ lamA j₂ := fun h2 ↦ hi₂ (h2.trans hlam.symm)
        simp [hO_ne hi2']
      rw [houter]
      have hrewrite :
          ∑ b : Fin (Fintype.card (S α)),
            ∑ a : Fin (Fintype.card (S α)),
              O (iso α a).1 j₁ * C (iso α a).1 (iso α b).1 * O (iso α b).1 j₂ =
            ((Oα α)ᵀ * Cα α * Oα α) ((iso α).symm ⟨j₁, rfl⟩) ((iso α).symm ⟨j₂, hlam.symm⟩) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hO_eq α _ j₁ (iso α a).2 rfl, hO_eq α _ j₂ (iso α b).2 hlam.symm,
          (iso α).symm_apply_apply a, (iso α).symm_apply_apply b]
        rfl
      rw [hrewrite, transpose_mul_mul_eq_diagonal_of_isSortedEigenDecomp (heigα α)]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [Matrix.diagonal_apply_eq]
        exact (hμ_eq α j₁ rfl).symm
      · have hne_idx : (iso α).symm ⟨j₁, rfl⟩ ≠ (iso α).symm ⟨j₂, hlam.symm⟩ := fun heq_idx ↦
          hj (congrArg Subtype.val ((iso α).symm.injective heq_idx))
        rw [Matrix.diagonal_apply_ne _ hne_idx, Matrix.diagonal_apply_ne _ hj]
    · have hj : j₁ ≠ j₂ := fun heq_j ↦ hlam (congrArg lamA heq_j)
      rw [Matrix.diagonal_apply_ne _ hj]
      refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun i₁ _ ↦ ?_
      by_cases hi1 : lamA i₁ = lamA j₁
      · by_cases hi2 : lamA i₂ = lamA j₂
        · have hne12 : lamA i₁ ≠ lamA i₂ := fun h ↦ hlam (hi1.symm.trans (h.trans hi2))
          rw [hC_zero hne12, mul_zero, zero_mul]
        · rw [hO_ne hi2, mul_zero]
      · rw [hO_ne hi1, zero_mul, zero_mul]
  have hμ_anti : Antitone μ := by
    intro j₁ j₂ hj
    by_cases hlam : lamA j₁ = lamA j₂
    · let α := lamA j₁
      rw [hμ_eq α j₁ rfl, hμ_eq α j₂ hlam.symm]
      have hmono : (iso α).symm ⟨j₁, rfl⟩ ≤ (iso α).symm ⟨j₂, hlam.symm⟩ :=
        (iso α).symm.monotone hj
      exact (Matrix.isSortedEigenDecomp_iff.mp (heigα α)).2.1 hmono
    · have hlt_lam : lamA j₂ < lamA j₁ := lt_of_le_of_ne (hantiA hj) (Ne.symm hlam)
      obtain ⟨k, hk, hj1k, hkj2, hjumpA⟩ := exists_jump_of_antitone_lt hantiA hlt_lam
      let v : Fin d → ℝ := fun i ↦ O i j₁
      let w : Fin d → ℝ := fun i ↦ O i j₂
      have hv_quad : ∑ i₁ : Fin d, ∑ i₂ : Fin d, v i₁ * C i₁ i₂ * v i₂ = μ j₁ := by
        have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j₁ j₁) hO_C
        rw [Matrix.mul_apply] at hdiag
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
          Matrix.diagonal_apply_eq] at hdiag
        rw [← hdiag, Finset.sum_comm]
      have hw_quad : ∑ i₁ : Fin d, ∑ i₂ : Fin d, w i₁ * C i₁ i₂ * w i₂ = μ j₂ := by
        have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j₂ j₂) hO_C
        rw [Matrix.mul_apply] at hdiag
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
          Matrix.diagonal_apply_eq] at hdiag
        rw [← hdiag, Finset.sum_comm]
      have hv_norm : ∑ i : Fin d, (v i) ^ 2 = 1 := by
        have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j₁ j₁) hOtO
        simpa [v, Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
      have hw_norm : ∑ i : Fin d, (w i) ^ 2 = 1 := by
        have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j₂ j₂) hOtO
        simpa [w, Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
      obtain ⟨hv_form, hv_sq⟩ := quad_form_conj_diagonal hQQt lamB v
      obtain ⟨hw_form, hw_sq⟩ := quad_form_conj_diagonal hQQt lamB w
      rw [← hC_eq, hv_quad] at hv_form
      rw [← hC_eq, hw_quad] at hw_form
      rw [hv_norm] at hv_sq
      rw [hw_norm] at hw_sq
      have hv_vanish : ∀ j : Fin d, lamB j < lamB k → ∑ i : Fin d, Q i j * v i = 0 := by
        intro j hBj
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hik : i ≤ k
        · have h0 := transpose_mul_eq_zero_of_le_jump_of_lt_lamB hd heigA heigB heq hk hjumpA hik
            hBj
          simp [Q, h0]
        · have hki : k < i := lt_of_not_ge hik
          have hlam_lt : lamA i < lamA j₁ :=
            lt_of_le_of_lt (hantiA (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hki)))
              (lt_of_lt_of_le hjumpA (hantiA hj1k))
          simp [v, hO_ne hlam_lt.ne]
      have hw_vanish : ∀ j : Fin d, lamB k < lamB j → ∑ i : Fin d, Q i j * w i = 0 := by
        intro j hBj
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hki : k < i
        · have h0 := transpose_mul_eq_zero_of_jump_lt_of_lamB_lt hd heigA heigB heq hk hjumpA hki
            hBj
          simp [Q, h0]
        · have hik : i ≤ k := le_of_not_gt hki
          have hlam_lt : lamA j₂ < lamA i :=
            lt_of_le_of_lt (hantiA (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hkj2)))
              (lt_of_lt_of_le hjumpA (hantiA hik))
          simp [w, hO_ne hlam_lt.ne']
      have hlower : lamB k ≤ μ j₁ := by
        calc lamB k
          _ = lamB k * ∑ j : Fin d, (∑ i : Fin d, Q i j * v i) ^ 2 := by rw [hv_sq, mul_one]
          _ = ∑ j : Fin d, lamB k * (∑ i : Fin d, Q i j * v i) ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ j : Fin d, lamB j * (∑ i : Fin d, Q i j * v i) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hBj : lamB j < lamB k
            · simp [hv_vanish j hBj]
            · exact mul_le_mul_of_nonneg_right (le_of_not_gt hBj) (sq_nonneg _)
          _ = μ j₁ := hv_form.symm
      have hupper : μ j₂ ≤ lamB k := by
        calc μ j₂
          _ = ∑ j : Fin d, lamB j * (∑ i : Fin d, Q i j * w i) ^ 2 := hw_form
          _ ≤ ∑ j : Fin d, lamB k * (∑ i : Fin d, Q i j * w i) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hBj : lamB k < lamB j
            · simp [hw_vanish j hBj]
            · exact mul_le_mul_of_nonneg_right (le_of_not_gt hBj) (sq_nonneg _)
          _ = lamB k * ∑ j : Fin d, (∑ i : Fin d, Q i j * w i) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = lamB k := by rw [hw_sq, mul_one]
      exact hupper.trans hlower
  let W : Matrix (Fin d) (Fin d) ℝ := U * O
  have hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hU hO
  have hWWt : W * Wᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hW
  have heigA_W : A.IsSortedEigenDecomp lamA W := by
    refine ⟨hW, hantiA, ?_⟩
    have hO_conj : O * Matrix.diagonal lamA * Oᵀ = Matrix.diagonal lamA := by
      calc O * Matrix.diagonal lamA * Oᵀ
        _ = O * (Oᵀ * Matrix.diagonal lamA * O) * Oᵀ := by rw [hO_lamA]
        _ = (O * Oᵀ) * Matrix.diagonal lamA * (O * Oᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lamA := by rw [hOOt, Matrix.one_mul, Matrix.mul_one]
    calc A
      _ = U * Matrix.diagonal lamA * Uᵀ := hA
      _ = U * (O * Matrix.diagonal lamA * Oᵀ) * Uᵀ := by rw [hO_conj]
      _ = W * Matrix.diagonal lamA * Wᵀ := by
        simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
  have heigB_μ : B.IsSortedEigenDecomp μ W := by
    refine ⟨hW, hμ_anti, ?_⟩
    have hW_conj : Wᵀ * B * W = Matrix.diagonal μ := by
      calc Wᵀ * B * W
        _ = Oᵀ * (Uᵀ * B * U) * O := by
          simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal μ := hO_C
    calc B
      _ = (W * Wᵀ) * B * (W * Wᵀ) := by rw [hWWt, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᵀ * B * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal μ * Wᵀ := by rw [hW_conj]
  have hμ_eq_lamB : μ = lamB := heigB_μ.lam_unique heigB
  exact ⟨W, heigA_W, hμ_eq_lamB ▸ heigB_μ⟩

/-- **Full co-monotone equality characterization in the symmetric von Neumann trace inequality**:
for real symmetric matrices `A, B` with sorted eigendecompositions `(lamA, U)` and `(lamB, V)`,
$\mathrm{Tr}(AB) = \sum_{j=1}^d \lambda_j(A)\lambda_j(B)$ holds if and only if `A` and `B` share a
common sorted orthonormal eigenbasis `W` (with no eigenvalue-separation assumption). -/
theorem trace_mul_eq_sum_mul_eigenvalues_iff {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    (A * B).trace = ∑ i : Fin d, lamA i * lamB i ↔
      ∃ W : Matrix (Fin d) (Fin d) ℝ,
        A.IsSortedEigenDecomp lamA W ∧ B.IsSortedEigenDecomp lamB W := by
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Matrix.isSortedEigenDecomp_iff.mp heigA with ⟨hU, _, _⟩
      rcases Matrix.isSortedEigenDecomp_iff.mp heigB with ⟨_, hantiB, _⟩
      refine ⟨U, heigA, hU, hantiB, ?_⟩
      ext i
      exact i.elim0
    · exact exists_sortedEigenDecomp_same_basis_of_trace_mul_eq hd heigA heigB heq
  · rintro ⟨W, hWA, hWB⟩
    exact trace_mul_eq_sum_mul_eigenvalues_of_same_basis hWA hWB

/-- **Full anti-monotone equality characterization in the symmetric von Neumann trace inequality**:
for real symmetric matrices `A, B` with sorted eigendecompositions `(lamA, U)` and `(lamB, V)`,
$\sum_{j=1}^d \lambda_j(A)\lambda_{d+1-j}(B) = \mathrm{Tr}(AB)$ holds if and only if `A` and `B`
share an orthonormal eigenbasis with reversed column ordering for `B`. -/
theorem sum_mul_rev_eigenvalues_eq_trace_mul_iff {d : ℕ}
    {A B U V : Matrix (Fin d) (Fin d) ℝ} {lamA lamB : Fin d → ℝ}
    (heigA : Matrix.IsSortedEigenDecomp A lamA U)
    (heigB : Matrix.IsSortedEigenDecomp B lamB V) :
    ∑ i : Fin d, lamA i * lamB (Fin.rev i) = (A * B).trace ↔
      ∃ W : Matrix (Fin d) (Fin d) ℝ,
        A.IsSortedEigenDecomp lamA W ∧ B.IsSortedEigenDecomp lamB (W.submatrix id Fin.rev) := by
  have hiff := trace_mul_eq_sum_mul_eigenvalues_iff heigA (isSortedEigenDecomp_neg_rev heigB)
  rw [Matrix.mul_neg, Matrix.trace_neg] at hiff
  simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at hiff
  refine Iff.trans ⟨Eq.symm, Eq.symm⟩ (hiff.trans ⟨?_, ?_⟩)
  · rintro ⟨W, hWA, hWB_neg⟩
    refine ⟨W, hWA, ?_⟩
    have hrev := isSortedEigenDecomp_neg_rev hWB_neg
    simpa only [neg_neg, Fin.rev_rev] using hrev
  · rintro ⟨W, hWA, hWB⟩
    refine ⟨W, hWA, ?_⟩
    have hrev := isSortedEigenDecomp_neg_rev hWB
    have hWrev : (W.submatrix id Fin.rev).submatrix id Fin.rev = W := by
      ext i j
      simp [Fin.rev_rev]
    rwa [hWrev] at hrev

end SymmetricVonNeumann

end Papers.arxiv_2505_00940
