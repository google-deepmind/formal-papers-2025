module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "A new perspective on Willems' fundamental lemma: Universality of persistently
   exciting inputs", arXiv:2503.12489 (v2), https://arxiv.org/abs/2503.12489v2, DOI:
   https://doi.org/10.1109/LCSYS.2025.3576276. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12489.CyclicConstruction

/-!
# Backward Matrix Sequence Rollouts and Left-Orthogonal Contraction

This module proves the trajectory rollout formulas and left-orthogonal annihilation identity for
the backward matrix recurrence `E_i = A E_{i+1} + ζ η_iᵀ` used in Lemma `\label{lem:henk}` and
Proposition `\label{prop:m1}` of Shakouri, van Waarde, and Camlibel (`arXiv:2503.12489v2`):

1. **Kernel annihilation**: `kernel_sum_eq_zero` extracts
   `∑_{i=0}^{k-1} η_i ⬝ᵥ u(t + i) = 0` from `ηᵀ H_k(u) = 0`.
2. **Phase-1 state rollout**: `controlTrajectory_phase1` proves
   `x(t) = -∑_{i=0}^{k-2} E_{i+1} *ᵥ u(t + i)` for all `t ≤ T - (k - 1)`.
3. **Phase-2 state rollout**: `controlTrajectory_phase2` proves the
   explicit split into `span {ζ, Aζ, …, A^{t-1}ζ}` and the truncated backward sum for
   `t + s` with `1 ≤ t ≤ n - 1` and `s = T - (k - 1)`.
4. **Left-orthogonal trajectory identity (`\label{eq:final_arg1}`–`\label{eq:final_arg3}`)**:
   `left_orth_trajectory_identity` shows that whenever `ξ ⬝ᵥ (A^r *ᵥ ζ) = 0` for all `r < n - 1`,
   `ξ ⬝ᵥ x(t) + ∑_{r=0}^{L-1} (ξ ᵥ* E_{r+1}) ⬝ᵥ u(t + r) = 0` for every `t ≤ T - L`.

## Main declarations

- `Papers.arxiv_2503_12489.outerVecMat_mulVec`
- `Papers.arxiv_2503_12489.kernel_sum_eq_zero`
- `Papers.arxiv_2503_12489.controlTrajectory_phase1`
- `Papers.arxiv_2503_12489.controlTrajectory_phase2`
- `Papers.arxiv_2503_12489.left_orth_trajectory_identity`

## Source correspondence

- `root.tex`, Section III (`\label{eq:ker2}`, `\label{eq:final_arg1}`–
  `\label{eq:final_arg3}`): `kernel_sum_eq_zero`, `controlTrajectory_phase1`,
  `controlTrajectory_phase2`, `left_orth_trajectory_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_12489

open Matrix PaperLib.Matrix

section TrajectoryRollout

/-- Outer-product action `(outerVecMat ζ w) *ᵥ u = (w ⬝ᵥ u) • ζ`. -/
theorem outerVecMat_mulVec {n m : ℕ} (ζ : Fin n → ℝ) (w : Fin m → ℝ) (u : Fin m → ℝ) :
    outerVecMat ζ w *ᵥ u = (w ⬝ᵥ u) • ζ := by
  ext row
  simp [outerVecMat_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Kernel annihilation equation extracted from `η ᵥ* hankelMatrix k hk u = 0`:
for every `t + k ≤ T`, `∑_{i=0}^{k-1} η_i ⬝ᵥ u(t + i) = 0`. -/
theorem kernel_sum_eq_zero {m T k : ℕ} (hk : k ≤ T) {u : Fin T → Fin m → ℝ}
    {η : Fin k → Fin m → ℝ}
    (hker : (fun q : Fin k × Fin m ↦ η q.1 q.2) ᵥ* hankelMatrix k hk u = 0)
    {t : ℕ} (ht : t + k ≤ T) :
    ∑ i : Fin k, η i ⬝ᵥ u ⟨t + (i : ℕ), by have := i.isLt; omega⟩ = 0 := by
  have hcol := congrFun hker ⟨t, by omega⟩
  simp only [Matrix.vecMul, dotProduct, hankelMatrix_apply, Pi.zero_apply,
    Fintype.sum_prod_type] at hcol
  refine Eq.trans ?_ hcol
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 2
  exact Fin.ext (by dsimp; omega)

/-- Phase-1 state formula: for `k ≥ 1` with `k - 1 ≤ T`, for all
`t ≤ T - (k - 1)`, `x(t) = -∑_{i=0}^{k-2} E_{i+1} *ᵥ u(t + i)`. -/
theorem controlTrajectory_phase1 {n m T k : ℕ} (hk1 : 1 ≤ k) (hkT : k - 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (ζ : Fin n → ℝ) (η : Fin k → Fin m → ℝ)
    (u : Fin T → Fin m → ℝ)
    (hker : ∀ (t : ℕ) (ht : t + k ≤ T),
      ∑ i : Fin k, η i ⬝ᵥ u ⟨t + (i : ℕ), by have := i.isLt; omega⟩ = 0)
    {t : ℕ} (ht : t ≤ T - (k - 1)) :
    let E := backwardMatrixSeq A ζ η
    let u_ext : ℕ → Fin m → ℝ := fun r ↦ if hr : r < T then u ⟨r, hr⟩ else 0
    controlTrajectory A (E 0) (specialInitialState k (fun i ↦ E (i + 1)) u) u_ext t =
      -∑ i ∈ Finset.range (k - 1), E (i + 1) *ᵥ u_ext (t + i) := by
  intro E u_ext
  induction t with
  | zero =>
    simp only [controlTrajectory_zero, specialInitialState_def, E, Nat.zero_add]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hit : i < T := by have := Finset.mem_range.mp hi; omega
    simp [u_ext, hit]
  | succ t ih =>
    have htk : t + k ≤ T := by omega
    rw [controlTrajectory_succ, ih (by omega), mulVec_neg, ← mulVecLin_apply, map_sum]
    have hstep_sum :
        (∑ i ∈ Finset.range (k - 1), A.mulVecLin (E (i + 1) *ᵥ u_ext (t + i))) =
          ∑ i ∈ Finset.range (k - 1),
            (E i *ᵥ u_ext (t + i) -
              (if hi : i < k then η ⟨i, hi⟩ ⬝ᵥ u_ext (t + i) else 0) • ζ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k - 1 := Finset.mem_range.mp hi
      have hik' : i < k := by omega
      have hrec : E i = A * E (i + 1) + outerVecMat ζ (η ⟨i, hik'⟩) :=
        backwardMatrixSeq_step A ζ η hik'
      have hmul : A.mulVecLin (E (i + 1) *ᵥ u_ext (t + i)) =
          (A * E (i + 1)) *ᵥ u_ext (t + i) := by
        rw [mulVecLin_apply, mulVec_mulVec]
      simp only [hik', ↓reduceDIte]
      rw [hmul, hrec, add_mulVec, outerVecMat_mulVec, add_sub_cancel_right]
    rw [hstep_sum, Finset.sum_sub_distrib, neg_sub, sub_add_eq_add_sub, add_comm]
    have hk_eq : k = (k - 1) + 1 := by omega
    have hker_t := hker t htk
    have hker_range :
        (∑ r ∈ Finset.range ((k - 1) + 1),
          if hr : r < k then η ⟨r, hr⟩ ⬝ᵥ u_ext (t + r) else 0) = 0 := by
      rw [← hk_eq, ← Fin.sum_univ_eq_sum_range _ k]
      refine Eq.trans ?_ hker_t
      refine Finset.sum_congr rfl fun (i : Fin k) _ ↦ ?_
      have hit : t + (i : ℕ) < T := by have := i.isLt; omega
      simp [u_ext, i.isLt, hit]
    rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true (by omega))] at hker_range
    have hker_head :
        (∑ x ∈ Finset.range (k - 1),
          (if hx : x < k then η ⟨x, hx⟩ ⬝ᵥ u_ext (t + x) else 0) • ζ) =
          -((η ⟨k - 1, by omega⟩ ⬝ᵥ u_ext (t + (k - 1))) • ζ) := by
      rw [← Finset.sum_smul, show
        (∑ x ∈ Finset.range (k - 1),
          if hx : x < k then η ⟨x, hx⟩ ⬝ᵥ u_ext (t + x) else 0) =
          -(η ⟨k - 1, by omega⟩ ⬝ᵥ u_ext (t + (k - 1))) by linarith, neg_smul]
    rw [hker_head]
    have hEk1 : E (k - 1) = outerVecMat ζ (η ⟨k - 1, by omega⟩) := by
      have hs := backwardMatrixSeq_step A ζ η (show k - 1 < k by omega)
      have hEk0 : E (k - 1 + 1) = 0 := backwardMatrixSeq_eq_zero_of_ge A ζ η (by omega)
      change E (k - 1) = A * E (k - 1 + 1) + outerVecMat ζ (η ⟨k - 1, by omega⟩) at hs
      rw [hEk0, Matrix.mul_zero, zero_add] at hs
      exact hs
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, neg_zero,
        Nat.add_zero]
      rw [← outerVecMat_mulVec, ← hEk1, Nat.sub_self, add_neg_cancel]
    · obtain ⟨d, hd⟩ : ∃ d, k - 1 = d + 1 := ⟨k - 2, by omega⟩
      rw [show Finset.range (k - 1) = Finset.range (d + 1) by rw [hd],
        Finset.sum_range_succ', Nat.add_zero]
      have hlast :
          ((η ⟨k - 1, by omega⟩ ⬝ᵥ u_ext (t + (k - 1))) • ζ) =
            E (d + 1) *ᵥ u_ext (t + 1 + d) := by
        rw [← outerVecMat_mulVec, ← hEk1]
        congr 2
        omega
      have hmid :
          (∑ x ∈ Finset.range d, E (x + 1) *ᵥ u_ext (t + (x + 1))) =
            ∑ x ∈ Finset.range d, E (x + 1) *ᵥ u_ext (t + 1 + x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 2
        omega
      rw [hlast, hmid, Finset.sum_range_succ]
      abel

/-- Phase-2 state formula: with `s = T - (k - 1)`, for all `t` with
`1 ≤ t` and `t ≤ n - 1` (where `k = n + L`),
`x(t + s) = ∑_{j=0}^{t-1} ∑_{i=j}^{k-2} (η_{i-j} ⬝ᵥ u(i + s)) • (A^{t-1-j} *ᵥ ζ)
             - ∑_{i=t}^{k-2} E_{i-t+1} *ᵥ u(i + s)`. -/
theorem controlTrajectory_phase2 {n m T L : ℕ} (hn1 : 1 ≤ n)
    (hkT : n + L - 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (ζ : Fin n → ℝ) (η : Fin (n + L) → Fin m → ℝ)
    (u : Fin T → Fin m → ℝ)
    (hker : ∀ (t : ℕ) (ht : t + (n + L) ≤ T),
      ∑ i : Fin (n + L), η i ⬝ᵥ u ⟨t + (i : ℕ), by have := i.isLt; omega⟩ = 0)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n - 1) :
    let k := n + L
    let s := T - (k - 1)
    let E := backwardMatrixSeq A ζ η
    let u_ext : ℕ → Fin m → ℝ := fun r ↦ if hr : r < T then u ⟨r, hr⟩ else 0
    controlTrajectory A (E 0) (specialInitialState k (fun i ↦ E (i + 1)) u) u_ext (t + s) =
      (∑ j ∈ Finset.range t,
        ∑ i ∈ Finset.Ico j (k - 1),
          (if hij : i - j < n + L then η ⟨i - j, hij⟩ ⬝ᵥ u_ext (i + s) else 0) •
          ((A ^ (t - 1 - j)) *ᵥ ζ)) -
      ∑ i ∈ Finset.Ico t (k - 1),
        E (i - t + 1) *ᵥ u_ext (i + s) := by
  intro k s E u_ext
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have h1s : 1 + s = s + 1 := by omega
    rw [h1s, controlTrajectory_succ,
      controlTrajectory_phase1 (by omega) hkT A ζ η u hker (le_refl s),
      mulVec_neg, ← mulVecLin_apply, map_sum]
    have hstep_sum :
        (∑ i ∈ Finset.range (k - 1), A.mulVecLin (E (i + 1) *ᵥ u_ext (s + i))) =
          ∑ i ∈ Finset.range (k - 1),
            (E i *ᵥ u_ext (s + i) -
              (if hi : i < n + L then η ⟨i, hi⟩ ⬝ᵥ u_ext (s + i) else 0) • ζ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k - 1 := Finset.mem_range.mp hi
      have hik' : i < n + L := by omega
      have hrec : E i = A * E (i + 1) + outerVecMat ζ (η ⟨i, hik'⟩) :=
        backwardMatrixSeq_step A ζ η hik'
      have hmul : A.mulVecLin (E (i + 1) *ᵥ u_ext (s + i)) =
          (A * E (i + 1)) *ᵥ u_ext (s + i) := by
        rw [mulVecLin_apply, mulVec_mulVec]
      simp only [hik', ↓reduceDIte]
      rw [hmul, hrec, add_mulVec, outerVecMat_mulVec, add_sub_cancel_right]
    rw [hstep_sum, Finset.sum_sub_distrib, neg_sub]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mulVec,
      Nat.Ico_zero_eq_range]
    have htk : 1 ≤ k - 1 := by omega
    have hins : Finset.range (k - 1) = insert 0 (Finset.Ico 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsplit_E :
        (∑ i ∈ Finset.range (k - 1), E i *ᵥ u_ext (s + i)) =
          E 0 *ᵥ u_ext s +
            ∑ i ∈ Finset.Ico 1 (k - 1), E (i - 1 + 1) *ᵥ u_ext (i + s) := by
      conv_lhs => rw [hins]
      rw [Finset.sum_insert (by simp), Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      congr 2 <;> omega
    rw [hsplit_E]
    have hsum_u :
        (∑ i ∈ Finset.range (k - 1),
          (if hi : i < n + L then η ⟨i, hi⟩ ⬝ᵥ u_ext (s + i) else 0) • ζ) =
        ∑ i ∈ Finset.range (k - 1),
          (if hij : i - 0 < n + L then η ⟨i - 0, hij⟩ ⬝ᵥ u_ext (i + s) else 0) • ζ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Nat.sub_zero, add_comm s i]
    rw [hsum_u]
    abel
  | succ d ih =>
    let t' := 1 + d
    have ht'1 : 1 ≤ t' := by omega
    have ht'n : t' ≤ n - 1 := by omega
    have hsucc : 1 + (d + 1) + s = (t' + s) + 1 := by omega
    rw [hsucc, controlTrajectory_succ, ih ht'1 ht'n,
      mulVec_sub, ← mulVecLin_apply, map_sum, ← mulVecLin_apply, map_sum]
    have hfirst :
        (∑ j ∈ Finset.range t',
          A.mulVecLin (∑ i ∈ Finset.Ico j (k - 1),
            (if hij : i - j < n + L then η ⟨i - j, hij⟩ ⬝ᵥ u_ext (i + s) else 0) •
            ((A ^ (t' - 1 - j)) *ᵥ ζ))) =
        ∑ j ∈ Finset.range t',
          ∑ i ∈ Finset.Ico j (k - 1),
            (if hij : i - j < n + L then η ⟨i - j, hij⟩ ⬝ᵥ u_ext (i + s) else 0) •
            ((A ^ (1 + (d + 1) - 1 - j)) *ᵥ ζ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j < t' := Finset.mem_range.mp hj
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, mulVecLin_apply, mulVec_mulVec, ← pow_succ',
        show 1 + (d + 1) - 1 - j = t' - 1 - j + 1 by omega]
    have hsecond :
        (∑ i ∈ Finset.Ico t' (k - 1),
          A.mulVecLin (E (i - t' + 1) *ᵥ u_ext (i + s))) =
        ∑ i ∈ Finset.Ico t' (k - 1),
          (E (i - t') *ᵥ u_ext (i + s) -
            (if hij : i - t' < n + L then η ⟨i - t', hij⟩ ⬝ᵥ u_ext (i + s) else 0) • ζ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit1 : t' ≤ i := (Finset.mem_Ico.mp hi).1
      have hit2 : i < k - 1 := (Finset.mem_Ico.mp hi).2
      have hit' : i - t' < n + L := by omega
      have hrec : E (i - t') = A * E (i - t' + 1) + outerVecMat ζ (η ⟨i - t', hit'⟩) :=
        backwardMatrixSeq_step A ζ η hit'
      have hmul : A.mulVecLin (E (i - t' + 1) *ᵥ u_ext (i + s)) =
          (A * E (i - t' + 1)) *ᵥ u_ext (i + s) := by
        rw [mulVecLin_apply, mulVec_mulVec]
      simp only [hit', ↓reduceDIte]
      rw [hmul, hrec, add_mulVec, outerVecMat_mulVec, add_sub_cancel_right]
    rw [hfirst, hsecond, Finset.sum_sub_distrib]
    have ht'_lt : t' < k - 1 := by omega
    have hins : Finset.Ico t' (k - 1) = insert t' (Finset.Ico (1 + (d + 1)) (k - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hsplit_E2 :
        (∑ i ∈ Finset.Ico t' (k - 1), E (i - t') *ᵥ u_ext (i + s)) =
          E 0 *ᵥ u_ext (t' + s) +
            ∑ i ∈ Finset.Ico (1 + (d + 1)) (k - 1),
              E (i - (1 + (d + 1)) + 1) *ᵥ u_ext (i + s) := by
      conv_lhs => rw [hins]
      rw [Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 + (d + 1) ≤ i := (Finset.mem_Ico.mp hi).1
      congr 2
      omega
    rw [hsplit_E2]
    have hrange_succ :
        (∑ j ∈ Finset.range (1 + (d + 1)),
          ∑ i ∈ Finset.Ico j (k - 1),
            (if hij : i - j < n + L then η ⟨i - j, hij⟩ ⬝ᵥ u_ext (i + s) else 0) •
            ((A ^ (1 + (d + 1) - 1 - j)) *ᵥ ζ)) =
        (∑ j ∈ Finset.range t',
          ∑ i ∈ Finset.Ico j (k - 1),
            (if hij : i - j < n + L then η ⟨i - j, hij⟩ ⬝ᵥ u_ext (i + s) else 0) •
            ((A ^ (1 + (d + 1) - 1 - j)) *ᵥ ζ)) +
        ∑ i ∈ Finset.Ico t' (k - 1),
          (if hij : i - t' < n + L then η ⟨i - t', hij⟩ ⬝ᵥ u_ext (i + s) else 0) • ζ := by
      rw [show 1 + (d + 1) = t' + 1 by omega, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hrange_succ]
    abel

/-- Left-contraction identity (`\label{eq:final_arg1}`–`\label{eq:final_arg3}`): if
`ξ ⬝ᵥ ((A ^ r) *ᵥ ζ) = 0` for all `r < n - 1`, then for every `t ≤ T - L`,
`ξ ⬝ᵥ x(t) + ∑_{r ∈ range L} (ξ ᵥ* E (r + 1)) ⬝ᵥ u(t + r) = 0`. -/
theorem left_orth_trajectory_identity {n m T L : ℕ} (hn1 : 1 ≤ n)
    (hkT : n + L - 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (ζ : Fin n → ℝ) (ξ : Fin n → ℝ)
    (hξ : ∀ r : ℕ, r + 1 < n → ξ ⬝ᵥ ((A ^ r) *ᵥ ζ) = 0)
    (η : Fin (n + L) → Fin m → ℝ) (u : Fin T → Fin m → ℝ)
    (hker : ∀ (t : ℕ) (ht : t + (n + L) ≤ T),
      ∑ i : Fin (n + L), η i ⬝ᵥ u ⟨t + (i : ℕ), by have := i.isLt; omega⟩ = 0)
    {t : ℕ} (ht : t ≤ T - L) :
    let k := n + L
    let E := backwardMatrixSeq A ζ η
    let u_ext : ℕ → Fin m → ℝ := fun r ↦ if hr : r < T then u ⟨r, hr⟩ else 0
    ξ ⬝ᵥ controlTrajectory A (E 0) (specialInitialState k (fun i ↦ E (i + 1)) u) u_ext t +
      ∑ r ∈ Finset.range L, (ξ ᵥ* E (r + 1)) ⬝ᵥ u_ext (t + r) = 0 := by
  intro k E u_ext
  have hξE : ∀ i : ℕ, L ≤ i → ξ ᵥ* E (i + 1) = 0 := by
    intro i hi
    ext col
    dsimp [E]
    rw [backwardMatrixSeq_eq_sum (i := i + 1) A ζ η]
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : i + 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr2 : r < n + L := (Finset.mem_Ico.mp hr).2
    simp only [dite_eq_left_of_eq_true (eq_true hr2)]
    have hpow_orth : ξ ⬝ᵥ ((A ^ (r - (i + 1))) *ᵥ ζ) = 0 := hξ (r - (i + 1)) (by omega)
    have hterm :
        (∑ row : Fin n, ξ row * (A ^ (r - (i + 1)) * outerVecMat ζ (η ⟨r, hr2⟩)) row col) =
          (ξ ⬝ᵥ ((A ^ (r - (i + 1))) *ᵥ ζ)) * η ⟨r, hr2⟩ col := by
      simp only [dotProduct, Matrix.mul_apply, outerVecMat_apply, Matrix.mulVec, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun row _ ↦ Finset.sum_congr rfl fun mid _ ↦ ?_
      ring
    rw [hterm, hpow_orth, zero_mul]
  let s := T - (k - 1)
  by_cases hts : t ≤ s
  · rw [controlTrajectory_phase1 (by omega) hkT A ζ η u hker hts, dotProduct_neg, dotProduct_sum]
    have hL_le : L ≤ k - 1 := by omega
    have hsplit :
        (∑ i ∈ Finset.range (k - 1), ξ ⬝ᵥ (E (i + 1) *ᵥ u_ext (t + i))) =
          ∑ i ∈ Finset.range L, ξ ⬝ᵥ (E (i + 1) *ᵥ u_ext (t + i)) := by
      rw [← Finset.sum_subset (Finset.range_mono hL_le)]
      intro i hi hnot
      have hLi : L ≤ i := by
        simp only [Finset.mem_range] at hnot
        omega
      rw [dotProduct_mulVec, hξE i hLi, zero_dotProduct]
    rw [hsplit]
    have hmatch :
        (∑ i ∈ Finset.range L, ξ ⬝ᵥ (E (i + 1) *ᵥ u_ext (t + i))) =
          ∑ r ∈ Finset.range L, (ξ ᵥ* E (r + 1)) ⬝ᵥ u_ext (t + r) :=
      Finset.sum_congr rfl fun r _ ↦ dotProduct_mulVec _ _ _
    rw [hmatch, neg_add_cancel]
  · have ht_gt : s < t := Nat.lt_of_not_le hts
    let τ := t - s
    have hτ1 : 1 ≤ τ := by omega
    have hτn : τ ≤ n - 1 := by omega
    have ht_eq : t = τ + s := by omega
    conv_lhs =>
      arg 1
      arg 2
      rw [ht_eq]
    rw [controlTrajectory_phase2 hn1 hkT A ζ η u hker hτ1 hτn,
      dotProduct_sub, dotProduct_sum, dotProduct_sum]
    have hdouble_zero :
        (∑ j ∈ Finset.range τ,
          ξ ⬝ᵥ ∑ i ∈ Finset.Ico j (k - 1),
            (if hij : i - j < n + L then η ⟨i - j, hij⟩ ⬝ᵥ u_ext (i + s) else 0) •
            ((A ^ (τ - 1 - j)) *ᵥ ζ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjτ : j < τ := Finset.mem_range.mp hj
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, hξ (τ - 1 - j) (by omega), mul_zero]
    rw [hdouble_zero, zero_sub]
    have htail :
        (∑ i ∈ Finset.Ico τ (k - 1),
          ξ ⬝ᵥ (E (i - τ + 1) *ᵥ u_ext (i + s))) =
        ∑ r ∈ Finset.range L, (ξ ᵥ* E (r + 1)) ⬝ᵥ u_ext (t + r) := by
      have hbij :
          (∑ i ∈ Finset.Ico τ (k - 1),
            ξ ⬝ᵥ (E (i - τ + 1) *ᵥ u_ext (i + s))) =
          ∑ r ∈ Finset.range (k - 1 - τ),
            ξ ⬝ᵥ (E (r + 1) *ᵥ u_ext (t + r)) := by
        refine Finset.sum_bij (fun i _ ↦ i - τ)
          (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have := (Finset.mem_Ico.mp hi₁).1
            have := (Finset.mem_Ico.mp hi₂).1
            omega)
          (fun r hr ↦ ⟨r + τ, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
          (fun i hi ↦ ?_)
        have hi1 : τ ≤ i := (Finset.mem_Ico.mp hi).1
        congr 2
        rw [ht_eq, ← Nat.add_sub_assoc hi1]
        congr 1
        omega
      rw [hbij]
      have hL_le2 : L ≤ k - 1 - τ := by omega
      rw [← Finset.sum_subset (Finset.range_mono hL_le2)]
      · exact Finset.sum_congr rfl fun r _ ↦ dotProduct_mulVec _ _ _
      · intro r hr hnot
        have hLr : L ≤ r := by
          simp only [Finset.mem_range] at hnot
          omega
        rw [dotProduct_mulVec, hξE r hLr, zero_dotProduct]
    rw [htail, neg_add_cancel]

end TrajectoryRollout

end Papers.arxiv_2503_12489
