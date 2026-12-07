module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_11797.HomogeneousDividedDiff
public import Papers.arxiv_2509_11797.PartitionDeterminants

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Homogeneous Wronskian, Sparse Elimination, and Hankel Determinant Forms

This module formalizes the intermediate homogeneous-limit determinant identities in Section 2.1
of Cornillault–Belliard (`arXiv:2509.11797v3`, lines 483–540) in Lean under standard Lean axioms:

1. **Equation `(490)` (`homogWronskianMat`, `homogWronskianDet`)**: limit of
   `mixedIzerginFactor` along the full punctured distinct-nodes filter
   (`tendsto_mixedIzerginFactor_homogWronskian`) and identification for rank-one boundary twists
   (`partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet`).
2. **Equations `(507)` and `(518)` (`homogWronskianSparseMatLe`, `homogWronskianSparseMatGe`)**:
   anti-triangular zero elimination from the polynomial degree of `ψ_k`.
3. **Equations `(532)` and `(537)`**: recursive Laplace
   reduction to the `min n m × min n m` Hankel determinant `tauHankel`
   (`homogWronskianDet_eq_tauHankel_le`, `homogWronskianDet_eq_tauHankel_ge`,
   `partitionFn_homog_eq_tauHankel_le`, `partitionFn_homog_eq_tauHankel_ge`).

## Source correspondence

- Section 2.1 (`arXiv:2509.11797v3`, lines 483–540):
  - Eq `(490)`: `homogWronskianMatLe`, `homogWronskianMatGe`, `homogWronskianMat`,
    `homogWronskianDet`, `tendsto_mixedIzerginFactor_homogWronskian`,
    `partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet`.
  - Eqs `(507)`, `(518)`: `homogWronskianSparseMatLe`, `homogWronskianMatLe_eq_sparse`,
    `homogWronskianSparseMatGe`, `homogWronskianMatGe_eq_sparse`.
  - Eqs `(532)`, `(537)`:
    `homogWronskianDet_eq_tauHankel_le`, `homogWronskianDet_eq_tauHankel_ge`,
    `partitionFn_homog_eq_tauHankel_le`, `partitionFn_homog_eq_tauHankel_ge`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2509_11797

private lemma tendsto_finset_prod_homog' {α ι R : Type*} [TopologicalSpace R] [CommMonoid R]
    [ContinuousMul R] {l : Filter α} (s : Finset ι) (f : ι → α → R) (g : ι → R)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun y ↦ ∏ i ∈ s, f i y) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Homogeneous `m × m` Wronskian matrix (`n ≤ m`) in Eq `(490)`: top `n` rows contain
`φ_β^{(i + j)}(u - v)`, and bottom `m - n` rows contain `ψ_{m - 1 - i}^{(j)}(-v)`. -/
noncomputable def homogWronskianMatLe (c β : ℂ) {n m : ℕ} (_hnm : n ≤ m) (u v : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i.1 < n then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
    else iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v)

/-- Unapplied unfolding identity for `homogWronskianMatLe`. -/
theorem homogWronskianMatLe_def (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) :
    homogWronskianMatLe c β hnm u v = Matrix.of fun i j ↦
      if i.1 < n then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v) := by rfl

/-- Entrywise evaluation of `homogWronskianMatLe`. -/
@[simp, grind =]
theorem homogWronskianMatLe_apply (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) (i j : Fin m) :
    homogWronskianMatLe c β hnm u v i j =
      if i.1 < n then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v) := by rfl

/-- Homogeneous `n × n` Wronskian matrix (`m ≤ n`) in Eq `(490)`: left `m` columns contain
`φ_β^{(i + j)}(u - v)`, and right `n - m` columns contain `ψ_{n - 1 - j}^{(i)}(u)`. -/
noncomputable def homogWronskianMatGe (c β : ℂ) {n m : ℕ} (_hmn : m ≤ n) (u v : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if j.1 < m then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
    else iteratedDeriv i.1 (psiPoly c (n - 1 - j.1)) u

/-- Unapplied unfolding identity for `homogWronskianMatGe`. -/
theorem homogWronskianMatGe_def (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ) :
    homogWronskianMatGe c β hmn u v = Matrix.of fun i j ↦
      if j.1 < m then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else iteratedDeriv i.1 (psiPoly c (n - 1 - j.1)) u := by rfl

/-- Entrywise evaluation of `homogWronskianMatGe`. -/
@[simp, grind =]
theorem homogWronskianMatGe_apply (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ) (i j : Fin n) :
    homogWronskianMatGe c β hmn u v i j =
      if j.1 < m then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else iteratedDeriv i.1 (psiPoly c (n - 1 - j.1)) u := by rfl

/-- Unified `max n m × max n m` homogeneous Wronskian matrix for Eq `(490)`. -/
noncomputable def homogWronskianMat (c β : ℂ) (n m : ℕ) (u v : ℂ) :
    Matrix (Fin (max n m)) (Fin (max n m)) ℂ :=
  if hnm : n ≤ m then
    (homogWronskianMatLe c β hnm u v).submatrix
      (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
  else
    (homogWronskianMatGe c β (Nat.le_of_not_ge hnm) u v).submatrix
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
      (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))

/-- Unapplied unfolding identity for `homogWronskianMat`. -/
theorem homogWronskianMat_def (c β : ℂ) (n m : ℕ) (u v : ℂ) :
    homogWronskianMat c β n m u v =
      if hnm : n ≤ m then
        (homogWronskianMatLe c β hnm u v).submatrix
          (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm))
      else
        (homogWronskianMatGe c β (Nat.le_of_not_ge hnm) u v).submatrix
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)))
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm))) := by rfl

/-- Entrywise evaluation of `homogWronskianMat`. -/
@[simp, grind =]
theorem homogWronskianMat_apply (c β : ℂ) (n m : ℕ) (u v : ℂ) (i j : Fin (max n m)) :
    homogWronskianMat c β n m u v i j =
      if hnm : n ≤ m then
        homogWronskianMatLe c β hnm u v
          (Fin.cast (Nat.max_eq_right hnm) i) (Fin.cast (Nat.max_eq_right hnm) j)
      else
        homogWronskianMatGe c β (Nat.le_of_not_ge hnm) u v
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) i)
          (Fin.cast (Nat.max_eq_left (Nat.le_of_not_ge hnm)) j) := by
  rw [homogWronskianMat_def]
  split_ifs <;> rfl

/-- On a square `n × n` lattice, `homogWronskianMatLe` and `homogWronskianMatGe` coincide. -/
theorem homogWronskianMatLe_self_eq_ge (c β : ℂ) (n : ℕ) (u v : ℂ) :
    homogWronskianMatLe c β (le_refl n) u v = homogWronskianMatGe c β (le_refl n) u v := by
  ext i j; simp [i.isLt, j.isLt]

/-- Reduction of `homogWronskianMat` to `homogWronskianMatLe` when `n ≤ m`. -/
theorem homogWronskianMat_of_le (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) :
    homogWronskianMat c β n m u v =
      (homogWronskianMatLe c β hnm u v).submatrix
        (Fin.cast (Nat.max_eq_right hnm)) (Fin.cast (Nat.max_eq_right hnm)) := by
  simp [homogWronskianMat_def, hnm]

/-- Reduction of `homogWronskianMat` to `homogWronskianMatGe` when `m ≤ n`. -/
theorem homogWronskianMat_of_ge (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ) :
    homogWronskianMat c β n m u v =
      (homogWronskianMatGe c β hmn u v).submatrix
        (Fin.cast (Nat.max_eq_left hmn)) (Fin.cast (Nat.max_eq_left hmn)) := by
  rw [homogWronskianMat_def]
  split_ifs with hnm
  · cases Nat.le_antisymm hnm hmn
    congr 1
    exact homogWronskianMatLe_self_eq_ge c β n u v
  · rfl

/-- Transpose duality `(homogWronskianMatLe c β hnm u v)ᵀ = homogWronskianMatGe c β hnm (-v) (-u)`.
-/
theorem homogWronskianMatLe_transpose (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) :
    (homogWronskianMatLe c β hnm u v)ᵀ = homogWronskianMatGe c β hnm (-v) (-u) := by
  ext i j
  simp only [Matrix.transpose_apply, homogWronskianMatLe_apply, homogWronskianMatGe_apply]
  split_ifs with hj
  · rw [add_comm j.1 i.1, show (-v) - (-u) = u - v by ring]
  · rfl

/-- Homogeneous Wronskian determinant factor in Eq `(490)`:
`c ^ ((n*(n-1) + m*(m-1))/2) / (φ_1(u - v)^(n*m) * ∏ k < n, k! * ∏ l < m, l!) * det`. -/
noncomputable def homogWronskianDet (c β : ℂ) (n m : ℕ) (u v : ℂ) : ℂ :=
  c ^ ((n * (n - 1) + m * (m - 1)) / 2) /
      (phiOne c (u - v) ^ (n * m) * (∏ k : Fin n, (k.1.factorial : ℂ)) *
        (∏ l : Fin m, (l.1.factorial : ℂ))) *
    (homogWronskianMat c β n m u v).det

/-- Unapplied unfolding identity for `homogWronskianDet`. -/
theorem homogWronskianDet_def (c β : ℂ) (n m : ℕ) (u : ℂ) :
    homogWronskianDet c β n m u = fun v ↦
      c ^ ((n * (n - 1) + m * (m - 1)) / 2) /
          (phiOne c (u - v) ^ (n * m) * (∏ k : Fin n, (k.1.factorial : ℂ)) *
            (∏ l : Fin m, (l.1.factorial : ℂ))) *
        (homogWronskianMat c β n m u v).det := by rfl

/-- Pointwise evaluation of `homogWronskianDet`. -/
@[simp, grind =]
theorem homogWronskianDet_apply (c β : ℂ) (n m : ℕ) (u v : ℂ) :
    homogWronskianDet c β n m u v =
      c ^ ((n * (n - 1) + m * (m - 1)) / 2) /
          (phiOne c (u - v) ^ (n * m) * (∏ k : Fin n, (k.1.factorial : ℂ)) *
            (∏ l : Fin m, (l.1.factorial : ℂ))) *
        (homogWronskianMat c β n m u v).det := by rfl

/-- Specialization of `homogWronskianDet` to `homogWronskianMatLe` when `n ≤ m`. -/
theorem homogWronskianDet_eq_le (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) :
    homogWronskianDet c β n m u v =
      c ^ ((n * (n - 1) + m * (m - 1)) / 2) /
          (phiOne c (u - v) ^ (n * m) * (∏ k : Fin n, (k.1.factorial : ℂ)) *
            (∏ l : Fin m, (l.1.factorial : ℂ))) *
        (homogWronskianMatLe c β hnm u v).det := by
  rw [homogWronskianDet_apply, homogWronskianMat_of_le c β hnm]
  let e := finCongr (Nat.max_eq_right hnm)
  change _ * ((homogWronskianMatLe c β hnm u v).submatrix e e).det = _
  rw [Matrix.det_submatrix_equiv_self]

/-- Specialization of `homogWronskianDet` to `homogWronskianMatGe` when `m ≤ n`. -/
theorem homogWronskianDet_eq_ge (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ) :
    homogWronskianDet c β n m u v =
      c ^ ((n * (n - 1) + m * (m - 1)) / 2) /
          (phiOne c (u - v) ^ (n * m) * (∏ k : Fin n, (k.1.factorial : ℂ)) *
            (∏ l : Fin m, (l.1.factorial : ℂ))) *
        (homogWronskianMatGe c β hmn u v).det := by
  rw [homogWronskianDet_apply, homogWronskianMat_of_ge c β hmn]
  let e := finCongr (Nat.max_eq_left hmn)
  change _ * ((homogWronskianMatGe c β hmn u v).submatrix e e).det = _
  rw [Matrix.det_submatrix_equiv_self]

/-- Swap symmetry `homogWronskianDet c β m n (-v) (-u) = homogWronskianDet c β n m u v`. -/
theorem homogWronskianDet_neg_swap (c β : ℂ) (n m : ℕ) (u v : ℂ) :
    homogWronskianDet c β m n (-v) (-u) = homogWronskianDet c β n m u v := by
  by_cases hnm : n ≤ m
  · rw [homogWronskianDet_eq_ge c β hnm (-v) (-u), homogWronskianDet_eq_le c β hnm u v,
      ← homogWronskianMatLe_transpose c β hnm u v, Matrix.det_transpose,
      show (-v) - (-u) = u - v by ring, add_comm (m * (m - 1)), mul_comm m n]
    ring
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    rw [homogWronskianDet_eq_le c β hmn (-v) (-u), homogWronskianDet_eq_ge c β hmn u v,
      ← Matrix.det_transpose, homogWronskianMatLe_transpose, neg_neg, neg_neg,
      show (-v) - (-u) = u - v by ring, add_comm (m * (m - 1)), mul_comm m n]
    ring

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases n with _ | n
  · simp
  · rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * n, by simp only [Nat.add_sub_cancel]; rw [hk]; ring⟩
    · exact ⟨(n + 1) * k, by simp only [Nat.add_sub_cancel]; rw [show n = 2 * k by omega]; ring⟩

private lemma card_prod_Ioi_eq_div_two (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have hset : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
        ext x; refine Fin.cases ?_ (fun r ↦ ?_) x <;> simp [Fin.succEmb]
      rw [hset, Finset.card_map, Finset.card_fin]
    have hsucc : ∀ i : Fin n, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      intro i
      have hset : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
        ext x; refine Fin.cases ?_ (fun r ↦ ?_) x <;>
          simp [Fin.succEmb, Fin.succ_lt_succ_iff]
      rw [hset, Finset.card_map]
    simp_rw [hsucc, h0, ih]
    have heven := two_dvd_mul_pred n
    have h2 : 2 * (n + n * (n - 1) / 2) = (n + 1) * n := by
      rw [mul_add, Nat.mul_div_cancel' heven]
      rcases n with _ | n' <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
    rw [Nat.add_sub_cancel, ← h2, Nat.mul_div_cancel_left _ two_pos]

private lemma vdmDelta_eq_det_vandermonde_div (c : ℂ) {n : ℕ} (u : Fin n → ℂ) :
    vdmDelta c u = (Matrix.vandermonde u).det / c ^ (n * (n - 1) / 2) := by
  rw [vdmDelta_eq_prod_sub_div, Matrix.det_vandermonde]
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i) / c) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i)) /
        c ^ ∑ i : Fin n, (Finset.Ioi i).card := by
    simp_rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, card_prod_Ioi_eq_div_two]

private lemma vdmDeltaPrime_eq_det_vandermonde_neg_div (c : ℂ) {m : ℕ} (v : Fin m → ℂ) :
    vdmDeltaPrime c v = (Matrix.vandermonde (-v)).det / c ^ (m * (m - 1) / 2) := by
  rw [vdmDeltaPrime_eq_vdmDelta_neg, vdmDelta_eq_det_vandermonde_div]

private lemma div_two_add_div_two_of_even {a b : ℕ} (ha : 2 ∣ a) (hb : 2 ∣ b) :
    a / 2 + b / 2 = (a + b) / 2 := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩; omega

private lemma det_lower_dividedDiff_mat {n : ℕ} {x : Fin n → ℂ} :
    (Matrix.of fun i p : Fin n ↦
        if p ≤ i then (∏ l ∈ (Finset.Iic i).erase p, (x p - x l))⁻¹ else 0).det =
      ((Matrix.vandermonde x).det)⁻¹ := by
  let T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i p ↦
    if p ≤ i then (∏ l ∈ (Finset.Iic i).erase p, (x p - x l))⁻¹ else 0
  have hT_tri : T.BlockTriangular OrderDual.toDual := fun i j hij ↦ by
    have hnot : ¬ j ≤ i := not_le.mpr hij
    simp [T, hnot]
  rw [Matrix.det_of_isLowerTriangular T hT_tri]
  have hdiag : ∀ i : Fin n, T i i = (∏ l ∈ Finset.Iio i, (x i - x l))⁻¹ := fun i ↦ by
    have her : (Finset.Iic i).erase i = Finset.Iio i := by
      ext l; simp [lt_iff_le_and_ne]
    simp [T, her]
  simp_rw [hdiag, Finset.prod_inv_distrib]
  congr 1
  rw [Matrix.det_vandermonde, Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
      at hp ⊢
    exact hp
  · rintro ⟨i₁, l₁⟩ _ ⟨i₂, l₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · intro q hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
      at hq ⊢
    exact hq
  · intro _ _; rfl

private lemma tendsto_mixedIzerginFactor_homogWronskian_le {c : ℂ} (β : ℂ) {n m : ℕ}
    (hnm : n ≤ m) {u v : ℂ} (hc : c ≠ 0) (huv : u ≠ v) (huvc : u - v + c ≠ 0) :
    Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ mixedIzerginFactor c β p.1 p.2)
      (nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
        {p : (Fin n → ℂ) × (Fin m → ℂ) |
          Function.Injective p.1 ∧ Function.Injective p.2})
      (𝓝 (homogWronskianDet c β n m u v)) := by
  let L := nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
    {p : (Fin n → ℂ) × (Fin m → ℂ) | Function.Injective p.1 ∧ Function.Injective p.2}
  have hpi1 : ∀ a : Fin n, Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.1 a) L (𝓝 u) :=
    fun a ↦ ((continuous_apply a).comp continuous_fst).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hpi2 : ∀ b : Fin m, Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.2 b) L (𝓝 v) :=
    fun b ↦ ((continuous_apply b).comp continuous_snd).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hphi1_ne : phiOne c (u - v) ≠ 0 := by
    rw [phiOne_eq_sq_div huv0 huvc]
    exact div_ne_zero (pow_ne_zero 2 hc) (mul_ne_zero huv0 huvc)
  have hpref_lim : Filter.Tendsto
      (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        prodPair (ratH c) p.1 p.2 / prodPair (ratG c) p.1 p.2)
      L (𝓝 (1 / phiOne c (u - v) ^ (n * m))) := by
    have hpt : ∀ a : Fin n, ∀ b : Fin m,
        Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
          ratH c (p.1 a) (p.2 b) / ratG c (p.1 a) (p.2 b)) L (𝓝 (1 / phiOne c (u - v))) := by
      intro a b
      have heq : (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
          ratH c (p.1 a) (p.2 b) / ratG c (p.1 a) (p.2 b)) =
          fun p ↦ (p.1 a - p.2 b) * (p.1 a - p.2 b + c) / c ^ 2 := by
        ext p; rw [ratH_def, ratG_def]; field_simp [hc]
      rw [heq]
      have ht := (((hpi1 a).sub (hpi2 b)).mul
        (((hpi1 a).sub (hpi2 b)).add (tendsto_const_nhds (x := c)))).div_const (c ^ 2)
      refine ht.trans_eq ?_
      rw [phiOne_eq_sq_div huv0 huvc]
      field_simp [hc, huv0, huvc]
    have hprod : Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        ∏ a : Fin n, ∏ b : Fin m, ratH c (p.1 a) (p.2 b) / ratG c (p.1 a) (p.2 b)) L
        (𝓝 (∏ _ : Fin n, ∏ _ : Fin m, (1 / phiOne c (u - v)))) :=
      tendsto_finset_prod_homog' Finset.univ _ _ fun a _ ↦
        tendsto_finset_prod_homog' Finset.univ _ _ fun b _ ↦ hpt a b
    refine hprod.congr' (Filter.Eventually.of_forall fun p ↦ ?_) |>.trans_eq ?_
    · simp only [prodPair_apply, Finset.prod_div_distrib]
    · simp [Finset.prod_const, ← pow_mul, mul_comm m n]
  let D_mat : ((Fin n → ℂ) × (Fin m → ℂ)) → Matrix (Fin m) (Fin m) ℂ := fun p ↦
    Matrix.of fun i j ↦
      if h : i.1 < n then
        Finset.dividedDiffEval (Finset.Iic ⟨i.1, h⟩) p.1
          (fun s ↦ Finset.dividedDiffEval (Finset.Iic j) (-p.2) (fun z ↦ phiBeta c β (s + z)))
      else
        Finset.dividedDiffEval (Finset.Iic j) (-p.2) (psiPoly c (m - 1 - i.1))
  let D_lim : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦
    if i.1 < n then
      iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v) / ((i.1.factorial : ℂ) * (j.1.factorial : ℂ))
    else
      iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v) / (j.1.factorial : ℂ)
  have hD_ten : Filter.Tendsto (fun p ↦ (D_mat p).det) L (𝓝 D_lim.det) := by
    refine (continuous_id.matrix_det : Continuous Matrix.det).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    by_cases hi : i.1 < n
    · simpa [D_mat, D_lim, hi] using tendsto_dividedDiffEval_phiBeta_add c β huv huvc ⟨i.1, hi⟩ j
    · have ht := tendsto_dividedDiffEval_psiPoly c (m - 1 - i.1) v j
      have ht' : Filter.Tendsto
          (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
            Finset.dividedDiffEval (Finset.Iic j) (-p.2) (psiPoly c (m - 1 - i.1))) L
          (𝓝 (iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v) / (j.1.factorial : ℂ))) :=
        ht.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ h.2))
      simpa [D_mat, D_lim, hi] using ht'
  have hD_lim_det : D_lim.det =
      ((∏ k : Fin n, (k.1.factorial : ℂ)) * (∏ l : Fin m, (l.1.factorial : ℂ)))⁻¹ *
        (homogWronskianMatLe c β hnm u v).det := by
    let dR : Fin m → ℂ := fun i ↦ if i.1 < n then ((i.1.factorial : ℂ))⁻¹ else 1
    let dC : Fin m → ℂ := fun j ↦ ((j.1.factorial : ℂ))⁻¹
    have hD_eq : D_lim =
        Matrix.diagonal dR * homogWronskianMatLe c β hnm u v * Matrix.diagonal dC := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [D_lim, homogWronskianMatLe_apply, dR, dC, Matrix.of_apply]
      split_ifs <;> simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    have hdR : (Matrix.diagonal dR).det = (∏ k : Fin n, (k.1.factorial : ℂ))⁻¹ := by
      rw [Matrix.det_diagonal, ← Finset.prod_inv_distrib]
      let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnm))
      rw [← Equiv.prod_comp e dR, Fintype.prod_sum_type]
      have h1 : (∏ i : Fin n, dR (e (Sum.inl i))) = ∏ k : Fin n, (k.1.factorial : ℂ)⁻¹ := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk : (e (Sum.inl k)).1 = k.1 := by simp [e]
        simp [dR, hk, k.2]
      have h2 : (∏ i : Fin (m - n), dR (e (Sum.inr i))) = 1 := by
        refine Finset.prod_eq_one fun k _ ↦ ?_
        have hk : (e (Sum.inr k)).1 = n + k.1 := by simp [e]
        simp [dR, hk]
      rw [h1, h2, mul_one]
    have hdC : (Matrix.diagonal dC).det = (∏ l : Fin m, (l.1.factorial : ℂ))⁻¹ := by
      rw [Matrix.det_diagonal, ← Finset.prod_inv_distrib]
    rw [hD_eq, Matrix.det_mul, Matrix.det_mul, hdR, hdC, mul_inv]
    ring
  have hev_fac : (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ mixedIzerginFactor c β p.1 p.2) =ᶠ[L]
      fun p ↦ (prodPair (ratH c) p.1 p.2 / prodPair (ratG c) p.1 p.2) *
        c ^ ((n * (n - 1) + m * (m - 1)) / 2) * (D_mat p).det := by
    filter_upwards [self_mem_nhdsWithin] with p ⟨hp1, hp2⟩
    let Tu : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i r ↦
      if r ≤ i then (∏ l ∈ (Finset.Iic i).erase r, (p.1 r - p.1 l))⁻¹ else 0
    let TL : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i r ↦
      if h : r.1 < n ∧ i.1 < n then Tu ⟨i.1, h.2⟩ ⟨r.1, h.1⟩
      else if i = r then 1 else 0
    let Tv : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j q ↦
      if q ≤ j then (∏ l ∈ (Finset.Iic j).erase q, ((-p.2) q - (-p.2) l))⁻¹ else 0
    let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnm))
    have hTL_det : TL.det = ((Matrix.vandermonde p.1).det)⁻¹ := by
      have hblk : TL.submatrix e e = Matrix.fromBlocks Tu 0 0 1 := by
        ext (a | a) (b | b)
        · have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
          have hb : (e (Sum.inl b)).1 = b.1 := by simp [e]
          simp [TL, ha, hb, a.2, b.2]
        · have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
          have hb : (e (Sum.inr b)).1 = n + b.1 := by simp [e]
          simp [TL, ha, hb, show ¬ n + b.1 < n by omega, e.apply_eq_iff_eq]
        · have ha : (e (Sum.inr a)).1 = n + a.1 := by simp [e]
          have hb : (e (Sum.inl b)).1 = b.1 := by simp [e]
          simp [TL, ha, hb, show ¬ n + a.1 < n by omega, e.apply_eq_iff_eq]
        · have ha : (e (Sum.inr a)).1 = n + a.1 := by simp [e]
          have hb : (e (Sum.inr b)).1 = n + b.1 := by simp [e]
          simp [TL, ha, hb, show ¬ n + a.1 < n by omega, e.apply_eq_iff_eq, Matrix.one_apply]
      rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        mul_one]
      exact det_lower_dividedDiff_mat
    have hTv_det : Tvᵀ.det = ((Matrix.vandermonde (-p.2)).det)⁻¹ := by
      rw [Matrix.det_transpose]
      exact det_lower_dividedDiff_mat
    have hmul_mat : TL * mixedIzerginMatLe c β hnm p.1 p.2 * Tvᵀ = D_mat p := by
      ext i j
      rw [Matrix.mul_apply]
      have hstep1 : ∀ q : Fin m,
          (TL * mixedIzerginMatLe c β hnm p.1 p.2) i q =
            if h : i.1 < n then
              Finset.dividedDiffEval (Finset.Iic ⟨i.1, h⟩) p.1
                (fun s ↦ phiBeta c β (s + (-p.2) q))
            else
              psiPoly c (m - 1 - i.1) (-p.2 q) := by
        intro q
        rw [Matrix.mul_apply]
        by_cases hi : i.1 < n
        · simp only [hi, ↓reduceDIte, Finset.dividedDiffEval_def]
          have hsum_e : (∑ r : Fin m, TL i r * mixedIzerginMatLe c β hnm p.1 p.2 r q) =
              ∑ r ∈ Finset.Iic ⟨i.1, hi⟩,
                phiBeta c β (p.1 r + (-p.2) q) /
                  ∏ l ∈ (Finset.Iic ⟨i.1, hi⟩).erase r, (p.1 r - p.1 l) := by
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
            have hbot : (∑ x : Fin (m - n), TL i (e (Sum.inr x)) *
                mixedIzerginMatLe c β hnm p.1 p.2 (e (Sum.inr x)) q) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              have hx_n : ¬ (e (Sum.inr x)).1 < n := by simp [e]
              have hne : i ≠ e (Sum.inr x) := fun h ↦ hx_n (h ▸ hi)
              simp [TL, hx_n, hne]
            rw [hbot, add_zero]
            have htop : (∑ x : Fin n, TL i (e (Sum.inl x)) *
                mixedIzerginMatLe c β hnm p.1 p.2 (e (Sum.inl x)) q) =
                ∑ x : Fin n, if x ≤ ⟨i.1, hi⟩ then
                  phiBeta c β (p.1 x + (-p.2) q) /
                    ∏ l ∈ (Finset.Iic ⟨i.1, hi⟩).erase x, (p.1 x - p.1 l)
                else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hx_n : (e (Sum.inl x)).1 = x.1 := by simp [e]
              have hcond : (e (Sum.inl x)).1 < n ∧ i.1 < n := ⟨by rw [hx_n]; exact x.2, hi⟩
              have hTL : TL i (e (Sum.inl x)) = Tu ⟨i.1, hi⟩ x := by
                dsimp only [TL, Matrix.of_apply]
                split_ifs
                rw [show (⟨(e (Sum.inl x)).1, hcond.1⟩ : Fin n) = x from Fin.ext hx_n]
              have hmix : mixedIzerginMatLe c β hnm p.1 p.2 (e (Sum.inl x)) q =
                  phiBeta c β (p.1 x + (-p.2) q) := by
                rw [mixedIzerginMatLe_apply]
                split_ifs with hbad
                · rw [show (⟨(e (Sum.inl x)).1, hbad⟩ : Fin n) = x from Fin.ext hx_n,
                    Pi.neg_apply, sub_eq_add_neg]
                · exact absurd hcond.1 hbad
              rw [hTL, hmix]
              simp only [Tu, Matrix.of_apply]
              by_cases hle : x ≤ ⟨i.1, hi⟩
              · simp [hle, div_eq_mul_inv, mul_comm]
              · simp [hle]
            rw [htop, ← Finset.sum_filter]
            congr 1; ext x; simp
          exact hsum_e
        · simp only [hi, ↓reduceDIte]
          rw [Finset.sum_eq_single i]
          · simp [TL, hi, mixedIzerginMatLe_apply]
          · intro r _ hri
            simp [TL, hi, hri.symm]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simp_rw [hstep1]
      by_cases hi : i.1 < n
      · simp only [D_mat, Matrix.of_apply, hi, ↓reduceDIte]
        have hsum_v : (∑ q : Fin m,
            Finset.dividedDiffEval (Finset.Iic ⟨i.1, hi⟩) p.1
              (fun s ↦ phiBeta c β (s + (-p.2) q)) * Tvᵀ q j) =
            Finset.dividedDiffEval (Finset.Iic j) (-p.2)
              (fun z ↦ Finset.dividedDiffEval (Finset.Iic ⟨i.1, hi⟩) p.1
                (fun s ↦ phiBeta c β (s + z))) := by
          simp only [Tv, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_zero]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun q : Fin m ↦ q ≤ j) = Finset.Iic j := by ext q; simp
          rw [hfilt, Finset.dividedDiffEval_def]
          refine Finset.sum_congr rfl fun q _ ↦ by rw [div_eq_mul_inv]
        rw [hsum_v]
        simp only [Finset.dividedDiffEval_def]
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      · simp only [D_mat, Matrix.of_apply, hi, ↓reduceDIte, Tv, Matrix.transpose_apply,
          mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun q : Fin m ↦ q ≤ j) = Finset.Iic j := by ext q; simp
        rw [hfilt, Finset.dividedDiffEval_def]
        refine Finset.sum_congr rfl fun q _ ↦ by rw [div_eq_mul_inv]; rfl
    have hdet_eq : (D_mat p).det =
        ((Matrix.vandermonde p.1).det * (Matrix.vandermonde (-p.2)).det)⁻¹ *
          (mixedIzerginMatLe c β hnm p.1 p.2).det := by
      rw [← hmul_mat, Matrix.det_mul, Matrix.det_mul, hTL_det, hTv_det, mul_inv]; ring
    rw [mixedIzerginFactor_eq_le c β hnm p.1 p.2, vdmDelta_eq_det_vandermonde_div c p.1,
      vdmDeltaPrime_eq_det_vandermonde_neg_div c p.2]
    have hv1 : (Matrix.vandermonde p.1).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hp1
    have hv2 : (Matrix.vandermonde (-p.2)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr (neg_injective.comp hp2)
    rw [hdet_eq, ← div_two_add_div_two_of_even (two_dvd_mul_pred n) (two_dvd_mul_pred m), pow_add]
    field_simp [hv1, hv2, pow_ne_zero (n * (n - 1) / 2) hc, pow_ne_zero (m * (m - 1) / 2) hc]
  have hlim := ((hpref_lim.mul tendsto_const_nhds).mul hD_ten).congr' hev_fac.symm
  refine hlim.trans_eq ?_
  rw [hD_lim_det, homogWronskianDet_eq_le c β hnm u v]
  ring

/-- Homogeneous limit (Eq `(490)`) of `mixedIzerginFactor` along the full punctured
distinct-nodes filter for arbitrary `(n, m)`, `c ≠ 0`, `u ≠ v`, and `u - v + c ≠ 0`. -/
theorem tendsto_mixedIzerginFactor_homogWronskian {c : ℂ} (β : ℂ) {n m : ℕ} {u v : ℂ}
    (hc : c ≠ 0) (huv : u ≠ v) (huvc : u - v + c ≠ 0) :
    Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ mixedIzerginFactor c β p.1 p.2)
      (nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
        {p : (Fin n → ℂ) × (Fin m → ℂ) |
          Function.Injective p.1 ∧ Function.Injective p.2})
      (𝓝 (homogWronskianDet c β n m u v)) := by
  by_cases hnm : n ≤ m
  · exact tendsto_mixedIzerginFactor_homogWronskian_le β hnm hc huv huvc
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    have hswap := tendsto_mixedIzerginFactor_homogWronskian_le (c := c) β hmn hc
      (fun h ↦ huv (neg_inj.mp h).symm)
      (by rw [show (-v) - (-u) + c = u - v + c by ring]; exact huvc)
    let L := nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
      {p : (Fin n → ℂ) × (Fin m → ℂ) | Function.Injective p.1 ∧ Function.Injective p.2}
    let L' := nhdsWithin (fun _ : Fin m ↦ -v, fun _ : Fin n ↦ -u)
      {p : (Fin m → ℂ) × (Fin n → ℂ) | Function.Injective p.1 ∧ Function.Injective p.2}
    have hmap : Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ (-p.2, -p.1)) L L' := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ (-p.2, -p.1)) :=
          continuous_snd.neg.prodMk continuous_fst.neg
        exact (hcont.continuousAt (x := (fun _ ↦ u, fun _ ↦ v))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p ⟨hp1, hp2⟩
        exact ⟨neg_injective.comp hp2, neg_injective.comp hp1⟩
    have hlim : Filter.Tendsto
        (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ mixedIzerginFactor c β (-p.2) (-p.1)) L
        (𝓝 (homogWronskianDet c β m n (-v) (-u))) := hswap.comp hmap
    have hlim' : Filter.Tendsto
        (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ mixedIzerginFactor c β p.1 p.2) L
        (𝓝 (homogWronskianDet c β m n (-v) (-u))) :=
      hlim.congr (fun p ↦ mixedIzerginFactor_neg_swap c β p.1 p.2)
    simpa only [homogWronskianDet_neg_swap] using hlim'

/-- Homogeneous partition function Eq `(490)` for rank-one twists when `c ≠ 0`, `tr(B Ĉ) ≠ 0`,
`u ≠ v`, and `u - v + c ≠ 0`. -/
theorem partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet {c : ℂ} (hc : c ≠ 0)
    {n m : ℕ} (e w s nVec : SpinSpace) {u v : ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (huv : u ≠ v) (huvc : u - v + c ≠ 0) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        homogWronskianDet c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m u v := by
  let B := rankOneTwist e w; let Chat := rankOneTwist s nVec; let β := twistBeta B Chat
  let L := nhdsWithin (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)
    {p : (Fin n → ℂ) × (Fin m → ℂ) | Function.Injective p.1 ∧ Function.Injective p.2}
  have hLHS : Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ partitionFn c p.1 p.2 B Chat) L
      (𝓝 (partitionFn c (fun _ ↦ u) (fun _ ↦ v) B Chat)) :=
    ((continuous_partitionFn c n m B Chat).continuousAt
      (x := (fun _ ↦ u, fun _ ↦ v))).tendsto.mono_left nhdsWithin_le_nhds
  have hRHS : Filter.Tendsto
      (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        rankOnePrefactor n m B Chat * mixedIzerginFactor c β p.1 p.2) L
      (𝓝 (rankOnePrefactor n m B Chat * homogWronskianDet c β n m u v)) :=
    (tendsto_const_nhds (x := rankOnePrefactor n m B Chat)).mul
      (tendsto_mixedIzerginFactor_homogWronskian β hc huv huvc)
  have hpi1 : ∀ i : Fin n, Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.1 i) L (𝓝 u) :=
    fun i ↦ (((continuous_apply i).comp continuous_fst).continuousAt
      (x := (fun _ ↦ u, fun _ ↦ v))).tendsto.mono_left nhdsWithin_le_nhds
  have hpi2 : ∀ j : Fin m, Filter.Tendsto (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ p.2 j) L (𝓝 v) :=
    fun j ↦ (((continuous_apply j).comp continuous_snd).continuousAt
      (x := (fun _ ↦ u, fun _ ↦ v))).tendsto.mono_left nhdsWithin_le_nhds
  have hev_uv : ∀ᶠ p in L, ∀ i j, p.1 i ≠ p.2 j :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      ((hpi1 i).sub (hpi2 j)).eventually_ne (sub_ne_zero.mpr huv) |>.mono fun _ h heq ↦
        h (sub_eq_zero.mpr heq)
  have hev_uvc : ∀ᶠ p in L, ∀ i j, p.1 i - p.2 j + c ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      (((hpi1 i).sub (hpi2 j)).add tendsto_const_nhds).eventually_ne huvc
  have hev : (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦ partitionFn c p.1 p.2 B Chat) =ᶠ[L]
      fun p ↦ rankOnePrefactor n m B Chat * mixedIzerginFactor c β p.1 p.2 := by
    filter_upwards [self_mem_nhdsWithin, hev_uv, hev_uvc] with p ⟨hp1, hp2⟩ huvp huvcp
    exact partitionFn_rankOneTwist_eq_newformulaZ hc e w s nVec hBC hp1 hp2 huvp huvcp
  exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ (neBot_nhdsWithin_distinct n m u v)
    hLHS (hRHS.congr' hev.symm)

/-- Sparse lower-anti-triangular form of the `m × m` homogeneous Wronskian matrix (`n ≤ m`,
Eq `(507)`). -/
noncomputable def homogWronskianSparseMatLe (c β : ℂ) {n m : ℕ} (_hnm : n ≤ m) (u v : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i.1 < n then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
    else if i.1 + j.1 < m - 1 then iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v)
    else if i.1 + j.1 = m - 1 then (-1 : ℂ) ^ j.1 * (j.1.factorial : ℂ) / c ^ j.1
    else 0

/-- Unapplied unfolding identity for `homogWronskianSparseMatLe`. -/
theorem homogWronskianSparseMatLe_def (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) :
    homogWronskianSparseMatLe c β hnm u v = Matrix.of fun i j ↦
      if i.1 < n then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else if i.1 + j.1 < m - 1 then iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v)
      else if i.1 + j.1 = m - 1 then (-1 : ℂ) ^ j.1 * (j.1.factorial : ℂ) / c ^ j.1
      else 0 := by rfl

/-- Entrywise evaluation of `homogWronskianSparseMatLe`. -/
@[simp, grind =]
theorem homogWronskianSparseMatLe_apply (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ)
    (i j : Fin m) :
    homogWronskianSparseMatLe c β hnm u v i j =
      if i.1 < n then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else if i.1 + j.1 < m - 1 then iteratedDeriv j.1 (psiPoly c (m - 1 - i.1)) (-v)
      else if i.1 + j.1 = m - 1 then (-1 : ℂ) ^ j.1 * (j.1.factorial : ℂ) / c ^ j.1
      else 0 := by rfl

/-- Identification `homogWronskianMatLe = homogWronskianSparseMatLe` (Eq `(507)`). -/
theorem homogWronskianMatLe_eq_sparse (c β : ℂ) {n m : ℕ} (hnm : n ≤ m) (u v : ℂ) :
    homogWronskianMatLe c β hnm u v = homogWronskianSparseMatLe c β hnm u v := by
  ext i j
  simp only [homogWronskianMatLe_apply, homogWronskianSparseMatLe_apply]
  by_cases hi : i.1 < n
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have him : i.1 ≤ m - 1 := Nat.le_pred_of_lt i.2
    by_cases hlt : i.1 + j.1 < m - 1
    · simp [hlt]
    · by_cases heq : i.1 + j.1 = m - 1
      · have hkj : m - 1 - i.1 = j.1 := by omega
        simp [heq, iteratedDeriv_psiPoly, hkj, Nat.descFactorial_self]
      · have hgt : m - 1 - i.1 < j.1 := by omega
        simp [hlt, heq, iteratedDeriv_psiPoly, hgt]

/-- Sparse upper-anti-triangular form of the `n × n` homogeneous Wronskian matrix (`m ≤ n`,
Eq `(518)`). -/
noncomputable def homogWronskianSparseMatGe (c β : ℂ) {n m : ℕ} (_hmn : m ≤ n) (u v : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if j.1 < m then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
    else if i.1 + j.1 < n - 1 then iteratedDeriv i.1 (psiPoly c (n - 1 - j.1)) u
    else if i.1 + j.1 = n - 1 then (-1 : ℂ) ^ i.1 * (i.1.factorial : ℂ) / c ^ i.1
    else 0

/-- Unapplied unfolding identity for `homogWronskianSparseMatGe`. -/
theorem homogWronskianSparseMatGe_def (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ) :
    homogWronskianSparseMatGe c β hmn u v = Matrix.of fun i j ↦
      if j.1 < m then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else if i.1 + j.1 < n - 1 then iteratedDeriv i.1 (psiPoly c (n - 1 - j.1)) u
      else if i.1 + j.1 = n - 1 then (-1 : ℂ) ^ i.1 * (i.1.factorial : ℂ) / c ^ i.1
      else 0 := by rfl

/-- Entrywise evaluation of `homogWronskianSparseMatGe`. -/
@[simp, grind =]
theorem homogWronskianSparseMatGe_apply (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ)
    (i j : Fin n) :
    homogWronskianSparseMatGe c β hmn u v i j =
      if j.1 < m then iteratedDeriv (i.1 + j.1) (phiBeta c β) (u - v)
      else if i.1 + j.1 < n - 1 then iteratedDeriv i.1 (psiPoly c (n - 1 - j.1)) u
      else if i.1 + j.1 = n - 1 then (-1 : ℂ) ^ i.1 * (i.1.factorial : ℂ) / c ^ i.1
      else 0 := by rfl

/-- Identification `homogWronskianMatGe = homogWronskianSparseMatGe` (Eq `(518)`). -/
theorem homogWronskianMatGe_eq_sparse (c β : ℂ) {n m : ℕ} (hmn : m ≤ n) (u v : ℂ) :
    homogWronskianMatGe c β hmn u v = homogWronskianSparseMatGe c β hmn u v := by
  ext i j
  simp only [homogWronskianMatGe_apply, homogWronskianSparseMatGe_apply]
  by_cases hj : j.1 < m
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hjn : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.2
    by_cases hlt : i.1 + j.1 < n - 1
    · simp [hlt]
    · by_cases heq : i.1 + j.1 = n - 1
      · have hki : n - 1 - j.1 = i.1 := by omega
        simp [heq, iteratedDeriv_psiPoly, hki, Nat.descFactorial_self]
      · have hgt : n - 1 - j.1 < i.1 := by omega
        simp [hlt, heq, iteratedDeriv_psiPoly, hgt]

private noncomputable def wronskianAux (c β : ℂ) (n d s : ℕ) (u v : ℂ) :
    Matrix (Fin (n + d)) (Fin (n + d)) ℂ :=
  Matrix.of fun i j ↦
    if i.1 < n then iteratedDeriv (s + i.1 + j.1) (phiBeta c β) (u - v)
    else iteratedDeriv j.1 (psiPoly c (n + d - 1 - i.1)) (-v)

private lemma iteratedDeriv_succ_psiPoly_succ (c : ℂ) (r j : ℕ) (x : ℂ) :
    iteratedDeriv (j + 1) (psiPoly c (r + 1)) x =
      -(((r + 1 : ℕ) : ℂ) / c) * iteratedDeriv j (psiPoly c r) x := by
  rw [iteratedDeriv_psiPoly, iteratedDeriv_psiPoly]
  by_cases hrj : r < j
  · have hrj' : r + 1 < j + 1 := Nat.succ_lt_succ hrj
    simp [hrj, hrj']
  · have hrj' : ¬ r + 1 < j + 1 := by omega
    simp only [hrj, hrj', ↓reduceIte]
    have hdesc : (r + 1).descFactorial (j + 1) = (r + 1) * r.descFactorial j :=
      Nat.succ_descFactorial_succ r j
    rw [hdesc, Nat.add_sub_add_right]
    push_cast
    rw [pow_succ, pow_succ]
    ring

private lemma det_wronskianAux (c β : ℂ) (n d s : ℕ) (u v : ℂ) :
    (wronskianAux c β n d s u v).det =
      (-1 : ℂ) ^ (n * d) * (∏ k ∈ Finset.range d, (k.factorial : ℂ)) / c ^ (d * (d - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦
          iteratedDeriv (s + d + i.1 + j.1) (phiBeta c β) (u - v)).det := by
  induction d generalizing s with
  | zero =>
    have hmat : wronskianAux c β n 0 s u v =
        Matrix.of fun i j : Fin n ↦
          iteratedDeriv (s + 0 + i.1 + j.1) (phiBeta c β) (u - v) := by
      ext i j; simp [wronskianAux]
    simp [hmat]
  | succ k ih =>
    let i₀ : Fin (n + (k + 1)) := Fin.last (n + k)
    have hlap := Matrix.det_succ_row (wronskianAux c β n (k + 1) s u v) i₀
    have hrow : ∀ j : Fin (n + (k + 1)),
        wronskianAux c β n (k + 1) s u v i₀ j = if j = 0 then 1 else 0 := by
      intro j
      have hi₀ : ¬ i₀.1 < n := by simp [i₀]
      have hdeg : n + (k + 1) - 1 - i₀.1 = 0 := by simp [i₀]
      simp only [wronskianAux, Matrix.of_apply, hi₀, ↓reduceIte, hdeg, iteratedDeriv_psiPoly]
      by_cases hj : j = 0
      · subst hj; simp
      · have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (Fin.ext_iff.not.mp hj)
        simp [hj, hj0]
    rw [Finset.sum_eq_single 0] at hlap
    · simp only [hrow 0, ↓reduceIte, mul_one, i₀, Fin.val_last, Fin.val_zero, add_zero] at hlap
      let scale : Fin (n + k) → ℂ := fun i' ↦
        if i'.1 < n then 1 else -(((n + k - i'.1 : ℕ) : ℂ) / c)
      have hsub :
          (wronskianAux c β n (k + 1) s u v).submatrix i₀.succAbove
            (0 : Fin (n + k + 1)).succAbove =
              Matrix.diagonal scale * wronskianAux c β n k (s + 1) u v := by
        ext i' j'
        rw [Matrix.submatrix_apply, Matrix.diagonal_mul]
        have hi' : (i₀.succAbove i').1 = i'.1 := by
          simp [i₀, Fin.succAbove_last]
        have hj' : ((0 : Fin (n + k + 1)).succAbove j').1 = j'.1 + 1 := by simp
        simp only [wronskianAux, Matrix.of_apply, hi', hj']
        by_cases hlt : i'.1 < n
        · simp only [scale, hlt, ↓reduceIte, one_mul]
          congr 1; omega
        · simp only [scale, hlt, ↓reduceIte]
          have hi_lt : i'.1 < n + k := i'.isLt
          have hr : n + (k + 1) - 1 - i'.1 = (n + k - 1 - i'.1) + 1 := by omega
          have hr' : n + k - i'.1 = (n + k - 1 - i'.1) + 1 := by omega
          rw [hr, hr', iteratedDeriv_succ_psiPoly_succ]
      have hscale_det : (Matrix.diagonal scale).det =
          (-1 : ℂ) ^ k * (k.factorial : ℂ) / c ^ k := by
        rw [Matrix.det_diagonal]
        let e : Fin n ⊕ Fin k ≃ Fin (n + k) := finSumFinEquiv
        rw [← Equiv.prod_comp e scale, Fintype.prod_sum_type]
        have h1 : (∏ a : Fin n, scale (e (Sum.inl a))) = 1 :=
          Finset.prod_eq_one fun a _ ↦ by
            have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
            simp [scale, ha, a.2]
        have h2 : (∏ b : Fin k, scale (e (Sum.inr b))) =
            (-1 : ℂ) ^ k * (k.factorial : ℂ) / c ^ k := by
          have hb_val : ∀ b : Fin k, scale (e (Sum.inr b)) =
              ((-1 : ℂ) / c) * (((k - b.1 : ℕ) : ℂ)) := by
            intro b
            have hb : (e (Sum.inr b)).1 = n + b.1 := by simp [e]
            simp only [scale, hb, show ¬ n + b.1 < n by omega, ↓reduceIte,
              show n + k - (n + b.1) = k - b.1 by omega]
            ring
          simp_rw [hb_val, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          have hfac : (∏ b : Fin k, ((k - b.1 : ℕ) : ℂ)) = (k.factorial : ℂ) := by
            have hnat : ∀ m : ℕ, (∏ b : Fin m, (m - b.1)) = m.factorial := fun m ↦ by
              induction m with
              | zero => simp
              | succ m' ihm =>
                rw [Fin.prod_univ_succ, Nat.factorial_succ, Fin.val_zero, Nat.sub_zero]
                simp [Nat.succ_sub_succ, ihm]
            rw [← Nat.cast_prod, hnat]
          rw [hfac, div_pow]; ring
        rw [h1, h2, one_mul]
      rw [hlap, hsub, Matrix.det_mul, hscale_det, ih (s + 1)]
      have hpow_c : c ^ k * c ^ (k * (k - 1) / 2) = c ^ ((k + 1) * k / 2) := by
        rw [← pow_add]; congr 1
        have heven := two_dvd_mul_pred k
        have heven2 := two_dvd_mul_pred (k + 1)
        rw [Nat.add_sub_cancel] at heven2
        have hnat : 2 * k + k * (k - 1) = (k + 1) * k := by
          rcases k with _ | k <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
        omega
      have hfac_prod : (k.factorial : ℂ) * ∏ m ∈ Finset.range k, (m.factorial : ℂ) =
          ∏ m ∈ Finset.range (k + 1), (m.factorial : ℂ) := by
        rw [Finset.prod_range_succ, mul_comm]
      have hsign : (-1 : ℂ) ^ (n + k) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n * k) =
          (-1 : ℂ) ^ (n * (k + 1)) := by
        have h2k : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
        rw [← pow_add, ← pow_add, show n + k + k + n * k = n * (k + 1) + 2 * k by ring,
          pow_add, h2k, mul_one]
      have hmat : (Matrix.of fun i j : Fin n ↦
          iteratedDeriv (s + 1 + k + i.1 + j.1) (phiBeta c β) (u - v)) =
          Matrix.of fun i j : Fin n ↦
            iteratedDeriv (s + (k + 1) + i.1 + j.1) (phiBeta c β) (u - v) := by
        ext i j; rw [show s + 1 + k = s + (k + 1) by omega]
      rw [Nat.add_sub_cancel, hmat]
      calc _ = ((-1 : ℂ) ^ (n + k) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n * k)) *
          ((k.factorial : ℂ) * ∏ m ∈ Finset.range k, (m.factorial : ℂ)) /
          (c ^ k * c ^ (k * (k - 1) / 2)) *
          (Matrix.of fun i j : Fin n ↦
            iteratedDeriv (s + (k + 1) + i.1 + j.1) (phiBeta c β) (u - v)).det := by ring
        _ = _ := by rw [hsign, hfac_prod, hpow_c]
    · intro j _ hj; simp [hrow j, hj]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Homogeneous Hankel determinant Eq `(532)` for `homogWronskianDet` when
`n ≤ m`. -/
theorem homogWronskianDet_eq_tauHankel_le {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m : ℕ} (hnm : n ≤ m)
    (u v : ℂ) :
    homogWronskianDet c β n m u v =
      (-1 : ℂ) ^ ((m - n) * (m + 1)) / phiOne c (u - v) ^ (n * m) * c ^ (n * (m - 1)) /
          (∏ k : Fin n, ((k.1.factorial : ℂ) * ((m - n + k.1).factorial : ℂ))) *
        tauHankel c β n m (u - v) := by
  let d := m - n
  have hmn_eq : n + d = m := Nat.add_sub_of_le hnm
  have hwr : (homogWronskianMatLe c β hnm u v).det = (wronskianAux c β n d 0 u v).det := by
    let e : Fin m ≃ Fin (n + d) := finCongr hmn_eq.symm
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1; ext i j; simp [e, homogWronskianMatLe_apply, wronskianAux, hmn_eq]
  have htau : (Matrix.of fun i j : Fin n ↦
      iteratedDeriv (0 + d + i.1 + j.1) (phiBeta c β) (u - v)).det =
      tauHankel c β n m (u - v) := by
    rw [tauHankel_apply]
    let e : Fin (min n m) ≃ Fin n := finCongr (Nat.min_eq_left hnm)
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    congr 1; ext i j; simp [e, Nat.dist_eq_sub_of_le hnm, d]
  rw [homogWronskianDet_eq_le c β hnm u v, hwr, det_wronskianAux c β n d 0 u v, htau]
  have hsign : (-1 : ℂ) ^ (n * d) = (-1 : ℂ) ^ ((m - n) * (m + 1)) := by
    have heven : 2 ∣ (n * d + (m - n) * (m + 1)) := by
      dsimp only [d]
      rw [show n * (m - n) + (m - n) * (m + 1) = (m - n) * (n + m + 1) by ring]
      rcases Nat.even_or_odd (m - n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + m + 1), by rw [hk]; ring⟩
      · have hodd : n + m = 2 * n + (m - n) := by omega
        exact ⟨(m - n) * (n + k + 1), by rw [hodd, hk]; ring⟩
    rcases heven with ⟨q, hq⟩
    have h1 : (-1 : ℂ) ^ (n * d) * (-1 : ℂ) ^ ((m - n) * (m + 1)) = 1 := by
      rw [← pow_add, hq, pow_mul, neg_one_sq, one_pow]
    have h2 : (-1 : ℂ) ^ ((m - n) * (m + 1)) * (-1 : ℂ) ^ ((m - n) * (m + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ (n * d)
        = ((-1 : ℂ) ^ (n * d) * (-1 : ℂ) ^ ((m - n) * (m + 1))) *
            (-1 : ℂ) ^ ((m - n) * (m + 1)) := by rw [mul_assoc, h2, mul_one]
      _ = (-1 : ℂ) ^ ((m - n) * (m + 1)) := by rw [h1, one_mul]
  have hfac_split : (∏ l : Fin m, (l.1.factorial : ℂ)) =
      (∏ k ∈ Finset.range d, (k.factorial : ℂ)) * ∏ k : Fin n, ((d + k.1).factorial : ℂ) := by
    let e : Fin d ⊕ Fin n ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega : d + n = m))
    have he1 : ∀ k : Fin d, (e (Sum.inl k)).1 = k.1 := fun k ↦ by simp [e]
    rw [← Equiv.prod_comp e (fun l : Fin m ↦ (l.1.factorial : ℂ)), Fintype.prod_sum_type]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ (k.factorial : ℂ)) d]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [he1 k]
  have hc_pow : c ^ ((n * (n - 1) + m * (m - 1)) / 2) =
      c ^ (n * (m - 1)) * c ^ (d * (d - 1) / 2) := by
    rw [← pow_add]; congr 1
    have h1 := two_dvd_mul_pred n; have h2 := two_dvd_mul_pred m; have h3 := two_dvd_mul_pred d
    have hid : n * (n - 1) + m * (m - 1) = 2 * (n * (m - 1)) + d * (d - 1) := by
      rcases n with _ | n <;> rcases m with _ | m
      · simp [d]
      · simp [d]
      · omega
      · simp only [Nat.add_sub_cancel]
        rcases eq_or_lt_of_le (by omega : n ≤ m) with rfl | hlt
        · simp only [d, Nat.sub_self]; ring
        · dsimp only [d]; rw [Nat.succ_sub_succ]
          have hd1 : 1 ≤ m - n := Nat.sub_pos_of_lt hlt
          zify [hlt.le, hd1]; ring
    omega
  have hfac_ne1 : (∏ k ∈ Finset.range d, (k.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_ne2 : (∏ k : Fin n, (k.1.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_ne3 : (∏ k : Fin n, ((d + k.1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcd_ne : c ^ (d * (d - 1) / 2) ≠ 0 := pow_ne_zero _ hc
  rw [hsign, hfac_split, hc_pow, Finset.prod_mul_distrib]
  dsimp only [d] at hfac_ne1 hfac_ne3 hcd_ne ⊢
  change _ * (_ / _ * _) = _
  field_simp [hfac_ne1, hfac_ne2, hfac_ne3, hcd_ne]

/-- Homogeneous Hankel determinant Eq `(537)` for `homogWronskianDet` when
`m ≤ n`. -/
theorem homogWronskianDet_eq_tauHankel_ge {c : ℂ} (hc : c ≠ 0) (β : ℂ) {n m : ℕ} (hmn : m ≤ n)
    (u v : ℂ) :
    homogWronskianDet c β n m u v =
      (-1 : ℂ) ^ ((n - m) * (n + 1)) / phiOne c (u - v) ^ (n * m) * c ^ (m * (n - 1)) /
          (∏ k : Fin m, ((k.1.factorial : ℂ) * ((n - m + k.1).factorial : ℂ))) *
        tauHankel c β n m (u - v) := by
  have htau : tauHankel c β m n ((-v) - (-u)) = tauHankel c β n m (u - v) := by
    rw [tauHankel_apply, tauHankel_apply, Nat.min_comm, Nat.dist_comm,
      show (-v) - (-u) = u - v by ring]
  rw [← homogWronskianDet_neg_swap, homogWronskianDet_eq_tauHankel_le hc β hmn (-v) (-u), htau,
    show (-v) - (-u) = u - v by ring, mul_comm m n]

/-- Partition function Hankel formula Eq `(532)` for `n ≤ m` when `β ≠ 1`. -/
theorem partitionFn_homog_eq_tauHankel_le {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    (e w s nVec : SpinSpace) {u v : ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (huv : u ≠ v) (huvc : u - v + c ≠ 0) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ m /
          (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ n *
        ((-1 : ℂ) ^ ((m - n) * (m + 1)) / phiOne c (u - v) ^ (n * m) * c ^ (n * (m - 1)) /
          (∏ k : Fin n, ((k.1.factorial : ℂ) * ((m - n + k.1).factorial : ℂ)))) *
        tauHankel c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m (u - v) := by
  rw [partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet hc e w s nVec hBC huv huvc,
    rankOnePrefactor_eq_div_one_sub_twistBeta n m hBC hbeta, Nat.min_eq_left hnm,
    homogWronskianDet_eq_tauHankel_le hc _ hnm u v]
  ring

/-- Partition function Hankel formula Eq `(537)` for `m ≤ n` when `β ≠ 1`. -/
theorem partitionFn_homog_eq_tauHankel_ge {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hmn : m ≤ n)
    (e w s nVec : SpinSpace) {u v : ℂ}
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hbeta : twistBeta (rankOneTwist e w) (rankOneTwist s nVec) ≠ 1)
    (huv : u ≠ v) (huvc : u - v + c ≠ 0) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w).trace ^ n * (rankOneTwist s nVec).trace ^ m /
          (1 - twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) ^ m *
        ((-1 : ℂ) ^ ((n - m) * (n + 1)) / phiOne c (u - v) ^ (n * m) * c ^ (m * (n - 1)) /
          (∏ k : Fin m, ((k.1.factorial : ℂ) * ((n - m + k.1).factorial : ℂ)))) *
        tauHankel c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m (u - v) := by
  rw [partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet hc e w s nVec hBC huv huvc,
    rankOnePrefactor_eq_div_one_sub_twistBeta n m hBC hbeta, Nat.min_eq_right hmn,
    homogWronskianDet_eq_tauHankel_ge hc _ hmn u v]
  ring

end Papers.arxiv_2509_11797
