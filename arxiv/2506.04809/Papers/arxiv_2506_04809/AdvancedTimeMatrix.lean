module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.Defs
public import Papers.arxiv_2506_04809.AdvancedTime
public import Mathlib.Data.Matrix.Basic

/-!
# Advanced-Time Propagation Matrices and Scatter-Increment Equivalence

Formalizes the direct retarded-time point-source field (Eq. (3), `Manuscript.tex:268–273`), the
zero-padded matrices $\mathbf{W}, \dot{\mathbf{W}}, \ddot{\mathbf{W}}$ (Eq. (6),
`Manuscript.tex:329–338`), scatter-increment operators (Eq. (5), `Manuscript.tex:304–307`), exact
polynomial reproduction for $q$, $\dot{q}$, $\ddot{q}$ at $(m - K + 1)\Delta t$, and unreversed
$x = \delta$ reproduction at zero shift $m\Delta t$ (Section 2.1, line 309 vs. Algorithm 4).

## Formalization notes

Reconciles Section 2.1's unreversed $x = \delta$ convention (`Manuscript.tex:309`) with
Algorithm 4's reversed $x = 1 - \delta$ weights (`Manuscript.tex:1055–1056`) and uses the
matrix dimension $N_W \times n_s$ for $\mathbf{W}\boldsymbol{\sigma}_i$ (`Manuscript.tex:333`);
see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Finset Matrix Polynomial
open scoped Real

namespace Papers.arxiv_2506_04809

/-! ### Direct point-source field and advanced-time propagation matrices -/

/-- Direct retarded-time superposition $p(\mathbf{x}, t) = \sum_k q_k(t - R_k/c)/(4\pi R_k)$
where $R_k = \|\mathbf{x} - \mathbf{y}_k\|$ (Eq. (3), `Manuscript.tex:268–273`). -/
@[expose] def directPointSourceField {ns : ℕ} (q : Fin ns → ℝ → ℝ) (y : Fin ns → Vec3)
    (x : Vec3) (c t : ℝ) : ℝ :=
  ∑ k : Fin ns, q k (t - ‖x - y k‖ / c) / (4 * Real.pi * ‖x - y k‖)

theorem directPointSourceField_def {ns : ℕ} (q : Fin ns → ℝ → ℝ) (y : Fin ns → Vec3)
    (x : Vec3) (c t : ℝ) : directPointSourceField q y x c t =
      ∑ k : Fin ns, q k (t - ‖x - y k‖ / c) / (4 * Real.pi * ‖x - y k‖) := rfl

/-- Zero-padded advanced-time matrix $\mathbf{W}$ encoding $w_k / (4\pi R_s)$ with reversed
weights at $x = 1 - \delta_s$ (Eq. (6), `Manuscript.tex:329–332`). -/
@[expose] def advancedTimeMatrix {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : Matrix (Fin nRows) (Fin ns) ℝ :=
  Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
    lagrangeInterpWeights K (1 - delayFrac dt c (R s))
      ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0

theorem advancedTimeMatrix_def {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : advancedTimeMatrix (nRows := nRows) K dt c R nShift =
      Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
        lagrangeInterpWeights K (1 - delayFrac dt c (R s))
          ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0 := rfl

/-- Zero-padded first-derivative matrix $\dot{\mathbf{W}}$ encoding $\dot{w}_k / (4\pi R_s)$
(Section 2.1, lines 336–338). -/
@[expose] def advancedTimeDeriv1Matrix {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : Matrix (Fin nRows) (Fin ns) ℝ :=
  Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
    lagrangeDeriv1Weights K dt (1 - delayFrac dt c (R s))
      ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0

theorem advancedTimeDeriv1Matrix_def {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : advancedTimeDeriv1Matrix (nRows := nRows) K dt c R nShift =
      Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
        lagrangeDeriv1Weights K dt (1 - delayFrac dt c (R s))
          ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0 := rfl

/-- Zero-padded second-derivative matrix $\ddot{\mathbf{W}}$ encoding $\ddot{w}_k / (4\pi R_s)$
(Section 2.1, lines 336–338). -/
@[expose] def advancedTimeDeriv2Matrix {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : Matrix (Fin nRows) (Fin ns) ℝ :=
  Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
    lagrangeDeriv2Weights K dt (1 - delayFrac dt c (R s))
      ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0

theorem advancedTimeDeriv2Matrix_def {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : advancedTimeDeriv2Matrix (nRows := nRows) K dt c R nShift =
      Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
        lagrangeDeriv2Weights K dt (1 - delayFrac dt c (R s))
          ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0 := rfl

/-- Scatter-increment evaluation of $p_m$ via $p_{i + N_{\min} + r} \gets \dots +
(\mathbf{W}\boldsymbol{\sigma}_i)_r$. -/
@[expose] def advancedTimeScatter {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ) (m : Fin nOut) : ℝ :=
  ∑ i : Fin nt, ∑ r : Fin nRows, if i.1 + nMin + r.1 = m.1 then
    (advancedTimeMatrix (nRows := nRows) K dt c R nShift).mulVec (σ i) r else 0

/-- Scatter-increment evaluation for $\dot{\mathbf{W}}$. -/
@[expose] def advancedTimeDeriv1Scatter {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : ℝ :=
  ∑ i : Fin nt, ∑ r : Fin nRows, if i.1 + nMin + r.1 = m.1 then
    (advancedTimeDeriv1Matrix (nRows := nRows) K dt c R nShift).mulVec (σ i) r else 0

/-- Scatter-increment evaluation for $\ddot{\mathbf{W}}$. -/
@[expose] def advancedTimeDeriv2Scatter {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : ℝ :=
  ∑ i : Fin nt, ∑ r : Fin nRows, if i.1 + nMin + r.1 = m.1 then
    (advancedTimeDeriv2Matrix (nRows := nRows) K dt c R nShift).mulVec (σ i) r else 0

/-! ### Scatter-increment vs. matrix-vector equivalence and polynomial reproduction -/

private theorem matrixScatter_eq_source_sum {ns nt nRows nOut : ℕ} (K : ℕ)
    (M : Matrix (Fin nRows) (Fin ns) ℝ) (w : Fin ns → Fin (K + 1) → ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ) (m : Fin nOut)
    (hM : ∀ (r : Fin nRows) (s : Fin ns), M r s = if nShift s ≤ r.1 then
      if h2 : r.1 - nShift s ≤ K then
        w s ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩ / (4 * Real.pi * R s) else 0 else 0) :
    (∑ i : Fin nt, ∑ r : Fin nRows,
      if i.1 + nMin + r.1 = m.1 then M.mulVec (σ i) r else 0) =
      ∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
        if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
          w s k * σ i s / (4 * Real.pi * R s) else 0 := by
  classical
  have hpush : ∀ (i : Fin nt) (r : Fin nRows),
      (if i.1 + nMin + r.1 = m.1 then M.mulVec (σ i) r else 0) =
      ∑ s : Fin ns, if i.1 + nMin + r.1 = m.1 then M r s * σ i s else 0 := fun i r ↦ by
    simp only [Matrix.mulVec, dotProduct]; split_ifs <;> simp
  simp_rw [hpush]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext r; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Fintype.sum_prod_type (f := fun p : Fin nRows × Fin nt ↦
        if p.2.1 + nMin + p.1.1 = m.1 then M p.1 s * σ p.2 s else 0),
      ← Fintype.sum_prod_type (f := fun q : Fin nt × Fin (K + 1) ↦
        if q.1.1 + nMin + nShift s + q.2.1 = m.1 ∧ nShift s + q.2.1 < nRows then
          w s q.2 * σ q.1 s / (4 * Real.pi * R s) else 0)]
  let S1 := Finset.univ.filter fun p : Fin nRows × Fin nt ↦
    p.2.1 + nMin + p.1.1 = m.1 ∧ nShift s ≤ p.1.1 ∧ p.1.1 - nShift s ≤ K
  let S2 := Finset.univ.filter fun q : Fin nt × Fin (K + 1) ↦
    q.1.1 + nMin + nShift s + q.2.1 = m.1 ∧ nShift s + q.2.1 < nRows
  rw [show (∑ p : Fin nRows × Fin nt, if p.2.1 + nMin + p.1.1 = m.1 then
      M p.1 s * σ p.2 s else 0) = ∑ p ∈ S1, M p.1 s * σ p.2 s from by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by
      rw [hM p.1 s]; split_ifs <;> simp_all,
    show (∑ q : Fin nt × Fin (K + 1), if q.1.1 + nMin + nShift s + q.2.1 = m.1 ∧
      nShift s + q.2.1 < nRows then w s q.2 * σ q.1 s / (4 * Real.pi * R s) else 0) =
      ∑ q ∈ S2, w s q.2 * σ q.1 s / (4 * Real.pi * R s) from by rw [Finset.sum_filter]]
  refine Finset.sum_bij'
    (fun p hp ↦ (p.2, ⟨p.1.1 - nShift s, Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2.2.2⟩))
    (fun q hq ↦ (⟨nShift s + q.2.1, (Finset.mem_filter.mp hq).2.2⟩, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
      by dsimp only; rw [Nat.add_sub_of_le hp'.2.1]; exact p.1.2⟩
  · intro q hq; have hq' := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, Nat.le_add_right _ _,
      by dsimp only; rw [Nat.add_sub_cancel_left]; exact Nat.lt_succ_iff.mp q.2.2⟩
  · intro p hp; have hp' := (Finset.mem_filter.mp hp).2
    ext <;> [exact Nat.add_sub_of_le hp'.2.1; rfl]
  · intro q _; ext <;> [rfl; exact Nat.add_sub_cancel_left _ _]
  · intro p hp; have hp' := (Finset.mem_filter.mp hp).2
    rw [hM p.1 s]; simp only [hp'.2.1, hp'.2.2, ↓reduceDIte, ↓reduceIte]; ring

/-- Elementwise equivalence between `advancedTimeScatter` and the per-source scatter sum. -/
theorem advancedTimeScatter_eq_source_sum {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : advancedTimeScatter (nRows := nRows) K dt c R nShift nMin σ m =
      ∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
        if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
          lagrangeInterpWeights K (1 - delayFrac dt c (R s)) k * σ i s / (4 * Real.pi * R s)
        else 0 :=
  matrixScatter_eq_source_sum K (advancedTimeMatrix (nRows := nRows) K dt c R nShift)
    (fun s k ↦ lagrangeInterpWeights K (1 - delayFrac dt c (R s)) k) R nShift nMin σ m
    fun r s ↦ by rw [advancedTimeMatrix_def, Matrix.of_apply]

/-- Elementwise equivalence between `advancedTimeDeriv1Scatter` and the per-source scatter sum. -/
theorem advancedTimeDeriv1Scatter_eq_source_sum {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : advancedTimeDeriv1Scatter (nRows := nRows) K dt c R nShift nMin σ m =
      ∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
        if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
          lagrangeDeriv1Weights K dt (1 - delayFrac dt c (R s)) k * σ i s /
            (4 * Real.pi * R s) else 0 :=
  matrixScatter_eq_source_sum K (advancedTimeDeriv1Matrix (nRows := nRows) K dt c R nShift)
    (fun s k ↦ lagrangeDeriv1Weights K dt (1 - delayFrac dt c (R s)) k) R nShift nMin σ m
    fun r s ↦ by rw [advancedTimeDeriv1Matrix_def, Matrix.of_apply]

/-- Elementwise equivalence between `advancedTimeDeriv2Scatter` and the per-source scatter sum. -/
theorem advancedTimeDeriv2Scatter_eq_source_sum {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : advancedTimeDeriv2Scatter (nRows := nRows) K dt c R nShift nMin σ m =
      ∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
        if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
          lagrangeDeriv2Weights K dt (1 - delayFrac dt c (R s)) k * σ i s /
            (4 * Real.pi * R s) else 0 :=
  matrixScatter_eq_source_sum K (advancedTimeDeriv2Matrix (nRows := nRows) K dt c R nShift)
    (fun s k ↦ lagrangeDeriv2Weights K dt (1 - delayFrac dt c (R s)) k) R nShift nMin σ m
    fun r s ↦ by rw [advancedTimeDeriv2Matrix_def, Matrix.of_apply]

private theorem scatter_poly_collapse {ns nt nRows nOut : ℕ} (K : ℕ) (dt : ℝ)
    (y : Fin ns → Vec3) (x : Vec3) (P : Fin ns → ℝ[X]) (w : Fin ns → Fin (K + 1) → ℝ)
    (nShift : Fin ns → ℕ) (nMin : ℕ) (m : Fin nOut)
    (hm_ge : ∀ (s : Fin ns) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin ns) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin ns) (k : Fin (K + 1)), nShift s + k.1 < nRows) :
    (∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
      if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
        w s k * (P s).eval ((i.1 : ℝ) * dt) / (4 * Real.pi * ‖x - y s‖) else 0) =
      ∑ s : Fin ns, (∑ k : Fin (K + 1),
          w s k * (P s).eval (((m.1 - (nMin + nShift s + k.1) : ℕ) : ℝ) * dt)) /
          (4 * Real.pi * ‖x - y s‖) := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin (K + 1),
      (∑ i : Fin nt, if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
        w s k * (P s).eval ((i.1 : ℝ) * dt) / (4 * Real.pi * ‖x - y s‖) else 0) =
      w s k * (P s).eval (((m.1 - (nMin + nShift s + k.1) : ℕ) : ℝ) * dt) /
        (4 * Real.pi * ‖x - y s‖) := fun k ↦ by
    rw [Finset.sum_eq_single ⟨m.1 - (nMin + nShift s + k.1), hm_lt s k⟩]
    · exact ite_eq_left_iff.mpr fun h ↦
        absurd ⟨by dsimp only; have := hm_ge s k; omega, hRow s k⟩ h
    · exact fun i _ hne ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp only; omega)) hne
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp_rw [hinner, ← Finset.sum_div]

private theorem natDegree_sub_affine_comp_le {K : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ K)
    (a b : ℝ) : (P.comp (Polynomial.C a - Polynomial.C b * Polynomial.X)).natDegree ≤ K := by
  have h1 : (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hP h1).trans (by omega))

private def revAffine (K m nMin nShift : ℕ) (dt : ℝ) : ℝ[X] :=
  Polynomial.C (((m : ℝ) - (nMin : ℝ) - (nShift : ℝ) - (K : ℝ)) * dt) +
    Polynomial.C dt * Polynomial.X

private theorem reversed_poly_reduce {ns nt nRows nOut : ℕ} (K : ℕ) {dt c : ℝ}
    (hdt : dt ≠ 0) (hc : c ≠ 0) (y : Fin ns → Vec3) (x : Vec3) (P : Fin ns → ℝ[X])
    (hP : ∀ s, (P s).natDegree ≤ K) (w : ℝ → Fin (K + 1) → ℝ) (q : Fin ns → ℝ → ℝ)
    (nShift : Fin ns → ℕ) (nMin : ℕ)
    (hShift : ∀ s, (nMin + nShift s : ℤ) = delayStep dt c ‖x - y s‖) (m : Fin nOut)
    (hm_ge : ∀ (s : Fin ns) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin ns) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin ns) (k : Fin (K + 1)), nShift s + k.1 < nRows)
    (hw : ∀ s, ((P s).comp (revAffine K m.1 nMin (nShift s) dt)).natDegree ≤ K →
      (∑ k : Fin (K + 1), w (1 - delayFrac dt c ‖x - y s‖) k *
        ((P s).comp (revAffine K m.1 nMin (nShift s) dt)).eval ((Fin.rev k : ℕ) : ℝ)) =
        q s ((revAffine K m.1 nMin (nShift s) dt).eval (1 - delayFrac dt c ‖x - y s‖))) :
    (∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
      if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
        w (1 - delayFrac dt c ‖x - y s‖) k * (P s).eval ((i.1 : ℝ) * dt) /
          (4 * Real.pi * ‖x - y s‖) else 0) =
      directPointSourceField q y x c (((m.1 : ℝ) - (K : ℝ) + 1) * dt) := by
  rw [scatter_poly_collapse K dt y x P _ nShift nMin m hm_ge hm_lt hRow, directPointSourceField_def]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (· / (4 * Real.pi * ‖x - y s‖)) ?_
  have hQ_deg : ((P s).comp (revAffine K m.1 nMin (nShift s) dt)).natDegree ≤ K := by
    have h1 : (revAffine K m.1 nMin (nShift s) dt).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (hP s) h1).trans (by omega))
  have hQ_node : ∀ k : Fin (K + 1), (P s).eval (((m.1 - (nMin + nShift s + k.1) : ℕ) : ℝ) * dt) =
      ((P s).comp (revAffine K m.1 nMin (nShift s) dt)).eval ((Fin.rev k : ℕ) : ℝ) := fun k ↦ by
    have hrev : ((Fin.rev k : ℕ) : ℝ) = (K : ℝ) - (k.1 : ℝ) := by
      have hnat : (Fin.rev k : ℕ) = K - k.1 := by simp [Fin.val_rev]
      rw [hnat, Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]
    have hsub : ((m.1 - (nMin + nShift s + k.1) : ℕ) : ℝ) =
        (m.1 : ℝ) - (nMin : ℝ) - (nShift s : ℝ) - (k.1 : ℝ) := by
      rw [Nat.cast_sub (hm_ge s k), Nat.cast_add, Nat.cast_add]; ring
    simp only [revAffine, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hrev, hsub]; congr 1; ring
  simp_rw [hQ_node]; rw [hw s hQ_deg]; congr 1
  have hShiftR : (nMin : ℝ) + (nShift s : ℝ) = (delayStep dt c ‖x - y s‖ : ℝ) := by
    exact_mod_cast hShift s
  simp only [revAffine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [delay_decomp_eq (mul_ne_zero hc hdt) ‖x - y s‖, ← hShiftR]; ring

/-- Exact retarded-time polynomial reproduction of `advancedTimeScatter` at
`((m.1 : ℝ) - K + 1) * dt`. -/
theorem advancedTimeScatter_eq_directPointSourceField_of_poly {ns nt nRows nOut : ℕ}
    (K : ℕ) {dt c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0) (y : Fin ns → Vec3) (x : Vec3)
    (P : Fin ns → ℝ[X]) (hP : ∀ s, (P s).natDegree ≤ K) (nShift : Fin ns → ℕ) (nMin : ℕ)
    (hShift : ∀ s, (nMin + nShift s : ℤ) = delayStep dt c ‖x - y s‖) (m : Fin nOut)
    (hm_ge : ∀ (s : Fin ns) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin ns) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin ns) (k : Fin (K + 1)), nShift s + k.1 < nRows) :
    advancedTimeScatter (nRows := nRows) K dt c (fun s ↦ ‖x - y s‖) nShift nMin
        (fun (i : Fin nt) s ↦ (P s).eval ((i.1 : ℝ) * dt)) m =
      directPointSourceField (fun s τ ↦ (P s).eval τ) y x c
        (((m.1 : ℝ) - (K : ℝ) + 1) * dt) := by
  rw [advancedTimeScatter_eq_source_sum]
  exact reversed_poly_reduce K hdt hc y x P hP (lagrangeInterpWeights K)
    (fun s τ ↦ (P s).eval τ) nShift nMin hShift m hm_ge hm_lt hRow fun s hQ_deg ↦ by
      rw [lagrangeInterpWeights_poly_exact hQ_deg, Polynomial.eval_comp]

/-- Exact retarded-time first-derivative polynomial reproduction of `advancedTimeDeriv1Scatter`
at `((m.1 : ℝ) - K + 1) * dt`. -/
theorem advancedTimeDeriv1Scatter_eq_directDeriv1_of_poly {ns nt nRows nOut : ℕ}
    (K : ℕ) {dt c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0) (y : Fin ns → Vec3) (x : Vec3)
    (P : Fin ns → ℝ[X]) (hP : ∀ s, (P s).natDegree ≤ K) (nShift : Fin ns → ℕ) (nMin : ℕ)
    (hShift : ∀ s, (nMin + nShift s : ℤ) = delayStep dt c ‖x - y s‖) (m : Fin nOut)
    (hm_ge : ∀ (s : Fin ns) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin ns) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin ns) (k : Fin (K + 1)), nShift s + k.1 < nRows) :
    advancedTimeDeriv1Scatter (nRows := nRows) K dt c (fun s ↦ ‖x - y s‖) nShift nMin
        (fun (i : Fin nt) s ↦ (P s).eval ((i.1 : ℝ) * dt)) m =
      directPointSourceField (fun s τ ↦ (P s).derivative.eval τ) y x c
        (((m.1 : ℝ) - (K : ℝ) + 1) * dt) := by
  rw [advancedTimeDeriv1Scatter_eq_source_sum]
  exact reversed_poly_reduce K hdt hc y x P hP (lagrangeDeriv1Weights K dt)
    (fun s τ ↦ (P s).derivative.eval τ) nShift nMin hShift m hm_ge hm_lt hRow fun s hQ_deg ↦ by
      rw [lagrangeDeriv1Weights_poly_exact hQ_deg dt]
      simp [revAffine, Polynomial.derivative_comp, inv_mul_cancel_left₀ hdt]

/-- Exact retarded-time second-derivative polynomial reproduction of `advancedTimeDeriv2Scatter`
at `((m.1 : ℝ) - K + 1) * dt`. -/
theorem advancedTimeDeriv2Scatter_eq_directDeriv2_of_poly {ns nt nRows nOut : ℕ}
    (K : ℕ) {dt c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0) (y : Fin ns → Vec3) (x : Vec3)
    (P : Fin ns → ℝ[X]) (hP : ∀ s, (P s).natDegree ≤ K) (nShift : Fin ns → ℕ) (nMin : ℕ)
    (hShift : ∀ s, (nMin + nShift s : ℤ) = delayStep dt c ‖x - y s‖) (m : Fin nOut)
    (hm_ge : ∀ (s : Fin ns) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin ns) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin ns) (k : Fin (K + 1)), nShift s + k.1 < nRows) :
    advancedTimeDeriv2Scatter (nRows := nRows) K dt c (fun s ↦ ‖x - y s‖) nShift nMin
        (fun (i : Fin nt) s ↦ (P s).eval ((i.1 : ℝ) * dt)) m =
      directPointSourceField (fun s τ ↦ (Polynomial.derivative^[2] (P s)).eval τ) y x c
        (((m.1 : ℝ) - (K : ℝ) + 1) * dt) := by
  rw [advancedTimeDeriv2Scatter_eq_source_sum]
  exact reversed_poly_reduce K hdt hc y x P hP (lagrangeDeriv2Weights K dt)
    (fun s τ ↦ (Polynomial.derivative^[2] (P s)).eval τ) nShift nMin hShift m hm_ge hm_lt hRow
    fun s hQ_deg ↦ by
      rw [lagrangeDeriv2Weights_poly_exact hQ_deg dt, Function.iterate_succ_apply',
        Function.iterate_one, Function.iterate_succ_apply', Function.iterate_one]
      simp only [revAffine, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_X, mul_one,
        Polynomial.derivative_mul, zero_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      exact (fun z : ℝ ↦ by field_simp : ∀ z : ℝ, (dt ^ 2)⁻¹ * (dt * (dt * z)) = z) _

/-- Non-vacuous witness for `advancedTimeScatter_eq_directPointSourceField_of_poly` with
`K = 1`, `R = 3 / 2`, `δ = 1 / 2`, and `P(τ) = τ`. -/
theorem advancedTimeScatter_poly_witness :
    let y : Fin 1 → Vec3 := fun _ ↦ 0
    let x : Vec3 := EuclideanSpace.single 0 (3 / 2 : ℝ)
    advancedTimeScatter (nRows := 4) 1 1 1 (fun s ↦ ‖x - y s‖) (fun _ ↦ 0) 1
        (fun (i : Fin 4) _ ↦ (i.1 : ℝ)) (⟨3, by omega⟩ : Fin 5) =
      directPointSourceField (fun _ τ ↦ τ) y x 1 3 ∧
    directPointSourceField (fun _ τ ↦ τ) y x 1 3 = 1 / (4 * Real.pi) := by
  intro y x
  have hn : ‖x - y 0‖ = (3 / 2 : ℝ) := by simp [x, y, EuclideanSpace.single]
  have hd : delayStep 1 1 ‖x - y 0‖ = 1 := by rw [delayStep_def, hn]; norm_num
  have h1 := advancedTimeScatter_eq_directPointSourceField_of_poly (ns := 1) (nt := 4) (nRows := 4)
    (nOut := 5) 1 one_ne_zero one_ne_zero y x (fun _ ↦ Polynomial.X) (fun _ ↦ by simp)
    (fun _ ↦ 0) 1 (fun _ ↦ hd.symm) ⟨3, by omega⟩ (fun _ k ↦ by fin_cases k <;> simp)
    (fun _ k ↦ by fin_cases k <;> simp) (fun _ k ↦ by fin_cases k <;> simp)
  have h2 : directPointSourceField (fun _ τ ↦ τ) y x 1 3 = 1 / (4 * Real.pi) := by
    rw [directPointSourceField_def, Fin.sum_univ_one, hn]; field_simp [Real.pi_ne_zero]; ring
  exact ⟨by simpa [Polynomial.eval_X] using h1, h2⟩

/-- Non-vacuous witness for `advancedTimeDeriv1Scatter_eq_directDeriv1_of_poly` with
`K = 2`, `R = 3 / 2`, `δ = 1 / 2`, and `P(τ) = τ ^ 2`. -/
theorem advancedTimeDeriv1Scatter_poly_witness :
    let y : Fin 1 → Vec3 := fun _ ↦ 0
    let x : Vec3 := EuclideanSpace.single 0 (3 / 2 : ℝ)
    advancedTimeDeriv1Scatter (nRows := 4) 2 1 1 (fun s ↦ ‖x - y s‖) (fun _ ↦ 0) 1
        (fun (i : Fin 4) _ ↦ (i.1 : ℝ) ^ 2) (⟨4, by omega⟩ : Fin 5) =
      directPointSourceField (fun _ τ ↦ 2 * τ) y x 1 3 ∧
    directPointSourceField (fun _ τ ↦ 2 * τ) y x 1 3 = 1 / (2 * Real.pi) ∧
    directPointSourceField (fun _ τ ↦ 2 * τ) y x 1 3 ≠ 0 := by
  intro y x
  have hn : ‖x - y 0‖ = (3 / 2 : ℝ) := by simp [x, y, EuclideanSpace.single]
  have hd : delayStep 1 1 ‖x - y 0‖ = 1 := by rw [delayStep_def, hn]; norm_num
  have h1 := advancedTimeDeriv1Scatter_eq_directDeriv1_of_poly (ns := 1) (nt := 4) (nRows := 4)
    (nOut := 5) 2 one_ne_zero one_ne_zero y x (fun _ ↦ Polynomial.X ^ 2) (fun _ ↦ by simp)
    (fun _ ↦ 0) 1 (fun _ ↦ hd.symm) ⟨4, by omega⟩ (fun _ k ↦ by fin_cases k <;> simp)
    (fun _ k ↦ by fin_cases k <;> simp) (fun _ k ↦ by fin_cases k <;> simp)
  have hq : (fun (i : Fin 4) (_ : Fin 1) ↦ (i.1 : ℝ) ^ 2) =
      fun i _ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval ((i.1 : ℝ) * 1) := by ext; simp
  have h2 : directPointSourceField (fun _ τ ↦ 2 * τ) y x 1 3 = 1 / (2 * Real.pi) := by
    rw [directPointSourceField_def, Fin.sum_univ_one, hn]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨hq ▸ h1.trans ?_, h2, by rw [h2]; positivity⟩
  congr 1; { funext _ τ; simp [-mul_eq_mul_right_iff]; ring }; dsimp only; norm_num

/-- Non-vacuous witness for `advancedTimeDeriv2Scatter_eq_directDeriv2_of_poly` with
`K = 2`, `R = 3 / 2`, `δ = 1 / 2`, and `P(τ) = τ ^ 2`, verifying exact value `2 / (4π R)`. -/
theorem advancedTimeDeriv2Scatter_poly_witness :
    let y : Fin 1 → Vec3 := fun _ ↦ 0
    let x : Vec3 := EuclideanSpace.single 0 (3 / 2 : ℝ)
    advancedTimeDeriv2Scatter (nRows := 4) 2 1 1 (fun s ↦ ‖x - y s‖) (fun _ ↦ 0) 1
        (fun (i : Fin 4) _ ↦ (i.1 : ℝ) ^ 2) (⟨4, by omega⟩ : Fin 5) =
      directPointSourceField (fun _ _ ↦ (2 : ℝ)) y x 1 3 ∧
    directPointSourceField (fun _ _ ↦ (2 : ℝ)) y x 1 3 = 2 / (4 * Real.pi * (3 / 2)) ∧
    directPointSourceField (fun _ _ ↦ (2 : ℝ)) y x 1 3 = 1 / (3 * Real.pi) := by
  intro y x
  have hn : ‖x - y 0‖ = (3 / 2 : ℝ) := by simp [x, y, EuclideanSpace.single]
  have hd : delayStep 1 1 ‖x - y 0‖ = 1 := by rw [delayStep_def, hn]; norm_num
  have h1 := advancedTimeDeriv2Scatter_eq_directDeriv2_of_poly (ns := 1) (nt := 4) (nRows := 4)
    (nOut := 5) 2 one_ne_zero one_ne_zero y x (fun _ ↦ Polynomial.X ^ 2) (fun _ ↦ by simp)
    (fun _ ↦ 0) 1 (fun _ ↦ hd.symm) ⟨4, by omega⟩ (fun _ k ↦ by fin_cases k <;> simp)
    (fun _ k ↦ by fin_cases k <;> simp) (fun _ k ↦ by fin_cases k <;> simp)
  have hq : (fun (i : Fin 4) (_ : Fin 1) ↦ (i.1 : ℝ) ^ 2) =
      fun i _ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval ((i.1 : ℝ) * 1) := by ext; simp
  have h2 : directPointSourceField (fun _ _ ↦ (2 : ℝ)) y x 1 3 =
      2 / (4 * Real.pi * (3 / 2)) := by rw [directPointSourceField_def, Fin.sum_univ_one, hn]
  have h3 : directPointSourceField (fun _ _ ↦ (2 : ℝ)) y x 1 3 = 1 / (3 * Real.pi) := by
    rw [h2]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨hq ▸ h1.trans ?_, h2, h3⟩
  congr 1; { funext _ _; simp; norm_num }; dsimp only; norm_num

/-- Multi-source non-vacuous witness for `advancedTimeScatter_eq_directPointSourceField_of_poly`
with two sources at distinct distances `7 / 2` and `5 / 2` and distinct shifts `1` and `0`. -/
theorem advancedTimeScatter_multiSource_poly_witness :
    let y : Fin 2 → Vec3 := ![0, EuclideanSpace.single 0 1]
    let x : Vec3 := EuclideanSpace.single 0 (7 / 2 : ℝ)
    let nShift : Fin 2 → ℕ := ![1, 0]
    let P : Fin 2 → ℝ[X] := ![Polynomial.X, Polynomial.C 2]
    advancedTimeScatter (nRows := 4) 1 1 1 (fun s ↦ ‖x - y s‖) nShift 2
        (fun (i : Fin 4) s ↦ (P s).eval (i.1 : ℝ)) (⟨4, by omega⟩ : Fin 6) =
      directPointSourceField (fun s τ ↦ (P s).eval τ) y x 1 4 ∧
    directPointSourceField (fun s τ ↦ (P s).eval τ) y x 1 4 = 33 / (140 * Real.pi) ∧
    directPointSourceField (fun s τ ↦ (P s).eval τ) y x 1 4 ≠ 0 := by
  intro y x nShift P
  have hn0 : ‖x - y 0‖ = (7 / 2 : ℝ) := by
    simp [x, y, EuclideanSpace.single]
  have hn1 : ‖x - y 1‖ = (5 / 2 : ℝ) := by
    have hsub : x - y 1 = EuclideanSpace.single 0 (5 / 2 : ℝ) := by
      ext i
      fin_cases i <;> simp [x, y, EuclideanSpace.single]
      norm_num
    rw [hsub]
    simp [EuclideanSpace.single]
  have hShift : ∀ s : Fin 2, (2 + nShift s : ℤ) = delayStep 1 1 ‖x - y s‖ := fun s ↦ by
    fin_cases s
    · change (2 + nShift 0 : ℤ) = delayStep 1 1 ‖x - y 0‖
      rw [delayStep_def, hn0]; norm_num [nShift]
    · change (2 + nShift 1 : ℤ) = delayStep 1 1 ‖x - y 1‖
      rw [delayStep_def, hn1]; norm_num [nShift]
  have h1 := advancedTimeScatter_eq_directPointSourceField_of_poly (ns := 2) (nt := 4) (nRows := 4)
    (nOut := 6) 1 one_ne_zero one_ne_zero y x P
    (fun s ↦ by fin_cases s <;> simp [P])
    nShift 2 hShift ⟨4, by omega⟩
    (fun s k ↦ by fin_cases s <;> fin_cases k <;> simp [nShift])
    (fun s k ↦ by fin_cases s <;> fin_cases k <;> simp [nShift])
    (fun s k ↦ by fin_cases s <;> fin_cases k <;> simp [nShift])
  have hq : (fun (i : Fin 4) s ↦ (P s).eval (i.1 : ℝ)) =
      fun i s ↦ (P s).eval ((i.1 : ℝ) * 1) := by ext; simp
  have h2 : directPointSourceField (fun s τ ↦ (P s).eval τ) y x 1 4 =
      33 / (140 * Real.pi) := by
    rw [directPointSourceField_def, Fin.sum_univ_two, hn0, hn1]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_X, Polynomial.eval_C]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨hq ▸ h1.trans ?_, h2, by rw [h2]; positivity⟩
  congr 1; norm_num

/-! ### Unreversed $x = \delta$ (Section 2.1) vs. reversed $x = 1 - \delta$ (Algorithm 4) -/

/-- Unreversed $(K+1)$-point Lagrange propagation matrix using $\ell_k(\delta_s) / (4\pi R_s)$
evaluated directly at $x = \delta_s$ (Section 2.1, line 309). -/
@[expose] def unreversedLagrangeMatrix {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : Matrix (Fin nRows) (Fin ns) ℝ :=
  Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
    (Lagrange.basis Finset.univ (equidistantNodes K)
      ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩).eval (delayFrac dt c (R s)) /
      (4 * Real.pi * R s) else 0 else 0

theorem unreversedLagrangeMatrix_def {ns nRows : ℕ} (K : ℕ) (dt c : ℝ) (R : Fin ns → ℝ)
    (nShift : Fin ns → ℕ) : unreversedLagrangeMatrix (nRows := nRows) K dt c R nShift =
      Matrix.of fun r s ↦ if nShift s ≤ r.1 then if h2 : r.1 - nShift s ≤ K then
        (Lagrange.basis Finset.univ (equidistantNodes K)
          ⟨r.1 - nShift s, Nat.lt_succ_of_le h2⟩).eval (delayFrac dt c (R s)) /
          (4 * Real.pi * R s) else 0 else 0 := rfl

/-- Scatter-increment operator using the unreversed $x = \delta_s$ Lagrange weights. -/
@[expose] def unreversedLagrangeScatter {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : ℝ :=
  ∑ i : Fin nt, ∑ r : Fin nRows, if i.1 + nMin + r.1 = m.1 then
    (unreversedLagrangeMatrix (nRows := nRows) K dt c R nShift).mulVec (σ i) r else 0

/-- Elementwise equivalence between `unreversedLagrangeScatter` and the per-source scatter sum. -/
theorem unreversedLagrangeScatter_eq_source_sum {ns nt nRows nOut : ℕ} (K : ℕ) (dt c : ℝ)
    (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ) (σ : Fin nt → Fin ns → ℝ)
    (m : Fin nOut) : unreversedLagrangeScatter (nRows := nRows) K dt c R nShift nMin σ m =
      ∑ s : Fin ns, ∑ i : Fin nt, ∑ k : Fin (K + 1),
        if i.1 + nMin + nShift s + k.1 = m.1 ∧ nShift s + k.1 < nRows then
          (Lagrange.basis Finset.univ (equidistantNodes K) k).eval (delayFrac dt c (R s)) *
            σ i s / (4 * Real.pi * R s) else 0 :=
  matrixScatter_eq_source_sum K (unreversedLagrangeMatrix (nRows := nRows) K dt c R nShift)
    (fun s k ↦ (Lagrange.basis Finset.univ (equidistantNodes K) k).eval (delayFrac dt c (R s)))
    R nShift nMin σ m fun r s ↦ by rw [unreversedLagrangeMatrix_def, Matrix.of_apply]

/-- Exact retarded-time polynomial reproduction of `unreversedLagrangeScatter` at zero global
time shift `(m.1 : ℝ) * dt` (Section 2.1, line 309: interpolation at $x = \delta$). -/
theorem unreversedLagrangeScatter_eq_directPointSourceField_of_poly {ns nt nRows nOut : ℕ}
    (K : ℕ) {dt c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0) (y : Fin ns → Vec3) (x : Vec3)
    (P : Fin ns → ℝ[X]) (hP : ∀ s, (P s).natDegree ≤ K) (nShift : Fin ns → ℕ) (nMin : ℕ)
    (hShift : ∀ s, (nMin + nShift s : ℤ) = delayStep dt c ‖x - y s‖) (m : Fin nOut)
    (hm_ge : ∀ (s : Fin ns) (k : Fin (K + 1)), nMin + nShift s + k.1 ≤ m.1)
    (hm_lt : ∀ (s : Fin ns) (k : Fin (K + 1)), m.1 - (nMin + nShift s + k.1) < nt)
    (hRow : ∀ (s : Fin ns) (k : Fin (K + 1)), nShift s + k.1 < nRows) :
    unreversedLagrangeScatter (nRows := nRows) K dt c (fun s ↦ ‖x - y s‖) nShift nMin
        (fun (i : Fin nt) s ↦ (P s).eval ((i.1 : ℝ) * dt)) m =
      directPointSourceField (fun s τ ↦ (P s).eval τ) y x c ((m.1 : ℝ) * dt) := by
  rw [unreversedLagrangeScatter_eq_source_sum, scatter_poly_collapse K dt y x P _ nShift nMin m
      hm_ge hm_lt hRow, directPointSourceField_def]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (· / (4 * Real.pi * ‖x - y s‖)) ?_
  let L : ℝ[X] := Polynomial.C (((m.1 : ℝ) - (nMin : ℝ) - (nShift s : ℝ)) * dt) -
    Polynomial.C dt * Polynomial.X
  have hQ_node : ∀ k : Fin (K + 1), (P s).eval (((m.1 - (nMin + nShift s + k.1) : ℕ) : ℝ) * dt) =
      ((P s).comp L).eval (equidistantNodes K k) := fun k ↦ by
    have hsub : ((m.1 - (nMin + nShift s + k.1) : ℕ) : ℝ) =
        (m.1 : ℝ) - (nMin : ℝ) - (nShift s : ℝ) - (k.1 : ℝ) := by
      rw [Nat.cast_sub (hm_ge s k), Nat.cast_add, Nat.cast_add]; ring
    simp only [L, equidistantNodes_apply, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hsub]; congr 1; ring
  simp_rw [hQ_node]
  rw [show (∑ k : Fin (K + 1), (Lagrange.basis Finset.univ (equidistantNodes K) k).eval
      (delayFrac dt c ‖x - y s‖) * ((P s).comp L).eval (equidistantNodes K k)) =
      Lagrange.nodalReconstruct (equidistantNodes K)
        (fun k ↦ ((P s).comp L).eval (equidistantNodes K k)) (delayFrac dt c ‖x - y s‖) from by
    rw [Lagrange.nodalReconstruct_apply]; simp [smul_eq_mul],
    Lagrange.nodalReconstruct_eval_poly (injective_equidistantNodes K)
      (natDegree_sub_affine_comp_le (hP s) _ dt)]
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]; congr 1
  have hShiftR : (nMin : ℝ) + (nShift s : ℝ) = (delayStep dt c ‖x - y s‖ : ℝ) := by
    exact_mod_cast hShift s
  rw [delay_decomp_eq (mul_ne_zero hc hdt) ‖x - y s‖, ← hShiftR]; ring

/-- Non-vacuous witness for `unreversedLagrangeScatter_eq_directPointSourceField_of_poly` with
`K = 2`, `R = 3 / 2`, `δ = 1 / 2`, `P(τ) = τ ^ 2`, and zero-shift evaluation time `4`. -/
theorem unreversedLagrangeScatter_poly_witness :
    let y : Fin 1 → Vec3 := fun _ ↦ 0
    let x : Vec3 := EuclideanSpace.single 0 (3 / 2 : ℝ)
    unreversedLagrangeScatter (nRows := 4) 2 1 1 (fun s ↦ ‖x - y s‖) (fun _ ↦ 0) 1
        (fun (i : Fin 4) _ ↦ (i.1 : ℝ) ^ 2) (⟨4, by omega⟩ : Fin 5) =
      directPointSourceField (fun _ τ ↦ τ ^ 2) y x 1 4 ∧
    directPointSourceField (fun _ τ ↦ τ ^ 2) y x 1 4 = 25 / (24 * Real.pi) := by
  intro y x
  have hn : ‖x - y 0‖ = (3 / 2 : ℝ) := by simp [x, y, EuclideanSpace.single]
  have hd : delayStep 1 1 ‖x - y 0‖ = 1 := by rw [delayStep_def, hn]; norm_num
  have h1 := unreversedLagrangeScatter_eq_directPointSourceField_of_poly (ns := 1) (nt := 4)
    (nRows := 4) (nOut := 5) 2 one_ne_zero one_ne_zero y x (fun _ ↦ Polynomial.X ^ 2)
    (fun _ ↦ by simp) (fun _ ↦ 0) 1 (fun _ ↦ hd.symm) ⟨4, by omega⟩
    (fun _ k ↦ by fin_cases k <;> simp) (fun _ k ↦ by fin_cases k <;> simp)
    (fun _ k ↦ by fin_cases k <;> simp)
  have hq : (fun (i : Fin 4) (_ : Fin 1) ↦ (i.1 : ℝ) ^ 2) =
      fun i _ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval ((i.1 : ℝ) * 1) := by ext; simp
  have h2 : directPointSourceField (fun _ τ ↦ τ ^ 2) y x 1 4 = 25 / (24 * Real.pi) := by
    rw [directPointSourceField_def, Fin.sum_univ_one, hn]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨hq ▸ h1.trans (by congr 1; { funext _ _; simp }; dsimp only; norm_num), h2⟩

private theorem basis_rev_comp_sub_eq (K : ℕ) (k : Fin (K + 1)) :
    (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).comp
        (Polynomial.C (K : ℝ) - Polynomial.X) =
      Lagrange.basis Finset.univ (equidistantNodes K) k := by
  let B₁ : ℝ[X] := (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).comp
    (Polynomial.C (K : ℝ) - Polynomial.X)
  have hdeg₁ : B₁.degree < (Finset.univ : Finset (Fin (K + 1))).card := by
    have hnat_rev : (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).natDegree ≤ K :=
      Polynomial.natDegree_le_of_degree_le (by
        rw [Lagrange.degree_basis (injective_equidistantNodes K).injOn (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel])
    have hnat_B1 : B₁.natDegree ≤ K := by
      simpa [B₁] using natDegree_sub_affine_comp_le hnat_rev (K : ℝ) 1
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat_B1))
  have hinterp := (Lagrange.eq_interpolate (injective_equidistantNodes K).injOn hdeg₁).symm
  rw [Lagrange.interpolate_apply] at hinterp
  have heval : ∀ j : Fin (K + 1),
      B₁.eval (equidistantNodes K j) = if k = j then (1 : ℝ) else 0 := fun j ↦ by
    have hnat : (Fin.rev j : ℕ) = K - j.1 := by simp [Fin.val_rev]
    have hrevj : (K : ℝ) - equidistantNodes K j = equidistantNodes K (Fin.rev j) := by
      rw [equidistantNodes_apply, equidistantNodes_apply, hnat,
        Nat.cast_sub (Nat.lt_succ_iff.mp j.2)]
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, hrevj]
    split_ifs with hkj
    · subst hkj; exact Lagrange.eval_basis_self (injective_equidistantNodes K).injOn
        (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne (fun h ↦ hkj (Fin.rev_inj.mp h)) (Finset.mem_univ _)
  calc B₁ = ∑ i : Fin (K + 1), Polynomial.C (B₁.eval (equidistantNodes K i)) *
        Lagrange.basis Finset.univ (equidistantNodes K) i := hinterp.symm
    _ = ∑ i : Fin (K + 1),
        (if k = i then Lagrange.basis Finset.univ (equidistantNodes K) k else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [heval i]; split_ifs with h <;> simp [h]
    _ = Lagrange.basis Finset.univ (equidistantNodes K) k := by simp [Finset.sum_ite_eq]

/-- Symmetry between reversed weights at $K - x$ and unreversed weights at $x$: at $K = 1$,
`1 - δ = K - δ` gives zero global shift, whereas for $K \ge 2$, `1 - δ = K - ((K - 1) + δ)`
shifts the time origin to `(m - K + 1) * dt`. -/
theorem lagrangeInterpWeights_reflect_eq_unreversed (K : ℕ) (x : ℝ) (k : Fin (K + 1)) :
    lagrangeInterpWeights K ((K : ℝ) - x) k =
      (Lagrange.basis Finset.univ (equidistantNodes K) k).eval x := by
  have h := congrArg (Polynomial.eval x) (basis_rev_comp_sub_eq K k)
  simpa [lagrangeInterpWeights_apply, Polynomial.eval_comp] using h

/-- Reversing the node ordering negates the first-derivative weight, explaining why Algorithm 4's
reversed weights at $x = 1 - \delta$ enter with a positive sign when reproducing $\dot{q}$. -/
theorem lagrangeDeriv1Weights_reflect_eq_neg_unreversed (K : ℕ) (dt x : ℝ) (k : Fin (K + 1)) :
    lagrangeDeriv1Weights K dt ((K : ℝ) - x) k =
      -(dt⁻¹ * (Lagrange.basis Finset.univ (equidistantNodes K) k).derivative.eval x) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.derivative.eval x) (basis_rev_comp_sub_eq K k)
  simp only [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg,
    Polynomial.eval_one] at h
  rw [lagrangeDeriv1Weights_apply, ← h]; ring

/-- At order $K = 1$, unreversed `x = δ` scatter and reversed Algorithm 4 `x = 1 - δ` scatter
coincide identically. -/
theorem unreversedLagrangeScatter_eq_advancedTimeScatter_order_one {ns nt nRows nOut : ℕ}
    (dt c : ℝ) (R : Fin ns → ℝ) (nShift : Fin ns → ℕ) (nMin : ℕ)
    (σ : Fin nt → Fin ns → ℝ) (m : Fin nOut) :
    unreversedLagrangeScatter (nRows := nRows) 1 dt c R nShift nMin σ m =
      advancedTimeScatter (nRows := nRows) 1 dt c R nShift nMin σ m := by
  rw [unreversedLagrangeScatter_eq_source_sum, advancedTimeScatter_eq_source_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Lagrange.basis Finset.univ (equidistantNodes 1) k).eval (delayFrac dt c (R s)) =
      lagrangeInterpWeights 1 (1 - delayFrac dt c (R s)) k from
    (lagrangeInterpWeights_reflect_eq_unreversed 1 (delayFrac dt c (R s)) k).symm.trans
      (by norm_num)]

end Papers.arxiv_2506_04809
