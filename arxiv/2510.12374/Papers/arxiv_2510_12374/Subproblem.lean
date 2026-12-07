module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_12374.ExactPenalty

/-!
# Spectral and Polyhedral Bundle Subproblems and Minimax/QP Reformulations

This module formalizes the feasible-matrix families $\mathcal{W}, \mathcal{W}_1, \mathcal{W}_2,
\mathcal{W}_3, \mathcal{W}_4$ from Sections 2.3–2.4, their subset inclusions and lower-approximation
models, and the spectral and polyhedral minimax-to-QP reformulations (2.9)–(2.13)
(`jcm_template.tex:246–295`). The $\xi$-regularized QP subproblem (2.14) (`jcm_template.tex:300`),
its dual (2.15) (`jcm_template.tex:307`), Algorithm 3.1 (`jcm_template.tex:384`), and the
subproblem counterexamples live in `Papers.arxiv_2510_12374.RegularizedQP`.

## Main declarations

- `Papers.arxiv_2510_12374.penaltyTraceBall`: $\mathcal{W} = \{X \in \mathbb{S}_+^n :
  \mathrm{Tr}(X) \le \rho\}$.
- `Papers.arxiv_2510_12374.spectralBundleSet1`,
  `Papers.arxiv_2510_12374.spectralBundleSet2`,
  `Papers.arxiv_2510_12374.spectralLowerApproxModel`,
  `Papers.arxiv_2510_12374.spectralMinimax_saddle_value`:
  $\mathcal{W}_1 \subset \mathcal{W}_2 \subset \mathcal{W}$ and spectral minimax saddle-point
  identity ((2.9), Section 2.3, `jcm_template.tex:246–254`).
- `Papers.arxiv_2510_12374.polyhedralBundleSet3`,
  `Papers.arxiv_2510_12374.polyhedralBundleSet4`,
  `Papers.arxiv_2510_12374.polyhedralBundleMatrix`:
  $\mathcal{W}_3 \subset \mathcal{W}_4 \subset \mathcal{W}$ (Section 2.4).
- `Papers.arxiv_2510_12374.lowerApproxModel`: lower model
  $F_{\mathcal{W}_4}(y) = -b^T y + \max_{u \ge 0, \mathbf{1}^T u \le \rho} (B^T y - a)^T u$
  satisfying $F_{\mathcal{W}_4}(y) \le F(y)$ everywhere.
- `Papers.arxiv_2510_12374.polyhedralQPObj`,
  `Papers.arxiv_2510_12374.proximal_lowerApprox_eq_of_qp_min`,
  `Papers.arxiv_2510_12374.polyhedral_subproblem_min_eq_qp`,
  `Papers.arxiv_2510_12374.exists_min_polyhedralQPObj`: QP reformulation ((2.10)–(2.13),
  `jcm_template.tex:262–295`) and minimax exchange on the compact simplex
  $\{u \in \mathbb{R}_{\ge 0}^{l+1} : \sum u_i \le \rho\}$.

## Source correspondence

Formalizes Sections 2.3–2.4 of `arXiv:2510.12374v1`:
- Section 2.3 (`jcm_template.tex:223–255`): `penaltyTraceBall`, `spectralBundleSet1`,
  `spectralBundleSet2`, `spectralBundleSet1_subset_two`, `spectralBundleSet2_subset_ball`,
  `spectralLowerApproxModel`, `spectralMinimax_saddle_value`.
- Section 2.4 (`jcm_template.tex:256–296`):
  `polyhedralBundleSet3`, `polyhedralBundleSet4`, `polyhedralBundleSet3_subset_four`,
  `polyhedralBundleSet4_subset_ball`, `lowerApproxModel`, `lowerApproxModel_le_dualPenalty`,
  `proximal_lowerApprox_eq_of_qp_min`, `polyhedral_subproblem_min_eq_qp`,
  `exists_min_polyhedralQPObj`.

## Formalization Notes

In `arXiv:2510.12374v1`, the final equalities in (2.9) (`jcm_template.tex:252`), (2.10)
(`jcm_template.tex:269`), and `jcm_template.tex:287` omit the leading minus sign (and constant
shift $-\langle b, y\rangle - \frac{t}{2}\|b\|^2$ on line 287) after negating the inner maximum to
a minimization problem. `spectralMinimax_saddle_value` and `polyhedral_subproblem_min_eq_qp` prove
the exact signed/shifted equalities; see `README.md#formalization-notes` and
`subproblem_literal_sign_shift_counterexample` in `RegularizedQP.lean`.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_12374

/-! ### 1. Matrix bundle families W, W_1, W_2, W_3, W_4 -/

section BundleSets

variable {n : ℕ}

/-- Full trace-bounded PSD matrix family
$\mathcal{W} = \{X \in \mathbb{S}_+^n : \mathrm{Tr}(X) \le \rho\}$. -/
def penaltyTraceBall (n : ℕ) (ρ : ℝ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ ρ}

/-- Definitional equality for `Papers.arxiv_2510_12374.penaltyTraceBall`. -/
lemma penaltyTraceBall_def (n : ℕ) (ρ : ℝ) :
    penaltyTraceBall n ρ =
      {X : Matrix.SymmFrobenius (Fin n) | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ ρ} := by rfl

/-- Membership characterization for `Papers.arxiv_2510_12374.penaltyTraceBall`. -/
@[simp, grind =] lemma mem_penaltyTraceBall_iff {ρ : ℝ} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ penaltyTraceBall n ρ ↔ X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ ρ := by rfl

/-- Helper bundling $P S P^T \in \mathbb{S}^n$ from $P \in \mathbb{R}^{n \times r}$ and
$S \in \mathbb{S}^r$. -/
noncomputable def conjSymm {r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix.SymmFrobenius (Fin r)) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (P * S.toMatrix * Pᵀ) <| by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      S.transpose_toMatrix, Matrix.mul_assoc]

/-- Definitional matrix formula for `Papers.arxiv_2510_12374.conjSymm`. -/
@[simp, grind =] lemma toMatrix_conjSymm {r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix.SymmFrobenius (Fin r)) :
    (conjSymm P S).toMatrix = P * S.toMatrix * Pᵀ := by rfl

lemma conjSymm_posSemidef {r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S : Matrix.SymmFrobenius (Fin r)} (hS : S.toMatrix.PosSemidef) :
    (conjSymm P S).toMatrix.PosSemidef := by
  rw [toMatrix_conjSymm]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same P

lemma trace_conjSymm_eq_of_transpose_mul {r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : Pᵀ * P = 1) (S : Matrix.SymmFrobenius (Fin r)) :
    (conjSymm P S).toMatrix.trace = S.toMatrix.trace := by
  rw [toMatrix_conjSymm, Matrix.trace_mul_cycle, hP, Matrix.one_mul]

/-- Spectral-bundle set
$\mathcal{W}_1 = \{P S P^T : S \in \mathbb{S}_+^r, \mathrm{Tr}(S) \le \rho\}$
for a fixed orthonormal matrix `P` (`Pᵀ * P = 1`). -/
@[expose] def spectralBundleSet1 {r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) (ρ : ℝ) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∃ S : Matrix.SymmFrobenius (Fin r),
    S.toMatrix.PosSemidef ∧ S.toMatrix.trace ≤ ρ ∧ X = conjSymm P S}

/-- Extended spectral-bundle set
$\mathcal{W}_2 = \{\eta W + P S P^T : \eta \ge 0, S \in \mathbb{S}_+^r,
\eta + \mathrm{Tr}(S) \le \rho\}$. -/
@[expose] def spectralBundleSet2 {r : ℕ} (W : Matrix.SymmFrobenius (Fin n))
    (P : Matrix (Fin n) (Fin r) ℝ) (ρ : ℝ) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∃ (η : ℝ) (S : Matrix.SymmFrobenius (Fin r)),
    0 ≤ η ∧ S.toMatrix.PosSemidef ∧ η + S.toMatrix.trace ≤ ρ ∧
      X = η • W + conjSymm P S}

/-- Inclusion $\mathcal{W}_1 \subset \mathcal{W}_2$. -/
theorem spectralBundleSet1_subset_two {r : ℕ} (W : Matrix.SymmFrobenius (Fin n))
    (P : Matrix (Fin n) (Fin r) ℝ) (ρ : ℝ) :
    spectralBundleSet1 P ρ ⊆ spectralBundleSet2 W P ρ := by
  rintro X ⟨S, hS, hStr, rfl⟩
  exact ⟨0, S, le_rfl, hS, by linarith, by simp⟩

/-- Inclusion $\mathcal{W}_2 \subset \mathcal{W}$ whenever $W \succeq 0$, $\mathrm{Tr}(W) = 1$,
and $P^T P = I$ (in fact $\mathrm{Tr}(W) \le 1$ suffices). -/
theorem spectralBundleSet2_subset_ball {r : ℕ}
    {W : Matrix.SymmFrobenius (Fin n)} (hWpsd : W.toMatrix.PosSemidef)
    (hWtr : W.toMatrix.trace ≤ 1) {P : Matrix (Fin n) (Fin r) ℝ} (hP : Pᵀ * P = 1) (ρ : ℝ) :
    spectralBundleSet2 W P ρ ⊆ penaltyTraceBall n ρ := by
  rintro X ⟨η, S, hη, hSpsd, hsum, rfl⟩
  refine ⟨(hWpsd.smul hη).add (conjSymm_posSemidef P hSpsd), ?_⟩
  rw [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_conjSymm_eq_of_transpose_mul hP S]
  nlinarith

/-- Spectral bundle lower approximation model ((2.9), `jcm_template.tex:246–254`):
$F_{\mathcal{W}_2}(y) = -b^T y + \sup_{X \in \mathcal{W}_2} \langle X, \mathcal{A}^T y - C \rangle$.
-/
noncomputable def spectralLowerApproxModel {m r : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Matrix (Fin n) (Fin r) ℝ) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -⟪b, y⟫_ℝ + sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦
    ⟪X, A.adjoint y - C⟫_ℝ) '' spectralBundleSet2 W P ρ)

/-- Definitional formula for `Papers.arxiv_2510_12374.spectralLowerApproxModel`. -/
lemma spectralLowerApproxModel_def {m r : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Matrix (Fin n) (Fin r) ℝ) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    spectralLowerApproxModel A b C W P ρ y =
      -⟪b, y⟫_ℝ + sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦
        ⟪X, A.adjoint y - C⟫_ℝ) '' spectralBundleSet2 W P ρ) := by rfl

private lemma convex_spectralBundleSet2 {r : ℕ}
    (W : Matrix.SymmFrobenius (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) (ρ : ℝ) :
    Convex ℝ (spectralBundleSet2 W P ρ) := by
  rintro _ ⟨η₁, S₁, hη₁, hS₁, hsum₁, rfl⟩ _ ⟨η₂, S₂, hη₂, hS₂, hsum₂, rfl⟩ a b ha hb hab
  refine ⟨a * η₁ + b * η₂, a • S₁ + b • S₂, by positivity,
    (hS₁.smul ha).add (hS₂.smul hb), ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hsum₁ ha
    have h2 := mul_le_mul_of_nonneg_left hsum₂ hb
    calc a * η₁ + b * η₂ + (a * S₁.toMatrix.trace + b * S₂.toMatrix.trace)
        = a * (η₁ + S₁.toMatrix.trace) + b * (η₂ + S₂.toMatrix.trace) := by ring
      _ ≤ a * ρ + b * ρ := add_le_add h1 h2
      _ = (a + b) * ρ := by ring
      _ = ρ := by rw [hab, one_mul]
  · ext i j
    simp only [map_add, map_smul, toMatrix_conjSymm, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Spectral bundle minimax saddle-point identity ((2.9), `jcm_template.tex:246–254`)**: for
`0 < t`, `W ⪰ 0` with `Tr(W) ≤ 1`, and orthonormal columns `Pᵀ * P = 1`, if
`WStar ∈ spectralBundleSet2 W P ρ` minimizes the quadratic SDP objective
`X ↦ (t / 2) * ‖A X - b‖ ^ 2 + ⟪X, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ`, then
`zStar = y + t • (b - A WStar)` minimizes `z ↦ spectralLowerApproxModel ... z + ‖z - y‖^2 / (2 t)`
and achieves the exact negated quadratic SDP minimum value. -/
theorem spectralMinimax_saddle_value {m r : ℕ} [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C W : Matrix.SymmFrobenius (Fin n)}
    {P : Matrix (Fin n) (Fin r) ℝ} {ρ t : ℝ} (ht : 0 < t)
    (hWpsd : W.toMatrix.PosSemidef) (hWtr : W.toMatrix.trace ≤ 1) (hP : Pᵀ * P = 1)
    {y : EuclideanSpace ℝ (Fin m)} {WStar : Matrix.SymmFrobenius (Fin n)}
    (hWStar : WStar ∈ spectralBundleSet2 W P ρ)
    (hmin : ∀ X ∈ spectralBundleSet2 W P ρ,
      (t / 2) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ ≤
        (t / 2) * ‖A X - b‖ ^ 2 + ⟪X, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ) :
    let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - A WStar)
    (∀ z : EuclideanSpace ℝ (Fin m),
      spectralLowerApproxModel A b C W P ρ zStar + (1 / (2 * t)) * ‖zStar - y‖ ^ 2 ≤
        spectralLowerApproxModel A b C W P ρ z + (1 / (2 * t)) * ‖z - y‖ ^ 2) ∧
    (spectralLowerApproxModel A b C W P ρ zStar + (1 / (2 * t)) * ‖zStar - y‖ ^ 2 =
      -((t / 2) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ)) := by
  let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - A WStar)
  have hvar : ∀ X ∈ spectralBundleSet2 W P ρ,
      ⟪X, A.adjoint zStar - C⟫_ℝ ≤ ⟪WStar, A.adjoint zStar - C⟫_ℝ := by
    intro X hX
    let φ : ℝ → ℝ := fun s ↦
      let Xs := (1 - s) • WStar + s • X
      (t / 2) * ‖A Xs - b‖ ^ 2 + ⟪Xs, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ
    have hge0 : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ (φ s - φ 0) / s := fun s hs0 hs1 ↦ by
      have hmem : (1 - s) • WStar + s • X ∈ spectralBundleSet2 W P ρ :=
        convex_spectralBundleSet2 W P ρ hWStar hX (sub_nonneg.mpr hs1) hs0.le (by ring)
      have hle := hmin _ hmem
      have h0 : φ 0 = (t / 2) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ := by
        simp [φ]
      exact div_nonneg (by rw [h0]; exact sub_nonneg.mpr hle) hs0.le
    have hexpand : ∀ s : ℝ, φ s - φ 0 =
        s * (t * ⟪A WStar - b, A (X - WStar)⟫_ℝ + ⟪X - WStar, C - A.adjoint y⟫_ℝ) +
        s ^ 2 * ((t / 2) * ‖A (X - WStar)‖ ^ 2) := fun s ↦ by
      have hcomb : (1 - s) • WStar + s • X = WStar + s • (X - WStar) := by module
      have hAcomb : A ((1 - s) • WStar + s • X) - b =
          (A WStar - b) + s • A (X - WStar) := by
        rw [hcomb, map_add, map_smul]; abel
      dsimp only [φ]
      rw [hAcomb, hcomb, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      ring
    have hderiv_nn : 0 ≤ t * ⟪A WStar - b, A (X - WStar)⟫_ℝ + ⟪X - WStar, C - A.adjoint y⟫_ℝ := by
      have hdiv : ∀ s : ℝ, 0 < s → s ≤ 1 →
          0 ≤ (t * ⟪A WStar - b, A (X - WStar)⟫_ℝ + ⟪X - WStar, C - A.adjoint y⟫_ℝ) +
            s * ((t / 2) * ‖A (X - WStar)‖ ^ 2) := fun s hs0 hs1 ↦ by
        have h1 := hge0 s hs0 hs1
        rw [hexpand s] at h1
        have heq : (s * (t * ⟪A WStar - b, A (X - WStar)⟫_ℝ + ⟪X - WStar, C - A.adjoint y⟫_ℝ) +
              s ^ 2 * ((t / 2) * ‖A (X - WStar)‖ ^ 2)) / s =
            (t * ⟪A WStar - b, A (X - WStar)⟫_ℝ + ⟪X - WStar, C - A.adjoint y⟫_ℝ) +
              s * ((t / 2) * ‖A (X - WStar)‖ ^ 2) := by
          field_simp [hs0.ne']
        rwa [heq] at h1
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let s := min 1 (ε / ((t / 2) * ‖A (X - WStar)‖ ^ 2 + 1))
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ ε / ((t / 2) * ‖A (X - WStar)‖ ^ 2 + 1) := min_le_right _ _
      have hb : s * ((t / 2) * ‖A (X - WStar)‖ ^ 2) ≤ ε := by
        have h1 : s * ((t / 2) * ‖A (X - WStar)‖ ^ 2 + 1) ≤ ε :=
          (le_div_iff₀ (by positivity)).mp hs2
        have h2 : s * ((t / 2) * ‖A (X - WStar)‖ ^ 2) ≤
            s * ((t / 2) * ‖A (X - WStar)‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs0.le
        exact h2.trans h1
      linarith [hdiv s hs0 hs1]
    have hrew : ⟪X - WStar, A.adjoint zStar - C⟫_ℝ =
        -(t * ⟪A WStar - b, A (X - WStar)⟫_ℝ + ⟪X - WStar, C - A.adjoint y⟫_ℝ) := by
      have hadj : ⟪X - WStar, A.adjoint zStar⟫_ℝ = ⟪A (X - WStar), zStar⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right A _ zStar
      have hadj_y : ⟪X - WStar, A.adjoint y⟫_ℝ = ⟪A (X - WStar), y⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right A _ y
      rw [inner_sub_right, inner_sub_right, hadj, hadj_y]
      dsimp only [zStar]
      rw [inner_add_right, inner_smul_right, inner_sub_right,
        real_inner_comm (A (X - WStar)) (A WStar - b), inner_sub_right]
      ring
    rw [inner_sub_left] at hrew
    linarith
  have hsup_zStar : sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦
      ⟪X, A.adjoint zStar - C⟫_ℝ) '' spectralBundleSet2 W P ρ) =
      ⟪WStar, A.adjoint zStar - C⟫_ℝ := by
    have hbdd : BddAbove ((fun X : Matrix.SymmFrobenius (Fin n) ↦
        ⟪X, A.adjoint zStar - C⟫_ℝ) '' spectralBundleSet2 W P ρ) :=
      ⟨⟪WStar, A.adjoint zStar - C⟫_ℝ, by rintro _ ⟨X, hX, rfl⟩; exact hvar X hX⟩
    exact le_antisymm
      (csSup_le ⟨_, ⟨WStar, hWStar, rfl⟩⟩ (by rintro _ ⟨X, hX, rfl⟩; exact hvar X hX))
      (le_csSup hbdd ⟨WStar, hWStar, rfl⟩)
  have hval_zStar : spectralLowerApproxModel A b C W P ρ zStar =
      -⟪b, zStar⟫_ℝ + ⟪WStar, A.adjoint zStar - C⟫_ℝ := by
    rw [spectralLowerApproxModel_def, hsup_zStar]
  have hsaddle_val : spectralLowerApproxModel A b C W P ρ zStar +
      (1 / (2 * t)) * ‖zStar - y‖ ^ 2 =
      -((t / 2) * ‖A WStar - b‖ ^ 2 + ⟪WStar, C - A.adjoint y⟫_ℝ + ⟪b, y⟫_ℝ) := by
    rw [hval_zStar]
    have hzsub : zStar - y = t • (b - A WStar) := by dsimp [zStar]; abel
    have hnorm : ‖zStar - y‖ ^ 2 = t ^ 2 * ‖A WStar - b‖ ^ 2 := by
      rw [hzsub, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, norm_sub_rev]
    have hadj_z : ⟪WStar, A.adjoint zStar⟫_ℝ = ⟪A WStar, zStar⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right A WStar zStar
    have hadj_y : ⟪WStar, A.adjoint y⟫_ℝ = ⟪A WStar, y⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right A WStar y
    rw [hnorm, inner_sub_right, inner_sub_right, hadj_z, hadj_y]
    have hlin : -⟪b, zStar⟫_ℝ + ⟪A WStar, zStar⟫_ℝ =
        (-⟪b, y⟫_ℝ + ⟪A WStar, y⟫_ℝ) - t * ‖A WStar - b‖ ^ 2 := by
      dsimp only [zStar]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_right, inner_sub_right, real_inner_comm (A WStar) b]
      ring
    have h1 : (1 / (2 * t)) * (t ^ 2 * ‖A WStar - b‖ ^ 2) = (t / 2) * ‖A WStar - b‖ ^ 2 := by
      field_simp [ht.ne']
    linarith
  refine ⟨fun z ↦ ?_, hsaddle_val⟩
  have hbdd_z : BddAbove ((fun X : Matrix.SymmFrobenius (Fin n) ↦
      ⟪X, A.adjoint z - C⟫_ℝ) '' spectralBundleSet2 W P ρ) := by
    refine ⟨ρ * maxEigPos (A.adjoint z - C), ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    have hball := spectralBundleSet2_subset_ball hWpsd hWtr hP ρ hX
    calc ⟪X, A.adjoint z - C⟫_ℝ
        ≤ maxEig (A.adjoint z - C) * X.toMatrix.trace := inner_le_maxEig_mul_trace hball.1 _
      _ ≤ maxEigPos (A.adjoint z - C) * X.toMatrix.trace :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hball.1.trace_nonneg
      _ ≤ maxEigPos (A.adjoint z - C) * ρ :=
          mul_le_mul_of_nonneg_left hball.2 (le_max_right _ _)
      _ = ρ * maxEigPos (A.adjoint z - C) := mul_comm _ _
  have hlower_z : -⟪b, z⟫_ℝ + ⟪WStar, A.adjoint z - C⟫_ℝ ≤
      spectralLowerApproxModel A b C W P ρ z := by
    rw [spectralLowerApproxModel_def]
    exact add_le_add_right (le_csSup hbdd_z ⟨WStar, hWStar, rfl⟩) _
  have hquad_id :
      (-⟪b, z⟫_ℝ + ⟪WStar, A.adjoint z - C⟫_ℝ + (1 / (2 * t)) * ‖z - y‖ ^ 2) -
        (-⟪b, zStar⟫_ℝ + ⟪WStar, A.adjoint zStar - C⟫_ℝ + (1 / (2 * t)) * ‖zStar - y‖ ^ 2) =
      (1 / (2 * t)) * ‖z - zStar‖ ^ 2 := by
    have hdiff_y : z - y = (z - zStar) + (zStar - y) := by abel
    have hzsub : zStar - y = t • (b - A WStar) := by dsimp [zStar]; abel
    have hadj_z : ⟪WStar, A.adjoint z⟫_ℝ = ⟪A WStar, z⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right A WStar z
    have hadj_zS : ⟪WStar, A.adjoint zStar⟫_ℝ = ⟪A WStar, zStar⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right A WStar zStar
    rw [inner_sub_right, inner_sub_right, hadj_z, hadj_zS, hdiff_y, norm_add_sq_real, hzsub,
      inner_smul_right, inner_sub_right, real_inner_comm b (z - zStar),
      real_inner_comm (A WStar) (z - zStar), inner_sub_right, inner_sub_right]
    have hcomb : (1 / (2 * t)) * (‖z - zStar‖ ^ 2 +
          2 * (t * (⟪b, z⟫_ℝ - ⟪b, zStar⟫_ℝ - (⟪A WStar, z⟫_ℝ - ⟪A WStar, zStar⟫_ℝ))) +
          ‖t • (b - A WStar)‖ ^ 2) - (1 / (2 * t)) * ‖t • (b - A WStar)‖ ^ 2 =
        (1 / (2 * t)) * ‖z - zStar‖ ^ 2 +
          (⟪b, z⟫_ℝ - ⟪b, zStar⟫_ℝ - (⟪A WStar, z⟫_ℝ - ⟪A WStar, zStar⟫_ℝ)) := by
      field_simp [ht.ne']; ring
    linarith
  have hnn : 0 ≤ (1 / (2 * t)) * ‖z - zStar‖ ^ 2 := by positivity
  linarith

/-- Symmetric matrix combined from aggregate matrix $W$ and active columns $P = [v_1, \dots, v_l]$:
$\eta W + \sum_{j=1}^l x_j v_j v_j^T = \eta W + P \mathrm{diag}(x) P^T$. -/
noncomputable def polyhedralBundleMatrix {l : ℕ}
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x : Fin l → ℝ) : Matrix.SymmFrobenius (Fin n) :=
  η • W + ∑ j : Fin l, x j • Matrix.SymmFrobenius.outerSelf (P j)

/-- Definitional formula for `Papers.arxiv_2510_12374.polyhedralBundleMatrix`. -/
lemma polyhedralBundleMatrix_def {l : ℕ}
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x : Fin l → ℝ) :
    polyhedralBundleMatrix W P η x =
      η • W + ∑ j : Fin l, x j • Matrix.SymmFrobenius.outerSelf (P j) := by rfl

lemma polyhedralBundleMatrix_toMatrix {l : ℕ}
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x : Fin l → ℝ) :
    (polyhedralBundleMatrix W P η x).toMatrix =
      η • W.toMatrix +
        (Matrix.of fun i j ↦ (P j).ofLp i) * Matrix.diagonal x *
          (Matrix.of fun i j ↦ (P j).ofLp i)ᵀ := by
  ext i k
  simp only [polyhedralBundleMatrix_def, map_add, map_smul, map_sum, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  simp only [mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hin : (∑ a : Fin l, if a = j then (P a).ofLp i * x a else 0) = (P j).ofLp i * x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hin]
  ring

lemma trace_outerSelf_eq_norm_sq (v : EuclideanSpace ℝ (Fin n)) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix.trace = ‖v‖ ^ 2 := by
  have hsq := EuclideanSpace.norm_sq_eq v
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  simpa [Real.norm_eq_abs, sq_abs, sq] using hsq.symm

lemma trace_polyhedralBundleMatrix {l : ℕ}
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x : Fin l → ℝ) :
    (polyhedralBundleMatrix W P η x).toMatrix.trace =
      η * W.toMatrix.trace + ∑ j : Fin l, x j * ‖P j‖ ^ 2 := by
  rw [polyhedralBundleMatrix_def, map_add, map_smul, map_sum, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Matrix.trace_smul, smul_eq_mul, trace_outerSelf_eq_norm_sq]

/-- Polyhedral bundle matrix set without historical aggregate term:
$\mathcal{W}_3 = \{\sum_{j=1}^l x_j v_j v_j^T : x \ge 0, \sum x_j \le \rho\}$. -/
@[expose] def polyhedralBundleSet3 {l : ℕ} (P : Fin l → EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∃ x : Fin l → ℝ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j ≤ ρ) ∧
    X = polyhedralBundleMatrix 0 P 0 x}

/-- Polyhedral bundle matrix set with historical aggregate term:
$\mathcal{W}_4 = \{\eta W + \sum_{j=1}^l x_j v_j v_j^T : \eta \ge 0, x \ge 0,
\eta + \sum x_j \le \rho\}$. -/
@[expose] def polyhedralBundleSet4 {l : ℕ} (W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | ∃ (η : ℝ) (x : Fin l → ℝ), 0 ≤ η ∧ (∀ j, 0 ≤ x j) ∧ η + (∑ j, x j) ≤ ρ ∧
    X = polyhedralBundleMatrix W P η x}

/-- Inclusion $\mathcal{W}_3 \subset \mathcal{W}_4$. -/
theorem polyhedralBundleSet3_subset_four {l : ℕ} (W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    polyhedralBundleSet3 P ρ ⊆ polyhedralBundleSet4 W P ρ := by
  rintro X ⟨x, hx0, hxsum, rfl⟩
  refine ⟨0, x, le_rfl, hx0, by linarith, ?_⟩
  simp [polyhedralBundleMatrix_def]

/-- Inclusion $\mathcal{W}_4 \subset \mathcal{W}$ whenever $W \succeq 0$, $\mathrm{Tr}(W) \le 1$,
and each column $v_j$ of $P$ satisfies $\|v_j\|_2 \le 1$ (unit-normalized columns in the paper). -/
theorem polyhedralBundleSet4_subset_ball {l : ℕ}
    {W : Matrix.SymmFrobenius (Fin n)} (hWpsd : W.toMatrix.PosSemidef)
    (hWtr : W.toMatrix.trace ≤ 1)
    {P : Fin l → EuclideanSpace ℝ (Fin n)} (hP : ∀ j, ‖P j‖ ≤ 1) (ρ : ℝ) :
    polyhedralBundleSet4 W P ρ ⊆ penaltyTraceBall n ρ := by
  rintro X ⟨η, x, hη, hx0, hsum, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [polyhedralBundleMatrix_def, map_add, map_smul, map_sum]
    refine (hWpsd.smul hη).add ?_
    refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
    rw [map_smul]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf (P j)).smul (hx0 j)
  · rw [trace_polyhedralBundleMatrix]
    have hW_bound : η * W.toMatrix.trace ≤ η := by nlinarith
    have hP_bound : ∑ j : Fin l, x j * ‖P j‖ ^ 2 ≤ ∑ j : Fin l, x j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : ‖P j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (P j), hP j]
      nlinarith [hx0 j]
    linarith

end BundleSets

/-! ### 2. Polyhedral lower approximation model and QP reformulation ((2.10)–(2.13)) -/

section PolyhedralSubproblem

variable {m n l : ℕ}

/-- Combined data vector $a = [\langle C, W \rangle; \langle C, v_1 v_1^T \rangle; \dots]$ of
length $1 + l$. -/
noncomputable def polyhedralDataVec
    (C W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (l + 1)) :=
  WithLp.toLp 2 fun i ↦ Fin.cases ⟪C, W⟫_ℝ (fun j ↦ ⟪C, Matrix.SymmFrobenius.outerSelf (P j)⟫_ℝ) i

/-- Combined constraint-image columns $B = [\mathcal{A}(W), \mathcal{A}(v_1 v_1^T), \dots]$ as a
linear map $\mathbb{R}^{l+1} \to \mathbb{R}^m$ (columns indexed by `Fin (l + 1)`). -/
@[expose] noncomputable def polyhedralDataOp
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun u := u.ofLp 0 • A W + ∑ j : Fin l, u.ofLp j.succ • A (Matrix.SymmFrobenius.outerSelf (P j))
  map_add' u₁ u₂ := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      smul_add, RingHom.id_apply]
  cont := by
    refine Continuous.add ?_ ?_
    · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const
    · exact continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j.succ).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const

@[simp, grind =] lemma polyhedralDataVec_zero
    (C W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n)) :
    (polyhedralDataVec C W P).ofLp 0 = ⟪C, W⟫_ℝ := by rfl

@[simp, grind =] lemma polyhedralDataVec_succ
    (C W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n)) (j : Fin l) :
    (polyhedralDataVec C W P).ofLp j.succ = ⟪C, Matrix.SymmFrobenius.outerSelf (P j)⟫_ℝ := by
  simp [polyhedralDataVec]

/-- Exact linearity bridge: pairing `u` against `polyhedralDataVec` and `polyhedralDataOp` matches
applying `C` and `A` to `polyhedralBundleMatrix W P (u 0) (fun j ↦ u j.succ)`. -/
theorem inner_polyhedralDataVec_eq
    (C W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (l + 1))) :
    ⟪polyhedralDataVec C W P, u⟫_ℝ =
      ⟪C, polyhedralBundleMatrix W P (u.ofLp 0) (fun j ↦ u.ofLp j.succ)⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, polyhedralBundleMatrix_def, inner_add_right,
    inner_smul_right, inner_sum]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, polyhedralDataVec_zero,
    polyhedralDataVec_succ, inner_smul_right]

theorem polyhedralDataOp_apply_eq
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Matrix.SymmFrobenius (Fin n)) (P : Fin l → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (l + 1))) :
    polyhedralDataOp A W P u =
      A (polyhedralBundleMatrix W P (u.ofLp 0) (fun j ↦ u.ofLp j.succ)) := by
  change u.ofLp 0 • A W + ∑ j : Fin l, u.ofLp j.succ • A (Matrix.SymmFrobenius.outerSelf (P j)) =
    A (u.ofLp 0 • W + ∑ j : Fin l, u.ofLp j.succ • Matrix.SymmFrobenius.outerSelf (P j))
  rw [map_add, map_smul, map_sum]
  refine congrArg (u.ofLp 0 • A W + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_smul]

/-- Compact simplex feasible domain for $u = [\eta; x] \in \mathbb{R}^{l+1}$:
$\{u \in \mathbb{R}_{\ge 0}^{l+1} : \sum_i u_i \le \rho\}$. -/
@[expose] def simplexBall (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | (∀ i : Fin d, 0 ≤ u.ofLp i) ∧ ∑ i : Fin d, u.ofLp i ≤ ρ}

/-- Convexity and compactness of `simplexBall d ρ` for `0 ≤ ρ`. -/
theorem isCompact_and_convex_simplexBall (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsCompact (simplexBall d ρ) ∧ Convex ℝ (simplexBall d ρ) ∧ (simplexBall d ρ).Nonempty := by
  have hconv : Convex ℝ (simplexBall d ρ) := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hu.2, hv.2]
  have hclosed : IsClosed (simplexBall d ρ) := by
    have h1 : IsClosed {u : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ u.ofLp i} := by
      rw [show {u : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ u.ofLp i} =
          ⋂ i : Fin d, {u : EuclideanSpace ℝ (Fin d) | 0 ≤ u.ofLp i} from by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
    have h2 : IsClosed {u : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, u.ofLp i ≤ ρ} :=
      isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (simplexBall d ρ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨ρ, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u‖ ^ 2 ≤ ρ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖u.ofLp i‖ ^ 2
          = ∑ i : Fin d, u.ofLp i ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        _ ≤ (∑ i : Fin d, u.ofLp i) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hu.1 i
        _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hu.1 i) hu.2 2
    exact (sq_le_sq₀ (norm_nonneg u) hρ).mp hsq
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩, hconv,
    ⟨0, fun _ ↦ le_rfl, by simp [hρ]⟩⟩

/-- Polyhedral lower approximation model
$F_{\mathcal{W}_4}(y) = -b^T y + \sup_{X \in \mathcal{W}_4} \langle X, \mathcal{A}^T y - C \rangle
= -b^T y + \sup_{u \ge 0, \mathbf{1}^T u \le \rho}
\langle \mathcal{A}(X(u)), y \rangle - \langle C, X(u) \rangle$. -/
noncomputable def lowerApproxModel
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -⟪b, y⟫_ℝ +
    sSup ((fun u : EuclideanSpace ℝ (Fin (l + 1)) ↦
      ⟪polyhedralDataOp A W P u, y⟫_ℝ - ⟪polyhedralDataVec C W P, u⟫_ℝ) '' simplexBall (l + 1) ρ)

/-- Definitional formula for `Papers.arxiv_2510_12374.lowerApproxModel`. -/
lemma lowerApproxModel_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lowerApproxModel A b C W P ρ y =
      -⟪b, y⟫_ℝ +
        sSup ((fun u : EuclideanSpace ℝ (Fin (l + 1)) ↦
          ⟪polyhedralDataOp A W P u, y⟫_ℝ - ⟪polyhedralDataVec C W P, u⟫_ℝ) ''
          simplexBall (l + 1) ρ) := by rfl

/-- The polyhedral lower approximation model is a global minorant of `dualPenalty` whenever
$W \succeq 0$, $\mathrm{Tr}(W) \le 1$, $\|v_j\| \le 1$, and $0 \le \rho$. -/
theorem lowerApproxModel_le_dualPenalty [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C W : Matrix.SymmFrobenius (Fin n)}
    {P : Fin l → EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hWpsd : W.toMatrix.PosSemidef) (hWtr : W.toMatrix.trace ≤ 1)
    (hP : ∀ j, ‖P j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin m)) :
    lowerApproxModel A b C W P ρ y ≤ dualPenalty A b C ρ y := by
  rw [lowerApproxModel, dualPenalty_eq_neg_inner_add_sSup A b C hρ y]
  refine add_le_add_right ?_ _
  have hne : (simplexBall (l + 1) ρ).Nonempty := (isCompact_and_convex_simplexBall (l + 1) hρ).2.2
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  let X := polyhedralBundleMatrix W P (u.ofLp 0) (fun j ↦ u.ofLp j.succ)
  have hX_mem4 : X ∈ polyhedralBundleSet4 W P ρ := by
    refine ⟨u.ofLp 0, fun j ↦ u.ofLp j.succ, hu.1 0, fun j ↦ hu.1 j.succ, ?_, rfl⟩
    simpa [Fin.sum_univ_succ] using hu.2
  have hX_ball : X ∈ penaltyTraceBall n ρ :=
    polyhedralBundleSet4_subset_ball hWpsd hWtr hP ρ hX_mem4
  have heq : ⟪polyhedralDataOp A W P u, y⟫_ℝ - ⟪polyhedralDataVec C W P, u⟫_ℝ =
      ⟪X, A.adjoint y - C⟫_ℝ := by
    rw [polyhedralDataOp_apply_eq, inner_polyhedralDataVec_eq,
      ← ContinuousLinearMap.adjoint_inner_right, inner_sub_right, real_inner_comm C X]
  dsimp only
  rw [heq]
  have hbdd : BddAbove ((fun Y : Matrix.SymmFrobenius (Fin n) ↦ ⟪Y, A.adjoint y - C⟫_ℝ) ''
      penaltyTraceBall n ρ) := by
    refine ⟨ρ * maxEigPos (A.adjoint y - C), ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    calc ⟪Y, A.adjoint y - C⟫_ℝ
        ≤ maxEig (A.adjoint y - C) * Y.toMatrix.trace := inner_le_maxEig_mul_trace hY.1 _
      _ ≤ maxEigPos (A.adjoint y - C) * Y.toMatrix.trace :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hY.1.trace_nonneg
      _ ≤ maxEigPos (A.adjoint y - C) * ρ := mul_le_mul_of_nonneg_left hY.2 (le_max_right _ _)
      _ = ρ * maxEigPos (A.adjoint y - C) := mul_comm _ _
  exact le_csSup hbdd ⟨X, hX_ball, rfl⟩

/-- Convexity of `lowerApproxModel` on `Set.univ` for `0 ≤ ρ`. -/
theorem convexOn_lowerApproxModel
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (lowerApproxModel A b C W P ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b₀ ha hb hab ↦ ?_⟩
  let S := simplexBall (l + 1) ρ
  obtain ⟨hcomp, _, hne⟩ := isCompact_and_convex_simplexBall (l + 1) hρ
  let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (l + 1)) → ℝ := fun z u ↦
    ⟪polyhedralDataOp A W P u, z⟫_ℝ - ⟪polyhedralDataVec C W P, u⟫_ℝ
  have hφ_cont : ∀ z, Continuous (φ z) := fun z ↦
    (continuous_inner.comp ((polyhedralDataOp A W P).continuous.prodMk continuous_const)).sub
      (continuous_inner.comp (continuous_const.prodMk continuous_id))
  have hbdd : ∀ z, BddAbove (φ z '' S) := fun z ↦ (hcomp.image (hφ_cont z)).bddAbove
  have hsup_le : sSup (φ (a • x + b₀ • y) '' S) ≤
      a * sSup (φ x '' S) + b₀ * sSup (φ y '' S) := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsplit : φ (a • x + b₀ • y) u = a * φ x u + b₀ * φ y u := by
      dsimp only [φ]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc (a * ⟪polyhedralDataOp A W P u, x⟫_ℝ + b₀ * ⟪polyhedralDataOp A W P u, y⟫_ℝ) -
            ⟪polyhedralDataVec C W P, u⟫_ℝ
          = (a * ⟪polyhedralDataOp A W P u, x⟫_ℝ + b₀ * ⟪polyhedralDataOp A W P u, y⟫_ℝ) -
              (a + b₀) * ⟪polyhedralDataVec C W P, u⟫_ℝ := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hsplit]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd x) ⟨u, hu, rfl⟩) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd y) ⟨u, hu, rfl⟩) hb)
  have hlin : -⟪b, a • x + b₀ • y⟫_ℝ = a * (-⟪b, x⟫_ℝ) + b₀ * (-⟪b, y⟫_ℝ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  simp only [lowerApproxModel, smul_eq_mul]
  rw [hlin]
  nlinarith

/-- Proximal QP objective ((2.13) / (2.14) with parameter $\xi \ge 0$):
$\frac{1}{2} t \|B u\|_2^2 + \frac{\xi}{2} \|u\|_2^2 + (a - B^T (y_k + t b))^T u$. -/
noncomputable def polyhedralQPObj
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (t ξ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin (l + 1))) : ℝ :=
  (t / 2) * ‖polyhedralDataOp A W P u‖ ^ 2 + (ξ / 2) * ‖u‖ ^ 2 +
    (⟪polyhedralDataVec C W P, u⟫_ℝ - ⟪polyhedralDataOp A W P u, y + t • b⟫_ℝ)

/-- Definitional formula for `Papers.arxiv_2510_12374.polyhedralQPObj`. -/
lemma polyhedralQPObj_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) (t ξ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin (l + 1))) :
    polyhedralQPObj A b C W P t ξ y u =
      (t / 2) * ‖polyhedralDataOp A W P u‖ ^ 2 + (ξ / 2) * ‖u‖ ^ 2 +
        (⟪polyhedralDataVec C W P, u⟫_ℝ - ⟪polyhedralDataOp A W P u, y + t • b⟫_ℝ) := by rfl

/-- Saddle-point identity linking `lowerApproxModel` proximal minimization ((2.10)) to the
unregularized QP ((2.13), $\xi = 0$): for every $t > 0$ and $\rho \ge 0$, any minimizer
$u^\star \in \text{simplexBall}$ of `polyhedralQPObj A b C W P t 0 y` yields the closed-form
candidate $z^\star = y + t(b - B u^\star)$ minimizing
`z ↦ lowerApproxModel ... z + (1 / (2 t)) ‖z - y‖^2` and attaining the exact model value
`-⟪b, zStar⟫_ℝ + ⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ`. -/
theorem proximal_lowerApprox_eq_of_qp_min
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C W : Matrix.SymmFrobenius (Fin n)}
    {P : Fin l → EuclideanSpace ℝ (Fin n)} {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin (l + 1))} (huStar : uStar ∈ simplexBall (l + 1) ρ)
    (hmin_u : ∀ u ∈ simplexBall (l + 1) ρ,
      polyhedralQPObj A b C W P t 0 y uStar ≤ polyhedralQPObj A b C W P t 0 y u) :
    let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - polyhedralDataOp A W P uStar)
    (∀ z : EuclideanSpace ℝ (Fin m),
      lowerApproxModel A b C W P ρ zStar + (1 / (2 * t)) * ‖zStar - y‖ ^ 2 ≤
        lowerApproxModel A b C W P ρ z + (1 / (2 * t)) * ‖z - y‖ ^ 2) ∧
    (lowerApproxModel A b C W P ρ zStar =
      -⟪b, zStar⟫_ℝ + ⟪polyhedralDataOp A W P uStar, zStar⟫_ℝ -
        ⟪polyhedralDataVec C W P, uStar⟫_ℝ) := by
  set B := polyhedralDataOp A W P
  set a := polyhedralDataVec C W P
  let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - B uStar)
  have hvar : ∀ u ∈ simplexBall (l + 1) ρ,
      ⟪B u, zStar⟫_ℝ - ⟪a, u⟫_ℝ ≤ ⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ := by
    intro u hu
    let φ : ℝ → ℝ := fun s ↦ polyhedralQPObj A b C W P t 0 y ((1 - s) • uStar + s • u)
    have hconv_S := (isCompact_and_convex_simplexBall (l + 1) hρ).2.1
    have hge0 : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ (φ s - φ 0) / s := fun s hs0 hs1 ↦ by
      have hmem : (1 - s) • uStar + s • u ∈ simplexBall (l + 1) ρ :=
        hconv_S huStar hu (sub_nonneg.mpr hs1) hs0.le (by ring)
      have hle := hmin_u _ hmem
      have h0 : φ 0 = polyhedralQPObj A b C W P t 0 y uStar := by simp [φ]
      exact div_nonneg (by linarith) hs0.le
    have hexpand : ∀ s : ℝ, φ s - φ 0 =
        s * (t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ - ⟪B (u - uStar), y + t • b⟫_ℝ) +
        s ^ 2 * ((t / 2) * ‖B (u - uStar)‖ ^ 2) := by
      intro s
      have hcomb : (1 - s) • uStar + s • u = uStar + s • (u - uStar) := by module
      have h0 : (1 - (0 : ℝ)) • uStar + (0 : ℝ) • u = uStar := by simp
      dsimp only [φ, polyhedralQPObj]
      change (t / 2) * ‖B ((1 - s) • uStar + s • u)‖ ^ 2 + (0 / 2) * ‖(1 - s) • uStar + s • u‖ ^ 2 +
            (⟪a, (1 - s) • uStar + s • u⟫_ℝ - ⟪B ((1 - s) • uStar + s • u), y + t • b⟫_ℝ) -
          ((t / 2) * ‖B ((1 - (0 : ℝ)) • uStar + (0 : ℝ) • u)‖ ^ 2 +
            (0 / 2) * ‖(1 - (0 : ℝ)) • uStar + (0 : ℝ) • u‖ ^ 2 +
            (⟪a, (1 - (0 : ℝ)) • uStar + (0 : ℝ) • u⟫_ℝ -
              ⟪B ((1 - (0 : ℝ)) • uStar + (0 : ℝ) • u), y + t • b⟫_ℝ)) =
        s * (t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ - ⟪B (u - uStar), y + t • b⟫_ℝ) +
        s ^ 2 * ((t / 2) * ‖B (u - uStar)‖ ^ 2)
      rw [hcomb, h0, map_add, map_smul, norm_add_sq_real, inner_add_right, inner_smul_right,
        inner_add_left, inner_smul_left, RCLike.conj_to_real, zero_div, zero_mul, add_zero,
        zero_mul, add_zero, norm_smul, Real.norm_eq_abs]
      have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
      rw [mul_pow, hsq, inner_smul_right]
      ring
    have hderiv_nn : 0 ≤ t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ -
        ⟪B (u - uStar), y + t • b⟫_ℝ := by
      have hdiv : ∀ s : ℝ, 0 < s → s ≤ 1 →
          0 ≤ (t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ - ⟪B (u - uStar), y + t • b⟫_ℝ) +
            s * ((t / 2) * ‖B (u - uStar)‖ ^ 2) := fun s hs0 hs1 ↦ by
        have h1 := hge0 s hs0 hs1
        rw [hexpand s] at h1
        have heq : (s * (t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ -
              ⟪B (u - uStar), y + t • b⟫_ℝ) + s ^ 2 * ((t / 2) * ‖B (u - uStar)‖ ^ 2)) / s =
            (t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ -
              ⟪B (u - uStar), y + t • b⟫_ℝ) + s * ((t / 2) * ‖B (u - uStar)‖ ^ 2) := by
          field_simp [hs0.ne']
        rwa [heq] at h1
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let s := min 1 (ε / ((t / 2) * ‖B (u - uStar)‖ ^ 2 + 1))
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ ε / ((t / 2) * ‖B (u - uStar)‖ ^ 2 + 1) := min_le_right _ _
      have hb : s * ((t / 2) * ‖B (u - uStar)‖ ^ 2) ≤ ε := by
        have h1 : s * ((t / 2) * ‖B (u - uStar)‖ ^ 2 + 1) ≤ ε :=
          (le_div_iff₀ (by positivity)).mp hs2
        have h2 : s * ((t / 2) * ‖B (u - uStar)‖ ^ 2) ≤ s * ((t / 2) * ‖B (u - uStar)‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs0.le
        exact h2.trans h1
      linarith [hdiv s hs0 hs1]
    have heq_z : ⟪B (u - uStar), zStar⟫_ℝ - ⟪a, u - uStar⟫_ℝ =
        -(t * ⟪B uStar, B (u - uStar)⟫_ℝ + ⟪a, u - uStar⟫_ℝ - ⟪B (u - uStar), y + t • b⟫_ℝ) := by
      have hBz : ⟪B (u - uStar), zStar⟫_ℝ =
          ⟪B (u - uStar), y + t • b⟫_ℝ - t * ⟪B uStar, B (u - uStar)⟫_ℝ := by
        have hz : zStar = (y + t • b) - t • B uStar := by dsimp [zStar]; module
        rw [hz, inner_sub_right, inner_smul_right, real_inner_comm (B (u - uStar)) (B uStar)]
      linarith
    have hdiff : ⟪B u, zStar⟫_ℝ - ⟪a, u⟫_ℝ - (⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ) =
        ⟪B (u - uStar), zStar⟫_ℝ - ⟪a, u - uStar⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    linarith
  have hcomp := (isCompact_and_convex_simplexBall (l + 1) hρ).1
  have hne := (isCompact_and_convex_simplexBall (l + 1) hρ).2.2
  have hbdd : BddAbove ((fun u ↦ ⟪B u, zStar⟫_ℝ - ⟪a, u⟫_ℝ) '' simplexBall (l + 1) ρ) := by
    exact ⟨⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ, by rintro _ ⟨u, hu, rfl⟩; exact hvar u hu⟩
  have hsup_eq : sSup ((fun u ↦ ⟪B u, zStar⟫_ℝ - ⟪a, u⟫_ℝ) '' simplexBall (l + 1) ρ) =
      ⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ :=
    le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hvar u hu))
      (le_csSup hbdd ⟨uStar, huStar, rfl⟩)
  have hval_zStar : lowerApproxModel A b C W P ρ zStar =
      -⟪b, zStar⟫_ℝ + (⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ) := by
    rw [lowerApproxModel]; exact congrArg (-⟪b, zStar⟫_ℝ + ·) hsup_eq
  refine ⟨fun z ↦ ?_, by linarith⟩
  have hbdd_z : BddAbove ((fun u ↦ ⟪B u, z⟫_ℝ - ⟪a, u⟫_ℝ) '' simplexBall (l + 1) ρ) :=
    (hcomp.image ((continuous_inner.comp (B.continuous.prodMk continuous_const)).sub
      (continuous_inner.comp (continuous_const.prodMk continuous_id)))).bddAbove
  have hlower_z : -⟪b, z⟫_ℝ + (⟪B uStar, z⟫_ℝ - ⟪a, uStar⟫_ℝ) ≤ lowerApproxModel A b C W P ρ z := by
    change -⟪b, z⟫_ℝ + (⟪B uStar, z⟫_ℝ - ⟪a, uStar⟫_ℝ) ≤
      -⟪b, z⟫_ℝ + sSup ((fun u ↦ ⟪B u, z⟫_ℝ - ⟪a, u⟫_ℝ) '' simplexBall (l + 1) ρ)
    exact add_le_add_right (le_csSup hbdd_z ⟨uStar, huStar, rfl⟩) (-⟪b, z⟫_ℝ)
  have hquad_id :
      (-⟪b, z⟫_ℝ + (⟪B uStar, z⟫_ℝ - ⟪a, uStar⟫_ℝ) + (1 / (2 * t)) * ‖z - y‖ ^ 2) -
        (-⟪b, zStar⟫_ℝ + (⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ) + (1 / (2 * t)) * ‖zStar - y‖ ^ 2) =
      (1 / (2 * t)) * ‖z - zStar‖ ^ 2 := by
    have hdiff_y : z - y = (z - zStar) + (zStar - y) := by abel
    have hzStar_sub : zStar - y = t • (b - B uStar) := by dsimp [zStar]; abel
    rw [hdiff_y, norm_add_sq_real, hzStar_sub, inner_smul_right, inner_sub_right]
    have hpair1 : ⟪z - zStar, b⟫_ℝ = ⟪b, z - zStar⟫_ℝ := real_inner_comm _ _
    have hpair2 : ⟪z - zStar, B uStar⟫_ℝ = ⟪B uStar, z - zStar⟫_ℝ := real_inner_comm _ _
    rw [hpair1, hpair2]
    have hsplit_inner : (-⟪b, z⟫_ℝ + ⟪B uStar, z⟫_ℝ) - (-⟪b, zStar⟫_ℝ + ⟪B uStar, zStar⟫_ℝ) =
        ⟪B uStar, z - zStar⟫_ℝ - ⟪b, z - zStar⟫_ℝ := by
      rw [inner_sub_right b, inner_sub_right (B uStar)]; ring
    linarith [show (-⟪b, z⟫_ℝ + (⟪B uStar, z⟫_ℝ - ⟪a, uStar⟫_ℝ)) -
        (-⟪b, zStar⟫_ℝ + (⟪B uStar, zStar⟫_ℝ - ⟪a, uStar⟫_ℝ)) =
        ⟪B uStar, z - zStar⟫_ℝ - ⟪b, z - zStar⟫_ℝ by linarith,
      show (1 / (2 * t)) * (‖z - zStar‖ ^ 2 +
          2 * (t * (⟪b, z - zStar⟫_ℝ - ⟪B uStar, z - zStar⟫_ℝ)) + ‖t • (b - B uStar)‖ ^ 2) -
          (1 / (2 * t)) * ‖t • (b - B uStar)‖ ^ 2 =
        (1 / (2 * t)) * ‖z - zStar‖ ^ 2 + (⟪b, z - zStar⟫_ℝ - ⟪B uStar, z - zStar⟫_ℝ) by
          field_simp [ht.ne']; ring]
  have hnn : 0 ≤ (1 / (2 * t)) * ‖z - zStar‖ ^ 2 := by positivity
  linarith

/-- **Polyhedral subproblem minimax value identity ((2.10)–(2.13))**: for any minimizer
`uStar ∈ simplexBall (l + 1) ρ` of the unregularized QP (`ξ = 0`), the optimal value of the
proximal lower-model subproblem (2.10) equals
`-⟪b, y⟫_ℝ - (t / 2) * ‖b‖ ^ 2 - polyhedralQPObj A b C W P t 0 y uStar`. -/
theorem polyhedral_subproblem_min_eq_qp
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C W : Matrix.SymmFrobenius (Fin n)}
    {P : Fin l → EuclideanSpace ℝ (Fin n)} {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin (l + 1))} (huStar : uStar ∈ simplexBall (l + 1) ρ)
    (hmin_u : ∀ u ∈ simplexBall (l + 1) ρ,
      polyhedralQPObj A b C W P t 0 y uStar ≤ polyhedralQPObj A b C W P t 0 y u) :
    let zStar : EuclideanSpace ℝ (Fin m) := y + t • (b - polyhedralDataOp A W P uStar)
    lowerApproxModel A b C W P ρ zStar + (1 / (2 * t)) * ‖zStar - y‖ ^ 2 =
      -⟪b, y⟫_ℝ - (t / 2) * ‖b‖ ^ 2 - polyhedralQPObj A b C W P t 0 y uStar := by
  intro zStar
  have hval := (proximal_lowerApprox_eq_of_qp_min hρ ht huStar hmin_u).2
  set Bu := polyhedralDataOp A W P uStar
  set a := polyhedralDataVec C W P
  have hzsub : zStar - y = t • (b - Bu) := by dsimp [zStar]; abel
  have hnorm : ‖zStar - y‖ ^ 2 = t ^ 2 * ‖b - Bu‖ ^ 2 := by
    rw [hzsub, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  have hnorm_sub : ‖b - Bu‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, Bu⟫_ℝ + ‖Bu‖ ^ 2 := norm_sub_sq_real b Bu
  have h1 : (1 / (2 * t)) * ‖zStar - y‖ ^ 2 = (t / 2) * (‖b‖ ^ 2 - 2 * ⟪b, Bu⟫_ℝ + ‖Bu‖ ^ 2) := by
    rw [hnorm, hnorm_sub]; field_simp [ht.ne']
  have h2 : -⟪b, zStar⟫_ℝ + ⟪Bu, zStar⟫_ℝ =
      -⟪b, y⟫_ℝ + ⟪Bu, y⟫_ℝ - t * (‖b‖ ^ 2 - 2 * ⟪b, Bu⟫_ℝ + ‖Bu‖ ^ 2) := by
    dsimp only [zStar]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm Bu b]
    ring
  have h3 : polyhedralQPObj A b C W P t 0 y uStar =
      (t / 2) * ‖Bu‖ ^ 2 + (⟪a, uStar⟫_ℝ - (⟪Bu, y⟫_ℝ + t * ⟪b, Bu⟫_ℝ)) := by
    rw [polyhedralQPObj_def, zero_div, zero_mul, add_zero, inner_add_right, inner_smul_right,
      real_inner_comm Bu b]
  rw [hval, h1, h3]
  linarith

/-- Existence of a QP minimizer `uStar ∈ simplexBall (l + 1) ρ` for any regularization `ξ ≥ 0`. -/
theorem exists_min_polyhedralQPObj
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C W : Matrix.SymmFrobenius (Fin n))
    (P : Fin l → EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) (t ξ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∃ uStar ∈ simplexBall (l + 1) ρ, ∀ u ∈ simplexBall (l + 1) ρ,
      polyhedralQPObj A b C W P t ξ y uStar ≤ polyhedralQPObj A b C W P t ξ y u := by
  obtain ⟨hcomp, _, hne⟩ := isCompact_and_convex_simplexBall (l + 1) hρ
  have hcont : Continuous (polyhedralQPObj A b C W P t ξ y) := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_const.mul ((continuous_norm.comp (polyhedralDataOp A W P).continuous).pow 2)
    · exact continuous_const.mul (continuous_norm.pow 2)
    · exact (continuous_inner.comp (continuous_const.prodMk continuous_id)).sub
        (continuous_inner.comp ((polyhedralDataOp A W P).continuous.prodMk continuous_const))
  exact hcomp.exists_isMinOn hne hcont.continuousOn

end PolyhedralSubproblem

end Papers.arxiv_2510_12374
