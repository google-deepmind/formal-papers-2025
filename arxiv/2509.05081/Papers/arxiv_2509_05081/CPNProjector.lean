module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.CPNComplex
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization

/-!
# Rank-One Projector Formalism for the $\mathbb{CP}^{N-1}$ Model

This module formalizes the outer-product matrix calculus, the rank-one projector
$P = \phi\phi^\dagger$, and the unconstrained $f$-formulation of Section 2.1 of Ferko, Galli,
Huang, and Tartaglino-Mazzucchelli
(`arXiv:2509.05081v1`):

1. Outer product `rankOneMat`, matrix-vector action `applyMat`, and entrywise matrix partial
   derivatives `matCoordDeriv`, `matCoordDerivPlus`, and `matCoordDerivMinus`.
2. Rank-one projector $P = \phi\phi^\dagger$ (`projMatrix`), algebraic projector identities
   ($\mathrm{tr}(P)=1$, $P^\dagger = P^2 = P$), canonical bridge to
   `TauCeti.ComplexProjectiveSpace.lineProjection`, and projector Lagrangian
   $\mathcal{L} = \frac{1}{2}\mathrm{tr}((\partial_\mu P)^2)$.
3. Unconstrained multiplet EOM equivalence `fEOM_iff_cpnEOM` (Eq. (2.43)).

## Source correspondence

Corresponds to Section 2.1 (lines 981–1013) of
`current_draft.tex`.
-/

public section

open Matrix Set Complex
open scoped Topology

namespace Papers.arxiv_2509_05081

noncomputable section

variable {N : ℕ}

/-! ### 1. Rank-one matrices and entrywise matrix derivatives -/

section MatrixCalculus

/-- Outer product matrix $u v^\dagger \in M_N(\mathbb{C})$. -/
def rankOneMat (u v : Multiplet N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ u i * starRingEnd ℂ (v j)

theorem rankOneMat_apply (u v : Multiplet N) (i j : Fin N) :
    rankOneMat u v i j = u i * starRingEnd ℂ (v j) := by rfl

/-- Action of an $N \times N$ complex matrix on a `Multiplet N`. -/
def applyMat (M : Matrix (Fin N) (Fin N) ℂ) (w : Multiplet N) : Multiplet N :=
  WithLp.toLp 2 (M *ᵥ w.ofLp)

theorem applyMat_apply (M : Matrix (Fin N) (Fin N) ℂ) (w : Multiplet N) (i : Fin N) :
    applyMat M w i = (M *ᵥ w.ofLp) i := by rfl

@[simp]
theorem applyMat_zero (w : Multiplet N) : applyMat (0 : Matrix (Fin N) (Fin N) ℂ) w = 0 := by
  ext i; simp [applyMat_apply]

@[simp]
theorem applyMat_one (w : Multiplet N) : applyMat (1 : Matrix (Fin N) (Fin N) ℂ) w = w := by
  ext i; simp [applyMat_apply]

theorem applyMat_add (A B : Matrix (Fin N) (Fin N) ℂ) (w : Multiplet N) :
    applyMat (A + B) w = applyMat A w + applyMat B w := by
  ext i; simp [applyMat_apply, Matrix.add_mulVec]

theorem applyMat_sub (A B : Matrix (Fin N) (Fin N) ℂ) (w : Multiplet N) :
    applyMat (A - B) w = applyMat A w - applyMat B w := by
  ext i; simp [applyMat_apply, Matrix.sub_mulVec]

theorem applyMat_add_right (M : Matrix (Fin N) (Fin N) ℂ) (u v : Multiplet N) :
    applyMat M (u + v) = applyMat M u + applyMat M v := by
  ext i; simp [applyMat_apply, Matrix.mulVec_add]

theorem applyMat_sub_right (M : Matrix (Fin N) (Fin N) ℂ) (u v : Multiplet N) :
    applyMat M (u - v) = applyMat M u - applyMat M v := by
  ext i; simp [applyMat_apply, Matrix.mulVec_sub]

theorem applyMat_smul (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (w : Multiplet N) :
    applyMat (c • A) w = c • applyMat A w := by
  ext i; simp [applyMat_apply, Matrix.smul_mulVec]

theorem applyMat_const_smul_right (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (w : Multiplet N) :
    applyMat A (c • w) = c • applyMat A w := by
  ext i; simp [applyMat_apply, Matrix.mulVec_smul]

theorem applyMat_mul (A B : Matrix (Fin N) (Fin N) ℂ) (w : Multiplet N) :
    applyMat (A * B) w = applyMat A (applyMat B w) := by
  ext i
  change ((A * B) *ᵥ w.ofLp) i = (A *ᵥ (B *ᵥ w.ofLp)) i
  rw [Matrix.mulVec_mulVec]

theorem applyMat_rankOneMat (u v w : Multiplet N) :
    applyMat (rankOneMat u v) w = inner ℂ v w • u := by
  ext i
  simp only [applyMat_apply, Matrix.mulVec, rankOneMat_apply, dotProduct, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem rankOneMat_conjTranspose (u v : Multiplet N) :
    (rankOneMat u v)ᴴ = rankOneMat v u := by
  ext i j
  simp [rankOneMat_apply, Matrix.conjTranspose_apply, mul_comm]

theorem trace_rankOneMat (u v : Multiplet N) :
    (rankOneMat u v).trace = inner ℂ v u := by
  rw [Matrix.trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, rankOneMat_apply, RCLike.inner_apply]

theorem rankOneMat_mul_rankOneMat (u v a b : Multiplet N) :
    rankOneMat u v * rankOneMat a b = inner ℂ v a • rankOneMat u b := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem rankOneMat_eq_zero_of_left_ne_zero {u v : Multiplet N} (hu : u ≠ 0)
    (h : rankOneMat u v = 0) : v = 0 := by
  have hnorm : inner ℂ u u ≠ 0 := by
    rw [inner_multiplet_self]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  have hconj : rankOneMat v u = 0 := by
    rw [← rankOneMat_conjTranspose, h, Matrix.conjTranspose_zero]
  have hm := congrArg (applyMat · u) hconj
  rw [applyMat_rankOneMat, applyMat_zero] at hm
  exact (smul_eq_zero.mp hm).resolve_left hnorm

theorem rankOneMat_add_left (u₁ u₂ v : Multiplet N) :
    rankOneMat (u₁ + u₂) v = rankOneMat u₁ v + rankOneMat u₂ v := by
  ext i j; simp [rankOneMat_apply, add_mul]

theorem rankOneMat_sub_left (u₁ u₂ v : Multiplet N) :
    rankOneMat (u₁ - u₂) v = rankOneMat u₁ v - rankOneMat u₂ v := by
  ext i j; simp [rankOneMat_apply, sub_mul]

theorem rankOneMat_add_right (u v₁ v₂ : Multiplet N) :
    rankOneMat u (v₁ + v₂) = rankOneMat u v₁ + rankOneMat u v₂ := by
  ext i j; simp [rankOneMat_apply, map_add, mul_add]

theorem rankOneMat_sub_right (u v₁ v₂ : Multiplet N) :
    rankOneMat u (v₁ - v₂) = rankOneMat u v₁ - rankOneMat u v₂ := by
  ext i j; simp [rankOneMat_apply, map_sub, mul_sub]

theorem rankOneMat_smul_left (c : ℂ) (u v : Multiplet N) :
    rankOneMat (c • u) v = c • rankOneMat u v := by
  ext i j; simp [rankOneMat_apply, mul_assoc]

theorem rankOneMat_smul_right (c : ℂ) (u v : Multiplet N) :
    rankOneMat u (c • v) = starRingEnd ℂ c • rankOneMat u v := by
  ext i j; simp [rankOneMat_apply, map_mul]; ring

@[simp]
theorem rankOneMat_zero_left (v : Multiplet N) : rankOneMat 0 v = 0 := by
  ext i j; simp [rankOneMat_apply]

@[simp]
theorem rankOneMat_zero_right (u : Multiplet N) : rankOneMat u 0 = 0 := by
  ext i j; simp [rankOneMat_apply]

/-- Entrywise partial derivative $\partial_\mu M(x)$ of a matrix-valued map on spacetime. -/
def matCoordDeriv (μ : Fin 2) (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ coordDeriv μ (fun y ↦ M y i j) x

/-- Entrywise holomorphic complex derivative $\partial_+ M(x)$. -/
def matCoordDerivPlus (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (matCoordDeriv 0 M x - Complex.I • matCoordDeriv 1 M x)

/-- Entrywise antiholomorphic complex derivative $\partial_- M(x)$. -/
def matCoordDerivMinus (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (matCoordDeriv 0 M x + Complex.I • matCoordDeriv 1 M x)

theorem matCoordDeriv_def (μ : Fin 2) (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) :
    matCoordDeriv μ M x = Matrix.of fun i j ↦ coordDeriv μ (fun y ↦ M y i j) x := by rfl

theorem matCoordDerivPlus_def (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) :
    matCoordDerivPlus M x =
      (1 / 2 : ℂ) • (matCoordDeriv 0 M x - Complex.I • matCoordDeriv 1 M x) := by rfl

theorem matCoordDerivMinus_def (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) :
    matCoordDerivMinus M x =
      (1 / 2 : ℂ) • (matCoordDeriv 0 M x + Complex.I • matCoordDeriv 1 M x) := by rfl

theorem matCoordDeriv_apply (μ : Fin 2) (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (i j : Fin N) :
    matCoordDeriv μ M x i j = coordDeriv μ (fun y ↦ M y i j) x := by rfl

theorem matCoordDerivPlus_apply (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (i j : Fin N) :
    matCoordDerivPlus M x i j = coordDerivPlus (fun y ↦ M y i j) x := by
  rw [matCoordDerivPlus, coordDerivPlus_def]
  simp [matCoordDeriv_apply, smul_eq_mul]

theorem matCoordDerivMinus_apply (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (i j : Fin N) :
    matCoordDerivMinus M x i j = coordDerivMinus (fun y ↦ M y i j) x := by
  rw [matCoordDerivMinus, coordDerivMinus_def]
  simp [matCoordDeriv_apply, smul_eq_mul]

/-- Entrywise $C^2$ regularity for a matrix-valued field. -/
def MatContDiffAt (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ) (x : Spacetime2D) : Prop :=
  ∀ i j : Fin N, ContDiffAt ℝ 2 (fun y ↦ M y i j) x

theorem matContDiffAt_iff (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ) (x : Spacetime2D) :
    MatContDiffAt M x ↔ ∀ i j : Fin N, ContDiffAt ℝ 2 (fun y ↦ M y i j) x :=
  Iff.rfl

/-- Entrywise differentiability for a matrix-valued field. -/
def MatDifferentiableAt (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ) (x : Spacetime2D) : Prop :=
  ∀ i j : Fin N, DifferentiableAt ℝ (fun y ↦ M y i j) x

theorem matDifferentiableAt_iff (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ) (x : Spacetime2D) :
    MatDifferentiableAt M x ↔ ∀ i j : Fin N, DifferentiableAt ℝ (fun y ↦ M y i j) x :=
  Iff.rfl

theorem matContDiffAt_rankOneMat {u v : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    MatContDiffAt (fun y ↦ rankOneMat (u y) (v y)) x := by
  intro i j
  have hui : ContDiffAt ℝ 2 (fun y ↦ u y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.contDiffAt.comp x hu
  have hvj : ContDiffAt ℝ 2 (fun y ↦ starRingEnd ℂ (v y j)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.contDiffAt.comp x hv)
  exact hui.mul hvj

theorem matDifferentiableAt_rankOneMat {u v : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    MatDifferentiableAt (fun y ↦ rankOneMat (u y) (v y)) x := by
  intro i j
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp x hu
  have hvj : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (v y j)) x :=
    Complex.conjCLE.differentiableAt.comp x
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).differentiableAt.comp x hv)
  exact hui.mul hvj

theorem matDifferentiableAt_of_matContDiffAt {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hM : MatContDiffAt M x) : MatDifferentiableAt M x :=
  fun i j ↦ (hM i j).differentiableAt (by simp)

theorem matDifferentiableAt_matCoordDeriv {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hM : MatContDiffAt M x) (μ : Fin 2) :
    MatDifferentiableAt (matCoordDeriv μ M) x :=
  fun i j ↦ differentiableAt_coordDeriv (hM i j) μ

theorem matDifferentiableAt_add {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    MatDifferentiableAt (fun y ↦ A y + B y) x :=
  fun i j ↦ (hA i j).add (hB i j)

theorem matDifferentiableAt_sub {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    MatDifferentiableAt (fun y ↦ A y - B y) x :=
  fun i j ↦ (hA i j).sub (hB i j)

theorem matDifferentiableAt_const_smul (c : ℂ) {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hM : MatDifferentiableAt M x) :
    MatDifferentiableAt (fun y ↦ c • M y) x :=
  fun i j ↦ (hM i j).const_smul c

theorem matDifferentiableAt_commutator {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    MatDifferentiableAt (fun y ↦ ⁅A y, B y⁆) x := by
  intro i j
  have hfn : (fun y ↦ ⁅A y, B y⁆ i j) =
      fun y ↦ (∑ k : Fin N, A y i k * B y k j) - ∑ k : Fin N, B y i k * A y k j :=
    funext fun y ↦ by simp [Ring.lie_def, Matrix.mul_apply]
  rw [hfn]
  exact (DifferentiableAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)).sub
    (DifferentiableAt.fun_sum fun k _ ↦ (hB i k).mul (hA k j))

theorem matCoordDeriv_add {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ A y + B y) x = matCoordDeriv μ A x + matCoordDeriv μ B x := by
  ext i j
  simp only [matCoordDeriv_apply, Matrix.add_apply]
  exact coordDeriv_add (hA i j) (hB i j) μ

theorem matCoordDeriv_sub {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ A y - B y) x = matCoordDeriv μ A x - matCoordDeriv μ B x := by
  ext i j
  simp only [matCoordDeriv_apply, Matrix.sub_apply]
  exact coordDeriv_sub (hA i j) (hB i j) μ

theorem matCoordDeriv_const_smul (c : ℂ) {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hM : MatDifferentiableAt M x) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ c • M y) x = c • matCoordDeriv μ M x := by
  ext i j
  simp only [matCoordDeriv_apply, Matrix.smul_apply]
  exact coordDeriv_const_smul c (hM i j) μ

theorem matCoordDeriv_mul {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ A y * B y) x =
      matCoordDeriv μ A x * B x + A x * matCoordDeriv μ B x := by
  ext i j
  simp only [matCoordDeriv_apply, Matrix.mul_apply, Matrix.add_apply]
  have hd : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ A y i k * B y k j) x :=
    fun k ↦ (hA i k).mul (hB k j)
  have hsum : coordDeriv μ (fun y ↦ ∑ k : Fin N, A y i k * B y k j) x =
      ∑ k : Fin N, coordDeriv μ (fun y ↦ A y i k * B y k j) x := by
    simp only [coordDeriv_def, fderiv_fun_sum fun k _ ↦ hd k, sum_apply]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ coordDeriv_mul (hA i k) (hB k j) μ

theorem matCoordDeriv_comm {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hM : MatContDiffAt M x) (μ ν : Fin 2) :
    matCoordDeriv μ (matCoordDeriv ν M) x = matCoordDeriv ν (matCoordDeriv μ M) x := by
  ext i j
  simp only [matCoordDeriv_apply]
  exact coordDeriv_comm (hM i j) μ ν

theorem matCoordDeriv_commutator {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ ⁅A y, B y⁆) x =
      ⁅matCoordDeriv μ A x, B x⁆ + ⁅A x, matCoordDeriv μ B x⁆ := by
  have hAB : MatDifferentiableAt (fun y ↦ A y * B y) x := fun i j ↦ by
    have hfun : (fun y ↦ (A y * B y) i j) = fun y ↦ ∑ k : Fin N, A y i k * B y k j :=
      funext fun y ↦ by simp only [Matrix.mul_apply]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  have hBA : MatDifferentiableAt (fun y ↦ B y * A y) x := fun i j ↦ by
    have hfun : (fun y ↦ (B y * A y) i j) = fun y ↦ ∑ k : Fin N, B y i k * A y k j :=
      funext fun y ↦ by simp only [Matrix.mul_apply]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hB i k).mul (hA k j)
  have hfn : (fun y ↦ ⁅A y, B y⁆) = fun y ↦ A y * B y - B y * A y :=
    funext fun y ↦ Ring.lie_def _ _
  rw [hfn, matCoordDeriv_sub hAB hBA μ, matCoordDeriv_mul hA hB μ, matCoordDeriv_mul hB hA μ,
    Ring.lie_def, Ring.lie_def]
  abel

theorem matCoordDerivPlus_add {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    matCoordDerivPlus (fun y ↦ A y + B y) x = matCoordDerivPlus A x + matCoordDerivPlus B x := by
  rw [matCoordDerivPlus, matCoordDerivPlus, matCoordDerivPlus,
    matCoordDeriv_add hA hB 0, matCoordDeriv_add hA hB 1]
  ext i j; simp; ring

theorem matCoordDerivMinus_add {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    matCoordDerivMinus (fun y ↦ A y + B y) x =
      matCoordDerivMinus A x + matCoordDerivMinus B x := by
  rw [matCoordDerivMinus, matCoordDerivMinus, matCoordDerivMinus,
    matCoordDeriv_add hA hB 0, matCoordDeriv_add hA hB 1]
  ext i j; simp; ring

theorem matCoordDerivPlus_const_smul (c : ℂ) {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hM : MatDifferentiableAt M x) :
    matCoordDerivPlus (fun y ↦ c • M y) x = c • matCoordDerivPlus M x := by
  rw [matCoordDerivPlus, matCoordDerivPlus,
    matCoordDeriv_const_smul c hM 0, matCoordDeriv_const_smul c hM 1]
  ext i j; simp; ring

theorem matCoordDerivMinus_const_smul (c : ℂ) {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hM : MatDifferentiableAt M x) :
    matCoordDerivMinus (fun y ↦ c • M y) x = c • matCoordDerivMinus M x := by
  rw [matCoordDerivMinus, matCoordDerivMinus,
    matCoordDeriv_const_smul c hM 0, matCoordDeriv_const_smul c hM 1]
  ext i j; simp; ring

theorem matCoordDerivPlus_comm_matCoordDerivMinus
    {M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D} (hM : MatContDiffAt M x) :
    matCoordDerivPlus (matCoordDerivMinus M) x =
      matCoordDerivMinus (matCoordDerivPlus M) x := by
  ext i j
  rw [matCoordDerivPlus_apply, matCoordDerivMinus_apply]
  have h1 : (fun y ↦ matCoordDerivMinus M y i j) = fun y ↦ coordDerivMinus (fun z ↦ M z i j) y :=
    funext fun y ↦ matCoordDerivMinus_apply M y i j
  have h2 : (fun y ↦ matCoordDerivPlus M y i j) = fun y ↦ coordDerivPlus (fun z ↦ M z i j) y :=
    funext fun y ↦ matCoordDerivPlus_apply M y i j
  rw [h1, h2]
  exact coordDerivPlus_comm_coordDerivMinus (hM i j)

theorem matCoordDerivPlus_commutator {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    matCoordDerivPlus (fun y ↦ ⁅A y, B y⁆) x =
      ⁅matCoordDerivPlus A x, B x⁆ + ⁅A x, matCoordDerivPlus B x⁆ := by
  rw [matCoordDerivPlus, matCoordDeriv_commutator hA hB 0, matCoordDeriv_commutator hA hB 1]
  ext i j
  simp only [matCoordDerivPlus, Ring.lie_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    smul_eq_mul]
  ring

theorem matCoordDerivMinus_commutator {A B : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (hA : MatDifferentiableAt A x) (hB : MatDifferentiableAt B x) :
    matCoordDerivMinus (fun y ↦ ⁅A y, B y⁆) x =
      ⁅matCoordDerivMinus A x, B x⁆ + ⁅A x, matCoordDerivMinus B x⁆ := by
  rw [matCoordDerivMinus, matCoordDeriv_commutator hA hB 0, matCoordDeriv_commutator hA hB 1]
  ext i j
  simp only [matCoordDerivMinus, Ring.lie_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_eq_mul]
  ring

theorem matCoordDeriv_rankOneMat {u v : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ rankOneMat (u y) (v y)) x =
      rankOneMat (coordDeriv μ u x) (v x) + rankOneMat (u x) (coordDeriv μ v x) := by
  ext i j
  simp only [matCoordDeriv_apply, Matrix.add_apply, rankOneMat_apply]
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp x hu
  have hvj : DifferentiableAt ℝ (fun y ↦ v y j) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).differentiableAt.comp x hv
  have hcvj : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (v y j)) x :=
    Complex.conjCLE.differentiableAt.comp x hvj
  have hpi : ∀ (w : Spacetime2D → Multiplet N), DifferentiableAt ℝ w x → ∀ k : Fin N,
      coordDeriv μ (fun y ↦ w y k) x = coordDeriv μ w x k := by
    intro w hw k
    have hc := ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).hasFDerivAt.comp x
      hw.hasFDerivAt
    have hfn : (fun y ↦ w y k) =
        ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ) ∘ w := rfl
    rw [coordDeriv_def, hfn, hc.fderiv, ContinuousLinearMap.comp_apply]
    simp [coordDeriv_def]
  have hcv : coordDeriv μ (fun y ↦ starRingEnd ℂ (v y j)) x =
      starRingEnd ℂ (coordDeriv μ v x j) := by
    have hc := Complex.conjCLE.hasFDerivAt.comp x
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).hasFDerivAt.comp x hv.hasFDerivAt)
    have hfn : (fun y ↦ starRingEnd ℂ (v y j)) =
        Complex.conjCLE ∘ ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ) ∘ v := rfl
    rw [coordDeriv_def, hfn, hc.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    simp [coordDeriv_def]
  rw [coordDeriv_mul hui hcvj μ, hpi u hu i, hcv]

end MatrixCalculus

/-! ### 2. Projector $P = \phi\phi^\dagger$, canonical $\mathbb{CP}^{n}$ bridge, and $f$-EOM -/

section ProjectorFormalism

/-- Rank-one Hermitian projector $P = \phi \phi^\dagger$ (Eq. (2.41)). -/
def projMatrix (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Matrix (Fin N) (Fin N) ℂ :=
  rankOneMat (φ x) (φ x)

theorem projMatrix_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projMatrix φ x = rankOneMat (φ x) (φ x) := by rfl

theorem matContDiffAt_projMatrix {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) : MatContDiffAt (projMatrix φ) x :=
  matContDiffAt_rankOneMat hφ hφ

/-- Canonical bridge: `projMatrix` implements `TauCeti.ComplexProjectiveSpace.lineProjection`
for any unit multiplet in $\mathbb{C}^{n+1}$. -/
theorem projMatrix_applyMat_eq_lineProjection {n : ℕ} (φ : Spacetime2D → Multiplet (n + 1))
    (x : Spacetime2D) (hunit : ‖φ x‖ ^ 2 = 1) (w : Multiplet (n + 1)) :
    applyMat (projMatrix φ x) w =
      TauCeti.ComplexProjectiveSpace.lineProjection
        (TauCeti.ComplexProjectiveSpace.ofNeZero (φ x) (norm_ne_zero_iff.mp
          (by intro h0; rw [h0, zero_pow two_ne_zero] at hunit; norm_num at hunit)))
        w := by
  have hne : φ x ≠ 0 := norm_ne_zero_iff.mp (by
    intro h0; rw [h0, zero_pow two_ne_zero] at hunit; norm_num at hunit)
  have huc : (‖φ x‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  rw [projMatrix_def, applyMat_rankOneMat,
    TauCeti.ComplexProjectiveSpace.lineProjection_ofNeZero_apply hne, huc, div_one]

/-- Canonical bridge for normalized unconstrained fields $f \neq 0$:
`projMatrix (normalizeMultiplet f) x` implements `lineProjection (ofNeZero (f x) hf)`. -/
theorem projMatrix_normalize_applyMat_eq_lineProjection {n : ℕ}
    (f : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D) (hf : f x ≠ 0)
    (w : Multiplet (n + 1)) :
    applyMat (projMatrix (normalizeMultiplet f) x) w =
      TauCeti.ComplexProjectiveSpace.lineProjection
        (TauCeti.ComplexProjectiveSpace.ofNeZero (f x) hf) w := by
  have hne : ‖f x‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hf)
  rw [projMatrix_def, applyMat_rankOneMat, normalizeMultiplet_def,
    TauCeti.ComplexProjectiveSpace.lineProjection_ofNeZero_apply hf,
    inner_smul_left, smul_smul]
  congr 1
  simp only [map_inv₀, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr hne]

@[simp]
theorem trace_projMatrix {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hunit : ‖φ x‖ ^ 2 = 1) : (projMatrix φ x).trace = 1 := by
  rw [projMatrix_def, trace_rankOneMat, inner_multiplet_self, hunit, Complex.ofReal_one]

@[simp]
theorem projMatrix_conjTranspose (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    (projMatrix φ x)ᴴ = projMatrix φ x :=
  rankOneMat_conjTranspose _ _

@[simp]
theorem projMatrix_sq {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hunit : ‖φ x‖ ^ 2 = 1) : projMatrix φ x * projMatrix φ x = projMatrix φ x := by
  rw [projMatrix_def, rankOneMat_mul_rankOneMat, inner_multiplet_self, hunit, Complex.ofReal_one,
    one_smul]

theorem matCoordDeriv_projMatrix_eq {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    matCoordDeriv μ (projMatrix φ) x =
      rankOneMat (covDeriv μ φ x) (φ x) + rankOneMat (φ x) (covDeriv μ φ x) := by
  have hfn : projMatrix φ = fun y ↦ rankOneMat (φ y) (φ y) := funext fun y ↦ projMatrix_def φ y
  rw [hfn, matCoordDeriv_rankOneMat hφ hφ μ, covDeriv_def, rankOneMat_sub_left,
    rankOneMat_sub_right, rankOneMat_smul_left, rankOneMat_smul_right,
    show starRingEnd ℂ (inner ℂ (φ x) (coordDeriv μ φ x)) =
      -inner ℂ (φ x) (coordDeriv μ φ x) by
      rw [inner_conj_symm]; exact inner_coordDeriv_multiplet_eq_neg hφ hunit μ]
  ext i j; simp

theorem matCoordDerivPlus_projMatrix_eq {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    matCoordDerivPlus (projMatrix φ) x =
      rankOneMat (covDerivPlus φ x) (φ x) + rankOneMat (φ x) (covDerivMinus φ x) := by
  rw [matCoordDerivPlus, matCoordDeriv_projMatrix_eq hφ hunit 0,
    matCoordDeriv_projMatrix_eq hφ hunit 1, covDerivPlus_def, covDerivMinus_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, rankOneMat_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_mul,
    map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

theorem matCoordDerivMinus_projMatrix_eq {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    matCoordDerivMinus (projMatrix φ) x =
      rankOneMat (covDerivMinus φ x) (φ x) + rankOneMat (φ x) (covDerivPlus φ x) := by
  rw [matCoordDerivMinus, matCoordDeriv_projMatrix_eq hφ hunit 0,
    matCoordDeriv_projMatrix_eq hφ hunit 1, covDerivMinus_def, covDerivPlus_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, rankOneMat_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_mul,
    map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- Projector Lagrangian $\mathcal{L} = \frac{1}{2}\mathrm{tr}((\partial_\mu P)^2)$
(Eq. (2.42)). -/
theorem cpnLagrangian_eq_half_trace_matCoordDeriv_projMatrix {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (cpnLagrangian φ x : ℂ) =
      (1 / 2 : ℂ) * ∑ μ : Fin 2,
        (matCoordDeriv μ (projMatrix φ) x * matCoordDeriv μ (projMatrix φ) x).trace := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  rw [cpnLagrangian_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [matCoordDeriv_projMatrix_eq hφ hunit μ, add_mul, mul_add, mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    inner_multiplet_covDeriv hx μ, inner_covDeriv_multiplet hx μ,
    inner_multiplet_self, hx, Complex.ofReal_one]
  simp only [zero_smul, one_smul, Matrix.trace_zero, Matrix.trace_smul, trace_rankOneMat,
    inner_multiplet_self, hx, Complex.ofReal_one, smul_eq_mul]
  push_cast
  ring

/-- Unconstrained multiplet EOM (Eq. (2.43)):
$(1 - P)(\partial^2 f - 2 (\partial_\mu f) \frac{f^\dagger \partial^\mu f}{|f|^2}) = 0$. -/
def fEOM (f : Spacetime2D → Multiplet N) (x : Spacetime2D) : Prop :=
  let P := projMatrix (normalizeMultiplet f) x
  applyMat (1 - P)
    (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ f) x -
      (2 * inner ℂ (f x) (coordDeriv μ f x) / (‖f x‖ ^ 2 : ℂ)) • coordDeriv μ f x)) = 0

theorem fEOM_def (f : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    fEOM f x ↔
      applyMat (1 - projMatrix (normalizeMultiplet f) x)
        (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ f) x -
          (2 * inner ℂ (f x) (coordDeriv μ f x) / (‖f x‖ ^ 2 : ℂ)) • coordDeriv μ f x)) = 0 :=
  Iff.rfl

private lemma cpnEOM_iff_applyMat_one_sub_proj {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnEOM φ x ↔
      applyMat (1 - projMatrix φ x)
        (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ φ) x -
          (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x)) = 0 := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hkill : applyMat (1 - projMatrix φ x) (φ x) = 0 := by
    rw [applyMat_sub, applyMat_one, projMatrix_def, applyMat_rankOneMat,
      inner_multiplet_self, hx, Complex.ofReal_one, one_smul, sub_self]
  let W := ∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x + (cpnLagrangian φ x : ℂ) • φ x
  have hW_perp : inner ℂ (φ x) W = 0 := by
    simp only [W, inner_add_right, inner_smul_right, inner_multiplet_self, hx, Complex.ofReal_one,
      mul_one, inner_multiplet_covDerivSq hφ hunit, neg_add_cancel]
  have hPW : applyMat (1 - projMatrix φ x) W = W := by
    rw [applyMat_sub, applyMat_one, projMatrix_def, applyMat_rankOneMat, hW_perp, zero_smul,
      sub_zero]
  have hdiff : ∀ μ : Fin 2,
      covDerivAlong φ μ (covDeriv μ φ) x -
        (coordDeriv μ (coordDeriv μ φ) x -
          (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x) =
      (-coordDeriv μ (fun y ↦ inner ℂ (φ y) (coordDeriv μ φ y)) x +
        inner ℂ (φ x) (coordDeriv μ φ x) ^ 2) • φ x := by
    intro μ
    have hfn : covDeriv μ φ = fun y ↦ coordDeriv μ φ y - inner ℂ (φ y) (coordDeriv μ φ y) • φ y :=
      funext fun y ↦ covDeriv_def μ φ y
    have hterm : DifferentiableAt ℝ (fun y ↦ inner ℂ (φ y) (coordDeriv μ φ y) • φ y) x :=
      ((differentiableAt_multiplet_inner hφx
        (differentiableAt_coordDeriv hφ μ)).hasFDerivAt.smul hφx.hasFDerivAt).differentiableAt
    rw [covDerivAlong_def, covDeriv_def, hfn,
      coordDeriv_sub (differentiableAt_coordDeriv hφ μ) hterm μ,
      coordDeriv_smul_complex (differentiableAt_multiplet_inner hφx
        (differentiableAt_coordDeriv hφ μ)) hφx μ]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have happly_eq : applyMat (1 - projMatrix φ x) W =
      applyMat (1 - projMatrix φ x)
        (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ φ) x -
          (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x)) := by
    have hsub : W - ∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ φ) x -
        (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x) =
        ((cpnLagrangian φ x : ℂ) + ∑ μ : Fin 2,
          (-coordDeriv μ (fun y ↦ inner ℂ (φ y) (coordDeriv μ φ y)) x +
            inner ℂ (φ x) (coordDeriv μ φ x) ^ 2)) • φ x := by
      have hsub_sum : (∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x) -
          (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ φ) x -
            (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x)) =
          ∑ μ : Fin 2, (covDerivAlong φ μ (covDeriv μ φ) x -
            (coordDeriv μ (coordDeriv μ φ) x -
              (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x)) := by
        simp only [Finset.sum_sub_distrib]
      dsimp [W]
      rw [add_sub_right_comm, hsub_sum]
      simp only [hdiff, ← Finset.sum_smul]
      rw [show cpnLagrangian φ x • φ x = (cpnLagrangian φ x : ℂ) • φ x from rfl, ← add_smul,
        add_comm (a := (cpnLagrangian φ x : ℂ))]
    have hk := congrArg (applyMat (1 - projMatrix φ x)) hsub
    rw [applyMat_sub_right, applyMat_const_smul_right, hkill, smul_zero] at hk
    exact sub_eq_zero.mp hk
  rw [cpnEOM_def]
  change W = 0 ↔ _
  rw [← happly_eq, hPW]

private lemma contDiffAt_inv_norm_multiplet {f : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hf : ContDiffAt ℝ 2 f x) (hf0 : f x ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ (‖f y‖ : ℂ)⁻¹) x := by
  have hsq : ContDiffAt ℝ 2 (fun y ↦ ‖f y‖ ^ 2) x := by
    have hsum : (fun y ↦ ‖f y‖ ^ 2) =
        fun y ↦ ∑ i : Fin N, ((f y i).re ^ 2 + (f y i).im ^ 2) := by
      ext y
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsum]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hfi : ContDiffAt ℝ 2 (fun y ↦ f y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.contDiffAt.comp x hf
    exact ((Complex.reCLM.contDiff.contDiffAt.comp x hfi).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp x hfi).pow 2)
  have hpos : ‖f x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0)
  have hpos' : 0 < ‖f x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf0)
  have hinv_eq : (fun y ↦ ‖f y‖⁻¹) = fun y ↦ (Real.sqrt (‖f y‖ ^ 2))⁻¹ := by
    ext y; rw [Real.sqrt_sq (norm_nonneg _)]
  have hinv : ContDiffAt ℝ 2 (fun y ↦ ‖f y‖⁻¹) x := by
    rw [hinv_eq]
    exact (hsq.sqrt hpos).inv (Real.sqrt_ne_zero'.mpr hpos')
  have hinv_c : (fun y ↦ (‖f y‖ : ℂ)⁻¹) = Complex.ofRealCLM ∘ fun y ↦ ‖f y‖⁻¹ := by
    ext y; simp [Complex.ofReal_inv]
  rw [hinv_c]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hinv

/-- Equivalence between the unconstrained $f$-EOM (Eq. (2.43)) and `cpnEOM (normalizeMultiplet f)`.
-/
theorem fEOM_iff_cpnEOM {f : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hf : ContDiffAt ℝ 2 f x) (hf0 : f x ≠ 0) :
    fEOM f x ↔ cpnEOM (normalizeMultiplet f) x := by
  let s : Spacetime2D → ℂ := fun y ↦ (‖f y‖ : ℂ)⁻¹
  let φ := normalizeMultiplet f
  have hs_cd : ContDiffAt ℝ 2 s x := contDiffAt_inv_norm_multiplet hf hf0
  have hφ_eq : φ = fun y ↦ s y • f y := funext fun y ↦ by
    change normalizeMultiplet f y = s y • f y
    simp only [normalizeMultiplet_def, s]
  have hφ_cd : ContDiffAt ℝ 2 φ x := by
    rw [hφ_eq]; exact hs_cd.smul hf
  have hne_ev : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuousAt.eventually_ne hf0
  have hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1 :=
    hne_ev.mono fun y hy ↦ norm_sq_normalizeMultiplet hy
  rw [cpnEOM_iff_applyMat_one_sub_proj hφ_cd hunit, fEOM_def]
  have hs_diff : DifferentiableAt ℝ s x := hs_cd.differentiableAt (by simp)
  have hfx_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hs_ne : s x ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf0))
  have hkill_φ : applyMat (1 - projMatrix φ x) (φ x) = 0 := by
    rw [applyMat_sub, applyMat_one, projMatrix_def, applyMat_rankOneMat,
      inner_multiplet_self, hunit.self_of_nhds, Complex.ofReal_one, one_smul, sub_self]
  have hkill_f : applyMat (1 - projMatrix φ x) (f x) = 0 := by
    have hfe : f x = ((‖f x‖ : ℝ) : ℂ) • φ x := by
      rw [hφ_eq, smul_smul]
      simp [s, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf0))]
    rw [hfe, applyMat_const_smul_right, hkill_φ, smul_zero]
  have hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ s y :=
    (hs_cd.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hterm : ∀ μ : Fin 2,
      applyMat (1 - projMatrix φ x)
        (coordDeriv μ (coordDeriv μ φ) x -
          (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x) =
      s x • applyMat (1 - projMatrix φ x)
        (coordDeriv μ (coordDeriv μ f) x -
          (2 * inner ℂ (f x) (coordDeriv μ f x) / (‖f x‖ ^ 2 : ℂ)) • coordDeriv μ f x) := by
    intro μ
    have hcd1_ev : ∀ᶠ y in 𝓝 x,
        coordDeriv μ φ y = coordDeriv μ s y • f y + s y • coordDeriv μ f y :=
      (hs_ev.and hf_ev).mono fun y ⟨hsy, hfy⟩ ↦ by
        rw [hφ_eq, coordDeriv_smul_complex hsy hfy μ]
    have hcd1 : coordDeriv μ φ x = coordDeriv μ s x • f x + s x • coordDeriv μ f x :=
      hcd1_ev.self_of_nhds
    have hds_diff : DifferentiableAt ℝ (coordDeriv μ s) x := differentiableAt_coordDeriv hs_cd μ
    have hdf_diff : DifferentiableAt ℝ (coordDeriv μ f) x := differentiableAt_coordDeriv hf μ
    have ht1 : DifferentiableAt ℝ (fun y ↦ coordDeriv μ s y • f y) x :=
      (hds_diff.hasFDerivAt.smul hfx_diff.hasFDerivAt).differentiableAt
    have ht2 : DifferentiableAt ℝ (fun y ↦ s y • coordDeriv μ f y) x :=
      (hs_diff.hasFDerivAt.smul hdf_diff.hasFDerivAt).differentiableAt
    have hcd2 : coordDeriv μ (coordDeriv μ φ) x =
        coordDeriv μ (coordDeriv μ s) x • f x +
        (2 * coordDeriv μ s x) • coordDeriv μ f x +
        s x • coordDeriv μ (coordDeriv μ f) x := by
      rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq hcd1_ev, ← coordDeriv_def,
        coordDeriv_add ht1 ht2 μ, coordDeriv_smul_complex hds_diff hfx_diff μ,
        coordDeriv_smul_complex hs_diff hdf_diff μ]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hstar_s : starRingEnd ℂ (s x) = s x := by
      simp [s, map_inv₀, Complex.conj_ofReal]
    have hin_φ : inner ℂ (φ x) (coordDeriv μ φ x) =
        (s x)⁻¹ * coordDeriv μ s x +
          s x ^ 2 * inner ℂ (f x) (coordDeriv μ f x) := by
      nth_rw 1 [hφ_eq]
      rw [hcd1, inner_smul_left, hstar_s, inner_add_right, inner_smul_right,
        inner_smul_right, inner_multiplet_self]
      have hss : s x * ((‖f x‖ ^ 2 : ℝ) : ℂ) = (s x)⁻¹ := by
        simp [s]
        have hnz : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf0)
        field_simp [hnz]
      calc s x * (coordDeriv μ s x * ((‖f x‖ ^ 2 : ℝ) : ℂ) +
            s x * inner ℂ (f x) (coordDeriv μ f x))
          = (s x * ((‖f x‖ ^ 2 : ℝ) : ℂ)) * coordDeriv μ s x +
              s x ^ 2 * inner ℂ (f x) (coordDeriv μ f x) := by ring
        _ = (s x)⁻¹ * coordDeriv μ s x + s x ^ 2 * inner ℂ (f x) (coordDeriv μ f x) := by
              rw [hss]
    have hss2 : s x ^ 2 = ((‖f x‖ ^ 2 : ℝ) : ℂ)⁻¹ := by simp [s]
    rw [hin_φ, hcd2, hcd1, hss2]
    set d2f := coordDeriv μ (coordDeriv μ f) x
    set df := coordDeriv μ f x
    set ds := coordDeriv μ s x
    set d2s := coordDeriv μ (coordDeriv μ s) x
    set z := inner ℂ (f x) df
    set r2 : ℂ := ((‖f x‖ ^ 2 : ℝ) : ℂ)
    have hr2 : r2 ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0))
    have hcomb : (d2s • f x + (2 * ds) • df + s x • d2f) -
        (2 * ((s x)⁻¹ * ds + r2⁻¹ * z)) • (ds • f x + s x • df) =
        (d2s - 2 * ((s x)⁻¹ * ds + r2⁻¹ * z) * ds) • f x +
        s x • (d2f - (2 * z / r2) • df) := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hs_ne, hr2]
      ring
    rw [hcomb, applyMat_add_right, applyMat_const_smul_right, hkill_f, smul_zero, zero_add,
      applyMat_const_smul_right]
    dsimp only [r2]
    push_cast
    rfl
  have hsum_eq : applyMat (1 - projMatrix φ x)
        (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ φ) x -
          (2 * inner ℂ (φ x) (coordDeriv μ φ x)) • coordDeriv μ φ x)) =
      s x • applyMat (1 - projMatrix φ x)
        (∑ μ : Fin 2, (coordDeriv μ (coordDeriv μ f) x -
          (2 * inner ℂ (f x) (coordDeriv μ f x) / (‖f x‖ ^ 2 : ℂ)) • coordDeriv μ f x)) := by
    simp only [Fin.sum_univ_two, applyMat_add_right, hterm 0, hterm 1, smul_add]
  rw [hsum_eq, smul_eq_zero, or_iff_right hs_ne]

end ProjectorFormalism

end

end Papers.arxiv_2509_05081
