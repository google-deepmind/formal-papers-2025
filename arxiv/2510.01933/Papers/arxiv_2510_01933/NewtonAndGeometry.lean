module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thor Catteau, Benjamin Glancy, Allen
   Holder, Angela Milkowski, Alexa Renner, Connor Tasik, Rebecca Testa, "Central Path Art",
   arXiv:2510.01933 (v1), https://arxiv.org/abs/2510.01933v1, DOI:
   https://doi.org/10.1080/17513472.2026.2713542. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01933.ConvergenceAnalysis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Newton Steps and Affine Transformations of Central Paths (Subsections 3.1 & 3.2)

Formalization of Subsections 3.1 and 3.2 of Catteau, Glancy, Holder, Milkowski, Renner, Tasik, and
Testa, *Central Path Art* (`arXiv:2510.01933v1`):

1. **Primal-dual Newton system `(9)` and Schur complement elimination `(10)` (Subsection 3.1)**:
   `newtonStepMatrix`, `newtonStepRhs`, `newtonStepSystem_iff` (`(9)`),
   `newtonStep_schur_general`, `newtonStep_feasible_invariance`,
   `newtonStep_feasible_iff_schur` (`(10)`), `posDef_schurComplement`,
   `existsUnique_newtonStep_feasible`, the complementarity midpoint deviation bound `(13)`
   (`complementarity_interpolation_midpoint_bound`,
   `complementarity_interpolation_midpoint_norm_bound`,
   `complementarity_midpoint_unscaled_mu_ne`), and `not_midpoint_max_uninterpolated_mu_example`.
2. **Redundant-constraint counterexample (Subsection 3.2, Figure 3)**:
   `redundant_constraint_same_polytope` and `redundant_constraint_disjoint_centralPath`.
3. **Affine transformation invariance (Theorem 5) and regular
   $k$-gon rotations**: `affineTransformSystem`, `kktSystem_affineTransform_iff`,
   `image_centralPath_affine`, `regularPolygonMatrix`, `rot2D`, `regularPolygonRotatedObj`, and
   `regularPolygonRotatedObj_apply`.
-/

public section

namespace Papers.arxiv_2510_01933

open Filter Set PaperLib
open scoped Matrix Topology BigOperators

/-! ### 9. Primal-Dual Newton Step System and Midpoint Deviation (Subsection 3.1) -/

section NewtonSystem

variable {m n : ℕ}

/-- Primal-dual Newton Jacobian matrix `(9)` for linear constraints
$G(x) = A x - b$:
$$\begin{bmatrix} 0 & 0 & A^T \\ A & I & 0 \\ 0 & Y & S \end{bmatrix}.$$ -/
def newtonStepMatrix (A : Matrix (Fin m) (Fin n) ℝ) (s y : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m ⊕ Fin m) (Fin n ⊕ Fin m ⊕ Fin m) ℝ
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl _, Sum.inr (Sum.inl _) => 0
  | Sum.inl j, Sum.inr (Sum.inr i) => A i j
  | Sum.inr (Sum.inl i), Sum.inl j => A i j
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl i') => if i = i' then 1 else 0
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr _), Sum.inl _ => 0
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inl i') => if i = i' then y i else 0
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr i') => if i = i' then s i else 0

/-- Right-hand side $-F(x, s, y, \mu) = (c - A^T y, b - A x - s, \mu e - S y)$ of the Newton step
system `(9)`. -/
def newtonStepRhs (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (s y : Fin m → ℝ) (μ : ℝ) :
    Fin n ⊕ Fin m ⊕ Fin m → ℝ
  | Sum.inl j => c j - (Aᵀ *ᵥ y) j
  | Sum.inr (Sum.inl i) => b i - (A *ᵥ x) i - s i
  | Sum.inr (Sum.inr i) => μ - s i * y i

/-- Componentwise characterization of the primal-dual Newton step system `(9)`. -/
theorem newtonStepSystem_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (s y : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (ds dy : Fin m → ℝ) :
    newtonStepMatrix A s y *ᵥ Sum.elim dx (Sum.elim ds dy) = newtonStepRhs A b c x s y μ ↔
      (Aᵀ *ᵥ dy = c - Aᵀ *ᵥ y) ∧
      (A *ᵥ dx + ds = b - A *ᵥ x - s) ∧
      (∀ i : Fin m, y i * ds i + s i * dy i = μ - s i * y i) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext j
      have hj := congr_fun h (Sum.inl j)
      simpa [newtonStepMatrix, newtonStepRhs, Matrix.mulVec, dotProduct] using hj
    · ext i
      have hi := congr_fun h (Sum.inr (Sum.inl i))
      simpa [newtonStepMatrix, newtonStepRhs, Matrix.mulVec, dotProduct] using hi
    · intro i
      have hi := congr_fun h (Sum.inr (Sum.inr i))
      simpa [newtonStepMatrix, newtonStepRhs, Matrix.mulVec, dotProduct] using hi
  · rintro ⟨h1, h2, h3⟩
    ext (j | i | i)
    · simpa [newtonStepMatrix, newtonStepRhs, Matrix.mulVec, dotProduct] using congr_fun h1 j
    · simpa [newtonStepMatrix, newtonStepRhs, Matrix.mulVec, dotProduct] using congr_fun h2 i
    · simpa [newtonStepMatrix, newtonStepRhs, Matrix.mulVec, dotProduct] using h3 i

private lemma schur_mulVec_apply (A : Matrix (Fin m) (Fin n) ℝ) (s y : Fin m → ℝ)
    (dx : Fin n → ℝ) (j : Fin n) :
    ((Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) *ᵥ dx) j =
      ∑ i : Fin m, A i j * (y i / s i) * (A *ᵥ dx) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- General Schur complement elimination (lines 755–756 of `arXiv:2510.01933v1`): any solution
`(dx, ds, dy)` to the Newton step system `(9)` with $s_i \neq 0$ satisfies
$A^T S^{-1} Y A \Delta x = A^T S^{-1} Y (b - A x - s) + c - \mu A^T S^{-1} e$. -/
theorem newtonStep_schur_general {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {s y : Fin m → ℝ} {μ : ℝ} (hs : ∀ i : Fin m, s i ≠ 0)
    {dx : Fin n → ℝ} {ds dy : Fin m → ℝ}
    (hstep : newtonStepMatrix A s y *ᵥ Sum.elim dx (Sum.elim ds dy) =
      newtonStepRhs A b c x s y μ) :
    (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) *ᵥ dx =
      Aᵀ *ᵥ (fun i ↦ (y i / s i) * (b i - (A *ᵥ x) i - s i)) +
        c - μ • (Aᵀ *ᵥ (fun i ↦ (s i)⁻¹)) := by
  obtain ⟨h1, h2, h3⟩ := (newtonStepSystem_iff A b c x s y μ dx ds dy).mp hstep
  ext j
  have h1j := congr_fun h1 j
  have hsum : ∑ i : Fin m, A i j * (y i / s i) * (A *ᵥ dx) i =
      ∑ i : Fin m, A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) +
        c j - μ * ∑ i : Fin m, A i j * (s i)⁻¹ := by
    have hterm : ∀ i : Fin m,
        A i j * (y i / s i) * (A *ᵥ dx) i =
          A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) +
            A i j * dy i + A i j * y i - μ * (A i j * (s i)⁻¹) := fun i ↦ by
      have h2i := congr_fun h2 i
      simp only [Pi.add_apply, Pi.sub_apply] at h2i
      have hdx_i : (A *ᵥ dx) i = b i - (A *ᵥ x) i - s i - ds i := by linarith
      have h3i := h3 i
      have hsi := hs i
      calc A i j * (y i / s i) * (A *ᵥ dx) i
        _ = A i j * (y i / s i) * (b i - (A *ᵥ x) i - s i - ds i) := by rw [hdx_i]
        _ = A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) -
              A i j * (s i)⁻¹ * (y i * ds i) := by
          field_simp [hsi]
        _ = A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) -
              A i j * (s i)⁻¹ * (μ - s i * y i - s i * dy i) := by
          have : y i * ds i = μ - s i * y i - s i * dy i := by linarith
          rw [this]
        _ = A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) +
              A i j * dy i + A i j * y i - μ * (A i j * (s i)⁻¹) := by
          field_simp [hsi]; ring
    calc ∑ i : Fin m, A i j * (y i / s i) * (A *ᵥ dx) i
      _ = ∑ i : Fin m, (A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) +
            A i j * dy i + A i j * y i - μ * (A i j * (s i)⁻¹)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin m, A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i))) +
            (∑ i : Fin m, A i j * dy i) + (∑ i : Fin m, A i j * y i) -
            μ * ∑ i : Fin m, A i j * (s i)⁻¹ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ i : Fin m, A i j * ((y i / s i) * (b i - (A *ᵥ x) i - s i)) +
            c j - μ * ∑ i : Fin m, A i j * (s i)⁻¹ := by
        have h1j' : ∑ i : Fin m, A i j * dy i = c j - ∑ i : Fin m, A i j * y i := by
          simpa [Matrix.mulVec, dotProduct] using h1j
        linarith
  rw [schur_mulVec_apply]
  simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct] using hsum

/-- Feasibility preservation along Newton updates (lines 760–766): if $A x + s = b$ and
$A \Delta x + \Delta s = 0$, then $A (x + \alpha \Delta x) + (s + \alpha \Delta s) = b$ for every
step length $\alpha \in \mathbb{R}$. -/
theorem newtonStep_feasible_invariance (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x dx : Fin n → ℝ) (s ds : Fin m → ℝ)
    (hfeas : A *ᵥ x + s = b) (hdir : A *ᵥ dx + ds = 0) (α : ℝ) :
    A *ᵥ (x + α • dx) + (s + α • ds) = b := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  calc A *ᵥ x + α • (A *ᵥ dx) + (s + α • ds)
    _ = (A *ᵥ x + s) + α • (A *ᵥ dx + ds) := by rw [smul_add]; abel
    _ = b + α • 0 := by rw [hfeas, hdir]
    _ = b := by simp

/-- Equivalence between the primal-dual Newton system `(9)` and the reduced Schur complement
system `(10)` when $(x, s)$ is primal feasible ($A x + s = b$):
$$A^T S^{-1} Y A \Delta x = c - \mu A^T S^{-1} e, \qquad
  \Delta s = -A \Delta x, \qquad \Delta y = \mu S^{-1} e - y - S^{-1} Y \Delta s.$$ -/
theorem newtonStep_feasible_iff_schur {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {s y : Fin m → ℝ} {μ : ℝ}
    (hfeas : A *ᵥ x + s = b) (hs : ∀ i : Fin m, s i ≠ 0)
    (dx : Fin n → ℝ) (ds dy : Fin m → ℝ) :
    newtonStepMatrix A s y *ᵥ Sum.elim dx (Sum.elim ds dy) = newtonStepRhs A b c x s y μ ↔
      ((Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) *ᵥ dx =
        c - μ • (Aᵀ *ᵥ (fun i ↦ (s i)⁻¹))) ∧
      (ds = -(A *ᵥ dx)) ∧
      (∀ i : Fin m, dy i = μ * (s i)⁻¹ - y i - (y i / s i) * ds i) := by
  have hrhs0 : b - A *ᵥ x - s = 0 := by
    ext i
    have hi := congr_fun hfeas i
    simp only [Pi.add_apply] at hi
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith
  have hrhs0_i : ∀ i : Fin m, b i - (A *ᵥ x) i - s i = 0 := fun i ↦ congr_fun hrhs0 i
  constructor
  · intro hstep
    have hschur := newtonStep_schur_general hs hstep
    simp only [hrhs0_i, mul_zero] at hschur
    have hzero : Aᵀ *ᵥ (fun _ : Fin m ↦ (0 : ℝ)) = 0 := by
      ext j; simp [Matrix.mulVec, dotProduct]
    rw [hzero, zero_add] at hschur
    obtain ⟨_, h2, h3⟩ := (newtonStepSystem_iff A b c x s y μ dx ds dy).mp hstep
    rw [hrhs0] at h2
    refine ⟨hschur, ?_, ?_⟩
    · ext i
      have h2i := congr_fun h2 i
      simp only [Pi.add_apply, Pi.zero_apply] at h2i
      simp only [Pi.neg_apply]
      linarith
    · intro i
      have h3i := h3 i
      have hsi := hs i
      field_simp [hsi]
      linarith
  · rintro ⟨hschur, hds, hdy⟩
    rw [newtonStepSystem_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext j
      have hschur_j := congr_fun hschur j
      rw [schur_mulVec_apply] at hschur_j
      have hsum : ∑ i : Fin m, A i j * dy i = c j - ∑ i : Fin m, A i j * y i := by
        have hterm : ∀ i : Fin m,
            A i j * dy i =
              A i j * (y i / s i) * (A *ᵥ dx) i + μ * (A i j * (s i)⁻¹) - A i j * y i :=
          fun i ↦ by
            have hdsi : ds i = -(A *ᵥ dx) i := congr_fun hds i
            rw [hdy i, hdsi]
            have hsi := hs i
            field_simp [hsi]; ring
        calc ∑ i : Fin m, A i j * dy i
          _ = ∑ i : Fin m, (A i j * (y i / s i) * (A *ᵥ dx) i +
                μ * (A i j * (s i)⁻¹) - A i j * y i) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (∑ i : Fin m, A i j * (y i / s i) * (A *ᵥ dx) i) +
                μ * (∑ i : Fin m, A i j * (s i)⁻¹) - ∑ i : Fin m, A i j * y i := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          _ = c j - ∑ i : Fin m, A i j * y i := by
            have hsj : ∑ i : Fin m, A i j * (y i / s i) * (A *ᵥ dx) i =
                c j - μ * ∑ i : Fin m, A i j * (s i)⁻¹ := by
              simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
                using hschur_j
            linarith
      simpa [Matrix.mulVec, dotProduct] using hsum
    · rw [hds, hrhs0, add_neg_cancel]
    · intro i
      rw [hdy i]
      have hsi := hs i
      field_simp [hsi]; ring

/-- Positive definiteness of the Schur complement matrix $A^T S^{-1} Y A \succ 0$ (lines 772–780)
when $A$ has full column rank and $s > 0, y > 0$. -/
theorem posDef_schurComplement {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {s y : Fin m → ℝ} (hs : ∀ i : Fin m, 0 < s i) (hy : ∀ i : Fin m, 0 < y i) :
    (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A).PosDef := by
  refine ⟨?_, fun vf hvne ↦ ?_⟩
  · ext j l
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · let v : Fin n → ℝ := fun i ↦ vf i
    have hquad : (vf.sum fun j xi ↦ vf.sum fun l xj ↦
        star xi * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * xj) =
        ∑ i : Fin m, (y i / s i) * (A *ᵥ v) i ^ 2 := by
      have houter : (vf.sum fun j xi ↦ vf.sum fun l xj ↦
          star xi * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * xj) =
          ∑ j : Fin n, vf.sum fun l xj ↦
            star (vf j) * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * xj :=
        Finsupp.sum_fintype vf _ (fun _ ↦ by simp)
      have hinner : ∀ j : Fin n,
          (vf.sum fun l xj ↦
            star (vf j) * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * xj) =
          ∑ l : Fin n,
            star (vf j) * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * vf l := fun j ↦
        Finsupp.sum_fintype vf _ (fun _ ↦ by simp)
      have hsum_inner :
          (∑ j : Fin n, vf.sum fun l xj ↦
            star (vf j) * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * xj) =
          ∑ j : Fin n, ∑ l : Fin n,
            star (vf j) * (Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A) j l * vf l :=
        Finset.sum_congr rfl fun j _ ↦ hinner j
      rw [houter, hsum_inner]
      simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change (∑ j : Fin n, ∑ l : Fin n, v j * (∑ i : Fin m, A i j * (y i / s i) * A i l) * v l) =
        ∑ i : Fin m, (y i / s i) * (A *ᵥ v) i ^ 2
      simp only [Finset.mul_sum, Finset.sum_mul]
      have hcomm1 :
          (∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin m, v j * (A i j * (y i / s i) * A i l) * v l) =
          ∑ j : Fin n, ∑ i : Fin m, ∑ l : Fin n, v j * (A i j * (y i / s i) * A i l) * v l :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hcomm1, Finset.sum_comm]
      have hterm_i : ∀ i : Fin m,
          (∑ j : Fin n, ∑ l : Fin n, v j * (A i j * (y i / s i) * A i l) * v l) =
          (y i / s i) * (A *ᵥ v) i ^ 2 := fun i ↦ by
        calc ∑ j : Fin n, ∑ l : Fin n, v j * (A i j * (y i / s i) * A i l) * v l
          _ = (y i / s i) * (∑ j : Fin n, A i j * v j) * (∑ l : Fin n, A i l * v l) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
          _ = (y i / s i) * (A *ᵥ v) i ^ 2 := by
            simp only [Matrix.mulVec, dotProduct]; ring
      exact Finset.sum_congr rfl fun i _ ↦ hterm_i i
    rw [hquad]
    have hv0 : v ≠ 0 := by
      intro h0
      apply hvne
      ext j
      exact congr_fun h0 j
    have hAv0 : A *ᵥ v ≠ 0 := fun h0 ↦ hv0 (hA (by simpa using h0))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hAv0
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (div_nonneg (hy i).le (hs i).le) (sq_nonneg _)
    · exact mul_pos (div_pos (hy i₀) (hs i₀)) (sq_pos_of_ne_zero hi₀)

/-- Existence and uniqueness of the primal-dual Newton step `(dx, ds, dy)` from any primal
feasible point `(x, s)` with `s > 0`, `y > 0`, and full column rank `A` (lines 735–738 and
782–787 of `arXiv:2510.01933v1`). -/
theorem existsUnique_newtonStep_feasible {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {x : Fin n → ℝ} {s y : Fin m → ℝ} (hfeas : A *ᵥ x + s = b)
    (hs : ∀ i : Fin m, 0 < s i) (hy : ∀ i : Fin m, 0 < y i) (μ : ℝ) :
    ∃! step : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ),
      newtonStepMatrix A s y *ᵥ Sum.elim step.1 (Sum.elim step.2.1 step.2.2) =
        newtonStepRhs A b c x s y μ := by
  have hs_ne : ∀ i : Fin m, s i ≠ 0 := fun i ↦ (hs i).ne'
  let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * Matrix.diagonal (fun i ↦ y i / s i) * A
  have hunit : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (posDef_schurComplement hA hs hy).isUnit
  let rhs : Fin n → ℝ := c - μ • (Aᵀ *ᵥ (fun i ↦ (s i)⁻¹))
  let dx : Fin n → ℝ := M⁻¹ *ᵥ rhs
  let ds : Fin m → ℝ := -(A *ᵥ dx)
  let dy : Fin m → ℝ := fun i ↦ μ * (s i)⁻¹ - y i - (y i / s i) * ds i
  refine ⟨(dx, ds, dy), ?_, ?_⟩
  · dsimp only
    rw [newtonStep_feasible_iff_schur hfeas hs_ne]
    refine ⟨?_, rfl, fun _ ↦ rfl⟩
    dsimp only [dx]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  · rintro ⟨dx', ds', dy'⟩ hstep
    dsimp only at hstep
    rw [newtonStep_feasible_iff_schur hfeas hs_ne] at hstep
    rcases hstep with ⟨hschur, hds', hdy'⟩
    have hdx' : dx' = dx := by
      calc dx' = (M⁻¹ * M) *ᵥ dx' := by
            rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
        _ = M⁻¹ *ᵥ (M *ᵥ dx') := by rw [Matrix.mulVec_mulVec]
        _ = M⁻¹ *ᵥ rhs := by rw [hschur]
    have hds_eq : ds' = ds := by rw [hds', hdx']
    have hdy_eq : dy' = dy := by
      ext i
      rw [hdy' i, hds_eq]
    exact Prod.ext hdx' (Prod.ext hds_eq hdy_eq)

/-- Algebraic expansion of the complementarity product along a linear interpolation
$s(\theta) = (1 - \theta) s^k + \theta s^{k+1}$, $y(\theta) = (1 - \theta) y^k + \theta y^{k+1}$. -/
private lemma complementarity_interpolation_identity (s₁ s₂ y₁ y₂ θ : ℝ) :
    ((1 - θ) * s₁ + θ * s₂) * ((1 - θ) * y₁ + θ * y₂) =
      (1 - θ) * (s₁ * y₁) + θ * (s₂ * y₂) - θ * (1 - θ) * (s₂ - s₁) * (y₂ - y₁) := by
  ring

/-- Midpoint deviation extremality `(13)`: on $\theta \in [0, 1]$,
the complementarity deviation from the linear interpolant $(1 - \theta) \mu_1 + \theta \mu_2$ along
the chord between pairs $(s^1, y^1)$ with $s^1 \odot y^1 = \mu_1 e$ and $(s^2, y^2)$ with
$s^2 \odot y^2 = \mu_2 e$ attains its maximum at the midpoint $\theta = 1/2$, where it equals
$\frac{1}{4} |(s^2_i - s^1_i)(y^2_i - y^1_i)|$. -/
theorem complementarity_interpolation_midpoint_bound {s₁ s₂ y₁ y₂ μ₁ μ₂ θ : ℝ}
    (h1 : s₁ * y₁ = μ₁) (h2 : s₂ * y₂ = μ₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |((1 - θ) * s₁ + θ * s₂) * ((1 - θ) * y₁ + θ * y₂) - ((1 - θ) * μ₁ + θ * μ₂)| ≤
      |((1 / 2 : ℝ) * s₁ + (1 / 2) * s₂) * ((1 / 2) * y₁ + (1 / 2) * y₂) -
        (1 / 2 : ℝ) * (μ₁ + μ₂)| ∧
      |((1 / 2 : ℝ) * s₁ + (1 / 2) * s₂) * ((1 / 2) * y₁ + (1 / 2) * y₂) -
        (1 / 2 : ℝ) * (μ₁ + μ₂)| =
        (1 / 4 : ℝ) * |(s₂ - s₁) * (y₂ - y₁)| := by
  have hdev : ∀ t : ℝ,
      ((1 - t) * s₁ + t * s₂) * ((1 - t) * y₁ + t * y₂) - ((1 - t) * μ₁ + t * μ₂) =
        -(t * (1 - t) * ((s₂ - s₁) * (y₂ - y₁))) := fun t ↦ by
    rw [complementarity_interpolation_identity, h1, h2]
    ring
  have hmid :
      |((1 / 2 : ℝ) * s₁ + (1 / 2) * s₂) * ((1 / 2) * y₁ + (1 / 2) * y₂) -
        (1 / 2 : ℝ) * (μ₁ + μ₂)| =
        (1 / 4 : ℝ) * |(s₂ - s₁) * (y₂ - y₁)| := by
    have hhalf : (1 / 2 : ℝ) * s₁ + (1 / 2) * s₂ = (1 - 1 / 2) * s₁ + (1 / 2) * s₂ := by ring
    have hhalf' : (1 / 2 : ℝ) * y₁ + (1 / 2) * y₂ = (1 - 1 / 2) * y₁ + (1 / 2) * y₂ := by ring
    have hhalfμ : (1 / 2 : ℝ) * (μ₁ + μ₂) = (1 - 1 / 2) * μ₁ + (1 / 2) * μ₂ := by ring
    rw [hhalf, hhalf', hhalfμ, hdev (1 / 2), abs_neg, abs_mul, abs_of_nonneg (by norm_num)]
    norm_num
  refine ⟨?_, hmid⟩
  rw [hmid, hdev θ, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  nlinarith [sq_nonneg (θ - 1 / 2)]

/-- Vector Euclidean-norm version of the midpoint deviation bound `(13)`
(lines 825–828 of `arXiv:2510.01933v1`): along the chord between
pairs $(s^1, y^1)$ with $s^1 \odot y^1 = \mu_1 e$ and $(s^2, y^2)$ with $s^2 \odot y^2 = \mu_2 e$,
the $\ell_2$ norm of the deviation from $((1 - \theta)\mu_1 + \theta \mu_2)e$ at any
$\theta \in [0, 1]$ is bounded by
$\frac{1}{4} \|(s^1 + s^2) \odot (y^1 + y^2) - 2(\mu_1 + \mu_2)e\|_2$. -/
theorem complementarity_interpolation_midpoint_norm_bound {m : ℕ} {s₁ s₂ y₁ y₂ : Fin m → ℝ}
    {μ₁ μ₂ θ : ℝ} (h1 : ∀ i, s₁ i * y₁ i = μ₁) (h2 : ∀ i, s₂ i * y₂ i = μ₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦
      ((1 - θ) * s₁ i + θ * s₂ i) * ((1 - θ) * y₁ i + θ * y₂ i) -
        ((1 - θ) * μ₁ + θ * μ₂))‖ ≤
      (1 / 4 : ℝ) * ‖WithLp.toLp 2 (fun i : Fin m ↦
        (s₁ i + s₂ i) * (y₁ i + y₂ i) - 2 * (μ₁ + μ₂))‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have h14 : (1 / 4 : ℝ) = √((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h14, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs]
  obtain ⟨hle, heq⟩ := complementarity_interpolation_midpoint_bound (h1 i) (h2 i) hθ0 hθ1
  have hid4 : (s₁ i + s₂ i) * (y₁ i + y₂ i) - 2 * (μ₁ + μ₂) =
      -((s₂ i - s₁ i) * (y₂ i - y₁ i)) := by
    have hi1 := h1 i
    have hi2 := h2 i
    linear_combination 2 * hi1 + 2 * hi2
  have hle' :
      |((1 - θ) * s₁ i + θ * s₂ i) * ((1 - θ) * y₁ i + θ * y₂ i) -
        ((1 - θ) * μ₁ + θ * μ₂)| ≤
        (1 / 4 : ℝ) * |(s₁ i + s₂ i) * (y₁ i + y₂ i) - 2 * (μ₁ + μ₂)| := by
    rw [hid4, abs_neg]
    exact hle.trans_eq heq
  nlinarith [abs_nonneg (((1 - θ) * s₁ i + θ * s₂ i) * ((1 - θ) * y₁ i + θ * y₂ i) -
      ((1 - θ) * μ₁ + θ * μ₂)),
    abs_nonneg ((s₁ i + s₂ i) * (y₁ i + y₂ i) - 2 * (μ₁ + μ₂))]

/-- Witness showing that factoring $\frac{1}{4}$ out of the midpoint residual `(13)` requires
scaling $\mu$ to $4 \mu$: without scaling $\mu$, the
unscaled identity fails for distinct positive pairs $s_1 = 1, s_2 = 4, y_1 = 3, y_2 = 3/4$ at
$\mu = 3$. -/
theorem complementarity_midpoint_unscaled_mu_ne :
    ∃ s₁ s₂ y₁ y₂ μ : ℝ,
      0 < s₁ ∧ 0 < s₂ ∧ 0 < y₁ ∧ 0 < y₂ ∧ s₁ ≠ s₂ ∧ s₁ * y₁ = μ ∧ s₂ * y₂ = μ ∧
        |((1 / 2 : ℝ) * s₁ + (1 / 2 : ℝ) * s₂) * ((1 / 2 : ℝ) * y₁ + (1 / 2 : ℝ) * y₂) - μ| ≠
          (1 / 4 : ℝ) * |(s₁ + s₂) * (y₁ + y₂) - μ| := by
  refine ⟨1, 4, 3, 3 / 4, 3, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Fraction-to-the-boundary step size
$\alpha = \omega \min(\{1\} \cup \{-v_i / \Delta v_i \mid \Delta v_i < 0\})$
from Subsection 3.1 (lines 725–733 of `arXiv:2510.01933v1`). -/
noncomputable def fractionToBoundaryStep {m : ℕ} (v dv : Fin m → ℝ) (ω : ℝ) : ℝ :=
  ω * (insert (1 : ℝ)
    ((Finset.univ.filter fun i : Fin m ↦ dv i < 0).image fun i ↦ -v i / dv i)).inf'
    (Finset.insert_nonempty _ _) id

private lemma pos_fractionToBoundaryStep_inf {m : ℕ} {v dv : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) :
    0 < (insert (1 : ℝ)
      ((Finset.univ.filter fun i : Fin m ↦ dv i < 0).image fun i ↦ -v i / dv i)).inf'
      (Finset.insert_nonempty _ _) id := by
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_inf'
    (Finset.insert_nonempty (1 : ℝ)
      ((Finset.univ.filter fun i : Fin m ↦ dv i < 0).image fun i ↦ -v i / dv i)) id
  rw [heq]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hr
  rcases hr with rfl | ⟨i, hdv, rfl⟩
  · exact zero_lt_one
  · have hneg : 0 < -dv i := neg_pos.mpr hdv
    rw [neg_div, ← div_neg]
    exact div_pos (hv i) hneg

/-- Strict positivity of the fraction-to-the-boundary step size $\alpha > 0$ when $v > 0$ and
$\omega > 0$ (Subsection 3.1, lines 725–731). -/
theorem pos_fractionToBoundaryStep {m : ℕ} {v dv : Fin m → ℝ} {ω : ℝ}
    (hv : ∀ i : Fin m, 0 < v i) (hω : 0 < ω) :
    0 < fractionToBoundaryStep v dv ω :=
  mul_pos hω (pos_fractionToBoundaryStep_inf hv)

/-- Strict interior preservation $v + \alpha \Delta v > 0$ along a damped
fraction-to-the-boundary step with $0 < \omega < 1$ (Subsection 3.1, lines 715–733). -/
theorem pos_add_fractionToBoundaryStep_mul {m : ℕ} {v dv : Fin m → ℝ} {ω : ℝ}
    (hv : ∀ i : Fin m, 0 < v i) (hω0 : 0 < ω) (hω1 : ω < 1) :
    ∀ i : Fin m, 0 < v i + fractionToBoundaryStep v dv ω * dv i := by
  intro i
  have hα_pos : 0 < fractionToBoundaryStep v dv ω := pos_fractionToBoundaryStep hv hω0
  by_cases hdv : 0 ≤ dv i
  · exact add_pos_of_pos_of_nonneg (hv i) (mul_nonneg hα_pos.le hdv)
  · have hdv_neg : dv i < 0 := lt_of_not_ge hdv
    have hmem : -v i / dv i ∈ insert (1 : ℝ)
        ((Finset.univ.filter fun j : Fin m ↦ dv j < 0).image fun j ↦ -v j / dv j) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨i, hdv_neg, rfl⟩
    have hinf_le : (insert (1 : ℝ)
        ((Finset.univ.filter fun j : Fin m ↦ dv j < 0).image fun j ↦ -v j / dv j)).inf'
        (Finset.insert_nonempty _ _) id ≤ -v i / dv i :=
      Finset.inf'_le id hmem
    have hinf_pos := pos_fractionToBoundaryStep_inf (dv := dv) hv
    have hα_lt : fractionToBoundaryStep v dv ω < -v i / dv i := by
      calc fractionToBoundaryStep v dv ω
        _ = ω * (insert (1 : ℝ) ((Finset.univ.filter fun j : Fin m ↦ dv j < 0).image
              fun j ↦ -v j / dv j)).inf' (Finset.insert_nonempty _ _) id := rfl
        _ < 1 * (insert (1 : ℝ) ((Finset.univ.filter fun j : Fin m ↦ dv j < 0).image
              fun j ↦ -v j / dv j)).inf' (Finset.insert_nonempty _ _) id :=
          mul_lt_mul_of_pos_right hω1 hinf_pos
        _ ≤ -v i / dv i := by linarith
    rw [neg_div, ← div_neg] at hα_lt
    have hmul_lt : fractionToBoundaryStep v dv ω * -dv i < v i :=
      (lt_div_iff₀ (neg_pos.mpr hdv_neg)).mp hα_lt
    linarith

/-- Nonnegativity preservation $v + \alpha \Delta v \ge 0$ along a fraction-to-the-boundary step
with $0 \le \omega \le 1$ (Subsection 3.1, lines 721–733). -/
theorem nonneg_add_fractionToBoundaryStep_mul {m : ℕ} {v dv : Fin m → ℝ} {ω : ℝ}
    (hv : ∀ i : Fin m, 0 < v i) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ∀ i : Fin m, 0 ≤ v i + fractionToBoundaryStep v dv ω * dv i := by
  rcases eq_or_lt_of_le hω0 with rfl | hω_pos
  · intro i
    simp only [fractionToBoundaryStep, zero_mul, add_zero]
    exact (hv i).le
  · rcases eq_or_lt_of_le hω1 with rfl | hω_lt
    · intro i
      have hinf_pos := pos_fractionToBoundaryStep_inf (dv := dv) hv
      have hα_nonneg : 0 ≤ fractionToBoundaryStep v dv 1 :=
        mul_nonneg zero_le_one hinf_pos.le
      by_cases hdv : 0 ≤ dv i
      · exact add_nonneg (hv i).le (mul_nonneg hα_nonneg hdv)
      · have hdv_neg : dv i < 0 := lt_of_not_ge hdv
        have hmem : -v i / dv i ∈ insert (1 : ℝ)
            ((Finset.univ.filter fun j : Fin m ↦ dv j < 0).image fun j ↦ -v j / dv j) := by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact Or.inr ⟨i, hdv_neg, rfl⟩
        have hinf_le : (insert (1 : ℝ)
            ((Finset.univ.filter fun j : Fin m ↦ dv j < 0).image fun j ↦ -v j / dv j)).inf'
            (Finset.insert_nonempty _ _) id ≤ -v i / dv i :=
          Finset.inf'_le id hmem
        have hα_le : fractionToBoundaryStep v dv 1 ≤ -v i / dv i := by
          simpa [fractionToBoundaryStep] using hinf_le
        rw [neg_div, ← div_neg] at hα_le
        have hmul_le : fractionToBoundaryStep v dv 1 * -dv i ≤ v i :=
          (le_div_iff₀ (neg_pos.mpr hdv_neg)).mp hα_le
        linarith
    · intro i
      exact (pos_add_fractionToBoundaryStep_mul hv hω_pos hω_lt i).le

/-- Witness showing that without the minus sign on $v_i / \Delta v_i$, the fraction-to-the-boundary
formula from Subsection 3.1 (lines 725–728 of `arXiv:2510.01933v1`) can produce a strictly
negative step size. -/
theorem not_pos_unnegated_fractionToBoundaryStep_example :
    let v : Fin 1 → ℝ := ![1]
    let dv : Fin 1 → ℝ := ![-2]
    let ω : ℝ := 1 / 2
    ω * (insert (1 : ℝ)
      ((Finset.univ.filter fun i : Fin 1 ↦ dv i < 0).image fun i ↦ v i / dv i)).inf'
      (Finset.insert_nonempty _ _) id < 0 := by
  intro v dv ω
  have hmem : (-1 / 2 : ℝ) ∈ insert (1 : ℝ)
      ((Finset.univ.filter fun i : Fin 1 ↦ dv i < 0).image fun i ↦ v i / dv i) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine Or.inr ⟨0, by norm_num [dv], ?_⟩
    norm_num [v, dv]
  have hinf : (insert (1 : ℝ)
      ((Finset.univ.filter fun i : Fin 1 ↦ dv i < 0).image fun i ↦ v i / dv i)).inf'
      (Finset.insert_nonempty _ _) id ≤ -1 / 2 := Finset.inf'_le id hmem
  dsimp only [ω]
  linarith

end NewtonSystem

/-! ### 10. Redundant-Constraint Counterexample (Subsection 3.2, Figure 3) -/

section RedundantConstraintExample

/-- Constraint matrix $A \in \mathbb{R}^{4 \times 2}$ defining the square $[-1, 1]^2$ via
$A x \le e$ (lines 915–916). -/
def box2DMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; -1, 0; 0, 1; 0, -1]

/-- Augmented constraint matrix $\hat{A} \in \mathbb{R}^{5 \times 2}$ obtained by appending the
redundant inequality $\frac{1}{2} x_1 + \frac{1}{2} x_2 \le 1$ (lines 918–919). -/
noncomputable def box2DRedundantMatrix : Matrix (Fin 5) (Fin 2) ℝ :=
  !![1, 0; -1, 0; 0, 1; 0, -1; 1 / 2, 1 / 2]

/-- The 4-constraint system $G(x) = A x - e$ on $[-1, 1]^2$. -/
def box2DSystem : AffineConvexSystem 4 2 where
  A := box2DMatrix
  b := fun _ ↦ 1
  fullColumnRank := by
    intro x y h
    have h0 := congr_fun h 0
    have h2 := congr_fun h 2
    ext i
    fin_cases i
    · simpa [box2DMatrix, Matrix.mulVec, dotProduct] using h0
    · simpa [box2DMatrix, Matrix.mulVec, dotProduct] using h2
  nonempty_strictInterior :=
    ⟨0, Optimization.mem_polyhedronStrictInterior_iff.mpr fun _ ↦ by simp⟩
  isCompact_feasibleSet := by
    have heq :
        box2DMatrix.halfspacePolyhedron (fun _ : Fin 4 ↦ (1 : ℝ)) =
          Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
      ext x
      simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Metric.mem_closedBall,
        dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le]
      constructor
      · intro h i
        fin_cases i
        · dsimp only; simp only [Fin.zero_eta]
          exact ⟨by have := h 1; simp [box2DMatrix, Matrix.mulVec, dotProduct] at this; linarith,
            by have := h 0; simp [box2DMatrix, Matrix.mulVec, dotProduct] at this; linarith⟩
        · dsimp only; simp only [Fin.mk_one]
          exact ⟨by have := h 3; simp [box2DMatrix, Matrix.mulVec, dotProduct] at this; linarith,
            by have := h 2; simp [box2DMatrix, Matrix.mulVec, dotProduct] at this; linarith⟩
      · intro h i
        fin_cases i <;>
          simp [box2DMatrix, Matrix.mulVec, dotProduct] <;>
          linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2]
    rw [heq]
    exact isCompact_closedBall 0 1

private lemma box2DMatrix_mulVec (x : Fin 2 → ℝ) :
    box2DMatrix *ᵥ x = fun i : Fin 4 ↦ match i with
      | 0 => x 0
      | 1 => -x 0
      | 2 => x 1
      | 3 => -x 1 := by
  ext i; fin_cases i <;> simp [box2DMatrix, Matrix.mulVec, dotProduct]

private lemma box2DMatrix_transpose_mulVec (y : Fin 4 → ℝ) :
    box2DMatrixᵀ *ᵥ y = ![y 0 - y 1, y 2 - y 3] := by
  ext i; fin_cases i <;>
    simp [box2DMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Witness showing that for consecutive iterates $(s^1, y^1)$ at $\mu_1$ and $(s^2, y^2)$ at
$\mu_2$ with $\mu_1 \neq \mu_2$, the complementarity deviation from the uninterpolated endpoint
$\mu_1 e$ in `(13)` (`CentralPathArt_arXiv.tex:815-829`) need not
attain its maximum over $\theta \in [0, 1]$ at $\theta = 1/2$: on `box2DSystem` with $c = 0$,
$\mu_1 = 2$, and $\mu_2 = 1$, the $\ell_2$ deviation at $\theta = 1/2$ is $1 < 2$, strictly less
than the deviation at $\theta = 1$. -/
theorem not_midpoint_max_uninterpolated_mu_example :
    ∃ (x₁ x₂ : Fin 2 → ℝ) (s₁ y₁ s₂ y₂ : Fin 4 → ℝ) (μ₁ μ₂ : ℝ),
      0 < μ₁ ∧ 0 < μ₂ ∧ μ₁ ≠ μ₂ ∧
      kktSystem box2DSystem.toSmoothConvexSystem.G ![0, 0] μ₁ x₁ s₁ y₁ ∧
      kktSystem box2DSystem.toSmoothConvexSystem.G ![0, 0] μ₂ x₂ s₂ y₂ ∧
      ‖WithLp.toLp 2 (fun i : Fin 4 ↦
          ((1 / 2 : ℝ) * s₁ i + (1 / 2) * s₂ i) *
            ((1 / 2) * y₁ i + (1 / 2) * y₂ i) - μ₁)‖ <
        ‖WithLp.toLp 2 (fun i : Fin 4 ↦
          ((1 - (1 : ℝ)) * s₁ i + (1 : ℝ) * s₂ i) *
            ((1 - (1 : ℝ)) * y₁ i + (1 : ℝ) * y₂ i) - μ₁)‖ := by
  refine ⟨0, 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, 2, 1,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [AffineConvexSystem.toSmoothConvexSystem_G, kktSystem_affine_iff]
    refine ⟨?_, ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    · change box2DMatrixᵀ *ᵥ (fun _ : Fin 4 ↦ (2 : ℝ)) = ![0, 0]
      rw [box2DMatrix_transpose_mulVec]
      ext i
      fin_cases i <;> norm_num
    · change box2DMatrix *ᵥ (0 : Fin 2 → ℝ) + (fun _ ↦ 1) = (fun _ ↦ 1)
      rw [box2DMatrix_mulVec]
      ext i
      fin_cases i <;> norm_num
  · rw [AffineConvexSystem.toSmoothConvexSystem_G, kktSystem_affine_iff]
    refine ⟨?_, ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    · change box2DMatrixᵀ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = ![0, 0]
      rw [box2DMatrix_transpose_mulVec]
      ext i
      fin_cases i <;> norm_num
    · change box2DMatrix *ᵥ (0 : Fin 2 → ℝ) + (fun _ ↦ 1) = (fun _ ↦ 1)
      rw [box2DMatrix_mulVec]
      ext i
      fin_cases i <;> norm_num
  · rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    norm_num [Fin.sum_univ_four]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

private lemma box2DRedundantMatrix_mulVec (x : Fin 2 → ℝ) :
    box2DRedundantMatrix *ᵥ x = fun i : Fin 5 ↦ match i with
      | 0 => x 0
      | 1 => -x 0
      | 2 => x 1
      | 3 => -x 1
      | 4 => (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := by
  ext i; fin_cases i <;> simp [box2DRedundantMatrix, Matrix.mulVec, dotProduct]

private lemma box2DRedundantMatrix_transpose_mulVec (y : Fin 5 → ℝ) :
    box2DRedundantMatrixᵀ *ᵥ y =
      ![y 0 - y 1 + (1 / 2 : ℝ) * y 4, y 2 - y 3 + (1 / 2 : ℝ) * y 4] := by
  ext i; fin_cases i <;>
    simp [box2DRedundantMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- The 5-constraint system $\hat{G}(x) = \hat{A} x - e$ obtained by adding the redundant
inequality $\frac{1}{2} x_1 + \frac{1}{2} x_2 \le 1$. -/
noncomputable def box2DRedundantSystem : AffineConvexSystem 5 2 where
  A := box2DRedundantMatrix
  b := fun _ ↦ 1
  fullColumnRank := by
    intro x y h
    have h0 := congr_fun h 0
    have h2 := congr_fun h 2
    ext i
    fin_cases i
    · simpa [box2DRedundantMatrix, Matrix.mulVec, dotProduct] using h0
    · simpa [box2DRedundantMatrix, Matrix.mulVec, dotProduct] using h2
  nonempty_strictInterior :=
    ⟨0, Optimization.mem_polyhedronStrictInterior_iff.mpr fun _ ↦ by simp⟩
  isCompact_feasibleSet := by
    have hsub :
        box2DRedundantMatrix.halfspacePolyhedron (fun _ : Fin 5 ↦ (1 : ℝ)) ⊆
          box2DMatrix.halfspacePolyhedron (fun _ : Fin 4 ↦ (1 : ℝ)) := by
      intro x hx i
      fin_cases i
      · simpa [box2DMatrix, box2DRedundantMatrix] using hx 0
      · simpa [box2DMatrix, box2DRedundantMatrix] using hx 1
      · simpa [box2DMatrix, box2DRedundantMatrix] using hx 2
      · simpa [box2DMatrix, box2DRedundantMatrix] using hx 3
    exact box2DSystem.isCompact_feasibleSet.of_isClosed_subset
      (Matrix.isClosed_halfspacePolyhedron _ _) hsub

/-- Adding $\frac{1}{2} x_1 + \frac{1}{2} x_2 \le 1$ does not change the feasible polytope
$[-1, 1]^2$ (line 924). -/
theorem redundant_constraint_same_polytope :
    box2DSystem.toSmoothConvexSystem.feasibleSet =
      box2DRedundantSystem.toSmoothConvexSystem.feasibleSet := by
  ext x
  simp only [SmoothConvexSystem.mem_feasibleSet_iff, AffineConvexSystem.toSmoothConvexSystem_G,
    AffineConvexSystem.G_apply, box2DSystem, box2DRedundantSystem, box2DMatrix_mulVec,
    box2DRedundantMatrix_mulVec, Pi.sub_apply, sub_nonpos]
  constructor
  · intro h i
    fin_cases i
    · simpa using h 0
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3
    · have hx1 := h 0
      have hx2 := h 2
      dsimp only at hx1 hx2 ⊢
      linarith
  · intro h i
    fin_cases i
    · simpa using h 0
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3

/-- Disjointness of the central paths $\mathbf{P}(G(x), c)$ and $\mathbf{P}(\hat{G}(x), c)$ for
$c = (1, 2)^T$ (lines 926–938, Figure 3): even though the feasible polytopes coincide, adding
the redundant inequality $\frac{1}{2} x_1 + \frac{1}{2} x_2 \le 1$ shifts the central path
completely off the original trajectory. -/
theorem redundant_constraint_disjoint_centralPath :
    Disjoint (centralPath box2DSystem.toSmoothConvexSystem.G ![1, 2])
      (centralPath box2DRedundantSystem.toSmoothConvexSystem.G ![1, 2]) := by
  rw [Set.disjoint_left]
  rintro x ⟨μ₁, hμ₁, s₁, y₁, hkkt₁⟩ ⟨μ₂, hμ₂, s₂, y₂, hkkt₂⟩
  rw [AffineConvexSystem.toSmoothConvexSystem_G, kktSystem_affine_iff] at hkkt₁ hkkt₂
  obtain ⟨hdual₁, hfeas₁, hcomp₁, hs₁, hy₁⟩ := hkkt₁
  obtain ⟨hdual₂, hfeas₂, hcomp₂, hs₂, hy₂⟩ := hkkt₂
  change box2DMatrix *ᵥ x + s₁ = (fun _ ↦ 1) at hfeas₁
  change box2DMatrixᵀ *ᵥ y₁ = ![1, 2] at hdual₁
  change box2DRedundantMatrix *ᵥ x + s₂ = (fun _ ↦ 1) at hfeas₂
  change box2DRedundantMatrixᵀ *ᵥ y₂ = ![1, 2] at hdual₂
  rw [box2DMatrix_mulVec] at hfeas₁
  rw [box2DMatrix_transpose_mulVec] at hdual₁
  rw [box2DRedundantMatrix_mulVec] at hfeas₂
  rw [box2DRedundantMatrix_transpose_mulVec] at hdual₂
  have hs1_0 : s₁ 0 = 1 - x 0 := by
    have := congr_fun hfeas₁ 0; dsimp only [Pi.add_apply] at this; linarith
  have hs1_1 : s₁ 1 = 1 + x 0 := by
    have := congr_fun hfeas₁ 1; dsimp only [Pi.add_apply] at this; linarith
  have hs1_2 : s₁ 2 = 1 - x 1 := by
    have := congr_fun hfeas₁ 2; dsimp only [Pi.add_apply] at this; linarith
  have hs1_3 : s₁ 3 = 1 + x 1 := by
    have := congr_fun hfeas₁ 3; dsimp only [Pi.add_apply] at this; linarith
  have hd1_0 : y₁ 0 - y₁ 1 = 1 := by
    have := congr_fun hdual₁ 0; dsimp only [Matrix.cons_val_zero] at this; exact this
  have hd1_1 : y₁ 2 - y₁ 3 = 2 := by
    have := congr_fun hdual₁ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have hx0_bounds : -1 < x 0 ∧ x 0 < 1 := ⟨by linarith [hs₁ 1], by linarith [hs₁ 0]⟩
  have hx1_bounds : -1 < x 1 ∧ x 1 < 1 := ⟨by linarith [hs₁ 3], by linarith [hs₁ 2]⟩
  have h1x0_pos : 0 < 1 - x 0 ^ 2 := by nlinarith [hx0_bounds.1, hx0_bounds.2]
  have h1x1_pos : 0 < 1 - x 1 ^ 2 := by nlinarith [hx1_bounds.1, hx1_bounds.2]
  have hrel1 : 2 * (1 - x 1 ^ 2) * x 0 = (1 - x 0 ^ 2) * x 1 := by
    have hc10 := hcomp₁ 0; have hc11 := hcomp₁ 1; have hc12 := hcomp₁ 2; have hc13 := hcomp₁ 3
    rw [hs1_0] at hc10; rw [hs1_1] at hc11; rw [hs1_2] at hc12; rw [hs1_3] at hc13
    have hy10 : y₁ 0 = μ₁ / (1 - x 0) :=
      eq_div_of_mul_eq (by linarith) (mul_comm (1 - x 0) (y₁ 0) ▸ hc10)
    have hy11 : y₁ 1 = μ₁ / (1 + x 0) :=
      eq_div_of_mul_eq (by linarith) (mul_comm (1 + x 0) (y₁ 1) ▸ hc11)
    have hy12 : y₁ 2 = μ₁ / (1 - x 1) :=
      eq_div_of_mul_eq (by linarith) (mul_comm (1 - x 1) (y₁ 2) ▸ hc12)
    have hy13 : y₁ 3 = μ₁ / (1 + x 1) :=
      eq_div_of_mul_eq (by linarith) (mul_comm (1 + x 1) (y₁ 3) ▸ hc13)
    have hdiff0 : 2 * μ₁ * x 0 = 1 - x 0 ^ 2 := by
      rw [hy10, hy11] at hd1_0
      have hne1 : 1 - x 0 ≠ 0 := by linarith
      have hne2 : 1 + x 0 ≠ 0 := by linarith
      field_simp [hne1, hne2] at hd1_0
      linarith
    have hdiff1 : 2 * μ₁ * x 1 = 2 * (1 - x 1 ^ 2) := by
      rw [hy12, hy13] at hd1_1
      have hne1 : 1 - x 1 ≠ 0 := by linarith
      have hne2 : 1 + x 1 ≠ 0 := by linarith
      field_simp [hne1, hne2] at hd1_1
      linarith
    calc 2 * (1 - x 1 ^ 2) * x 0
      _ = (2 * μ₁ * x 1) * x 0 := by rw [← hdiff1]
      _ = (2 * μ₁ * x 0) * x 1 := by ring
      _ = (1 - x 0 ^ 2) * x 1 := by rw [hdiff0]
  have hx0_pos : 0 < x 0 := by
    have hc10 := hcomp₁ 0; have hc11 := hcomp₁ 1
    rw [hs1_0] at hc10; rw [hs1_1] at hc11
    nlinarith [hy₁ 0, hy₁ 1]
  have hx1_pos : 0 < x 1 := by
    have hc12 := hcomp₁ 2; have hc13 := hcomp₁ 3
    rw [hs1_2] at hc12; rw [hs1_3] at hc13
    nlinarith [hy₁ 2, hy₁ 3]
  have hs2_0 : s₂ 0 = 1 - x 0 := by
    have := congr_fun hfeas₂ 0; dsimp only [Pi.add_apply] at this; linarith
  have hs2_1 : s₂ 1 = 1 + x 0 := by
    have := congr_fun hfeas₂ 1; dsimp only [Pi.add_apply] at this; linarith
  have hs2_2 : s₂ 2 = 1 - x 1 := by
    have := congr_fun hfeas₂ 2; dsimp only [Pi.add_apply] at this; linarith
  have hs2_3 : s₂ 3 = 1 + x 1 := by
    have := congr_fun hfeas₂ 3; dsimp only [Pi.add_apply] at this; linarith
  have hd2_0 : y₂ 0 - y₂ 1 + (1 / 2 : ℝ) * y₂ 4 = 1 := by
    have := congr_fun hdual₂ 0; dsimp only [Matrix.cons_val_zero] at this; exact this
  have hd2_1 : y₂ 2 - y₂ 3 + (1 / 2 : ℝ) * y₂ 4 = 2 := by
    have := congr_fun hdual₂ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have hc20 := hcomp₂ 0; have hc21 := hcomp₂ 1; have hc22 := hcomp₂ 2; have hc23 := hcomp₂ 3
  rw [hs2_0] at hc20; rw [hs2_1] at hc21; rw [hs2_2] at hc22; rw [hs2_3] at hc23
  have hy20 : y₂ 0 = μ₂ / (1 - x 0) :=
    eq_div_of_mul_eq (by linarith) (mul_comm (1 - x 0) (y₂ 0) ▸ hc20)
  have hy21 : y₂ 1 = μ₂ / (1 + x 0) :=
    eq_div_of_mul_eq (by linarith) (mul_comm (1 + x 0) (y₂ 1) ▸ hc21)
  have hy22 : y₂ 2 = μ₂ / (1 - x 1) :=
    eq_div_of_mul_eq (by linarith) (mul_comm (1 - x 1) (y₂ 2) ▸ hc22)
  have hy23 : y₂ 3 = μ₂ / (1 + x 1) :=
    eq_div_of_mul_eq (by linarith) (mul_comm (1 + x 1) (y₂ 3) ▸ hc23)
  have hdiff2_0 : 2 * μ₂ * x 0 = (1 - (1 / 2 : ℝ) * y₂ 4) * (1 - x 0 ^ 2) := by
    rw [hy20, hy21] at hd2_0
    have hne1 : 1 - x 0 ≠ 0 := by linarith
    have hne2 : 1 + x 0 ≠ 0 := by linarith
    field_simp [hne1, hne2] at hd2_0
    linarith
  have hdiff2_1 : 2 * μ₂ * x 1 = (2 - (1 / 2 : ℝ) * y₂ 4) * (1 - x 1 ^ 2) := by
    rw [hy22, hy23] at hd2_1
    have hne1 : 1 - x 1 ≠ 0 := by linarith
    have hne2 : 1 + x 1 ≠ 0 := by linarith
    field_simp [hne1, hne2] at hd2_1
    linarith
  have hy24_pos : 0 < y₂ 4 := hy₂ 4
  have hrel2 : (2 - (1 / 2 : ℝ) * y₂ 4) * (2 * (1 - x 1 ^ 2) * x 0) =
      2 * (1 - (1 / 2 : ℝ) * y₂ 4) * ((1 - x 0 ^ 2) * x 1) := by
    calc (2 - (1 / 2 : ℝ) * y₂ 4) * (2 * (1 - x 1 ^ 2) * x 0)
      _ = 2 * ((2 - (1 / 2 : ℝ) * y₂ 4) * (1 - x 1 ^ 2)) * x 0 := by ring
      _ = 2 * (2 * μ₂ * x 1) * x 0 := by rw [hdiff2_1]
      _ = 2 * ((2 * μ₂ * x 0) * x 1) := by ring
      _ = 2 * (((1 - (1 / 2 : ℝ) * y₂ 4) * (1 - x 0 ^ 2)) * x 1) := by rw [hdiff2_0]
      _ = 2 * (1 - (1 / 2 : ℝ) * y₂ 4) * ((1 - x 0 ^ 2) * x 1) := by ring
  rw [hrel1] at hrel2
  have hpos_prod : 0 < (1 - x 0 ^ 2) * x 1 := mul_pos h1x0_pos hx1_pos
  nlinarith

/-- Non-equality of the central paths $\mathbf{P}(G(x), c) \neq \mathbf{P}(\hat{G}(x), c)$ for
$c = (1, 2)^T$ (lines 926–938, Figure 3), deduced from nonemptiness at $\mu = 1$ and
`redundant_constraint_disjoint_centralPath`. -/
theorem redundant_constraint_ne_centralPath :
    centralPath box2DSystem.toSmoothConvexSystem.G ![1, 2] ≠
      centralPath box2DRedundantSystem.toSmoothConvexSystem.G ![1, 2] := by
  intro heq
  have hmem : primalPath box2DSystem.toSmoothConvexSystem ![1, 2] 1 ∈
      centralPath box2DSystem.toSmoothConvexSystem.G ![1, 2] := by
    rw [centralPath_eq_image_primalPath]
    exact ⟨1, zero_lt_one, rfl⟩
  have hmem' : primalPath box2DSystem.toSmoothConvexSystem ![1, 2] 1 ∈
      centralPath box2DRedundantSystem.toSmoothConvexSystem.G ![1, 2] :=
    heq ▸ hmem
  exact Set.disjoint_left.mp redundant_constraint_disjoint_centralPath hmem hmem'

end RedundantConstraintExample

/-! ### 11. Affine Transformation Invariance (Theorem 5) & Regular Polygons (Subsection 3.2) -/

section AffineInvariance

variable {m n : ℕ}

/-- Affine image of a linear constraint system `L : AffineConvexSystem m n` under the invertible
affine map $T(x) = B x + d$ (lines 941–951): $\hat{G}(z) = A B^{-1} z - (b + A B^{-1} d)$. -/
noncomputable def affineTransformSystem (L : AffineConvexSystem m n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (d : Fin n → ℝ) : AffineConvexSystem m n where
  A := L.A * B⁻¹
  b := L.b + (L.A * B⁻¹) *ᵥ d
  fullColumnRank := by
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    intro z₁ z₂ hz
    have hz' : L.A *ᵥ (B⁻¹ *ᵥ z₁) = L.A *ᵥ (B⁻¹ *ᵥ z₂) := by
      simpa only [Matrix.mulVec_mulVec] using hz
    have hinv := L.fullColumnRank hz'
    calc z₁ = (B * B⁻¹) *ᵥ z₁ := by rw [Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
      _ = B *ᵥ (B⁻¹ *ᵥ z₁) := by rw [Matrix.mulVec_mulVec]
      _ = B *ᵥ (B⁻¹ *ᵥ z₂) := by rw [hinv]
      _ = (B * B⁻¹) *ᵥ z₂ := by rw [← Matrix.mulVec_mulVec]
      _ = z₂ := by rw [Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
  nonempty_strictInterior := by
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    obtain ⟨x₀, hx₀⟩ := L.nonempty_strictInterior
    refine ⟨B *ᵥ x₀ + d, Optimization.mem_polyhedronStrictInterior_iff.mpr fun i ↦ ?_⟩
    have hmul : (L.A * B⁻¹) *ᵥ (B *ᵥ x₀ + d) = L.A *ᵥ x₀ + (L.A * B⁻¹) *ᵥ d := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul_cancel_right B L.A hunit]
    rw [hmul, Pi.add_apply, Pi.add_apply, add_lt_add_iff_right]
    exact Optimization.mem_polyhedronStrictInterior_iff.mp hx₀ i
  isCompact_feasibleSet := by
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    have himage :
        (L.A * B⁻¹).halfspacePolyhedron (L.b + (L.A * B⁻¹) *ᵥ d) =
          (fun x : Fin n → ℝ ↦ B *ᵥ x + d) '' L.A.halfspacePolyhedron L.b := by
      ext z
      simp only [Matrix.mem_halfspacePolyhedron_iff, mem_image, Pi.le_def]
      constructor
      · intro hz
        refine ⟨B⁻¹ *ᵥ (z - d), fun i ↦ ?_, ?_⟩
        · have h1 : L.A *ᵥ (B⁻¹ *ᵥ (z - d)) = (L.A * B⁻¹) *ᵥ z - (L.A * B⁻¹) *ᵥ d := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub]
          have h1i := congr_fun h1 i
          have hzi := hz i
          simp only [Pi.sub_apply, Pi.add_apply] at h1i hzi
          linarith
        · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
          ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      · rintro ⟨x, hx, rfl⟩ i
        have hmul : (L.A * B⁻¹) *ᵥ (B *ᵥ x + d) = L.A *ᵥ x + (L.A * B⁻¹) *ᵥ d := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul_cancel_right B L.A hunit]
        have hmuli := congr_fun hmul i
        have hxi := hx i
        simp only [Pi.add_apply] at hmuli hxi ⊢
        linarith
    rw [himage]
    have hcont : Continuous (fun x : Fin n → ℝ ↦ B *ᵥ x) := by
      refine continuous_pi fun i ↦ ?_
      have hcd : ContDiff ℝ 1 (fun x : Fin n → ℝ ↦ ∑ j : Fin n, B i j * x j) :=
        ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_pi.mp contDiff_id) j)
      exact hcd.continuous
    exact L.isCompact_feasibleSet.image (hcont.add continuous_const)

/-- Pointwise KKT correspondence under an invertible affine transformation $T(x) = B x + d$
(remark following Theorem 5, lines 975–979): $(x, s, y)$ solves the KKT system for $(G, c, \mu)$
if and only if $(B x + d, s, y)$ solves the KKT system for $(\hat{G}, (B^{-1})^T c, \mu)$. -/
theorem kktSystem_affineTransform_iff (L : AffineConvexSystem m n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (d : Fin n → ℝ)
    (c : Fin n → ℝ) (μ : ℝ) (x : Fin n → ℝ) (s y : Fin m → ℝ) :
    kktSystem L.G c μ x s y ↔
      kktSystem (affineTransformSystem L B hB d).G ((B⁻¹)ᵀ *ᵥ c) μ (B *ᵥ x + d) s y := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [kktSystem_affine_iff, kktSystem_affine_iff]
  have hfeas_eq : (affineTransformSystem L B hB d).A *ᵥ (B *ᵥ x + d) + s =
      (affineTransformSystem L B hB d).b ↔ L.A *ᵥ x + s = L.b := by
    simp only [affineTransformSystem]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul_cancel_right B L.A hunit]
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.add_apply] at hi ⊢
      linarith
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.add_apply] at hi ⊢
      linarith
  have hdual_eq : (affineTransformSystem L B hB d).Aᵀ *ᵥ y = (B⁻¹)ᵀ *ᵥ c ↔ L.Aᵀ *ᵥ y = c := by
    simp only [affineTransformSystem, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      calc L.Aᵀ *ᵥ y = Bᵀ *ᵥ ((B⁻¹)ᵀ *ᵥ (L.Aᵀ *ᵥ y)) := by
            rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hunit,
              Matrix.transpose_one, Matrix.one_mulVec]
        _ = Bᵀ *ᵥ ((B⁻¹)ᵀ *ᵥ c) := by rw [h]
        _ = c := by
            rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hunit,
              Matrix.transpose_one, Matrix.one_mulVec]
    · intro h; rw [h]
  tauto

/-- **Theorem 5** (lines 949–954): For an invertible $n \times n$
matrix $B$ and $T(x) = B x + d$, the image under $T$ of the central path $\mathbf{P}(G(x), c)$
equals the central path $\mathbf{P}(\hat{G}(z), (B^{-1})^T c)$ of the transformed system. -/
theorem image_centralPath_affine (L : AffineConvexSystem m n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (d : Fin n → ℝ) (c : Fin n → ℝ) :
    (fun x : Fin n → ℝ ↦ B *ᵥ x + d) '' centralPath L.G c =
      centralPath (affineTransformSystem L B hB d).G ((B⁻¹)ᵀ *ᵥ c) := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  ext z
  simp only [mem_image, centralPath_def, Set.mem_ofPred]
  constructor
  · rintro ⟨x, ⟨μ, hμ, s, y, hkkt⟩, rfl⟩
    exact ⟨μ, hμ, s, y, (kktSystem_affineTransform_iff L B hB d c μ x s y).mp hkkt⟩
  · rintro ⟨μ, hμ, s, y, hkkt⟩
    refine ⟨B⁻¹ *ᵥ (z - d), ⟨μ, hμ, s, y, ?_⟩, ?_⟩
    · have hz : B *ᵥ (B⁻¹ *ᵥ (z - d)) + d = z := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
        ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [kktSystem_affineTransform_iff L B hB d c μ, hz]
      exact hkkt
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
      ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Constraint matrix $A^k \in \mathbb{R}^{k \times 2}$ of the regular $k$-gon (line 986), whose
$i$-th row is $(\cos(2\pi i / k), \sin(2\pi i / k))$. -/
noncomputable def regularPolygonMatrix (k : ℕ) : Matrix (Fin k) (Fin 2) ℝ
  | i, 0 => Real.cos ((i : ℝ) * (2 * Real.pi) / k)
  | i, 1 => Real.sin ((i : ℝ) * (2 * Real.pi) / k)

/-- Two-dimensional clockwise rotation matrix $R(\theta)$ (line 991):
$$R(\theta) = \begin{bmatrix} \cos\theta & \sin\theta \\
-\sin\theta & \cos\theta \end{bmatrix}.$$ -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- Every 2D rotation matrix $R(\theta)$ has determinant $1$. -/
theorem rot2D_det (θ : ℝ) : (rot2D θ).det = 1 := by
  simp only [rot2D, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ
    _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq θ

/-- Orthogonality $R(\theta) R(\theta)^T = I$ of the 2D rotation matrix. -/
theorem rot2D_mul_transpose (θ : ℝ) : rot2D θ * (rot2D θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot2D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
  · calc Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ
      _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ
  · ring
  · ring
  · calc -Real.sin θ * -Real.sin θ + Real.cos θ * Real.cos θ
      _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ

/-- Inverse of $R(\theta)$ equals its transpose $R(\theta)^T$. -/
theorem rot2D_inv (θ : ℝ) : (rot2D θ)⁻¹ = (rot2D θ)ᵀ := by
  have hunit : IsUnit (rot2D θ).det := by rw [rot2D_det]; exact isUnit_one
  calc (rot2D θ)⁻¹ = (rot2D θ)⁻¹ * (rot2D θ * (rot2D θ)ᵀ) := by
        rw [rot2D_mul_transpose, Matrix.mul_one]
    _ = ((rot2D θ)⁻¹ * rot2D θ) * (rot2D θ)ᵀ := by rw [Matrix.mul_assoc]
    _ = (rot2D θ)ᵀ := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Rotated regular $k$-gon objective vector $c^i(\theta) = (A^k_i R(\theta))^T$ from
Subsection 3.2 (lines 995–999 of `arXiv:2510.01933v1`). -/
noncomputable def regularPolygonRotatedObj (k : ℕ) (i : Fin k) (θ : ℝ) : Fin 2 → ℝ :=
  (rot2D θ)ᵀ *ᵥ fun j ↦ regularPolygonMatrix k i j

/-- Explicit trigonometric form of the rotated $k$-gon objective vector:
$(A^k_i R(\theta))^T = (\cos(2\pi i / k + \theta), \sin(2\pi i / k + \theta))^T$. -/
theorem regularPolygonRotatedObj_apply (k : ℕ) (i : Fin k) (θ : ℝ) :
    regularPolygonRotatedObj k i θ =
      ![Real.cos ((i : ℝ) * (2 * Real.pi) / k + θ),
        Real.sin ((i : ℝ) * (2 * Real.pi) / k + θ)] := by
  ext j
  fin_cases j <;>
    simp only [regularPolygonRotatedObj, rot2D, regularPolygonMatrix, Matrix.mulVec,
      Matrix.transpose_apply, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [Real.cos_add]
    ring
  · rw [Real.sin_add]
    ring

private lemma regularPolygonMatrix_mulVec_apply (k : ℕ) (x : Fin 2 → ℝ) (i : Fin k) :
    (regularPolygonMatrix k *ᵥ x) i =
      Real.cos ((i : ℝ) * (2 * Real.pi) / k) * x 0 +
        Real.sin ((i : ℝ) * (2 * Real.pi) / k) * x 1 := by
  simp [regularPolygonMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear-constraint system $G^k(x) = A^k x - e$ of the regular $k$-gon for $k \ge 3$
(Subsection 3.2, lines 983–988 of `arXiv:2510.01933v1`). -/
noncomputable def regularPolygonSystem (k : ℕ) (hk : 3 ≤ k) : AffineConvexSystem k 2 where
  A := regularPolygonMatrix k
  b := fun _ ↦ 1
  fullColumnRank := by
    intro x y h
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h0 := congr_fun h ⟨0, by omega⟩
    have h1 := congr_fun h ⟨1, by omega⟩
    rw [regularPolygonMatrix_mulVec_apply, regularPolygonMatrix_mulVec_apply] at h0 h1
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, one_mul,
      add_zero, Nat.cast_one] at h0 h1
    have hsin_pos : 0 < Real.sin (2 * Real.pi / k) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hk_pos) ?_
      rw [div_lt_iff₀ hk_pos]
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have hx1 : x 1 = y 1 := by
      rw [h0] at h1
      exact mul_left_cancel₀ hsin_pos.ne' (by linarith)
    ext j
    fin_cases j
    · exact h0
    · exact hx1
  nonempty_strictInterior :=
    ⟨0, Optimization.mem_polyhedronStrictInterior_iff.mpr fun _ ↦ by simp⟩
  isCompact_feasibleSet := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    let θ₁ : ℝ := 2 * Real.pi / k
    let θ_mid : ℝ := ((k / 2 : ℕ) : ℝ) * (2 * Real.pi) / k
    let ψ : ℝ := ((1 + k / 2 : ℕ) : ℝ) * (2 * Real.pi) / k
    have hθ₁_pos : 0 < θ₁ := div_pos (by positivity) hk_pos
    have hθ₁_lt_pi : θ₁ < Real.pi := by
      rw [div_lt_iff₀ hk_pos]
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have hs₁_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_pos hθ₁_lt_pi
    have hθ_mid_nonneg : 0 ≤ θ_mid := by positivity
    have hθ_mid_le_pi : θ_mid ≤ Real.pi := by
      rw [div_le_iff₀ hk_pos]
      have hle : (2 * ((k / 2 : ℕ) : ℝ)) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
      nlinarith [Real.pi_pos]
    have hs_mid_nonneg : 0 ≤ Real.sin θ_mid :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_mid_nonneg hθ_mid_le_pi
    have hψ_eq : ψ = θ₁ + θ_mid := by
      dsimp only [ψ, θ₁, θ_mid]
      push_cast
      ring
    have hψ_gt_pi : Real.pi < ψ := by
      rw [lt_div_iff₀ hk_pos]
      have hgt : (k : ℝ) < 2 * ((1 + k / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k < 2 * (1 + k / 2))
      nlinarith [Real.pi_pos]
    have hψ_lt_two_pi : ψ < 2 * Real.pi := by
      rw [div_lt_iff₀ hk_pos]
      have hlt : ((1 + k / 2 : ℕ) : ℝ) < k := by exact_mod_cast (by omega : 1 + k / 2 < k)
      nlinarith [Real.pi_pos]
    have hsin_ψ_neg : Real.sin ψ < 0 := by
      have hpos : 0 < Real.sin (ψ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos
      linarith
    have hsin_add_eq : Real.sin θ₁ * Real.cos θ_mid + Real.sin θ_mid * Real.cos θ₁ =
      Real.sin ψ := by
      rw [hψ_eq, Real.sin_add]
      ring
    let a₀ : ℝ := (Real.sin θ₁ + Real.sin θ_mid) / Real.sin ψ
    let b₁ : ℝ := (1 + max |a₀| 1) / Real.sin θ₁
    have hsub :
        (regularPolygonMatrix k).halfspacePolyhedron (fun _ : Fin k ↦ (1 : ℝ)) ⊆
          Set.Icc ![a₀, -b₁] ![1, b₁] := by
      intro x hx
      rw [Matrix.mem_halfspacePolyhedron_iff] at hx
      have hx_i0 : x 0 ≤ 1 := by
        have h := hx ⟨0, by omega⟩
        simp only [regularPolygonMatrix_mulVec_apply, Nat.cast_zero, zero_mul,
          zero_div, Real.cos_zero, Real.sin_zero, one_mul, add_zero] at h
        exact h
      have hx_i1 : Real.cos θ₁ * x 0 + Real.sin θ₁ * x 1 ≤ 1 := by
        have h := hx ⟨1, by omega⟩
        simp only [regularPolygonMatrix_mulVec_apply, Nat.cast_one, one_mul] at h
        exact h
      have hx_last : Real.cos θ₁ * x 0 - Real.sin θ₁ * x 1 ≤ 1 := by
        have h := hx ⟨k - 1, by omega⟩
        simp only [regularPolygonMatrix_mulVec_apply] at h
        have hang : (((k - 1 : ℕ) : ℝ)) * (2 * Real.pi) / k = 2 * Real.pi - θ₁ := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          dsimp only [θ₁]
          field_simp [hk_ne]
          ring
        rw [hang, Real.cos_two_pi_sub, Real.sin_two_pi_sub] at h
        linarith
      have hx_mid : Real.cos θ_mid * x 0 + Real.sin θ_mid * x 1 ≤ 1 := by
        have h := hx ⟨k / 2, by omega⟩
        simp only [regularPolygonMatrix_mulVec_apply] at h
        exact h
      have hx0_lo : a₀ ≤ x 0 := by
        have h1 := mul_le_mul_of_nonneg_left hx_mid hs₁_pos.le
        have h2 := mul_le_mul_of_nonneg_left hx_last hs_mid_nonneg
        have hcomb : Real.sin ψ * x 0 ≤ Real.sin θ₁ + Real.sin θ_mid := by
          calc Real.sin ψ * x 0
            _ = (Real.sin θ₁ * Real.cos θ_mid + Real.sin θ_mid * Real.cos θ₁) * x 0 := by
                  rw [hsin_add_eq]
            _ = Real.sin θ₁ * (Real.cos θ_mid * x 0 + Real.sin θ_mid * x 1) +
                  Real.sin θ_mid * (Real.cos θ₁ * x 0 - Real.sin θ₁ * x 1) := by ring
            _ ≤ Real.sin θ₁ * 1 + Real.sin θ_mid * 1 := add_le_add h1 h2
            _ = Real.sin θ₁ + Real.sin θ_mid := by ring
        exact (div_le_iff_of_neg hsin_ψ_neg).mpr (by linarith [hcomb])
      have hx0_abs : |x 0| ≤ max |a₀| 1 := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_abs_le a₀, le_max_left |a₀| 1]
        · have h1 : (1 : ℝ) ≤ max |a₀| 1 := le_max_right |a₀| 1
          linarith
      have hcos_x0 : |Real.cos θ₁ * x 0| ≤ max |a₀| 1 := by
        rw [abs_mul]
        calc |Real.cos θ₁| * |x 0|
          _ ≤ 1 * max |a₀| 1 :=
                mul_le_mul (Real.abs_cos_le_one θ₁) hx0_abs (abs_nonneg _) zero_le_one
          _ = max |a₀| 1 := one_mul _
      have hcos_bounds := abs_le.mp hcos_x0
      have hx1_hi : x 1 ≤ b₁ := by
        dsimp only [b₁]
        rw [le_div_iff₀ hs₁_pos]
        linarith [hcos_bounds.1]
      have hx1_lo : -b₁ ≤ x 1 := by
        have hneg : -x 1 ≤ b₁ := by
          dsimp only [b₁]
          rw [le_div_iff₀ hs₁_pos]
          linarith [hcos_bounds.2]
        linarith
      refine ⟨?_, ?_⟩ <;> intro j <;> fin_cases j <;> simp [hx0_lo, hx_i0, hx1_lo, hx1_hi]
    exact isCompact_Icc.of_isClosed_subset (Matrix.isClosed_halfspacePolyhedron _ _) hsub

/-- Linear part $B_i = R(i\pi / 3) \mathrm{diag}(1/3, 1/3)$ of the six-pointed star affine
transformations (lines 1003–1006 of `arXiv:2510.01933v1`). -/
noncomputable def starBranchMatrix (i : Fin 6) : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2D ((i : ℝ) * Real.pi / 3) * !![(1 / 3 : ℝ), 0; 0, (1 / 3 : ℝ)]

/-- Translation offset $d_i = R(i\pi / 3) (-2, 0)^T$ of the six-pointed star affine
transformations (lines 1003–1006 of `arXiv:2510.01933v1`). -/
noncomputable def starBranchOffset (i : Fin 6) : Fin 2 → ℝ :=
  rot2D ((i : ℝ) * Real.pi / 3) *ᵥ ![-2, 0]

/-- Invertibility of each linear star transformation matrix $B_i$. -/
theorem starBranchMatrix_det_ne_zero (i : Fin 6) : (starBranchMatrix i).det ≠ 0 := by
  rw [starBranchMatrix, Matrix.det_mul, rot2D_det, one_mul, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Instantiation of Theorem 5 (`image_centralPath_affine`) on the regular $3$-gon
`regularPolygonSystem 3 (by decide)` under the $i$-th star affine transformation
$T_i(x) = B_i x + d_i$ (lines 1000–1011 of `arXiv:2510.01933v1`). -/
theorem image_centralPath_starBranch (i : Fin 6) (c : Fin 2 → ℝ) :
    (fun x : Fin 2 → ℝ ↦ starBranchMatrix i *ᵥ x + starBranchOffset i) ''
        centralPath (regularPolygonSystem 3 (by decide)).G c =
      centralPath
        (affineTransformSystem (regularPolygonSystem 3 (by decide))
          (starBranchMatrix i) (starBranchMatrix_det_ne_zero i) (starBranchOffset i)).G
        (((starBranchMatrix i)⁻¹)ᵀ *ᵥ c) :=
  image_centralPath_affine (regularPolygonSystem 3 (by decide))
    (starBranchMatrix i) (starBranchMatrix_det_ne_zero i) (starBranchOffset i) c

end AffineInvariance

end Papers.arxiv_2510_01933
