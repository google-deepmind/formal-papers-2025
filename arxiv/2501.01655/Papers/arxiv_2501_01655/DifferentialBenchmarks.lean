module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Krylov iterative methods for
   linear least squares problems with linear equality constraints", arXiv:2501.01655 (v1),
   https://arxiv.org/abs/2501.01655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01655.TestProblems

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete Differential Operator Benchmarks and Concrete LSE Test Problems

This module formalizes the discrete differential operator benchmark matrices $D_1$ and $D_2$ and
concrete synthetic test-problem instantiations from Section 5 (Table 5.1,
lines 856–876, 890–891) of Haibo Li, *"Krylov iterative methods for linear least squares problems
with linear equality constraints"* (`arXiv:2501.01655v1`), under standard Lean axioms:

1. **First-order discrete differential operator matrix $D_1$
   (`Papers.arxiv_2501_01655.firstOrderDiffMatrix`)**: bidiagonal matrix
   $D_1 \in \mathbb{R}^{n \times (n + 1)}$ with entries $1$ on $(i, i)$ and $-1$ on $(i, i + 1)$,
   coordinate forward-difference action $(D_1 x)_i = x_i - x_{i + 1}$, one-dimensional all-ones
   kernel $\ker(D_1) = \mathbb{R} \cdot \mathbf{1}$, full row rank $\mathrm{rank}(D_1) = n$, and
   surjectivity onto $\mathbb{R}^n$.
2. **Second-order discrete differential operator matrix $D_2$
   (`Papers.arxiv_2501_01655.secondOrderDiffMatrix`)**: tridiagonal matrix
   $D_2 \in \mathbb{R}^{n \times (n + 2)}$ with stencil $(-1, 2, -1)$ on columns
   $(i, i + 1, i + 2)$, exact factorization $D_2 = -D_1^{(n)} D_1^{(n + 1)}$, two-dimensional
   affine-linear kernel $\{j \mapsto \alpha + \beta j\}$, membership of the uniform-grid ramp
   $j \mapsto j / (n + 1)$ on $[0, 1]$ in $\ker(D_2)$, full row rank $\mathrm{rank}(D_2) = n$, and
   surjectivity onto $\mathbb{R}^n$.
3. **Concrete non-degenerate $D_1$ synthetic test-problem witnesses**: explicit `Fin 3`
   instantiations of the seven-step procedure on $A = D_1 \in \mathbb{R}^{2 \times 3}$ with
   all-ones seed $w_1 = (1, 1, 1)^{\mathsf{T}}$, first column $w_2$ of $(A B)^{\mathsf{T}}$, and
   nonzero orthogonal perturbations $z_1, z_2$, covering both square and rectangular inconsistent
   constraint systems ($d \notin \mathrm{range}(C)$).

## Main declarations

- `Papers.arxiv_2501_01655.firstOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.mulVec_firstOrderDiffMatrix_apply`,
  `Papers.arxiv_2501_01655.toEuclideanLin_firstOrderDiffMatrix_apply`,
  `Papers.arxiv_2501_01655.mulVec_firstOrderDiffMatrix_ones`,
  `Papers.arxiv_2501_01655.toEuclideanLin_firstOrderDiffMatrix_ones`,
  `Papers.arxiv_2501_01655.ker_toEuclideanLin_firstOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.rank_firstOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.range_toEuclideanLin_firstOrderDiffMatrix`.
- `Papers.arxiv_2501_01655.secondOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.mulVec_secondOrderDiffMatrix_apply`,
  `Papers.arxiv_2501_01655.toEuclideanLin_secondOrderDiffMatrix_apply`,
  `Papers.arxiv_2501_01655.secondOrderDiffMatrix_eq_neg_mul_firstOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.mem_ker_toEuclideanLin_secondOrderDiffMatrix_iff`,
  `Papers.arxiv_2501_01655.ker_toEuclideanLin_secondOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.uniformGrid_mem_ker_secondOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.rank_secondOrderDiffMatrix`,
  `Papers.arxiv_2501_01655.range_toEuclideanLin_secondOrderDiffMatrix`.
- `Papers.arxiv_2501_01655.exists_firstOrderDiffMatrix_two_testProblem`,
  `Papers.arxiv_2501_01655.exists_firstOrderDiffMatrix_two_rect_testProblem`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 5
  (Table 5.1, lines 856–876, 890–891):
  - First-order discrete differential operator $D_1$ and Example 1 setup (lines 856–866, 890):
    `Papers.arxiv_2501_01655.firstOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.firstOrderDiffMatrix_def`,
    `Papers.arxiv_2501_01655.firstOrderDiffMatrix_apply`,
    `Papers.arxiv_2501_01655.mulVec_firstOrderDiffMatrix_apply`,
    `Papers.arxiv_2501_01655.toEuclideanLin_firstOrderDiffMatrix_apply`,
    `Papers.arxiv_2501_01655.mulVec_firstOrderDiffMatrix_ones`,
    `Papers.arxiv_2501_01655.toEuclideanLin_firstOrderDiffMatrix_ones`,
    `Papers.arxiv_2501_01655.ker_toEuclideanLin_firstOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.rank_firstOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.range_toEuclideanLin_firstOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.exists_firstOrderDiffMatrix_two_testProblem`,
    `Papers.arxiv_2501_01655.exists_firstOrderDiffMatrix_two_rect_testProblem`.
  - Second-order discrete differential operator $D_2$ and Example 2 uniform-grid ramp
    (lines 867–876, 891): `Papers.arxiv_2501_01655.secondOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.secondOrderDiffMatrix_def`,
    `Papers.arxiv_2501_01655.secondOrderDiffMatrix_apply`,
    `Papers.arxiv_2501_01655.mulVec_secondOrderDiffMatrix_apply`,
    `Papers.arxiv_2501_01655.toEuclideanLin_secondOrderDiffMatrix_apply`,
    `Papers.arxiv_2501_01655.secondOrderDiffMatrix_eq_neg_mul_firstOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.mem_ker_toEuclideanLin_secondOrderDiffMatrix_iff`,
    `Papers.arxiv_2501_01655.ker_toEuclideanLin_secondOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.uniformGrid_mem_ker_secondOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.rank_secondOrderDiffMatrix`,
    `Papers.arxiv_2501_01655.range_toEuclideanLin_secondOrderDiffMatrix`.
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. First-Order Discrete Differential Operator Matrix `D₁` -/

section FirstOrderDiffMatrix

/-- **Scaled first-order discrete differential operator matrix**
`D₁ : Matrix (Fin n) (Fin (n + 1)) ℝ` with bidiagonal entries `1` on `(i, i)` and `-1` on
`(i, i + 1)`. -/
def firstOrderDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0

/-- Definitional formula for `firstOrderDiffMatrix`. -/
theorem firstOrderDiffMatrix_def (n : ℕ) :
    firstOrderDiffMatrix n =
      Matrix.of fun i j ↦ if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0 := by
  rfl

@[simp, grind =]
theorem firstOrderDiffMatrix_apply (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    firstOrderDiffMatrix n i j =
      if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0 := by rfl

/-- Coordinate action of `firstOrderDiffMatrix`:
`(firstOrderDiffMatrix n *ᵥ x) i = x i.castSucc - x i.succ`. -/
theorem mulVec_firstOrderDiffMatrix_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    (firstOrderDiffMatrix n *ᵥ x) i = x i.castSucc - x i.succ := by
  rw [mulVec, dotProduct]
  have hne : i.castSucc ≠ i.succ := fun h ↦ by simpa using congrArg Fin.val h
  have hterm : ∀ j : Fin (n + 1),
      firstOrderDiffMatrix n i j * x j =
        (if j = i.castSucc then x i.castSucc else 0) +
          (if j = i.succ then -x i.succ else 0) := fun j ↦ by
    rw [firstOrderDiffMatrix_apply]
    by_cases h0 : j.val = i.val
    · obtain rfl : j = i.castSucc := Fin.ext h0
      simp [hne]
    · by_cases h1 : j.val = i.val + 1
      · obtain rfl : j = i.succ := Fin.ext h1
        simp [hne.symm]
      · have hj0 : j ≠ i.castSucc := fun h ↦ h0 (by subst h; simp)
        have hj1 : j ≠ i.succ := fun h ↦ h1 (by subst h; simp)
        simp [h0, h1, hj0, hj1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [sub_eq_add_neg]

/-- Euclidean coordinate action of `(firstOrderDiffMatrix n).toEuclideanLin`. -/
theorem toEuclideanLin_firstOrderDiffMatrix_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) :
    (firstOrderDiffMatrix n).toEuclideanLin v i = v i.castSucc - v i.succ := by
  exact mulVec_firstOrderDiffMatrix_apply n v.ofLp i

/-- The all-ones vector `1 : Fin (n + 1) → ℝ` lies in the null space of `firstOrderDiffMatrix n`. -/
theorem mulVec_firstOrderDiffMatrix_ones (n : ℕ) : firstOrderDiffMatrix n *ᵥ 1 = 0 := by
  ext i
  rw [mulVec_firstOrderDiffMatrix_apply]
  simp

/-- `(firstOrderDiffMatrix n).toEuclideanLin` annihilates `WithLp.toLp 2 1`. -/
theorem toEuclideanLin_firstOrderDiffMatrix_ones (n : ℕ) :
    (firstOrderDiffMatrix n).toEuclideanLin (WithLp.toLp 2 1) = 0 := by
  exact (WithLp.ofLp_injective 2) (mulVec_firstOrderDiffMatrix_ones n)

/-- **Euclidean kernel of `firstOrderDiffMatrix`.**
`LinearMap.ker (firstOrderDiffMatrix n).toEuclideanLin = ℝ ∙ WithLp.toLp 2 1`. -/
theorem ker_toEuclideanLin_firstOrderDiffMatrix (n : ℕ) :
    LinearMap.ker (firstOrderDiffMatrix n).toEuclideanLin = ℝ ∙ WithLp.toLp 2 1 := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
  · have hstep : ∀ i : Fin n, v i.succ = v i.castSucc := fun i ↦ by
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) hv
      rw [toEuclideanLin_firstOrderDiffMatrix_apply, PiLp.zero_apply, sub_eq_zero] at hi
      exact hi.symm
    have hconst : ∀ j : Fin (n + 1), v j = v 0 := Fin.induction rfl fun i ih ↦ (hstep i).trans ih
    ext j; simp [hconst j]
  · rintro ⟨c, rfl⟩
    rw [map_smul, toEuclideanLin_firstOrderDiffMatrix_ones, smul_zero]

/-- **Full row rank of `firstOrderDiffMatrix`.** For every `n : ℕ`,
`(firstOrderDiffMatrix n).rank = n`. -/
theorem rank_firstOrderDiffMatrix (n : ℕ) : (firstOrderDiffMatrix n).rank = n := by
  rw [rank_eq_finrank_range_toEuclideanLin]
  have hsum := (firstOrderDiffMatrix n).toEuclideanLin.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hsum
  have hones_ne : (WithLp.toLp 2 (1 : Fin (n + 1) → ℝ)) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) h
  have hker : Module.finrank ℝ (LinearMap.ker (firstOrderDiffMatrix n).toEuclideanLin) = 1 := by
    rw [ker_toEuclideanLin_firstOrderDiffMatrix, finrank_span_singleton hones_ne]
  omega

/-- `(firstOrderDiffMatrix n).toEuclideanLin` is surjective (`LinearMap.range = ⊤`). -/
theorem range_toEuclideanLin_firstOrderDiffMatrix (n : ℕ) :
    LinearMap.range (firstOrderDiffMatrix n).toEuclideanLin = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← rank_eq_finrank_range_toEuclideanLin, rank_firstOrderDiffMatrix, finrank_euclideanSpace_fin]

end FirstOrderDiffMatrix

/-! ### 2. Second-Order Discrete Differential Operator Matrix `D₂` -/

section SecondOrderDiffMatrix

/-- **Scaled second-order discrete differential operator matrix**
`D₂ : Matrix (Fin n) (Fin (n + 2)) ℝ` with tridiagonal stencil `-1, 2, -1` on columns
`i, i + 1, i + 2`. -/
def secondOrderDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    if j.val = i.val then -1 else if j.val = i.val + 1 then 2 else if j.val = i.val + 2 then -1
    else 0

/-- Definitional formula for `secondOrderDiffMatrix`. -/
theorem secondOrderDiffMatrix_def (n : ℕ) :
    secondOrderDiffMatrix n =
      Matrix.of fun i j ↦
        if j.val = i.val then -1 else if j.val = i.val + 1 then 2
        else if j.val = i.val + 2 then -1 else 0 := by rfl

@[simp, grind =]
theorem secondOrderDiffMatrix_apply (n : ℕ) (i : Fin n) (j : Fin (n + 2)) :
    secondOrderDiffMatrix n i j =
      if j.val = i.val then -1 else if j.val = i.val + 1 then 2
      else if j.val = i.val + 2 then -1 else 0 := by rfl

/-- Coordinate action of `secondOrderDiffMatrix`:
`(secondOrderDiffMatrix n *ᵥ x) i = -x i.castSucc.castSucc + 2 * x i.succ.castSucc - x i.succ.succ`.
-/
theorem mulVec_secondOrderDiffMatrix_apply (n : ℕ) (x : Fin (n + 2) → ℝ) (i : Fin n) :
    (secondOrderDiffMatrix n *ᵥ x) i =
      -x i.castSucc.castSucc + 2 * x i.succ.castSucc - x i.succ.succ := by
  rw [mulVec, dotProduct]
  let j₀ : Fin (n + 2) := i.castSucc.castSucc
  let j₁ : Fin (n + 2) := i.succ.castSucc
  let j₂ : Fin (n + 2) := i.succ.succ
  have hne01 : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hne02 : j₀ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₂] at this; omega
  have hne12 : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₁, j₂] at this
  have hterm : ∀ j : Fin (n + 2),
      secondOrderDiffMatrix n i j * x j =
        (if j = j₀ then -x j₀ else 0) +
          ((if j = j₁ then 2 * x j₁ else 0) + (if j = j₂ then -x j₂ else 0)) := fun j ↦ by
    rw [secondOrderDiffMatrix_apply]
    by_cases h0 : j.val = i.val
    · have hj : j = j₀ := Fin.ext (by simpa [j₀] using h0)
      simp only [h0, ↓reduceIte]; simp only [hj, hne01, hne02, ↓reduceIte]; ring
    · by_cases h1 : j.val = i.val + 1
      · have hj : j = j₁ := Fin.ext (by simpa [j₁] using h1)
        simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
        simp only [hj, hne01.symm, hne12, ↓reduceIte]; ring
      · by_cases h2 : j.val = i.val + 2
        · have hj : j = j₂ := Fin.ext (by simpa [j₂] using h2)
          simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
          simp only [hj, hne02.symm, hne12.symm, ↓reduceIte]; ring
        · have hj0 : j ≠ j₀ := fun h ↦ h0 (by subst h; simp [j₀])
          have hj1 : j ≠ j₁ := fun h ↦ h1 (by subst h; simp [j₁])
          have hj2 : j ≠ j₂ := fun h ↦ h2 (by subst h; simp [j₂])
          simp only [h0, h1, h2, hj0, hj1, hj2, ↓reduceIte]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, j₀, j₁, j₂]
  ring

/-- Euclidean coordinate action of `(secondOrderDiffMatrix n).toEuclideanLin`. -/
theorem toEuclideanLin_secondOrderDiffMatrix_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin n) :
    (secondOrderDiffMatrix n).toEuclideanLin v i =
      -v i.castSucc.castSucc + 2 * v i.succ.castSucc - v i.succ.succ := by
  exact mulVec_secondOrderDiffMatrix_apply n v.ofLp i

/-- **Factorization of `secondOrderDiffMatrix` via `firstOrderDiffMatrix`.** -/
theorem secondOrderDiffMatrix_eq_neg_mul_firstOrderDiffMatrix (n : ℕ) :
    secondOrderDiffMatrix n = -(firstOrderDiffMatrix n * firstOrderDiffMatrix (n + 1)) := by
  refine (toLpLin 2 2 (R := ℝ)).injective (LinearMap.ext fun v ↦ ?_)
  ext i
  rw [map_neg, LinearMap.neg_apply, PiLp.neg_apply, toLpLin_mul_same, LinearMap.comp_apply,
    ← toEuclideanLin, ← toEuclideanLin, ← toEuclideanLin,
    toEuclideanLin_secondOrderDiffMatrix_apply, toEuclideanLin_firstOrderDiffMatrix_apply,
    toEuclideanLin_firstOrderDiffMatrix_apply, toEuclideanLin_firstOrderDiffMatrix_apply,
    show i.castSucc.succ = i.succ.castSucc from Fin.ext (by simp)]
  ring

/-- **Pointwise affine-linear kernel characterization of `secondOrderDiffMatrix`.** -/
theorem mem_ker_toEuclideanLin_secondOrderDiffMatrix_iff (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    v ∈ LinearMap.ker (secondOrderDiffMatrix n).toEuclideanLin ↔
      ∃ α β : ℝ, ∀ j : Fin (n + 2), v j = α + β * (j.val : ℝ) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let i₀ : Fin (n + 2) := ⟨0, by omega⟩
    let i₁ : Fin (n + 2) := ⟨1, by omega⟩
    let α : ℝ := v i₀
    let β : ℝ := v i₁ - v i₀
    have hind : ∀ k : ℕ, (hk : k < n + 2) → v ⟨k, hk⟩ = α + β * (k : ℝ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => dsimp [α, i₀]; ring
        | 1 => dsimp [α, β, i₀, i₁]; ring
        | m + 2 =>
          let i : Fin n := ⟨m, by omega⟩
          have hrow := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) hv
          rw [toEuclideanLin_secondOrderDiffMatrix_apply, PiLp.zero_apply] at hrow
          have hc0 : i.castSucc.castSucc = ⟨m, by omega⟩ := rfl
          have hc1 : i.succ.castSucc = ⟨m + 1, by omega⟩ := rfl
          have hc2 : i.succ.succ = ⟨m + 2, hk⟩ := rfl
          rw [hc0, hc1, hc2, ih m (by omega) (by omega), ih (m + 1) (by omega) (by omega)] at hrow
          push_cast at hrow ⊢; linarith
    exact ⟨α, β, fun j ↦ hind j.val j.isLt⟩
  · rintro ⟨α, β, hv⟩
    ext i
    rw [toEuclideanLin_secondOrderDiffMatrix_apply, PiLp.zero_apply, hv, hv, hv]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

/-- **Subspace kernel characterization of `secondOrderDiffMatrix`.** -/
theorem ker_toEuclideanLin_secondOrderDiffMatrix (n : ℕ) :
    LinearMap.ker (secondOrderDiffMatrix n).toEuclideanLin =
      Submodule.span ℝ {WithLp.toLp 2 1, WithLp.toLp 2 (fun j : Fin (n + 2) ↦ (j.val : ℝ))} := by
  ext v
  rw [mem_ker_toEuclideanLin_secondOrderDiffMatrix_iff, Submodule.mem_span_pair]
  refine ⟨fun ⟨α, β, hv⟩ ↦ ⟨α, β, by ext j; simp [hv j]⟩,
    fun ⟨α, β, hv⟩ ↦ ⟨α, β, fun j ↦ by rw [← hv]; simp⟩⟩

/-- The uniform-grid evaluation `j ↦ (j.val : ℝ) / (n + 1 : ℝ)` of `f(t) = t` on `[0, 1]` lies in
`ker (secondOrderDiffMatrix n).toEuclideanLin`. -/
theorem uniformGrid_mem_ker_secondOrderDiffMatrix (n : ℕ) :
    WithLp.toLp 2 (fun j : Fin (n + 2) ↦ (j.val : ℝ) / (n + 1 : ℝ)) ∈
      LinearMap.ker (secondOrderDiffMatrix n).toEuclideanLin :=
  (mem_ker_toEuclideanLin_secondOrderDiffMatrix_iff n _).mpr
    ⟨0, (n + 1 : ℝ)⁻¹, fun j ↦ by
      change (j.val : ℝ) / (n + 1 : ℝ) = 0 + (n + 1 : ℝ)⁻¹ * (j.val : ℝ); ring⟩

/-- **Full row rank of `secondOrderDiffMatrix`.** For every `n : ℕ`,
`(secondOrderDiffMatrix n).rank = n`. -/
theorem rank_secondOrderDiffMatrix (n : ℕ) : (secondOrderDiffMatrix n).rank = n := by
  rw [rank_eq_finrank_range_toEuclideanLin]
  have hsum := (secondOrderDiffMatrix n).toEuclideanLin.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hsum
  let u₀ : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 1
  let u₁ : EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 (fun j : Fin (n + 2) ↦ (j.val : ℝ))
  have hli : LinearIndependent ℝ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v ⟨0, by omega⟩) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v ⟨1, by omega⟩) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, u₀, u₁, Pi.one_apply,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero] at h0 h1
    intro k; fin_cases k
    · exact h0
    · simpa using (by linarith : c 1 = 0)
  have hspan_eq : Submodule.span ℝ (Set.range ![u₀, u₁]) = Submodule.span ℝ {u₀, u₁} := by
    congr 1; ext x; simp [or_comm]
  have hker : Module.finrank ℝ (LinearMap.ker (secondOrderDiffMatrix n).toEuclideanLin) = 2 := by
    rw [ker_toEuclideanLin_secondOrderDiffMatrix, ← hspan_eq, finrank_span_eq_card hli,
      Fintype.card_fin]
  omega

/-- `(secondOrderDiffMatrix n).toEuclideanLin` is surjective (`LinearMap.range = ⊤`). -/
theorem range_toEuclideanLin_secondOrderDiffMatrix (n : ℕ) :
    LinearMap.range (secondOrderDiffMatrix n).toEuclideanLin = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← rank_eq_finrank_range_toEuclideanLin, rank_secondOrderDiffMatrix,
    finrank_euclideanSpace_fin]

end SecondOrderDiffMatrix

/-! ### 3. Concrete Non-Degenerate `D₁` Synthetic Test-Problem Witnesses -/

section ConcreteTestProblemWitnesses

/-- **Full non-degenerate `D₁` synthetic test-problem witness (`A = firstOrderDiffMatrix 2`,
`m = Fin 2, n = Fin 3, p = Fin 3, t = Fin 1`).** Instantiates all steps of the synthetic
construction with `A = firstOrderDiffMatrix 2`, explicit rank-2 constraint matrix `C`, orthonormal
basis `B` of `ker C`, all-ones seed `w₁ = WithLp.toLp 2 ![1, 1, 1]`, `w₂` equal to the first column
of `(A * B)ᵀ`, and nonzero orthogonal perturbations `z₁ ≠ 0` and `z₂ ≠ 0`, jointly verifying every
hypothesis of `testProblemSol_eq_lseMinNormSol` alongside `x₁ ≠ 0`, `x₂ ≠ 0`, `z₁ ≠ 0`, `z₂ ≠ 0`,
and `testProblemSol x₁ x₂ = lseMinNormSol A C b d`. -/
theorem exists_firstOrderDiffMatrix_two_testProblem :
    let A : Matrix (Fin 2) (Fin 3) ℝ := firstOrderDiffMatrix 2
    let w₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
      (z₁ : EuclideanSpace ℝ (Fin 3)) (z₂ : EuclideanSpace ℝ (Fin 2)),
      let w₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ((A * B)ᵀ.col 0)
      let x₁ := testProblemX1 A C B w₁
      let d := testProblemD C x₁ z₁
      let x₂ := testProblemX2 B w₂
      let b := testProblemB A x₂ z₂
      Bᵀ * B = 1 ∧
      Function.Injective B.toEuclideanLin ∧
      LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin ∧
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ ∧
      IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B) ∧
      z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ ∧
      w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ ∧
      z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ ∧
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ z₁ ≠ 0 ∧ z₂ ≠ 0 ∧
      x₁ = lseFirstComp A C d ∧
      x₂ = lseSecondComp A C b ∧
      testProblemSol x₁ x₂ = lseMinNormSol A C b d := by
  intro A w₁
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0
  let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let z₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hCy : ∀ y : EuclideanSpace ℝ (Fin 3),
      (C.toEuclideanLin y) 0 = y 1 ∧ (C.toEuclideanLin y) 1 = y 2 ∧
        (C.toEuclideanLin y) 2 = 0 := fun y ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [C, toLpLin_apply, mulVec, dotProduct]
  have hBu : ∀ u : EuclideanSpace ℝ (Fin 1),
      (B.toEuclideanLin u) 0 = u 0 ∧ (B.toEuclideanLin u) 1 = 0 ∧
        (B.toEuclideanLin u) 2 = 0 := fun u ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [B, toLpLin_apply, mulVec, dotProduct]
  have hB_orth : Bᵀ * B = 1 := by ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply]
  have hB_inj : Function.Injective B.toEuclideanLin := fun u v huv ↦ by
    have h0 : u 0 = v 0 := by
      simpa [(hBu u).1, (hBu v).1] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) huv
    ext j; fin_cases j; exact h0
  have hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
    ext y; rw [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hy ↦ ⟨WithLp.toLp 2 ![y 0], ?_⟩⟩
    · rintro ⟨u, rfl⟩; ext i; fin_cases i
      · change (C.toEuclideanLin (B.toEuclideanLin u)) 0 = 0; rw [(hCy _).1, (hBu u).2.1]
      · change (C.toEuclideanLin (B.toEuclideanLin u)) 1 = 0; rw [(hCy _).2.1, (hBu u).2.2]
      · exact (hCy _).2.2
    · have hy1 : y 1 = 0 := by
        simpa [(hCy y).1] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hy
      have hy2 : y 2 = 0 := by
        simpa [(hCy y).2.1] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hy
      ext j; fin_cases j
      · change (B.toEuclideanLin _) 0 = y 0; rw [(hBu _).1]; simp
      · change (B.toEuclideanLin _) 1 = y 1; rw [(hBu _).2.1, hy1]
      · change (B.toEuclideanLin _) 2 = y 2; rw [(hBu _).2.2, hy2]
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    rcases Submodule.mem_inf.mp hy with ⟨hyA, hyC⟩
    rw [Submodule.mem_bot]
    dsimp [A] at hyA
    rw [ker_toEuclideanLin_firstOrderDiffMatrix, Submodule.mem_span_singleton] at hyA
    obtain ⟨c, rfl⟩ := hyA
    have hc : c = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (LinearMap.mem_ker.mp hyC)
      rw [(hCy _).1] at h0; simpa using h0
    simp [hc]
  have hBG : IsUnit (Bᵀ * (Aᵀ * A + Cᵀ * C) * B) :=
    (isUnit_transpose_mul_jointGram_mul_iff A hB_inj hB_range).mpr hker
  have hz₁_orth : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨y, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_three, (hCy y).2.2]; simp [z₁]
  let w₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ((A * B)ᵀ.col 0)
  have hw₂_orth : w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ :=
    col_transpose_mem_orthogonal_ker (A * B) 0
  have hAB1 : ∀ u : EuclideanSpace ℝ (Fin 1), ((A * B).toEuclideanLin u) 1 = 0 := fun u ↦ by
    have hcomp : (A * B).toEuclideanLin u =
        (firstOrderDiffMatrix 2).toEuclideanLin (B.toEuclideanLin u) := by
      dsimp [A]; rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, toEuclideanLin_firstOrderDiffMatrix_apply]
    change (B.toEuclideanLin u) 1 - (B.toEuclideanLin u) 2 = 0
    rw [(hBu u).2.1, (hBu u).2.2, sub_self]
  have hz₂_orth : z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two, hAB1 u]; simp [z₂]
  have hw₁_ker : w₁ ∈ LinearMap.ker A.toEuclideanLin := by
    have hw₁_eq : w₁ = WithLp.toLp 2 1 := by ext j; fin_cases j <;> simp [w₁]
    dsimp [A]; rw [hw₁_eq, LinearMap.mem_ker, toEuclideanLin_firstOrderDiffMatrix_ones]
  have hx₁_ne : testProblemX1 A C B w₁ ≠ 0 := by
    rw [testProblemX1_eq_self_of_mem_ker hB_range.le hw₁_ker]
    intro h; simpa [w₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have hx₂_ne : testProblemX2 B w₂ ≠ 0 := by
    have hw₂0 : w₂ 0 = 1 := by
      simp [w₂, A, B, Matrix.col, Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [Function.swap]
      norm_num
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [testProblemX2_def, (hBu w₂).1, hw₂0] at h0; simp at h0
  refine ⟨C, B, z₁, z₂, hB_orth, hB_inj, hB_range, hker, hBG, hz₁_orth, hw₂_orth, hz₂_orth,
    hx₁_ne, hx₂_ne,
    fun h ↦ by simpa [z₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h,
    fun h ↦ by simpa [z₂] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h,
    testProblemX1_eq_lseFirstComp A hB_inj hB_range hker w₁ hz₁_orth,
    testProblemX2_eq_lseSecondComp A hB_orth hB_range hw₂_orth hz₂_orth,
    testProblemSol_eq_lseMinNormSol A hB_inj hB_range hker w₁ hz₁_orth w₂ hz₂_orth⟩

/-- **Rectangular inconsistent-constraint `D₁` synthetic test-problem witness
(`A = firstOrderDiffMatrix 2 : Matrix (Fin 2) (Fin 3) ℝ`, `C : Matrix (Fin 2) (Fin 3) ℝ`).**
Instantiates the synthetic construction on a `2 × 3` constraint matrix `C` with
`w₁ = WithLp.toLp 2 ![1, 1, 1]`, `w₂` equal to the first column of `(A * B)ᵀ`, and `z₁ ≠ 0` in
`(range C)ᗮ` (`d ∉ LinearMap.range C.toEuclideanLin`). -/
theorem exists_firstOrderDiffMatrix_two_rect_testProblem :
    let A : Matrix (Fin 2) (Fin 3) ℝ := firstOrderDiffMatrix 2
    let w₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    ∃ (C : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
      (z₁ : EuclideanSpace ℝ (Fin 2)) (z₂ : EuclideanSpace ℝ (Fin 2)),
      let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((A * B)ᵀ.col 0)
      let x₁ := testProblemX1 A C B w₁
      let d := testProblemD C x₁ z₁
      let x₂ := testProblemX2 B w₂
      let b := testProblemB A x₂ z₂
      Bᵀ * B = 1 ∧
      Function.Injective B.toEuclideanLin ∧
      LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin ∧
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ ∧
      z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ ∧
      w₂ ∈ (LinearMap.ker (A * B).toEuclideanLin)ᗮ ∧
      z₂ ∈ (LinearMap.range (A * B).toEuclideanLin)ᗮ ∧
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ z₁ ≠ 0 ∧ d ∉ LinearMap.range C.toEuclideanLin ∧
      testProblemSol x₁ x₂ = lseMinNormSol A C b d := by
  intro A w₁
  let C : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let B : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then (1 : ℝ) else 0
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hCy : ∀ y : EuclideanSpace ℝ (Fin 3),
      (C.toEuclideanLin y) 0 = y 1 ∧ (C.toEuclideanLin y) 1 = 0 := fun y ↦ by
    constructor <;> simp [C, toLpLin_apply, mulVec, dotProduct]
  have hBu : ∀ u : EuclideanSpace ℝ (Fin 2),
      (B.toEuclideanLin u) 0 = u 0 ∧ (B.toEuclideanLin u) 1 = 0 ∧
        (B.toEuclideanLin u) 2 = u 1 := fun u ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [B, toLpLin_apply, mulVec, dotProduct]
  have hB_orth : Bᵀ * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hB_inj : Function.Injective B.toEuclideanLin := fun u v huv ↦ by
    have h0 : u 0 = v 0 := by
      simpa [(hBu u).1, (hBu v).1] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) huv
    have h1 : u 1 = v 1 := by
      simpa [(hBu u).2.2, (hBu v).2.2] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) huv
    ext j; fin_cases j
    · exact h0
    · simpa using h1
  have hB_range : LinearMap.range B.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
    ext y; rw [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hy ↦ ⟨WithLp.toLp 2 ![y 0, y 2], ?_⟩⟩
    · rintro ⟨u, rfl⟩; ext i; fin_cases i
      · change (C.toEuclideanLin (B.toEuclideanLin u)) 0 = 0; rw [(hCy _).1, (hBu u).2.1]
      · exact (hCy _).2
    · have hy1 : y 1 = 0 := by
        simpa [(hCy y).1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
      ext j; fin_cases j
      · change (B.toEuclideanLin _) 0 = y 0; rw [(hBu _).1]; simp
      · change (B.toEuclideanLin _) 1 = y 1; rw [(hBu _).2.1, hy1]
      · change (B.toEuclideanLin _) 2 = y 2; rw [(hBu _).2.2]; simp
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    rcases Submodule.mem_inf.mp hy with ⟨hyA, hyC⟩
    rw [Submodule.mem_bot]; dsimp [A] at hyA
    rw [ker_toEuclideanLin_firstOrderDiffMatrix, Submodule.mem_span_singleton] at hyA
    obtain ⟨c, rfl⟩ := hyA
    have hc : c = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (LinearMap.mem_ker.mp hyC)
      rw [(hCy _).1] at h0; simpa using h0
    simp [hc]
  have hz₁_orth : z₁ ∈ (LinearMap.range C.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨y, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two, (hCy y).2]; simp [z₁]
  let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ((A * B)ᵀ.col 0)
  have hw₁_ker : w₁ ∈ LinearMap.ker A.toEuclideanLin := by
    have hw₁_eq : w₁ = WithLp.toLp 2 1 := by ext j; fin_cases j <;> simp [w₁]
    dsimp [A]; rw [hw₁_eq, LinearMap.mem_ker, toEuclideanLin_firstOrderDiffMatrix_ones]
  have hx₁_ne : testProblemX1 A C B w₁ ≠ 0 := by
    rw [testProblemX1_eq_self_of_mem_ker hB_range.le hw₁_ker]
    intro h; simpa [w₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have hx₂_ne : testProblemX2 B w₂ ≠ 0 := by
    have hw₂0 : w₂ 0 = 1 := by
      simp [w₂, A, B, Matrix.col, Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [Function.swap]
      norm_num
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [testProblemX2_def, (hBu w₂).1, hw₂0] at h0; simp at h0
  have hd_not_range : testProblemD C (testProblemX1 A C B w₁) z₁ ∉
      LinearMap.range C.toEuclideanLin := by
    rintro ⟨y, hy⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hy
    rw [(hCy y).2, testProblemD_def, PiLp.add_apply, (hCy _).2] at h1; simp [z₁] at h1
  exact ⟨C, B, z₁, 0, hB_orth, hB_inj, hB_range, hker, hz₁_orth,
    col_transpose_mem_orthogonal_ker (A * B) 0, Submodule.zero_mem _, hx₁_ne, hx₂_ne,
    fun h ↦ by simpa [z₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h,
    hd_not_range,
    testProblemSol_eq_lseMinNormSol A hB_inj hB_range hker w₁ hz₁_orth w₂ (Submodule.zero_mem _)⟩

end ConcreteTestProblemWitnesses

end Papers.arxiv_2501_01655
