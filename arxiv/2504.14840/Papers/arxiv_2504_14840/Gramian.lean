module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Spectral Properties of the
Gramian of Finite Ultrametric Spaces", arXiv:2504.14840 (v1), https://arxiv.org/abs/2504.14840v1.
Original paper copyright (c) 2025 Gavin Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import Papers.arxiv_2504_14840.NegativeTypeGap

/-!
# The $p$-Gramian Matrix, Weight Vectors, and Generalized $p$-Negative Type Gap

Formalizes Sections 1 and 2 of Gavin Robertson, *Spectral Properties Of The Gramian Of Finite
Ultrametric Spaces* (`arXiv:2504.14840v1`), covering the $p$-Gramian matrix of a labelled finite
metric space, its quadratic-form identity and definiteness characterizations of (strict)
$p$-negative type, its explicit spectrum and eigenspace at $p = 0$, the variational eigenspace
criterion for the minimum eigenvalue of a real symmetric matrix, weight vectors, allowable sets,
the generalized $p$-negative type gap function $\Gamma_S(p)$, and the variational formula
identifying $\lambda_{\min}(G_p(X))$ with $\Gamma_S(p)$ for the Gramian allowable set $S$.

## Main declarations

- **Symmetric minimum-eigenvalue eigenspace criterion**:
  `mem_eigenspace_minEigenvalue_iff`.
- **$p$-Gramian matrix and negative-type characterizations**: `gramian`,
  `gramian_def`, `gramian_apply`, `gramian_apply_self`,
  `isSymm_gramian`, `isHermitian_gramian`, `exists_gramian_ne_of_perm`,
  `dotProduct_gramian_mulVec`, `isPNegativeType_iff_posSemidef_gramian`,
  `isPNegativeType_iff_minEigenvalue_gramian_nonneg`,
  `isStrictPNegativeType_iff_posDef_gramian`,
  `isStrictPNegativeType_iff_minEigenvalue_gramian_pos`.
- **Spectrum and eigenspace at $p = 0$**: `gramian_zero`,
  `minEigenvalue_gramian_zero`, `mem_eigenspace_gramian_zero_iff`,
  `finrank_eigenspace_gramian_zero`.
- **Weight vectors and allowable sets**: `weightVectors`, `weightVectors_def`,
  `mem_weightVectors`, `mul_eq_zero_of_mem_weightVectors`,
  `eq_zero_of_mem_weightVectors_of_eq`, `sub_sq_of_mem_weightVectors`,
  `sum_sub_eq_zero_of_mem_weightVectors`, `zero_mem_weightVectors`,
  `smul_mem_weightVectors`, `isClosed_weightVectors`, `IsAllowableSet`,
  `isAllowableSet_def`, `IsAllowableSet.nonempty`,
  `IsAllowableSet.subset_weightVectors`, `IsAllowableSet.zero_notMem`,
  `IsAllowableSet.exists_pos_smul_mem`, `IsAllowableSet.isCompact`.
- **Generalized gap function and Gramian allowable set**: `gamma`, `gamma_def`,
  `gamma_eq_neg_sum_sub`, `gamma_smul`, `continuous_gamma`,
  `IsAllowableSet.bddBelow_image_gamma`, `IsAllowableSet.exists_isLeast_gamma`,
  `gapFun`, `gapFun_def`, `IsAllowableSet.exists_mem_gapFun_eq`,
  `IsAllowableSet.gapFun_le_of_mem`, `IsAllowableSet.le_gapFun_iff`,
  `posNegWeight`, `posNegWeight_def`, `posNegWeight_fst_apply`,
  `posNegWeight_snd_apply`, `posNegWeight_sub`,
  `posNegWeight_smul_of_nonneg`, `posNegWeight_mem_weightVectors`,
  `gramianAllowableSet`, `gramianAllowableSet_def`,
  `mem_gramianAllowableSet`, `isAllowableSet_gramianAllowableSet`,
  `posNegWeight_smul_mem_gramianAllowableSet`,
  `smul_posNegWeight_mem_gramianAllowableSet`, `gamma_posNegWeight`,
  `gamma_posNegWeight_cons`, `gapFun_gramianAllowableSet_eq_minEigenvalue`.

## Source correspondence

- `main.tex` (`arXiv:2504.14840v1`):
  - Section 1: Definition 1.3 (`gramian`), Remark 1.4
    (`exists_gramian_ne_of_perm`), line 103
    (`isPNegativeType_iff_posSemidef_gramian`,
    `isStrictPNegativeType_iff_posDef_gramian`,
    `isStrictPNegativeType_iff_minEigenvalue_gramian_pos`), and $p = 0$ benchmark
    (`gramian_zero`, `minEigenvalue_gramian_zero`,
    `mem_eigenspace_gramian_zero_iff`, `finrank_eigenspace_gramian_zero`).
  - Section 2: Definition 2.1 (`weightVectors`),
    Definition 2.2 (`IsAllowableSet`), Definition 2.3 (`gamma`, `gapFun`),
    and Corollary 2.4 (lines 145–153, `gramianAllowableSet`,
    `isAllowableSet_gramianAllowableSet`,
    `gapFun_gramianAllowableSet_eq_minEigenvalue`).
  - Section 5, lines 277–291 algebraic infrastructure:
    `dotProduct_gramian_mulVec`, `posNegWeight`,
    `posNegWeight_smul_mem_gramianAllowableSet`, `gamma_posNegWeight`, and
    `mem_eigenspace_minEigenvalue_iff`.

## Formalization Notes

None.
-/

public section

open Metric Matrix
open scoped Matrix

namespace Papers.arxiv_2504_14840

/-! ### 0. Variational Minimum-Eigenvalue Eigenspace Criterion -/

/-- For a real symmetric (Hermitian) matrix `A`, a vector `η` lies in the eigenspace of
`A.mulVecLin` for `A.minEigenvalue` if and only if it attains equality in the Rayleigh lower bound
`η ⬝ᵥ (A *ᵥ η) = A.minEigenvalue * (η ⬝ᵥ η)`. -/
theorem mem_eigenspace_minEigenvalue_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : Fin n → ℝ} :
    η ∈ Module.End.eigenspace A.mulVecLin A.minEigenvalue ↔
      η ⬝ᵥ (A *ᵥ η) = A.minEigenvalue * (η ⬝ᵥ η) := by
  let B : Matrix (Fin n) (Fin n) ℝ := A - A.minEigenvalue • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hBH : B.IsHermitian :=
    hA.sub ((IsSelfAdjoint.all A.minEigenvalue).smul Matrix.isHermitian_one)
  have hB : B.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hBH fun v ↦ by
    simp only [B, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact Matrix.minEigenvalue_mul_dotProduct_le A v
  have hzero := hB.dotProduct_mulVec_zero_iff (x := η)
  simp only [B, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_eq_zero] at hzero
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, hzero.symm]

/-! ### 1. The $p$-Gramian Matrix and Negative-Type Characterizations -/

section Gramian

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- The $p$-Gramian matrix $G_p(X) = (g_{ij})_{i, j = 1}^n$ of a finite metric space $X$ with
point labelling `x : Fin (n + 1) ≃ X`, defined by
$g_{ij} = \frac{1}{2}(d_X(x_i, x_0)^p + d_X(x_j, x_0)^p - d_X(x_i, x_j)^p)$. -/
noncomputable def gramian (x : Fin (n + 1) ≃ X) (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      (distPow p (x i.succ) (x 0) + distPow p (x j.succ) (x 0) - distPow p (x i.succ) (x j.succ))

/-- Explicit matrix-of-entries formula for `gramian`. -/
theorem gramian_def (x : Fin (n + 1) ≃ X) (p : ℝ) :
    gramian x p = Matrix.of fun i j ↦ (1 / 2 : ℝ) *
      (distPow p (x i.succ) (x 0) + distPow p (x j.succ) (x 0) -
        distPow p (x i.succ) (x j.succ)) := by rfl

@[simp, grind =]
theorem gramian_apply (x : Fin (n + 1) ≃ X) (p : ℝ) (i j : Fin n) :
    gramian x p i j = (1 / 2 : ℝ) *
      (distPow p (x i.succ) (x 0) + distPow p (x j.succ) (x 0) -
        distPow p (x i.succ) (x j.succ)) := by rfl

/-- Diagonal entries of `gramian` equal `distPow p (x i.succ) (x 0)`. -/
theorem gramian_apply_self (x : Fin (n + 1) ≃ X) (p : ℝ) (i : Fin n) :
    gramian x p i i = distPow p (x i.succ) (x 0) := by
  simp only [gramian_apply, distPow_self, sub_zero]; ring

/-- The $p$-Gramian matrix is symmetric. -/
theorem isSymm_gramian (x : Fin (n + 1) ≃ X) (p : ℝ) : (gramian x p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gramian_apply, distPow_comm p (x j.succ) (x i.succ)]
  ring

/-- The $p$-Gramian matrix is Hermitian as a real matrix. -/
theorem isHermitian_gramian (x : Fin (n + 1) ≃ X) (p : ℝ) : (gramian x p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_gramian x p)

/-- Quadratic-form identity relating `η ⬝ᵥ (gramian x p *ᵥ η)` to the zero-sum distance-power
form on `Fin.cons (-∑ k, η k) η`. -/
theorem dotProduct_gramian_mulVec (x : Fin (n + 1) ≃ X) (p : ℝ) (η : Fin n → ℝ) :
    η ⬝ᵥ (gramian x p *ᵥ η) =
      -(1 / 2 : ℝ) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        distPow p (x i) (x j) * (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) i *
          (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) j := by
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, distPow_self, zero_mul, zero_add]
  have hrow0 : (∑ j : Fin n, distPow p (x 0) (x j.succ) * (-∑ k : Fin n, η k) * η j) =
      ∑ i : Fin n, ∑ j : Fin n, -(distPow p (x j.succ) (x 0) * η i * η j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [distPow_comm p (x 0) (x j.succ), show distPow p (x j.succ) (x 0) * (-∑ k : Fin n, η k) *
      η j = -(distPow p (x j.succ) (x 0) * η j) * ∑ i : Fin n, η i by ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcol0 : (∑ i : Fin n, (distPow p (x i.succ) (x 0) * η i * (-∑ k : Fin n, η k) +
        ∑ j : Fin n, distPow p (x i.succ) (x j.succ) * η i * η j)) =
      (∑ i : Fin n, ∑ j : Fin n, -(distPow p (x i.succ) (x 0) * η i * η j)) +
        ∑ i : Fin n, ∑ j : Fin n, distPow p (x i.succ) (x j.succ) * η i * η j := by
    rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show distPow p (x i.succ) (x 0) * η i * (-∑ k : Fin n, η k) =
      -(distPow p (x i.succ) (x 0) * η i) * ∑ j : Fin n, η j by ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [dotProduct, Matrix.mulVec, gramian_apply, Finset.mul_sum]
  rw [hrow0, hcol0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_cons_neg_sum_eq_zero {n : ℕ} (η : Fin n → ℝ) :
    ∑ i : Fin (n + 1), (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) i = 0 := by
  rw [Fin.sum_univ_succ, Fin.cons_zero]; simp

private lemma cons_neg_sum_tail_eq_of_sum_eq_zero {n : ℕ} {ξ : Fin (n + 1) → ℝ}
    (hξ : ∑ i, ξ i = 0) :
    (Fin.cons (-∑ k : Fin n, ξ k.succ) (fun k ↦ ξ k.succ) : Fin (n + 1) → ℝ) = ξ := by
  ext i; refine Fin.cases ?_ (fun _ ↦ by simp) i
  rw [Fin.sum_univ_succ] at hξ; simp only [Fin.cons_zero]; linarith

private lemma pullback_zero_sum_along_equiv (x : Fin (n + 1) ≃ X) {m : ℕ} {y : Fin m → X}
    (hy : Function.Injective y) (p : ℝ) {ζ : Fin m → ℝ} (hζ : ∑ a, ζ a = 0) :
    ∃ ξ : Fin (n + 1) → ℝ, ∑ i, ξ i = 0 ∧ (∀ a : Fin m, ξ (x.symm (y a)) = ζ a) ∧
      (∑ i, ∑ j, distPow p (x i) (x j) * ξ i * ξ j) =
        ∑ a, ∑ b, distPow p (y a) (y b) * ζ a * ζ b := by
  classical
  let ξ : Fin (n + 1) → ℝ := fun i ↦ ∑ a : Fin m, if x i = y a then ζ a else 0
  have hval (a : Fin m) : ξ (x.symm (y a)) = ζ a := by
    simp only [ξ, Equiv.apply_symm_apply, hy.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ i, ξ i = 0 := by
    simp only [ξ]; rw [Finset.sum_comm]
    have h1 : (∑ a : Fin m, ∑ i : Fin (n + 1), if x i = y a then ζ a else 0) = ∑ a, ζ a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [show ∀ i : Fin (n + 1), (x i = y a) ↔ i = x.symm (y a) from
        fun _ ↦ (x.eq_symm_apply).symm]
      simp
    rw [h1, hζ]
  have hquad : (∑ i, ∑ j, distPow p (x i) (x j) * ξ i * ξ j) =
      ∑ a, ∑ b, distPow p (y a) (y b) * ζ a * ζ b := by
    have hinner (i : Fin (n + 1)) : (∑ j, distPow p (x i) (x j) * ξ i * ξ j) =
        ∑ b : Fin m, distPow p (x i) (y b) * ξ i * ζ b := by
      simp only [ξ]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [show ∀ j : Fin (n + 1), (x j = y b) ↔ j = x.symm (y b) from
        fun _ ↦ (x.eq_symm_apply).symm, mul_ite, mul_zero]
      simp
    simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hterm (i : Fin (n + 1)) : distPow p (x i) (y b) * ξ i * ζ b =
        ∑ a : Fin m, if i = x.symm (y a) then distPow p (x i) (y b) * ζ a * ζ b else 0 := by
      simp only [ξ]; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← x.eq_symm_apply]; split_ifs <;> ring
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]
    rw [distPow_comm p (y a) (y b)]; ring
  exact ⟨ξ, hsum, hval, hquad⟩

/-- A labelled finite metric space has $p$-negative type if and only if its $p$-Gramian matrix is
positive semidefinite. -/
theorem isPNegativeType_iff_posSemidef_gramian (x : Fin (n + 1) ≃ X) (p : ℝ) :
    Metric.IsPNegativeType p X ↔ (gramian x p).PosSemidef := by
  constructor
  · intro hneg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_gramian x p) fun η ↦ ?_
    rw [star_trivial, dotProduct_gramian_mulVec]
    linarith [(isPNegativeType_iff_forall_fin.mp hneg) (n + 1) x
      (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) (sum_cons_neg_sum_eq_zero η)]
  · intro hpsd; rw [isPNegativeType_iff_forall_injective]; intro m _ y hy ζ hζ
    obtain ⟨ξ, hξ0, _, hquad⟩ := pullback_zero_sum_along_equiv x hy p hζ
    let η : Fin n → ℝ := fun k ↦ ξ k.succ
    have hcons : (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) = ξ :=
      cons_neg_sum_tail_eq_of_sum_eq_zero hξ0
    have hnn := hpsd.dotProduct_mulVec_nonneg η
    rw [star_trivial, dotProduct_gramian_mulVec, hcons, hquad] at hnn; linarith

/-- On at least two points (`[NeZero n]`), $X$ has $p$-negative type if and only if
`0 ≤ (gramian x p).minEigenvalue`. -/
theorem isPNegativeType_iff_minEigenvalue_gramian_nonneg [NeZero n] (x : Fin (n + 1) ≃ X)
    (p : ℝ) : Metric.IsPNegativeType p X ↔ 0 ≤ (gramian x p).minEigenvalue := by
  rw [isPNegativeType_iff_posSemidef_gramian x p,
    (Matrix.minEigenvalue_nonneg_iff_posSemidef (isSymm_gramian x p)).symm]

/-- A labelled finite metric space has strict $p$-negative type if and only if its $p$-Gramian
matrix is positive definite. -/
theorem isStrictPNegativeType_iff_posDef_gramian (x : Fin (n + 1) ≃ X) (p : ℝ) :
    Metric.IsStrictPNegativeType p X ↔ (gramian x p).PosDef := by
  constructor
  · intro hstrict
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_gramian x p) fun η hη ↦ ?_
    have hn1 : 1 ≤ n := by
      by_contra hlt; obtain rfl : n = 0 := by omega
      exact hη (Subsingleton.elim η 0)
    have hξ_ne : (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) ≠ 0 := fun h0 ↦
      hη (funext fun k ↦ by simpa using congrFun h0 k.succ)
    rw [star_trivial, dotProduct_gramian_mulVec]
    linarith [(isStrictPNegativeType_iff_forall_injective_lt.mp hstrict) (by omega : 2 ≤ n + 1) x
      x.injective (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) (sum_cons_neg_sum_eq_zero η) hξ_ne]
  · intro hpd; rw [isStrictPNegativeType_iff_forall_injective_eq_zero]
    refine ⟨(isPNegativeType_iff_posSemidef_gramian x p).mpr hpd.posSemidef,
      fun m _ y hy ζ hζ hquad0 ↦ ?_⟩
    obtain ⟨ξ, hξ0, hval, hquad⟩ := pullback_zero_sum_along_equiv x hy p hζ
    let η : Fin n → ℝ := fun k ↦ ξ k.succ
    have hcons : (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ) = ξ :=
      cons_neg_sum_tail_eq_of_sum_eq_zero hξ0
    have hdot0 : star η ⬝ᵥ (gramian x p *ᵥ η) = 0 := by
      rw [star_trivial, dotProduct_gramian_mulVec, hcons, hquad, hquad0, mul_zero]
    have hη0 : η = 0 := by
      by_contra hη_ne; exact (hpd.dotProduct_mulVec_pos hη_ne).ne' hdot0
    have hξ_zero : ξ = 0 := by
      rw [← hcons, hη0]; ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simp
    ext a; rw [← hval a, hξ_zero]; rfl

/-- On at least two points (`[NeZero n]`), $X$ has strict $p$-negative type if and only if the
minimum eigenvalue of its $p$-Gramian matrix is strictly positive. -/
theorem isStrictPNegativeType_iff_minEigenvalue_gramian_pos [NeZero n] (x : Fin (n + 1) ≃ X)
    (p : ℝ) : Metric.IsStrictPNegativeType p X ↔ 0 < (gramian x p).minEigenvalue := by
  rw [isStrictPNegativeType_iff_posDef_gramian x p,
    (Matrix.minEigenvalue_pos_iff_posDef (isSymm_gramian x p)).symm]

end Gramian

section PermDependence

private lemma injective_zero_one_three : Function.Injective ![(0 : ℝ), 1, 3] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The $p$-Gramian matrix depends genuinely on the point labelling, not solely on the metric
structure: there exist a $3$-point metric space $X$, a bijection `x : Fin 3 ≃ X`, and a
permutation `σ : Equiv.Perm (Fin 3)` such that `gramian (σ.trans x) 1 ≠ gramian x 1`. -/
theorem exists_gramian_ne_of_perm :
    ∃ (X : Type) (_ : MetricSpace X) (x : Fin 3 ≃ X) (σ : Equiv.Perm (Fin 3)),
      gramian (σ.trans x) 1 ≠ gramian x 1 := by
  let f : Fin 3 → ℝ := ![(0 : ℝ), 1, 3]
  let X := Set.range f
  let x : Fin 3 ≃ X := Equiv.ofInjective f injective_zero_one_three
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  refine ⟨X, inferInstance, x, σ, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [gramian_apply_self, gramian_apply_self, distPow_one, distPow_one] at h00
  have hx1 : (x (1 : Fin 3) : ℝ) = 1 := rfl
  have hx0 : (x (0 : Fin 3) : ℝ) = 0 := rfl
  have hx2 : (x (2 : Fin 3) : ℝ) = 3 := rfl
  have hσ1 : (σ.trans x) (1 : Fin 3) = x 1 := by simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have hσ0 : (σ.trans x) (0 : Fin 3) = x 2 := by simp [σ]
  change dist ((σ.trans x) (1 : Fin 3)) ((σ.trans x) (0 : Fin 3)) =
    dist (x (1 : Fin 3)) (x (0 : Fin 3)) at h00
  rw [hσ1, hσ0, Subtype.dist_eq, Subtype.dist_eq, hx1, hx2, hx0, Real.dist_eq, Real.dist_eq] at h00
  norm_num at h00

end PermDependence

/-! ### 2. Spectrum and Eigenspace of `gramian x 0` -/

section GramianZero

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- At $p = 0$, the Gramian of any labelled metric space has `1` on the diagonal and `1 / 2` off
the diagonal. -/
theorem gramian_zero (x : Fin (n + 1) ≃ X) :
    gramian x 0 = Matrix.of fun i j ↦ if i = j then 1 else (1 / 2 : ℝ) := by
  ext i j
  rw [gramian_apply, Matrix.of_apply,
    distPow_zero_of_ne (x.injective.ne (Fin.succ_ne_zero i)),
    distPow_zero_of_ne (x.injective.ne (Fin.succ_ne_zero j))]
  by_cases hij : i = j
  · subst hij; simp only [distPow_self, ↓reduceIte]; norm_num
  · rw [distPow_zero_of_ne (x.injective.ne (Fin.succ_injective _ |>.ne hij))]
    simp only [hij, ↓reduceIte]; norm_num

private lemma mulVec_gramian_zero_apply (x : Fin (n + 1) ≃ X) (η : Fin n → ℝ) (i : Fin n) :
    (gramian x 0 *ᵥ η) i = (1 / 2 : ℝ) * η i + (1 / 2 : ℝ) * ∑ j, η j := by
  rw [gramian_zero, Matrix.mulVec, dotProduct]
  have hrew (j : Fin n) :
      Matrix.of (fun a b : Fin n ↦ if a = b then (1 : ℝ) else 1 / 2) i j * η j =
        (if i = j then (1 / 2 : ℝ) * η j else 0) + (1 / 2 : ℝ) * η j := by
    simp only [Matrix.of_apply]; split_ifs with hij <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; simp

private lemma dotProduct_gramian_zero_mulVec (x : Fin (n + 1) ≃ X) (η : Fin n → ℝ) :
    η ⬝ᵥ (gramian x 0 *ᵥ η) = (1 / 2 : ℝ) * (η ⬝ᵥ η) + (1 / 2 : ℝ) * (∑ j, η j) ^ 2 := by
  simp only [dotProduct]; simp_rw [mulVec_gramian_zero_apply]
  have hrew (i : Fin n) : η i * ((1 / 2 : ℝ) * η i + (1 / 2 : ℝ) * ∑ j, η j) =
      (1 / 2 : ℝ) * (η i * η i) + η i * ((1 / 2 : ℝ) * ∑ j, η j) := by ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- On at least three points (`2 ≤ n`), the minimum eigenvalue of `gramian x 0` equals `1 / 2`. -/
theorem minEigenvalue_gramian_zero (x : Fin (n + 1) ≃ X) (hn : 2 ≤ n) :
    (gramian x 0).minEigenvalue = 1 / 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    let v : Fin n → ℝ := fun k ↦
      (Real.sqrt 2)⁻¹ * ((if k = i₀ then (1 : ℝ) else 0) - if k = i₁ then (1 : ℝ) else 0)
    have hv_sum : ∑ k, v k = 0 := by
      simp only [v, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]
    have hv_unit : v ⬝ᵥ v = 1 := by
      have hsq (k : Fin n) : v k * v k = ((Real.sqrt 2)⁻¹ ^ 2) *
          ((if k = i₀ then (1 : ℝ) else 0) + if k = i₁ then (1 : ℝ) else 0) := by
        by_cases hk0 : k = i₀
        · subst hk0; simp only [v, ↓reduceIte, hi01]; ring
        · by_cases hk1 : k = i₁
          · subst hk1; simp only [v, hi01.symm, ↓reduceIte]; ring
          · simp [v, hk0, hk1]
      simp only [dotProduct, hsq, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hle := Matrix.minEigenvalue_le_dotProduct (gramian x 0) hv_unit
    rw [dotProduct_gramian_zero_mulVec, hv_unit, hv_sum] at hle; linarith
  · obtain ⟨v, hv_unit, hv_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (gramian x 0)
    rw [← hv_eq, dotProduct_gramian_zero_mulVec, hv_unit]
    linarith [sq_nonneg (∑ j, v j)]

/-- The eigenspace of `(gramian x 0).mulVecLin` for eigenvalue `1 / 2` consists precisely of the
zero-sum vectors `∑ i, η i = 0`. -/
theorem mem_eigenspace_gramian_zero_iff (x : Fin (n + 1) ≃ X) {η : Fin n → ℝ} :
    η ∈ Module.End.eigenspace (gramian x 0).mulVecLin (1 / 2) ↔ ∑ i, η i = 0 := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  constructor
  · intro h; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    have hi := congrFun h ⟨0, hn⟩
    rw [mulVec_gramian_zero_apply, Pi.smul_apply, smul_eq_mul] at hi; linarith
  · intro hsum; ext i
    rw [mulVec_gramian_zero_apply, hsum, Pi.smul_apply, smul_eq_mul]; ring

/-- For `1 ≤ n`, the `1 / 2`-eigenspace of `(gramian x 0).mulVecLin` has dimension `n - 1`. -/
theorem finrank_eigenspace_gramian_zero (x : Fin (n + 1) ≃ X) (hn : 1 ≤ n) :
    Module.finrank ℝ (Module.End.eigenspace (gramian x 0).mulVecLin (1 / 2)) = n - 1 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
  have hker : Module.End.eigenspace (gramian x 0).mulVecLin (1 / 2) = LinearMap.ker L := by
    ext η; rw [mem_eigenspace_gramian_zero_iff, LinearMap.mem_ker]; simp [L]
  have hrange : LinearMap.range L = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ ⟨Pi.single ⟨0, hn⟩ r, by simp [L, Pi.single_apply]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  rw [hker]; omega

end GramianZero

/-! ### 3. Weight Vectors, Allowable Sets, and Generalized Gap Function -/

section WeightVectors

/-- The set $W_n \subseteq \mathbb{R}^{n+1} \times \mathbb{R}^{n+1}$ of *weight vectors*: pairs
`(s, t)` of entrywise nonnegative vectors on `Fin (n + 1)` with equal coordinate sums and
disjoint supports (`∑ i, s i * t i = 0`). -/
def weightVectors (n : ℕ) : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
  {w | (∀ i, 0 ≤ w.1 i) ∧ (∀ i, 0 ≤ w.2 i) ∧ ∑ i, w.1 i = ∑ i, w.2 i ∧
    ∑ i, w.1 i * w.2 i = 0}

/-- Explicit unfolding of `weightVectors`. -/
theorem weightVectors_def (n : ℕ) :
    weightVectors n = {w | (∀ i, 0 ≤ w.1 i) ∧ (∀ i, 0 ≤ w.2 i) ∧
      ∑ i, w.1 i = ∑ i, w.2 i ∧ ∑ i, w.1 i * w.2 i = 0} := by rfl

@[simp, grind =]
theorem mem_weightVectors {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} :
    w ∈ weightVectors n ↔ (∀ i, 0 ≤ w.1 i) ∧ (∀ i, 0 ≤ w.2 i) ∧
      ∑ i, w.1 i = ∑ i, w.2 i ∧ ∑ i, w.1 i * w.2 i = 0 := by rfl

/-- Coordinatewise orthogonality `w.1 i * w.2 i = 0` of any weight vector `w ∈ weightVectors n`. -/
theorem mul_eq_zero_of_mem_weightVectors {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hw : w ∈ weightVectors n) (i : Fin (n + 1)) : w.1 i * w.2 i = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw.1 j) (hw.2.1 j)).mp
    hw.2.2.2 i (Finset.mem_univ i)

/-- If a weight vector `w ∈ weightVectors n` has `w.1 i = w.2 i` at index `i`, then both
coordinates vanish at `i`. -/
theorem eq_zero_of_mem_weightVectors_of_eq {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hw : w ∈ weightVectors n) {i : Fin (n + 1)} (h : w.1 i = w.2 i) :
    w.1 i = 0 ∧ w.2 i = 0 := by
  have hmul := mul_eq_zero_of_mem_weightVectors hw i
  rw [h, mul_self_eq_zero] at hmul; exact ⟨h.trans hmul, hmul⟩

/-- Disjoint support implies `(w.1 i - w.2 i) ^ 2 = w.1 i ^ 2 + w.2 i ^ 2` for every weight
vector `w ∈ weightVectors n`. -/
theorem sub_sq_of_mem_weightVectors {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hw : w ∈ weightVectors n) (i : Fin (n + 1)) :
    (w.1 i - w.2 i) ^ 2 = w.1 i ^ 2 + w.2 i ^ 2 := by
  linear_combination -2 * mul_eq_zero_of_mem_weightVectors hw i

/-- For any weight vector `w ∈ weightVectors n`, the difference `w.1 - w.2` has zero coordinate
sum. -/
theorem sum_sub_eq_zero_of_mem_weightVectors {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hw : w ∈ weightVectors n) : ∑ i, (w.1 i - w.2 i) = 0 := by
  rw [Finset.sum_sub_distrib, hw.2.2.1, sub_self]

/-- The zero pair belongs to `weightVectors n`. -/
theorem zero_mem_weightVectors (n : ℕ) :
    (0 : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ∈ weightVectors n := by simp

/-- `weightVectors n` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_weightVectors {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hw : w ∈ weightVectors n) {r : ℝ} (hr : 0 ≤ r) : r • w ∈ weightVectors n := by
  rw [mem_weightVectors] at hw ⊢
  refine ⟨fun i ↦ mul_nonneg hr (hw.1 i), fun i ↦ mul_nonneg hr (hw.2.1 i), ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hw.2.2.1]
  · have hmul : (∑ i, r * w.1 i * (r * w.2 i)) = r ^ 2 * ∑ i, w.1 i * w.2 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hmul, hw.2.2.2, mul_zero]

/-- `weightVectors n` is a closed subset of `(Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)`. -/
theorem isClosed_weightVectors (n : ℕ) : IsClosed (weightVectors n) := by
  have h1 : IsClosed {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | ∀ i, 0 ≤ w.1 i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | ∀ i, 0 ≤ w.2 i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | ∑ i, w.1 i = ∑ i, w.2 i} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h4 : IsClosed {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | ∑ i, w.1 i * w.2 i = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- A subset $S \subseteq W_n$ is an *allowable set* if it is nonempty, contained in
`weightVectors n`, does not contain `0`, meets every open ray through a nonzero weight vector,
and is compact. -/
def IsAllowableSet (n : ℕ) (S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) : Prop :=
  S.Nonempty ∧ S ⊆ weightVectors n ∧ 0 ∉ S ∧
    (∀ w ∈ weightVectors n, w ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • w ∈ S) ∧ IsCompact S

/-- Explicit unfolding of `IsAllowableSet`. -/
theorem isAllowableSet_def (n : ℕ) (S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) :
    IsAllowableSet n S ↔ S.Nonempty ∧ S ⊆ weightVectors n ∧ 0 ∉ S ∧
      (∀ w ∈ weightVectors n, w ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • w ∈ S) ∧ IsCompact S := by rfl

/-- Every allowable set is nonempty. -/
theorem IsAllowableSet.nonempty {n : ℕ} {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) : S.Nonempty := by exact hS.1

/-- Every allowable set is contained in `weightVectors n`. -/
theorem IsAllowableSet.subset_weightVectors {n : ℕ}
    {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))} (hS : IsAllowableSet n S) :
    S ⊆ weightVectors n := by exact hS.2.1

/-- No allowable set contains `0`. -/
theorem IsAllowableSet.zero_notMem {n : ℕ} {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) : (0 : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ∉ S := by
  exact hS.2.2.1

/-- Every nonzero weight vector has a strictly positive scalar multiple in an allowable set `S`. -/
theorem IsAllowableSet.exists_pos_smul_mem {n : ℕ}
    {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))} (hS : IsAllowableSet n S)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n) (hne : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r • w ∈ S := by exact hS.2.2.2.1 w hw hne

/-- Every allowable set is compact. -/
theorem IsAllowableSet.isCompact {n : ℕ} {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) : IsCompact S := by exact hS.2.2.2.2

end WeightVectors

section GapFunction

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- The weight-vector quadratic functional
$\gamma(p) = 2 \sum_{i,j=0}^n s_i t_j d_X(x_i, x_j)^p -
\sum_{i,j=0}^n (s_i s_j + t_i t_j) d_X(x_i, x_j)^p$. -/
noncomputable def gamma (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (p : ℝ) : ℝ :=
  2 * ∑ i, ∑ j, w.1 i * w.2 j * distPow p (x i) (x j) -
    ∑ i, ∑ j, (w.1 i * w.1 j + w.2 i * w.2 j) * distPow p (x i) (x j)

/-- Explicit unfolding of `gamma`. -/
theorem gamma_def (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (p : ℝ) :
    gamma x w p = 2 * ∑ i, ∑ j, w.1 i * w.2 j * distPow p (x i) (x j) -
      ∑ i, ∑ j, (w.1 i * w.1 j + w.2 i * w.2 j) * distPow p (x i) (x j) := by rfl

/-- Algebraic identity rewriting `gamma x w p` as the negative distance-power quadratic
form in `w.1 - w.2`. -/
theorem gamma_eq_neg_sum_sub (x : Fin (n + 1) ≃ X)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (p : ℝ) :
    gamma x w p = -∑ i, ∑ j, distPow p (x i) (x j) * (w.1 i - w.2 i) * (w.1 j - w.2 j) := by
  have hsymm : (∑ i, ∑ j, w.2 i * w.1 j * distPow p (x i) (x j)) =
      ∑ i, ∑ j, w.1 i * w.2 j * distPow p (x i) (x j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [distPow_comm p (x j) (x i)]; ring
  rw [gamma_def, two_mul]; nth_rw 2 [← hsymm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic homogeneity of `gamma` under scalar multiplication of weight pairs. -/
theorem gamma_smul (x : Fin (n + 1) ≃ X) (r : ℝ)
    (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (p : ℝ) :
    gamma x (r • w) p = r ^ 2 * gamma x w p := by
  rw [gamma_eq_neg_sum_sub, gamma_eq_neg_sum_sub, mul_neg, Finset.mul_sum]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuity of `w ↦ gamma x w p` on `(Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)`. -/
@[fun_prop]
theorem continuous_gamma (x : Fin (n + 1) ≃ X) (p : ℝ) :
    Continuous fun w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ gamma x w p := by
  simp only [gamma_def]; fun_prop

/-- On any allowable set `S`, the image `(fun w ↦ gamma x w p) '' S` is bounded below. -/
theorem IsAllowableSet.bddBelow_image_gamma {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) (x : Fin (n + 1) ≃ X) (p : ℝ) :
    BddBelow ((fun w ↦ gamma x w p) '' S) :=
  (hS.isCompact.image (continuous_gamma x p)).bddBelow

/-- On any allowable set `S`, `gamma x · p` attains its minimum value at some `w ∈ S`. -/
theorem IsAllowableSet.exists_isLeast_gamma {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) (x : Fin (n + 1) ≃ X) (p : ℝ) :
    ∃ w ∈ S, IsLeast ((fun w' ↦ gamma x w' p) '' S) (gamma x w p) := by
  obtain ⟨_, ⟨w, hwS, rfl⟩, hleast⟩ :=
    (hS.isCompact.image (continuous_gamma x p)).exists_isLeast (hS.nonempty.image _)
  exact ⟨w, hwS, ⟨⟨w, hwS, rfl⟩, hleast⟩⟩

/-- The generalized *$p$-negative type gap function* $\Gamma_S(p) = \frac{1}{2} \inf_{w \in S}
\gamma(p)$ associated with a labelled finite metric space `x : Fin (n + 1) ≃ X` and a subset `S`
of weight pairs. -/
noncomputable def gapFun (x : Fin (n + 1) ≃ X)
    (S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sInf ((fun w ↦ gamma x w p) '' S)

/-- Explicit unfolding of `gapFun`. -/
theorem gapFun_def (x : Fin (n + 1) ≃ X)
    (S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))) (p : ℝ) :
    gapFun x S p = (1 / 2 : ℝ) * sInf ((fun w ↦ gamma x w p) '' S) := by rfl

/-- On an allowable set `S`, `gapFun x S p` is attained at some weight vector `w ∈ S`. -/
theorem IsAllowableSet.exists_mem_gapFun_eq {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) (x : Fin (n + 1) ≃ X) (p : ℝ) :
    ∃ w ∈ S, gapFun x S p = (1 / 2 : ℝ) * gamma x w p := by
  obtain ⟨w, hwS, hleast⟩ := hS.exists_isLeast_gamma x p
  exact ⟨w, hwS, by rw [gapFun_def, hleast.csInf_eq]⟩

/-- For an allowable set `S` and any `w ∈ S`, `gapFun x S p ≤ (1 / 2) * gamma x w p`. -/
theorem IsAllowableSet.gapFun_le_of_mem {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) (x : Fin (n + 1) ≃ X) (p : ℝ)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ S) :
    gapFun x S p ≤ (1 / 2 : ℝ) * gamma x w p := by
  rw [gapFun_def]
  exact mul_le_mul_of_nonneg_left (csInf_le (hS.bddBelow_image_gamma x p) ⟨w, hw, rfl⟩)
    (by norm_num)

/-- Lower-bound characterization of `gapFun x S p` on an allowable set `S`. -/
theorem IsAllowableSet.le_gapFun_iff {S : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))}
    (hS : IsAllowableSet n S) (x : Fin (n + 1) ≃ X) (p c : ℝ) :
    c ≤ gapFun x S p ↔ ∀ w ∈ S, 2 * c ≤ gamma x w p := by
  refine ⟨fun hc w hw ↦ by linarith [hS.gapFun_le_of_mem x p hw], fun hall ↦ ?_⟩
  obtain ⟨w, hwS, heq⟩ := hS.exists_mem_gapFun_eq x p
  linarith [hall w hwS]

end GapFunction

/-! ### 4. Positive/Negative Decomposition, Gramian Allowable Set, and Minimum-Eigenvalue Formula -/

section GramianAllowableSet

/-- Positive- and negative-part weight decomposition `(ξ⁺, ξ⁻)` of `ξ : Fin (n + 1) → ℝ`. -/
def posNegWeight {n : ℕ} (ξ : Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (fun i ↦ max (ξ i) 0, fun i ↦ max (-ξ i) 0)

/-- Explicit unfolding of `posNegWeight`. -/
theorem posNegWeight_def {n : ℕ} (ξ : Fin (n + 1) → ℝ) :
    posNegWeight ξ = (fun i ↦ max (ξ i) 0, fun i ↦ max (-ξ i) 0) := by rfl

@[simp, grind =]
theorem posNegWeight_fst_apply {n : ℕ} (ξ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (posNegWeight ξ).1 i = max (ξ i) 0 := by rfl

@[simp, grind =]
theorem posNegWeight_snd_apply {n : ℕ} (ξ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (posNegWeight ξ).2 i = max (-ξ i) 0 := by rfl

/-- Pointwise reconstruction `(posNegWeight ξ).1 i - (posNegWeight ξ).2 i = ξ i`. -/
theorem posNegWeight_sub {n : ℕ} (ξ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (posNegWeight ξ).1 i - (posNegWeight ξ).2 i = ξ i := by
  simp only [posNegWeight_fst_apply, posNegWeight_snd_apply]
  rcases le_or_gt 0 (ξ i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]

/-- Nonnegative scalar homogeneity of `posNegWeight`. -/
theorem posNegWeight_smul_of_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (ξ : Fin (n + 1) → ℝ) :
    posNegWeight (r • ξ) = r • posNegWeight ξ := by
  ext i <;> simp only [posNegWeight_fst_apply, posNegWeight_snd_apply, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  · rw [mul_max_of_nonneg _ _ hr, mul_zero]
  · rw [← mul_neg, mul_max_of_nonneg _ _ hr, mul_zero]

/-- Whenever `∑ i, ξ i = 0`, `posNegWeight ξ` belongs to `weightVectors n`. -/
theorem posNegWeight_mem_weightVectors {n : ℕ} {ξ : Fin (n + 1) → ℝ} (hξ : ∑ i, ξ i = 0) :
    posNegWeight ξ ∈ weightVectors n := by
  rw [mem_weightVectors]
  refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, ?_, Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · have hsub : ∑ i, ((posNegWeight ξ).1 i - (posNegWeight ξ).2 i) = 0 := by
      simp_rw [posNegWeight_sub, hξ]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hsub
  · simp only [posNegWeight_fst_apply, posNegWeight_snd_apply]
    rcases le_or_gt 0 (ξ i) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · rw [max_eq_right h.le, zero_mul]

/-- The Gramian allowable set
$S = \{(s, t) \in W_n : \sum_{i=1}^n s_i^2 + \sum_{i=1}^n t_i^2 = 1\}$. -/
def gramianAllowableSet (n : ℕ) : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
  {w ∈ weightVectors n | (∑ i : Fin n, w.1 i.succ ^ 2) + (∑ i : Fin n, w.2 i.succ ^ 2) = 1}

/-- Explicit unfolding of `gramianAllowableSet`. -/
theorem gramianAllowableSet_def (n : ℕ) :
    gramianAllowableSet n = {w ∈ weightVectors n |
      (∑ i : Fin n, w.1 i.succ ^ 2) + (∑ i : Fin n, w.2 i.succ ^ 2) = 1} := by rfl

@[simp, grind =]
theorem mem_gramianAllowableSet {n : ℕ} {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} :
    w ∈ gramianAllowableSet n ↔ w ∈ weightVectors n ∧
      (∑ i : Fin n, w.1 i.succ ^ 2) + (∑ i : Fin n, w.2 i.succ ^ 2) = 1 := by rfl

private lemma coord_succ_le_one_of_sum_sq_le_one {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hsq : ∑ i : Fin n, v i.succ ^ 2 ≤ 1) (i : Fin n) : v i.succ ≤ 1 := by
  nlinarith [(Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k.succ))
    (Finset.mem_univ i)).trans hsq]

private lemma sum_succ_le_card_of_sum_sq_le_one {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hsq : ∑ i : Fin n, v i.succ ^ 2 ≤ 1) : ∑ i : Fin n, v i.succ ≤ n := by
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    coord_succ_le_one_of_sum_sq_le_one hsq i

private lemma isCompact_gramianAllowableSet (n : ℕ) : IsCompact (gramianAllowableSet n) := by
  have hclosed : IsClosed (gramianAllowableSet n) :=
    (isClosed_weightVectors n).inter (isClosed_eq (by fun_prop) continuous_const)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,
    isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) + 1, fun w hw ↦ ?_⟩⟩
  have hB : 0 ≤ (n : ℝ) + 1 := by positivity
  rcases mem_gramianAllowableSet.mp hw with ⟨hwW, hsq⟩
  have hnn1 : 0 ≤ ∑ i : Fin n, w.1 i.succ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin n, w.2 i.succ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq1 : ∑ i : Fin n, w.1 i.succ ^ 2 ≤ 1 := by linarith
  have hsq2 : ∑ i : Fin n, w.2 i.succ ^ 2 ≤ 1 := by linarith
  have hzero_bound : w.1 0 ≤ (n : ℝ) + 1 ∧ w.2 0 ≤ (n : ℝ) + 1 := by
    have hsum_eq := hwW.2.2.1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum_eq
    have hsum_nn1 : 0 ≤ ∑ i : Fin n, w.1 i.succ := Finset.sum_nonneg fun i _ ↦ hwW.1 i.succ
    have hsum_nn2 : 0 ≤ ∑ i : Fin n, w.2 i.succ := Finset.sum_nonneg fun i _ ↦ hwW.2.1 i.succ
    rcases mul_eq_zero.mp (mul_eq_zero_of_mem_weightVectors hwW 0) with h10 | h20
    · exact ⟨by linarith, by linarith [sum_succ_le_card_of_sum_sq_le_one hsq1]⟩
    · exact ⟨by linarith [sum_succ_le_card_of_sum_sq_le_one hsq2], by linarith⟩
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hB, pi_norm_le_iff_of_nonneg hB]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Real.norm_of_nonneg (hwW.1 j)]
    exact Fin.cases hzero_bound.1 (fun i ↦ by
      linarith [coord_succ_le_one_of_sum_sq_le_one hsq1 i, Nat.cast_nonneg (α := ℝ) n]) j
  · rw [Real.norm_of_nonneg (hwW.2.1 j)]
    exact Fin.cases hzero_bound.2 (fun i ↦ by
      linarith [coord_succ_le_one_of_sum_sq_le_one hsq2 i, Nat.cast_nonneg (α := ℝ) n]) j

/-- For `n ≥ 1` (`[NeZero n]`), `gramianAllowableSet n` is an allowable set. -/
theorem isAllowableSet_gramianAllowableSet {n : ℕ} [NeZero n] :
    IsAllowableSet n (gramianAllowableSet n) := by
  refine ⟨?_, fun _ hw ↦ hw.1, fun h0 ↦ ?_, fun w hw hne ↦ ?_, isCompact_gramianAllowableSet n⟩
  · let ξ : Fin (n + 1) → ℝ := Fin.cons (-1) (Pi.single (0 : Fin n) (1 : ℝ))
    have hwW : posNegWeight ξ ∈ weightVectors n :=
      posNegWeight_mem_weightVectors (by simp [ξ, Fin.sum_univ_succ])
    refine ⟨posNegWeight ξ, mem_gramianAllowableSet.mpr ⟨hwW, ?_⟩⟩
    rw [← Finset.sum_add_distrib]
    simp_rw [← sub_sq_of_mem_weightVectors hwW, posNegWeight_sub]
    simp [ξ, Pi.single_apply]
  · have h := (mem_gramianAllowableSet.mp h0).2; norm_num at h
  · let S₂ : ℝ := (∑ i : Fin n, w.1 i.succ ^ 2) + ∑ i : Fin n, w.2 i.succ ^ 2
    have hnn1 : 0 ≤ ∑ i : Fin n, w.1 i.succ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin n, w.2 i.succ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS₂_pos : 0 < S₂ := lt_of_le_of_ne (add_nonneg hnn1 hnn2) fun h0 ↦ hne <| by
      have h10 : ∑ i : Fin n, w.1 i.succ ^ 2 = 0 := by dsimp [S₂] at h0; linarith
      have h20 : ∑ i : Fin n, w.2 i.succ ^ 2 = 0 := by dsimp [S₂] at h0; linarith
      have hw1 (i : Fin n) : w.1 i.succ = 0 := sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w.1 k.succ)).mp h10 i
          (Finset.mem_univ i)
      have hw2 (i : Fin n) : w.2 i.succ = 0 := sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w.2 k.succ)).mp h20 i
          (Finset.mem_univ i)
      have hsum := hw.2.2.1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      simp only [hw1, hw2, Finset.sum_const_zero, add_zero] at hsum
      obtain ⟨hw10, hw20⟩ := eq_zero_of_mem_weightVectors_of_eq hw hsum
      ext j <;> [exact Fin.cases hw10 hw1 j; exact Fin.cases hw20 hw2 j]
    let r : ℝ := (Real.sqrt S₂)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hS₂_pos)
    refine ⟨r, hr_pos, mem_gramianAllowableSet.mpr ⟨smul_mem_weightVectors hw hr_pos.le, ?_⟩⟩
    have hscale : ((∑ i : Fin n, ((r • w).1 i.succ) ^ 2) + ∑ i : Fin n, ((r • w).2 i.succ) ^ 2) =
        r ^ 2 * S₂ := by
      simp only [S₂, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum, mul_add]
    rw [hscale]; dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hS₂_pos.le, inv_mul_cancel₀ hS₂_pos.ne']

/-- Scaling `posNegWeight ξ` by `(Real.sqrt (∑ i, ξ i.succ ^ 2))⁻¹` yields an element of
`gramianAllowableSet n` whenever `∑ i, ξ i = 0` and `∑ i, ξ i.succ ^ 2 ≠ 0`. -/
theorem smul_posNegWeight_mem_gramianAllowableSet {n : ℕ} {ξ : Fin (n + 1) → ℝ}
    (hξ : ∑ i, ξ i = 0) (hne : (∑ i : Fin n, ξ i.succ ^ 2) ≠ 0) :
    (Real.sqrt (∑ i : Fin n, ξ i.succ ^ 2))⁻¹ • posNegWeight ξ ∈ gramianAllowableSet n := by
  set S₂ : ℝ := ∑ i : Fin n, ξ i.succ ^ 2
  have hS₂_pos : 0 < S₂ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ξ i.succ)) hne.symm
  let r : ℝ := (Real.sqrt S₂)⁻¹
  have hrW : r • posNegWeight ξ ∈ weightVectors n :=
    smul_mem_weightVectors (posNegWeight_mem_weightVectors hξ)
      (inv_nonneg.mpr (Real.sqrt_nonneg S₂))
  refine mem_gramianAllowableSet.mpr ⟨hrW, ?_⟩
  have hsub (i : Fin n) :
      ((r • posNegWeight ξ).1 i.succ - (r • posNegWeight ξ).2 i.succ) ^ 2 =
        r ^ 2 * ξ i.succ ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      posNegWeight_sub, mul_pow]
  rw [← Finset.sum_add_distrib, show (∑ i : Fin n, (((r • posNegWeight ξ).1 i.succ) ^ 2 +
        ((r • posNegWeight ξ).2 i.succ) ^ 2)) = ∑ i : Fin n, r ^ 2 * ξ i.succ ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ (sub_sq_of_mem_weightVectors hrW i.succ).symm.trans (hsub i),
    ← Finset.mul_sum]
  dsimp only [r, S₂]; rw [inv_pow, Real.sq_sqrt hS₂_pos.le, inv_mul_cancel₀ hS₂_pos.ne']

/-- Applying `posNegWeight` after scaling `ξ` by `(Real.sqrt (∑ i, ξ i.succ ^ 2))⁻¹` yields an
element of `gramianAllowableSet n` whenever `∑ i, ξ i = 0` and `∑ i, ξ i.succ ^ 2 ≠ 0`. -/
theorem posNegWeight_smul_mem_gramianAllowableSet {n : ℕ} {ξ : Fin (n + 1) → ℝ}
    (hξ : ∑ i, ξ i = 0) (hne : (∑ i : Fin n, ξ i.succ ^ 2) ≠ 0) :
    posNegWeight ((Real.sqrt (∑ i : Fin n, ξ i.succ ^ 2))⁻¹ • ξ) ∈ gramianAllowableSet n := by
  rw [posNegWeight_smul_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact smul_posNegWeight_mem_gramianAllowableSet hξ hne

section MetricFormulas

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- Evaluating `gamma` at `posNegWeight ξ` recovers the negative distance-power quadratic
form in `ξ`. -/
theorem gamma_posNegWeight (x : Fin (n + 1) ≃ X) (ξ : Fin (n + 1) → ℝ) (p : ℝ) :
    gamma x (posNegWeight ξ) p = -∑ i, ∑ j, distPow p (x i) (x j) * ξ i * ξ j := by
  simp only [gamma_eq_neg_sum_sub, posNegWeight_sub]

/-- Evaluating `gamma` on `posNegWeight (Fin.cons (-∑ k, η k) η)` recovers twice the
Gramian quadratic form `2 * (η ⬝ᵥ (gramian x p *ᵥ η))`. -/
theorem gamma_posNegWeight_cons (x : Fin (n + 1) ≃ X) (η : Fin n → ℝ) (p : ℝ) :
    gamma x (posNegWeight (Fin.cons (-∑ k, η k) η : Fin (n + 1) → ℝ)) p =
      2 * (η ⬝ᵥ (gramian x p *ᵥ η)) := by
  rw [dotProduct_gramian_mulVec, gamma_posNegWeight]; ring

private lemma dotProduct_sub_succ_gramian (x : Fin (n + 1) ≃ X) (p : ℝ)
    {w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : w ∈ weightVectors n) :
    (fun i : Fin n ↦ w.1 i.succ - w.2 i.succ) ⬝ᵥ
        (gramian x p *ᵥ fun i : Fin n ↦ w.1 i.succ - w.2 i.succ) =
      (1 / 2 : ℝ) * gamma x w p := by
  let ξ : Fin (n + 1) → ℝ := fun j ↦ w.1 j - w.2 j
  have hcons : (Fin.cons (-∑ k : Fin n, (w.1 k.succ - w.2 k.succ))
      (fun k : Fin n ↦ w.1 k.succ - w.2 k.succ) : Fin (n + 1) → ℝ) = ξ :=
    cons_neg_sum_tail_eq_of_sum_eq_zero (sum_sub_eq_zero_of_mem_weightVectors hw)
  rw [dotProduct_gramian_mulVec, hcons, gamma_eq_neg_sum_sub]; dsimp only [ξ]; ring

/-- **Minimum-eigenvalue gap formula**: for any finite metric space on `n + 1` points (`[NeZero n]`)
and any `p : ℝ`, the generalized $p$-negative type gap function on `gramianAllowableSet n` equals
the minimum eigenvalue of `gramian x p`. -/
theorem gapFun_gramianAllowableSet_eq_minEigenvalue [NeZero n] (x : Fin (n + 1) ≃ X) (p : ℝ) :
    gapFun x (gramianAllowableSet n) p = (gramian x p).minEigenvalue := by
  have hS := isAllowableSet_gramianAllowableSet (n := n)
  apply le_antisymm
  · obtain ⟨η, hη_unit, hη_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (gramian x p)
    let ξ : Fin (n + 1) → ℝ := Fin.cons (-∑ k, η k) η
    have hwW : posNegWeight ξ ∈ weightVectors n :=
      posNegWeight_mem_weightVectors (sum_cons_neg_sum_eq_zero η)
    have hwS : posNegWeight ξ ∈ gramianAllowableSet n := by
      refine mem_gramianAllowableSet.mpr ⟨hwW, ?_⟩
      rw [← Finset.sum_add_distrib]
      simp_rw [← sub_sq_of_mem_weightVectors hwW, posNegWeight_sub]
      simpa only [ξ, Fin.cons_succ, sq, dotProduct] using hη_unit
    have hle := hS.gapFun_le_of_mem x p hwS
    rw [gamma_posNegWeight_cons] at hle; linarith
  · rw [hS.le_gapFun_iff]; intro w hw
    rcases mem_gramianAllowableSet.mp hw with ⟨hwW, hsq⟩
    let η : Fin n → ℝ := fun i ↦ w.1 i.succ - w.2 i.succ
    have hη_unit : η ⬝ᵥ η = 1 := by
      change ∑ i : Fin n, (w.1 i.succ - w.2 i.succ) * (w.1 i.succ - w.2 i.succ) = 1
      simp_rw [← sq, sub_sq_of_mem_weightVectors hwW]; rwa [Finset.sum_add_distrib]
    have hmin := Matrix.minEigenvalue_le_dotProduct (gramian x p) hη_unit
    rw [dotProduct_sub_succ_gramian x p hwW] at hmin; linarith

end MetricFormulas

end GramianAllowableSet

end Papers.arxiv_2504_14840
