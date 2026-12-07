module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2504_13093.LatticeDomains

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodular Partial-Sum Transformation and $\delta$-Dilated Integrands

Formalization under standard Lean axioms of Section 3.1 of Youssef Lazar's preprint
`arXiv:2504.13093v2` (*"A lattice point counting approach for the study of the number of
self-avoiding walks on $\mathbb{Z}^{d}$"*), generalized across arbitrary dimension $d$ and
walk length $n$.

## Main declarations

- `coordVertexAt`, `sigmaSlice`, `sigmaVec`, `partialSumFun`, `invPartialSumFun`,
  `partialSumIntEquiv`, `partialSumLinearEquiv`, `partialSumEuclideanEquiv`, `partialSumMatrix`,
  `partialSumMatrix_det`, `volume_preserving_partialSum`: block-diagonal unimodular partial-sum
  transformation $x \leftrightarrow \sigma$ with $\det = 1$ and Lebesgue volume preservation.
- `sigmaBoxPred`, `sawCount_eq_tsum_sigma`, `sawCount_eq_tsum_sigma_unconstrained`: self-avoiding
  walk counting formulas in cumulative $\sigma$-coordinates (`\ref{cnsigma}`).
- `OrderedPair`, `card_orderedPair`, `annulusSet`, `psiFactor`, `psiProd`,
  `sawCount_eq_tsum_psiProd`, `latticeMargin`, `locallyConstant_at_lattice_psiProd`,
  `volume_psiProd_two_le`, `volume_psiProd_two_zero_le`, `volume_psiProd_two_zero_le_four_mul`:
  radial annulus sets, $\delta$-dilated factor functions $\psi_{jk}^{(\delta)}$, total product
  $\Psi_n^{(\delta)}$, lattice-sum invariance and local constancy for
  $0 < \delta < \sqrt{n^2 + 1} - n$, and two-dimensional volume upper bounds.

## Source correspondence

- **Section 3.1 (Unimodular transformation and Lemma `\ref{cnsigma}`)**: `partialSumFun`,
  `invPartialSumFun`, `partialSumIntEquiv`, `partialSumEuclideanEquiv`, `partialSumMatrix`,
  `partialSumMatrix_det`, `volume_preserving_partialSum`, `sawCount_eq_tsum_sigma`,
  `sawCount_eq_tsum_sigma_unconstrained`.
- **Section 3.1 (Annulus factors $\psi_{jk}$ and product $\prod_{j < k} \psi_{jk}$)**:
  `OrderedPair`, `annulusSet`, `psiFactor`, `psiProd`, `sawCount_eq_tsum_psiProd`,
  `latticeMargin`, `locallyConstant_at_lattice_psiProd`, `volume_psiProd_two_le`,
  `volume_psiProd_two_zero_le`, `volume_psiProd_two_zero_le_four_mul`.

## Formalization Notes

- In Section 3.1 of `arXiv:2504.13093v2` (Lemma `\ref{cnsigma}`), the summation range writes
  $|\sigma_{i \bmod n}| \le i$ (which degenerates at $i = n$ where $n \bmod n = 0$); the intended
  coordinate bound is $|\sigma_{a, l}| \le l + 1$ for $0 \le l < n$ (`sigmaBoxPred`),
  formalized in `sawCount_eq_tsum_sigma` and `sawCount_eq_tsum_sigma_unconstrained`.
- In Section 3.1 of `arXiv:2504.13093v2` (Eq. (`\ref{psi}`)), omitting $l = j$ from the box
  product $\prod_{l \ne j, k} \chi_{[-l, l]^2}(\sigma_l, \sigma_{l+n})$ leaves $(\sigma_1,
  \sigma_2) \in \mathbb{R}^2$ unconstrained in $\psi_{12}$ when $n = 2$, making $\psi_{12}$
  non-integrable on $\mathbb{R}^4$. Retaining all $l \ne k$ (matching Section 3.2 and Proposition
  `\ref{fourierprop}` of the source) yields `psiFactor`, which is compactly supported and belongs
  to $L^1 \cap L^2$.
-/

@[expose] public section

namespace Papers.arxiv_2504_13093

open scoped Matrix

/-! ### Part 1: Block-Diagonal Unimodular Partial Sum Transformation -/

/-- Cumulative vertex coordinate `σ_k(a)` encoded by `σ : Fin d × Fin n → R`, with `σ_0(a) = 0`
and `σ_{m+1}(a) = σ (a, m)`. -/
def coordVertexAt {d n : ℕ} {R : Type*} [Zero R]
    (σ : Fin d × Fin n → R) (k : Fin (n + 1)) (a : Fin d) : R :=
  if hk : (k : ℕ) = 0 then 0 else σ (a, ⟨k - 1, by omega⟩)

/-- At step `0`, `coordVertexAt σ 0 a = 0`. -/
@[simp, grind =]
theorem coordVertexAt_zero {d n : ℕ} {R : Type*} [Zero R]
    (σ : Fin d × Fin n → R) (a : Fin d) :
    coordVertexAt σ 0 a = 0 := by
  simp [coordVertexAt]

/-- At successor step `m.succ`, `coordVertexAt σ m.succ a = σ (a, m)`. -/
@[simp, grind =]
theorem coordVertexAt_succ {d n : ℕ} {R : Type*} [Zero R]
    (σ : Fin d × Fin n → R) (m : Fin n) (a : Fin d) :
    coordVertexAt σ m.succ a = σ (a, m) := by
  simp [coordVertexAt]

/-- Coordinate slice of `σ : EuclideanLatticeConfig d n` at step index `l : Fin n` in
`EuclideanSpace ℝ (Fin d)`. -/
def sigmaSlice {d n : ℕ} (σ : EuclideanLatticeConfig d n) (l : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ σ (a, l))

/-- Coordinate evaluation of `sigmaSlice σ l` at `a : Fin d`. -/
@[simp, grind =]
theorem sigmaSlice_apply {d n : ℕ} (σ : EuclideanLatticeConfig d n) (l : Fin n) (a : Fin d) :
    sigmaSlice σ l a = σ (a, l) :=
  rfl

/-- Squared Euclidean norm of `sigmaSlice σ l` as the sum of squared coordinates. -/
theorem norm_sq_sigmaSlice {d n : ℕ} (σ : EuclideanLatticeConfig d n) (l : Fin n) :
    ‖sigmaSlice σ l‖ ^ 2 = ∑ a : Fin d, σ (a, l) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

/-- Cumulative vertex vector `σ_k ∈ EuclideanSpace ℝ (Fin d)` for `k : Fin (n + 1)`. -/
def sigmaVec {d n : ℕ} (σ : EuclideanLatticeConfig d n) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ coordVertexAt (WithLp.ofLp σ) k a)

/-- At step `0`, `sigmaVec σ 0 = 0`. -/
@[simp, grind =]
theorem sigmaVec_zero {d n : ℕ} (σ : EuclideanLatticeConfig d n) :
    sigmaVec σ 0 = 0 := by
  ext a; simp [sigmaVec]

/-- At successor step `m.succ`, `sigmaVec σ m.succ = sigmaSlice σ m`. -/
@[simp, grind =]
theorem sigmaVec_succ {d n : ℕ} (σ : EuclideanLatticeConfig d n) (m : Fin n) :
    sigmaVec σ m.succ = sigmaSlice σ m := by
  ext a; simp [sigmaVec, sigmaSlice]

/-- Squared Euclidean distance `‖sigmaVec σ k - sigmaVec σ j‖ ^ 2` expressed in coordinates. -/
theorem norm_sq_sigmaVec_sub {d n : ℕ} (σ : EuclideanLatticeConfig d n) (j k : Fin (n + 1)) :
    ‖sigmaVec σ k - sigmaVec σ j‖ ^ 2 =
      ∑ a : Fin d,
        (coordVertexAt (WithLp.ofLp σ) k a - coordVertexAt (WithLp.ofLp σ) j a) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [sigmaVec]

/-- Cumulative partial-sum map `x ↦ σ` on `Fin d × Fin n → R`, sending `(a, l)` to
`∑ i ≤ l, x (a, i)`. -/
def partialSumFun {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (x : Fin d × Fin n → R) (p : Fin d × Fin n) : R :=
  ∑ i : Fin n, if (i : ℕ) ≤ (p.2 : ℕ) then x (p.1, i) else 0

/-- Coordinate evaluation of `partialSumFun x` at `p : Fin d × Fin n`. -/
@[simp, grind =]
theorem partialSumFun_apply {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (x : Fin d × Fin n → R) (p : Fin d × Fin n) :
    partialSumFun x p = ∑ i : Fin n, if (i : ℕ) ≤ (p.2 : ℕ) then x (p.1, i) else 0 :=
  rfl

/-- Evaluating `coordVertexAt` on `partialSumFun x` recovers `walkVertexFromSteps x`. -/
theorem coordVertexAt_partialSumFun_eq_walkVertexFromSteps {d n : ℕ} {R : Type*}
    [AddCommMonoid R] (x : Fin d × Fin n → R) (k : Fin (n + 1)) (a : Fin d) :
    coordVertexAt (partialSumFun x) k a = walkVertexFromSteps x k a := by
  induction k using Fin.induction with
  | zero => simp
  | succ m ih =>
    rw [walkVertexFromSteps_succ, ← ih, coordVertexAt_succ, partialSumFun_apply]
    have hprev : coordVertexAt (partialSumFun x) m.castSucc a =
        ∑ i : Fin n, if (i : ℕ) < (m : ℕ) then x (a, i) else 0 := by
      dsimp only [coordVertexAt]
      split_ifs with hm <;> simp only [Fin.val_castSucc] at hm ⊢
      · exact (Finset.sum_eq_zero fun i _ ↦ by simp [hm]).symm
      · rw [partialSumFun_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only; split_ifs <;> first | rfl | omega
    rw [hprev]
    have hterm : ∀ i : Fin n,
        (if (i : ℕ) ≤ (m : ℕ) then x (a, i) else 0) =
          (if (i : ℕ) < (m : ℕ) then x (a, i) else 0) + (if i = m then x (a, i) else 0) := by
      intro i; by_cases him : i = m
      · subst him; simp
      · have hne : (i : ℕ) ≠ (m : ℕ) := fun h ↦ him (Fin.ext h); split_ifs <;> simp <;> omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

/-- Inverse backward-difference map `σ ↦ x` on `Fin d × Fin n → R`, sending `(a, m)` to
`σ_{m+1}(a) - σ_m(a)`. -/
def invPartialSumFun {d n : ℕ} {R : Type*} [AddCommGroup R]
    (σ : Fin d × Fin n → R) (p : Fin d × Fin n) : R :=
  coordVertexAt σ p.2.succ p.1 - coordVertexAt σ p.2.castSucc p.1

/-- Coordinate evaluation of `invPartialSumFun σ` at `p : Fin d × Fin n`. -/
@[simp, grind =]
theorem invPartialSumFun_apply {d n : ℕ} {R : Type*} [AddCommGroup R]
    (σ : Fin d × Fin n → R) (p : Fin d × Fin n) :
    invPartialSumFun σ p = coordVertexAt σ p.2.succ p.1 - coordVertexAt σ p.2.castSucc p.1 :=
  rfl

/-- Left inverse identity `partialSumFun (invPartialSumFun σ) = σ`. -/
theorem partialSumFun_invPartialSumFun {d n : ℕ} {R : Type*} [AddCommGroup R]
    (σ : Fin d × Fin n → R) :
    partialSumFun (invPartialSumFun σ) = σ := by
  ext ⟨a, m⟩
  have hwalk : ∀ k : Fin (n + 1),
      walkVertexFromSteps (invPartialSumFun σ) k a = coordVertexAt σ k a :=
    Fin.induction (by simp) fun r ih ↦ by
      rw [walkVertexFromSteps_succ, ih, invPartialSumFun_apply, add_sub_cancel]
  rw [← coordVertexAt_succ (partialSumFun (invPartialSumFun σ)) m a,
    coordVertexAt_partialSumFun_eq_walkVertexFromSteps, hwalk m.succ, coordVertexAt_succ]

/-- Right inverse identity `invPartialSumFun (partialSumFun x) = x`. -/
theorem invPartialSumFun_partialSumFun {d n : ℕ} {R : Type*} [AddCommGroup R]
    (x : Fin d × Fin n → R) :
    invPartialSumFun (partialSumFun x) = x := by
  ext ⟨a, m⟩
  rw [invPartialSumFun_apply, coordVertexAt_partialSumFun_eq_walkVertexFromSteps,
    coordVertexAt_partialSumFun_eq_walkVertexFromSteps, walkVertexFromSteps_succ,
    add_sub_cancel_left]

/-- Additive automorphism `x ↦ σ` on `IntegerLatticeConfig d n`. -/
def partialSumIntEquiv (d n : ℕ) : IntegerLatticeConfig d n ≃+ IntegerLatticeConfig d n where
  toFun := partialSumFun
  invFun := invPartialSumFun
  left_inv := invPartialSumFun_partialSumFun
  right_inv := partialSumFun_invPartialSumFun
  map_add' x y := by
    ext ⟨a, m⟩
    simp only [partialSumFun_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- Coordinate evaluation of `partialSumIntEquiv d n x`. -/
@[simp, grind =]
theorem partialSumIntEquiv_apply (d n : ℕ) (x : IntegerLatticeConfig d n) (p : Fin d × Fin n) :
    partialSumIntEquiv d n x p = partialSumFun x p :=
  rfl

/-- Coordinate evaluation of `(partialSumIntEquiv d n).symm σ`. -/
@[simp, grind =]
theorem partialSumIntEquiv_symm_apply (d n : ℕ) (σ : IntegerLatticeConfig d n)
    (p : Fin d × Fin n) :
    (partialSumIntEquiv d n).symm σ p = invPartialSumFun σ p :=
  rfl

/-- Real linear automorphism `x ↦ σ` on `Fin d × Fin n → ℝ`. -/
def partialSumLinearEquiv (d n : ℕ) :
    (Fin d × Fin n → ℝ) ≃ₗ[ℝ] (Fin d × Fin n → ℝ) where
  toFun := partialSumFun
  invFun := invPartialSumFun
  left_inv := invPartialSumFun_partialSumFun
  right_inv := partialSumFun_invPartialSumFun
  map_add' x y := by
    ext ⟨a, m⟩
    simp only [partialSumFun_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  map_smul' c x := by
    ext ⟨a, m⟩
    simp only [partialSumFun_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- Continuous linear automorphism `x ↦ σ` on `EuclideanLatticeConfig d n`. -/
def partialSumEuclideanEquiv (d n : ℕ) :
    EuclideanLatticeConfig d n ≃L[ℝ] EuclideanLatticeConfig d n :=
  let lin : EuclideanLatticeConfig d n ≃ₗ[ℝ] EuclideanLatticeConfig d n :=
    (WithLp.linearEquiv 2 ℝ (Fin d × Fin n → ℝ)).trans
      ((partialSumLinearEquiv d n).trans (WithLp.linearEquiv 2 ℝ (Fin d × Fin n → ℝ)).symm)
  { toLinearEquiv := lin
    continuous_toFun := lin.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := lin.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Coordinate evaluation of `partialSumEuclideanEquiv d n x`. -/
@[simp, grind =]
theorem partialSumEuclideanEquiv_apply (d n : ℕ) (x : EuclideanLatticeConfig d n)
    (p : Fin d × Fin n) :
    partialSumEuclideanEquiv d n x p = partialSumFun (WithLp.ofLp x) p :=
  rfl

/-- Coordinate evaluation of `(partialSumEuclideanEquiv d n).symm σ`. -/
@[simp, grind =]
theorem partialSumEuclideanEquiv_symm_apply (d n : ℕ) (σ : EuclideanLatticeConfig d n)
    (p : Fin d × Fin n) :
    (partialSumEuclideanEquiv d n).symm σ p = invPartialSumFun (WithLp.ofLp σ) p :=
  rfl

/-- Consecutive vertex difference of `partialSumEuclideanEquiv d n x` recovers `sigmaSlice x l`. -/
theorem sigmaVec_partialSumEuclideanEquiv_sub (d n : ℕ) (x : EuclideanLatticeConfig d n)
    (l : Fin n) :
    sigmaVec (partialSumEuclideanEquiv d n x) l.succ -
        sigmaVec (partialSumEuclideanEquiv d n x) l.castSucc =
      sigmaSlice x l := by
  ext a
  change coordVertexAt (partialSumFun (WithLp.ofLp x)) l.succ a -
      coordVertexAt (partialSumFun (WithLp.ofLp x)) l.castSucc a = x (a, l)
  rw [coordVertexAt_partialSumFun_eq_walkVertexFromSteps,
    coordVertexAt_partialSumFun_eq_walkVertexFromSteps, walkVertexFromSteps_succ,
    add_sub_cancel_left]

/-- Block-diagonal lower-triangular integer matrix representing `partialSumFun` on
`Fin d × Fin n → ℤ`. -/
def partialSumMatrix (d n : ℕ) : Matrix (Fin d × Fin n) (Fin d × Fin n) ℤ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ (q.2 : ℕ) ≤ (p.2 : ℕ) then 1 else 0

/-- Entry evaluation of `partialSumMatrix d n`. -/
@[simp]
theorem partialSumMatrix_apply (d n : ℕ) (p q : Fin d × Fin n) :
    partialSumMatrix d n p q = if p.1 = q.1 ∧ (q.2 : ℕ) ≤ (p.2 : ℕ) then 1 else 0 :=
  rfl

/-- Matrix-vector multiplication by `partialSumMatrix d n` equals `partialSumFun`. -/
theorem partialSumMatrix_mulVec (d n : ℕ) (x : Fin d × Fin n → ℤ) :
    partialSumMatrix d n *ᵥ x = partialSumFun x := by
  ext ⟨a, m⟩
  simp only [Matrix.mulVec, dotProduct, partialSumMatrix_apply, partialSumFun_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hba.symm])
    (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) ≤ (m : ℕ) <;> simp [hi]

/-- `partialSumMatrix d n` is unimodular: `(partialSumMatrix d n).det = 1`. -/
theorem partialSumMatrix_det (d n : ℕ) : (partialSumMatrix d n).det = 1 := by
  let M : Matrix (Fin (d * n)) (Fin (d * n)) ℤ :=
    (partialSumMatrix d n).reindex finProdFinEquiv finProdFinEquiv
  have htri : M.IsLowerTriangular := by
    intro i j hij; have hij' : (i : ℕ) < (j : ℕ) := hij
    dsimp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, partialSumMatrix_apply]
    set p := finProdFinEquiv.symm i; set q := finProdFinEquiv.symm j
    have hp : (p.2 : ℕ) + n * (p.1 : ℕ) = (i : ℕ) :=
      congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    have hq : (q.2 : ℕ) + n * (q.1 : ℕ) = (j : ℕ) :=
      congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
    split_ifs with h
    · exfalso; rw [h.1] at hp; omega
    · rfl
  rw [← Matrix.det_reindex_self finProdFinEquiv (partialSumMatrix d n)]
  change M.det = 1; rw [Matrix.det_of_isLowerTriangular M htri]
  exact Finset.prod_eq_one fun i _ ↦ by
    simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, partialSumMatrix_apply]

private lemma partialSumLinearEquiv_eq_toLin (d n : ℕ) :
    (partialSumLinearEquiv d n : (Fin d × Fin n → ℝ) →ₗ[ℝ] (Fin d × Fin n → ℝ)) =
      Matrix.toLin' ((partialSumMatrix d n).map (Int.cast : ℤ → ℝ)) := by
  refine LinearMap.ext fun x ↦ funext fun ⟨a, m⟩ ↦ ?_
  change partialSumFun x (a, m) = (((partialSumMatrix d n).map (Int.cast : ℤ → ℝ)) *ᵥ x) (a, m)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, partialSumMatrix_apply,
    partialSumFun_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hba.symm])
    (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : (i : ℕ) ≤ (m : ℕ) <;> simp [hi]

/-- The continuous linear equivalence `partialSumEuclideanEquiv d n` preserves Lebesgue volume. -/
theorem volume_preserving_partialSum (d n : ℕ) :
    MeasureTheory.MeasurePreserving (partialSumEuclideanEquiv d n)
      MeasureTheory.volume MeasureTheory.volume := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d × Fin n → ℝ)).symm
  let fL : EuclideanLatticeConfig d n →ₗ[ℝ] EuclideanLatticeConfig d n :=
    (partialSumEuclideanEquiv d n : EuclideanLatticeConfig d n →ₗ[ℝ] EuclideanLatticeConfig d n)
  have hconj : fL = e.toLinearMap ∘ₗ
      ((partialSumLinearEquiv d n : (Fin d × Fin n → ℝ) →ₗ[ℝ] (Fin d × Fin n → ℝ)) ∘ₗ
        e.symm.toLinearMap) := LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
  have hdet : LinearMap.det fL = 1 := by
    rw [hconj, LinearMap.det_conj, partialSumLinearEquiv_eq_toLin, LinearMap.det_toLin',
      show (partialSumMatrix d n).map (Int.cast : ℤ → ℝ) =
        (Int.castRingHom ℝ).mapMatrix (partialSumMatrix d n) from rfl,
      ← RingHom.map_det, partialSumMatrix_det, map_one]
  have hdet_symm : LinearMap.det ((partialSumEuclideanEquiv d n).symm :
      EuclideanLatticeConfig d n →ₗ[ℝ] EuclideanLatticeConfig d n) = 1 := by
    have hcomp : fL.comp ((partialSumEuclideanEquiv d n).symm :
        EuclideanLatticeConfig d n →ₗ[ℝ] EuclideanLatticeConfig d n) = LinearMap.id := by
      refine LinearMap.ext fun x ↦ PiLp.ext fun p ↦ ?_
      exact congrArg (fun z : EuclideanLatticeConfig d n ↦ z p)
        ((partialSumEuclideanEquiv d n).apply_symm_apply x)
    have hmul := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id, hdet, one_mul] at hmul; exact hmul
  refine MeasureTheory.MeasurePreserving.mk (partialSumEuclideanEquiv d n).continuous.measurable ?_
  ext s hs
  rw [MeasureTheory.Measure.map_apply (partialSumEuclideanEquiv d n).continuous.measurable hs,
    MeasureTheory.Measure.addHaar_preimage_continuousLinearEquiv, hdet_symm]; simp

/-! ### Part 2: Self-Avoiding Walk Counting in $\sigma$-Coordinates -/

/-- Coordinatewise box predicate `|σ (a, l)| ≤ l + 1` on `IntegerLatticeConfig d n`. -/
def sigmaBoxPred (d n : ℕ) (σ : IntegerLatticeConfig d n) : Prop :=
  ∀ (a : Fin d) (l : Fin n), |σ (a, l)| ≤ (l : ℤ) + 1

instance (d n : ℕ) : DecidablePred (sigmaBoxPred d n) :=
  fun σ ↦ inferInstanceAs (Decidable (∀ (a : Fin d) (l : Fin n), |σ (a, l)| ≤ (l : ℤ) + 1))

private lemma sigmaBoxPred_of_step_sq_le_one (d n : ℕ) (σ : IntegerLatticeConfig d n)
    (hstep : ∀ l : Fin n, ∑ a : Fin d,
      (coordVertexAt (R := ℤ) σ l.succ a - coordVertexAt (R := ℤ) σ l.castSucc a) ^ 2 ≤ 1) :
    sigmaBoxPred d n σ := by
  intro a l
  have hl_lt : (l : ℕ) < n := l.isLt
  let x : IntegerLatticeConfig d n := (partialSumIntEquiv d n).symm σ
  have hx_bound : ∀ (b : Fin d) (i : Fin n), |x (b, i)| ≤ 1 := fun b i ↦ by
    have hsum : ∑ c : Fin d, x (c, i) ^ 2 ≤ 1 := by
      simpa [x, invPartialSumFun_apply] using hstep i
    have hsq : x (b, i) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun c _ ↦ sq_nonneg (x (c, i))) (Finset.mem_univ b)).trans hsum
    nlinarith [abs_nonneg (x (b, i)), sq_abs (x (b, i))]
  have hσ_eq : σ (a, l) = partialSumFun x (a, l) :=
    (congrFun ((partialSumIntEquiv d n).apply_symm_apply σ) (a, l)).symm
  rw [hσ_eq, partialSumFun_apply]
  calc |∑ i : Fin n, if (i : ℕ) ≤ (l : ℕ) then x (a, i) else 0|
      ≤ ∑ i : Fin n, |if (i : ℕ) ≤ (l : ℕ) then x (a, i) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, if (i : ℕ) ≤ (l : ℕ) then (1 : ℤ) else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · exact hx_bound a i
          · simp
    _ = (l : ℤ) + 1 := by
          have hcard :
              (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (l : ℕ))).card = (l : ℕ) + 1 := by
            rw [← Finset.card_range ((l : ℕ) + 1)]
            refine Finset.card_bij (fun i _ ↦ (i : ℕ))
              (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
              (fun i₁ _ i₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
            have hk_lt : k < (l : ℕ) + 1 := Finset.mem_range.mp hk
            refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            change k ≤ (l : ℕ); omega
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; omega

private lemma indicator_half_eq_indicator_one_of_int (S : ℤ) (R : ℝ) :
    Set.indicator (Set.Icc (1 / 2 : ℝ) R) (fun _ ↦ (1 : ℝ)) (S : ℝ) =
      Set.indicator (Set.Icc (1 : ℝ) R) (fun _ ↦ (1 : ℝ)) (S : ℝ) := by
  by_cases hS : (1 : ℝ) ≤ (S : ℝ)
  · have hhalf : (1 / 2 : ℝ) ≤ (S : ℝ) := by linarith
    by_cases hR : (S : ℝ) ≤ R
    · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hhalf, hR⟩),
        Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hS, hR⟩)]
    · rw [Set.indicator_of_notMem (fun h ↦ hR (Set.mem_Icc.mp h).2),
        Set.indicator_of_notMem (fun h ↦ hR (Set.mem_Icc.mp h).2)]
  · have hS_lt : S < 1 := by exact_mod_cast not_le.mp hS
    have hS_le : (S : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hS_lt
    have nhalf : ¬ ((1 / 2 : ℝ) ≤ (S : ℝ)) := by linarith
    rw [Set.indicator_of_notMem (fun h ↦ nhalf (Set.mem_Icc.mp h).1),
      Set.indicator_of_notMem (fun h ↦ hS (Set.mem_Icc.mp h).1)]

/-- Self-avoiding walk count `sawCount d n` as a constrained series over `IntegerLatticeConfig d n`
in cumulative $\sigma$-coordinates. -/
theorem sawCount_eq_tsum_sigma (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑' σ : IntegerLatticeConfig d n,
        if sigmaBoxPred d n σ then
          ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
            if j < k then
              Set.indicator (Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
                (∑ a : Fin d,
                  ((coordVertexAt (R := ℤ) σ k a : ℝ) -
                    (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2)
            else 1
        else 0 := by
  rw [sawCount_eq_tsum_step_indicators d n, ← (partialSumIntEquiv d n).toEquiv.symm.tsum_eq]
  refine tsum_congr fun σ ↦ ?_
  have hwalk : ∀ (k : Fin (n + 1)) (a : Fin d),
      walkVertexFromSteps ((partialSumIntEquiv d n).toEquiv.symm σ) k a =
        coordVertexAt (R := ℤ) σ k a := by
    intro k a
    have hfun : partialSumFun ((partialSumIntEquiv d n).symm σ) = σ := by
      ext p; exact congrFun ((partialSumIntEquiv d n).apply_symm_apply σ) p
    rw [← coordVertexAt_partialSumFun_eq_walkVertexFromSteps]
    exact congrFun (congrArg (fun z ↦ coordVertexAt (R := ℤ) z k) hfun) a
  split_ifs with hbox
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · simp_rw [hwalk]
      have hcast :
          (∑ a : Fin d,
            ((coordVertexAt (R := ℤ) σ k a : ℝ) - (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) =
            ((∑ a : Fin d,
              (coordVertexAt (R := ℤ) σ k a - coordVertexAt (R := ℤ) σ j a) ^ 2 : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, indicator_half_eq_indicator_one_of_int]
    · rfl
  · by_contra hne; apply hbox
    refine sigmaBoxPred_of_step_sq_le_one d n σ fun l ↦ ?_
    have hfac :
        Set.indicator (Set.Icc (1 : ℝ) (((l.succ : ℝ) - l.castSucc) ^ 2)) (fun _ ↦ (1 : ℝ))
          (∑ a : Fin d,
            (((walkVertexFromSteps ((partialSumIntEquiv d n).toEquiv.symm σ)
                  l.succ a : ℤ) : ℝ) -
              ((walkVertexFromSteps ((partialSumIntEquiv d n).toEquiv.symm σ)
                  l.castSucc a : ℤ) : ℝ)) ^ 2) ≠ 0 := by
      intro hz; apply hne
      refine Finset.prod_eq_zero (Finset.mem_univ l.castSucc)
        (Finset.prod_eq_zero (Finset.mem_univ l.succ) ?_)
      simp only [Fin.castSucc_lt_succ, reduceIte]; exact hz
    have hmem :
        (∑ a : Fin d,
          (((walkVertexFromSteps ((partialSumIntEquiv d n).toEquiv.symm σ)
                l.succ a : ℤ) : ℝ) -
            ((walkVertexFromSteps ((partialSumIntEquiv d n).toEquiv.symm σ)
                l.castSucc a : ℤ) : ℝ)) ^ 2) ∈
          Set.Icc (1 : ℝ) (((l.succ : ℝ) - l.castSucc) ^ 2) := by
      by_contra hnmem; exact hfac (Set.indicator_of_notMem hnmem _)
    have hbound : ((l.succ : ℝ) - l.castSucc) ^ 2 = 1 := by simp [Fin.val_castSucc]
    have hle1 : ((∑ a : Fin d, (coordVertexAt (R := ℤ) σ l.succ a -
        coordVertexAt (R := ℤ) σ l.castSucc a) ^ 2 : ℤ) : ℝ) ≤ 1 := by
      have h2 := hmem.2; rw [hbound] at h2; simpa [hwalk] using h2
    exact_mod_cast hle1

/-- Unconstrained box-product series formula for `sawCount d n` in cumulative
$\sigma$-coordinates. -/
theorem sawCount_eq_tsum_sigma_unconstrained (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑' σ : IntegerLatticeConfig d n,
        (∏ l : Fin n, ∏ a : Fin d,
          Set.indicator (Set.Icc (-((l : ℝ) + 1)) ((l : ℝ) + 1)) (fun _ ↦ (1 : ℝ)) (σ (a, l))) *
          ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
            if j < k then
              Set.indicator (Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
                (∑ a : Fin d,
                  ((coordVertexAt (R := ℤ) σ k a : ℝ) -
                    (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2)
            else 1 := by
  rw [sawCount_eq_tsum_sigma d n]
  refine tsum_congr fun σ ↦ ?_
  have hbox_prod :
      (∏ l : Fin n, ∏ a : Fin d,
        Set.indicator (Set.Icc (-((l : ℝ) + 1)) ((l : ℝ) + 1)) (fun _ ↦ (1 : ℝ)) (σ (a, l))) =
      if sigmaBoxPred d n σ then (1 : ℝ) else 0 := by
    split_ifs with hbox
    · refine Finset.prod_eq_one fun l _ ↦ Finset.prod_eq_one fun a _ ↦ ?_
      refine Set.indicator_of_mem (Set.mem_Icc.mpr ?_) _
      have habs := abs_le.mp (hbox a l)
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    · have hnot := hbox; simp only [sigmaBoxPred, not_forall] at hnot
      rcases hnot with ⟨a₀, l₀, hbad⟩
      refine Finset.prod_eq_zero (Finset.mem_univ l₀) (Finset.prod_eq_zero (Finset.mem_univ a₀) ?_)
      refine Set.indicator_of_notMem (fun hmem ↦ hbad (abs_le.mpr ?_)) _
      rw [Set.mem_Icc] at hmem; exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  rw [hbox_prod]; split_ifs <;> simp

/-! ### Part 3: Annulus Sets, $\delta$-Dilated Factors, and Volume Upper Bounds -/

/-- Ordered index pairs `(j, k)` with `0 ≤ j < k ≤ n`. -/
def OrderedPair (n : ℕ) : Type :=
  { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 }

instance (n : ℕ) : Fintype (OrderedPair n) :=
  inferInstanceAs (Fintype { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 })

instance (n : ℕ) : DecidableEq (OrderedPair n) :=
  inferInstanceAs (DecidableEq { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 })

private def orderedPairSuccEquiv (n : ℕ) :
    OrderedPair (n + 1) ≃ OrderedPair n ⊕ Fin (n + 1) where
  toFun p :=
    if hk : p.1.2 = Fin.last (n + 1) then Sum.inr (p.1.1.castPred (Fin.ne_last_of_lt p.2))
    else Sum.inl ⟨(p.1.1.castPred (Fin.ne_last_of_lt p.2), p.1.2.castPred hk),
      by change (p.1.1 : ℕ) < (p.1.2 : ℕ); exact p.2⟩
  invFun
    | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩
    | Sum.inr j => ⟨(j.castSucc, Fin.last (n + 1)), Fin.castSucc_lt_last j⟩
  left_inv p := by
    rcases p with ⟨⟨j, k⟩, hjk⟩
    by_cases hk : k = Fin.last (n + 1)
    · subst hk; simp only [reduceDIte]
      exact Subtype.ext (Prod.ext (Fin.castSucc_castPred j (Fin.ne_last_of_lt hjk)) rfl)
    · simp only [hk, reduceDIte]
      exact Subtype.ext (Prod.ext (Fin.castSucc_castPred j (Fin.ne_last_of_lt hjk))
        (Fin.castSucc_castPred k hk))
  right_inv x := by
    rcases x with ⟨⟨j, k⟩, hjk⟩ | j
    · have hk : k.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last k
      simp only [hk, reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.castPred_castSucc (Fin.castSucc_ne_last j))
        (Fin.castPred_castSucc hk)))
    · refine (dite_eq_left
        (rfl : (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.last (n + 1))).trans ?_
      exact congrArg Sum.inr (Fin.castPred_castSucc (Fin.castSucc_ne_last j))

/-- Cardinality `n * (n + 1) / 2` of `OrderedPair n`. -/
theorem card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n * (n + 1) / 2 := by
  induction n with
  | zero => have : IsEmpty (OrderedPair 0) := ⟨fun p ↦ by have := p.2; omega⟩; simp
  | succ m ih =>
    rw [Fintype.card_congr (orderedPairSuccEquiv m), Fintype.card_sum, ih, Fintype.card_fin]
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]

/-- Radial Euclidean annulus `closedBall 0 r₂ \ ball 0 r₁` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def annulusSet (d : ℕ) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 r₂ \ Metric.ball 0 r₁

/-- Membership characterization for `annulusSet d r₁ r₂`. -/
@[simp]
theorem mem_annulusSet_iff (d : ℕ) (r₁ r₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ annulusSet d r₁ r₂ ↔ r₁ ≤ ‖v‖ ∧ ‖v‖ ≤ r₂ := by
  simp only [annulusSet, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, not_lt]
  exact and_comm

/-- Measurability of `annulusSet d r₁ r₂`. -/
theorem measurableSet_annulusSet (d : ℕ) (r₁ r₂ : ℝ) :
    MeasurableSet (annulusSet d r₁ r₂) :=
  measurableSet_closedBall.diff measurableSet_ball

/-- $\delta$-dilated factor function $\psi_{jk}^{(\delta)}(\sigma)$ for `j k : Fin (n + 1)` on
`EuclideanLatticeConfig d n`. -/
noncomputable def psiFactor (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1))
    (σ : EuclideanLatticeConfig d n) : ℂ :=
  if j < k then
    (annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)).indicator (fun _ ↦ (1 : ℂ))
      (sigmaVec σ k - sigmaVec σ j) *
      ∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d,
          (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
            (fun _ ↦ (1 : ℂ)) (σ (a, l))
  else 1

/-- Definitional unfolding lemma for `psiFactor`. -/
theorem psiFactor_def (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1))
    (σ : EuclideanLatticeConfig d n) :
    psiFactor d n δ j k σ =
      if j < k then
        (annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)).indicator (fun _ ↦ (1 : ℂ))
          (sigmaVec σ k - sigmaVec σ j) *
          ∏ l : Fin n, if l.succ = k then 1 else
            ∏ a : Fin d,
              (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
                (fun _ ↦ (1 : ℂ)) (σ (a, l))
      else 1 :=
  rfl

private lemma zero_or_one_indicator {α : Type*} (s : Set α) (x : α) :
    s.indicator (fun _ ↦ (1 : ℂ)) x = 0 ∨ s.indicator (fun _ ↦ (1 : ℂ)) x = 1 := by
  by_cases hx : x ∈ s <;> [exact Or.inr (Set.indicator_of_mem hx _);
    exact Or.inl (Set.indicator_of_notMem hx _)]

private lemma zero_or_one_mul {z w : ℂ} (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1) :
    z * w = 0 ∨ z * w = 1 := by
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

private lemma zero_or_one_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∏ i ∈ s, f i) = 0 ∨ (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inr Finset.prod_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact zero_or_one_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `psiFactor d n δ j k σ` takes values in `{0, 1}`. -/
theorem psiFactor_eq_zero_or_one (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1))
    (σ : EuclideanLatticeConfig d n) :
    psiFactor d n δ j k σ = 0 ∨ psiFactor d n δ j k σ = 1 := by
  rw [psiFactor_def]; split_ifs
  · refine zero_or_one_mul (zero_or_one_indicator _ _) (zero_or_one_prod _ _ fun l _ ↦ ?_)
    split_ifs <;> [exact Or.inr rfl; exact zero_or_one_prod _ _ fun a _ ↦ zero_or_one_indicator _ _]
  · exact Or.inr rfl

/-- Pointwise norm bound `‖psiFactor d n δ j k σ‖ ≤ 1`. -/
theorem norm_psiFactor_le_one (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1))
    (σ : EuclideanLatticeConfig d n) :
    ‖psiFactor d n δ j k σ‖ ≤ 1 := by
  rcases psiFactor_eq_zero_or_one d n δ j k σ with h | h <;> simp [h]

private lemma continuous_sigmaSlice (d n : ℕ) (l : Fin n) :
    Continuous (fun σ : EuclideanLatticeConfig d n ↦ sigmaSlice σ l) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun a ↦ PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) (a, l))

private lemma continuous_sigmaVec (d n : ℕ) (k : Fin (n + 1)) :
    Continuous (fun σ : EuclideanLatticeConfig d n ↦ sigmaVec σ k) := by
  cases k using Fin.cases with
  | zero => simpa [sigmaVec_zero] using continuous_const
  | succ m => simpa [sigmaVec_succ] using continuous_sigmaSlice d n m

/-- Measurability of `psiFactor d n δ j k`. -/
theorem measurable_psiFactor (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1)) :
    Measurable (psiFactor d n δ j k) := by
  by_cases hjk : j < k
  · have heq : psiFactor d n δ j k = fun σ ↦
        (annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)).indicator (fun _ ↦ (1 : ℂ))
          (sigmaVec σ k - sigmaVec σ j) *
          ∏ l : Fin n, if l.succ = k then 1 else
            ∏ a : Fin d,
              (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
                (fun _ ↦ (1 : ℂ)) (σ (a, l)) := by
      ext σ; simp [psiFactor, hjk]
    rw [heq]
    refine Measurable.mul
      ((measurable_const.indicator (measurableSet_annulusSet d _ _)).comp
        ((continuous_sigmaVec d n k).sub (continuous_sigmaVec d n j)).measurable)
      (Finset.measurable_prod Finset.univ fun l _ ↦ ?_)
    by_cases hlk : l.succ = k
    · simp [hlk]
    · simp only [hlk, reduceIte]
      exact Finset.measurable_prod Finset.univ fun a _ ↦
        (measurable_const.indicator measurableSet_Icc).comp
          (PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) (a, l)).measurable
  · have heq : psiFactor d n δ j k = fun _ ↦ 1 := by ext σ; simp [psiFactor, hjk]
    rw [heq]; exact measurable_const

/-- `AEStronglyMeasurable` property of `psiFactor d n δ j k` with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_psiFactor (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1)) :
    MeasureTheory.AEStronglyMeasurable (psiFactor d n δ j k) MeasureTheory.volume :=
  (measurable_psiFactor d n δ j k).aestronglyMeasurable

private lemma coord_abs_le_of_psiFactor_ne_zero (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (j k : Fin (n + 1)) (hjk : j < k) (σ : EuclideanLatticeConfig d n)
    (hσ : psiFactor d n δ j k σ ≠ 0) (p : Fin d × Fin n) :
    |σ p| ≤ 2 * ((n : ℝ) + δ) := by
  rcases p with ⟨a, l⟩
  simp only [psiFactor, hjk, reduceIte] at hσ
  obtain ⟨h1, h2⟩ := not_or.mp (mul_eq_zero.not.mp hσ)
  have hann_mem : sigmaVec σ k - sigmaVec σ j ∈
      annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) := by
    by_contra hnmem; exact h1 (Set.indicator_of_notMem hnmem _)
  have hbox_abs : ∀ l' : Fin n, l'.succ ≠ k → |σ (a, l')| ≤ (n : ℝ) + δ := fun l' hl' ↦ by
    have hmem : σ (a, l') ∈ Set.Icc (-((l' : ℝ) + 1 + δ)) ((l' : ℝ) + 1 + δ) := by
      by_contra hnmem; apply h2
      refine Finset.prod_eq_zero (Finset.mem_univ l') ?_; simp only [hl', reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem hnmem _)
    have habs := abs_le.mpr (Set.mem_Icc.mp hmem)
    have hl'_le : (l' : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast l'.isLt
    linarith
  by_cases hlk : l.succ = k
  · have hdiff_le : |(sigmaVec σ k - sigmaVec σ j) a| ≤ (n : ℝ) + δ := by
      have hcoord : |(sigmaVec σ k - sigmaVec σ j) a| ≤ ‖sigmaVec σ k - sigmaVec σ j‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (sigmaVec σ k - sigmaVec σ j) a
      have hnorm := ((mem_annulusSet_iff d _ _ _).mp hann_mem).2
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith
    have hvk : (sigmaVec σ k) a = σ (a, l) := by rw [← hlk, sigmaVec_succ, sigmaSlice_apply]
    cases hj0 : (j : ℕ) with
    | zero =>
      have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, sigmaVec_zero, sub_zero, hvk] at hdiff_le; linarith
    | succ r =>
      have hr_lt : r < n := by
        have := hjk; rw [Fin.lt_def, hj0, ← hlk, Fin.val_succ] at this; omega
      let j' : Fin n := ⟨r, hr_lt⟩
      have hj_eq : j = j'.succ := Fin.ext (by simp [j', hj0])
      have hvj : (sigmaVec σ j) a = σ (a, j') := by rw [hj_eq, sigmaVec_succ, sigmaSlice_apply]
      have hsub_apply : (sigmaVec σ k - sigmaVec σ j) a = σ (a, l) - σ (a, j') := by
        simp [hvk, hvj]
      rw [hsub_apply] at hdiff_le
      have hj'_abs := hbox_abs j' (by rw [← hj_eq]; exact ne_of_lt hjk)
      have htri : |σ (a, l)| ≤ |σ (a, l) - σ (a, j')| + |σ (a, j')| := by
        simpa using abs_add_le (σ (a, l) - σ (a, j')) (σ (a, j'))
      linarith
  · have hle := hbox_abs l hlk
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) + δ := by positivity
    linarith

private lemma mem_closedBall_of_coord_abs_le (d n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (σ : EuclideanLatticeConfig d n) (hcoord : ∀ p : Fin d × Fin n, |σ p| ≤ B) :
    σ ∈ Metric.closedBall (0 : EuclideanLatticeConfig d n) (√((d * n : ℝ) * B ^ 2)) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ p : Fin d × Fin n, σ p ^ 2
      ≤ ∑ _ : Fin d × Fin n, B ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (σ p), hcoord p]) (hcoord p)
    _ = (d * n : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- `psiFactor d n δ j k` has compact support for `j < k` and `0 ≤ δ`. -/
theorem hasCompactSupport_psiFactor (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (j k : Fin (n + 1)) (hjk : j < k) :
    HasCompactSupport (psiFactor d n δ j k) := by
  let R : ℝ := √((d * n : ℝ) * (2 * ((n : ℝ) + δ)) ^ 2)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun σ hσ ↦ ?_
  exact mem_closedBall_of_coord_abs_le d n (by positivity) σ
    (coord_abs_le_of_psiFactor_ne_zero d n δ hδ j k hjk σ (Function.mem_support.mp hσ))

private lemma integrable_and_memLp_two_of_compactSupport (d n : ℕ)
    (f : EuclideanLatticeConfig d n → ℂ)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hf_supp : HasCompactSupport f) (hf_bdd : ∀ x, ‖f x‖ ≤ 1) :
    MeasureTheory.Integrable f MeasureTheory.volume ∧
      MeasureTheory.MemLp f 2 MeasureTheory.volume := by
  let K : Set (EuclideanLatticeConfig d n) := tsupport f
  have hK_meas : MeasurableSet K := (isClosed_tsupport f).measurableSet
  have hind : K.indicator f = f := by
    ext x; by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict K) :=
    ⟨by simp [K, hf_supp.measure_lt_top]⟩
  refine ⟨?_, ?_⟩
  · have hintK : MeasureTheory.IntegrableOn f K MeasureTheory.volume :=
      MeasureTheory.Integrable.of_bound hf_meas.restrict 1 (Filter.Eventually.of_forall hf_bdd)
    simpa [hind] using hintK.integrable_indicator hK_meas
  · rw [← hind, MeasureTheory.memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
    exact MeasureTheory.MemLp.of_bound hf_meas.restrict 1 (Filter.Eventually.of_forall hf_bdd)

/-- `psiFactor d n δ j k` is Lebesgue integrable for `j < k` and `0 ≤ δ`. -/
theorem integrable_psiFactor (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (j k : Fin (n + 1)) (hjk : j < k) :
    MeasureTheory.Integrable (psiFactor d n δ j k) MeasureTheory.volume :=
  (integrable_and_memLp_two_of_compactSupport d n (psiFactor d n δ j k)
    (aestronglyMeasurable_psiFactor d n δ j k)
    (hasCompactSupport_psiFactor d n δ hδ j k hjk) (norm_psiFactor_le_one d n δ j k)).1

/-- `psiFactor d n δ j k` belongs to $L^2$ for `j < k` and `0 ≤ δ`. -/
theorem memLp_two_psiFactor (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (j k : Fin (n + 1)) (hjk : j < k) :
    MeasureTheory.MemLp (psiFactor d n δ j k) 2 MeasureTheory.volume :=
  (integrable_and_memLp_two_of_compactSupport d n (psiFactor d n δ j k)
    (aestronglyMeasurable_psiFactor d n δ j k)
    (hasCompactSupport_psiFactor d n δ hδ j k hjk) (norm_psiFactor_le_one d n δ j k)).2

/-- Total $\delta$-dilated product $\Psi_n^{(\delta)}(\sigma) = \prod_{0 \le j < k \le n}
\psi_{jk}^{(\delta)}(\sigma)$ on `EuclideanLatticeConfig d n`. -/
noncomputable def psiProd (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) : ℂ :=
  ∏ p : OrderedPair n, psiFactor d n δ p.1.1 p.1.2 σ

/-- Definitional unfolding lemma for `psiProd`. -/
theorem psiProd_def (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) :
    psiProd d n δ σ = ∏ p : OrderedPair n, psiFactor d n δ p.1.1 p.1.2 σ :=
  rfl

/-- `psiProd d n δ σ` takes values in `{0, 1}`. -/
theorem psiProd_eq_zero_or_one (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) :
    psiProd d n δ σ = 0 ∨ psiProd d n δ σ = 1 :=
  zero_or_one_prod Finset.univ _ fun p _ ↦ psiFactor_eq_zero_or_one d n δ p.1.1 p.1.2 σ

/-- Pointwise norm bound `‖psiProd d n δ σ‖ ≤ 1`. -/
theorem norm_psiProd_le_one (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) :
    ‖psiProd d n δ σ‖ ≤ 1 := by
  rcases psiProd_eq_zero_or_one d n δ σ with h | h <;> simp [h]

/-- Measurability of `psiProd d n δ`. -/
theorem measurable_psiProd (d n : ℕ) (δ : ℝ) :
    Measurable (psiProd d n δ) :=
  Finset.measurable_prod Finset.univ fun p _ ↦ measurable_psiFactor d n δ p.1.1 p.1.2

/-- `AEStronglyMeasurable` property of `psiProd d n δ` with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_psiProd (d n : ℕ) (δ : ℝ) :
    MeasureTheory.AEStronglyMeasurable (psiProd d n δ) MeasureTheory.volume :=
  (measurable_psiProd d n δ).aestronglyMeasurable

/-- `psiProd d n δ` has compact support for all `d, n : ℕ` and `0 ≤ δ`. -/
theorem hasCompactSupport_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    HasCompactSupport (psiProd d n δ) := by
  let R : ℝ := √((d * n : ℝ) * (2 * ((n : ℝ) + δ)) ^ 2)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun σ hσ ↦ ?_
  refine mem_closedBall_of_coord_abs_le d n (by positivity) σ fun ⟨a, l⟩ ↦ ?_
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  let p₀ : OrderedPair n := ⟨(0, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  have hfac0 : psiFactor d n δ p₀.1.1 p₀.1.2 σ ≠ 0 := fun hz ↦
    Function.mem_support.mp hσ (Finset.prod_eq_zero (Finset.mem_univ p₀) hz)
  exact coord_abs_le_of_psiFactor_ne_zero d n δ hδ p₀.1.1 p₀.1.2 p₀.2 σ hfac0 (a, l)

/-- `psiProd d n δ` is Lebesgue integrable for all `d, n : ℕ` and `0 ≤ δ`. -/
theorem integrable_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    MeasureTheory.Integrable (psiProd d n δ) MeasureTheory.volume :=
  (integrable_and_memLp_two_of_compactSupport d n (psiProd d n δ)
    (aestronglyMeasurable_psiProd d n δ)
    (hasCompactSupport_psiProd d n δ hδ) (norm_psiProd_le_one d n δ)).1

/-- `psiProd d n δ` belongs to $L^2$ for all `d, n : ℕ` and `0 ≤ δ`. -/
theorem memLp_two_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    MeasureTheory.MemLp (psiProd d n δ) 2 MeasureTheory.volume :=
  (integrable_and_memLp_two_of_compactSupport d n (psiProd d n δ)
    (aestronglyMeasurable_psiProd d n δ)
    (hasCompactSupport_psiProd d n δ hδ) (norm_psiProd_le_one d n δ)).2

private lemma prod_orderedPair_eq_double_prod {α : Type*} [CommMonoid α]
    (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → α) :
    (∏ p : OrderedPair n, f p.1.1 p.1.2) =
      ∏ j : Fin (n + 1), ∏ k : Fin (n + 1), if j < k then f j k else 1 := by
  classical
  rw [← Fintype.prod_prod_type', ← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) (fun p ↦ p.1 < p.2)]
  have hnot : (∏ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ ¬ p.1 < p.2),
      if p.1 < p.2 then f p.1 p.2 else 1) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
  rw [hnot, mul_one]
  refine Finset.prod_bij (fun p _ ↦ p.1)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by simp [p.2])

private lemma delta_lt_half_of_lt_sqrt_sub {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    δ < 1 / 2 := by
  have hlt : √((n : ℝ) ^ 2 + 1) < (n : ℝ) + 1 / 2 := by
    refine Real.sqrt_lt' (by positivity) |>.mpr ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  linarith

private lemma lattice_annulus_mem_iff (d n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) (j k : Fin (n + 1)) (hjk : j < k)
    (σ : IntegerLatticeConfig d n) :
    sigmaVec (latticeEmbed d n σ) k - sigmaVec (latticeEmbed d n σ) j ∈
        annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) ↔
      (∑ a : Fin d,
        ((coordVertexAt (R := ℤ) σ k a : ℝ) - (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) ∈
        Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2) := by
  have hn : 1 ≤ n := by omega
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
  let S : ℤ := ∑ a : Fin d, (coordVertexAt (R := ℤ) σ k a - coordVertexAt (R := ℤ) σ j a) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_real : (∑ a : Fin d,
      ((coordVertexAt (R := ℤ) σ k a : ℝ) - (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) = (S : ℝ) := by
    simp only [S, Int.cast_sum, Int.cast_pow, Int.cast_sub]
  have hnorm_eq :
      ‖sigmaVec (latticeEmbed d n σ) k - sigmaVec (latticeEmbed d n σ) j‖ = √(S : ℝ) := by
    have hsq :
        ‖sigmaVec (latticeEmbed d n σ) k - sigmaVec (latticeEmbed d n σ) j‖ ^ 2 = (S : ℝ) := by
      rw [norm_sq_sigmaVec_sub]
      have hcoord : ∀ a : Fin d,
          coordVertexAt (WithLp.ofLp (latticeEmbed d n σ)) k a =
            (coordVertexAt (R := ℤ) σ k a : ℝ) ∧
          coordVertexAt (WithLp.ofLp (latticeEmbed d n σ)) j a =
            (coordVertexAt (R := ℤ) σ j a : ℝ) := fun a ↦ by
        constructor
        · cases k using Fin.cases <;> simp
        · cases j using Fin.cases <;> simp
      simp_rw [fun a ↦ (hcoord a).1, fun a ↦ (hcoord a).2]; exact hS_real
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [mem_annulusSet_iff, hnorm_eq, hS_real, Set.mem_Icc]
  have hlow : (1 / 2 - δ ≤ √(S : ℝ)) ↔ ((1 / 2 : ℝ) ≤ (S : ℝ)) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (1 / 2 : ℝ) - δ),
      Real.sqrt_le_sqrt_iff (by exact_mod_cast hS_nonneg)]
    have hsq_lt : (1 / 2 - δ) ^ 2 < 1 := by nlinarith
    constructor
    · intro hle; by_contra hnle
      have hS_lt : S < 1 := by exact_mod_cast (by linarith : (S : ℝ) < 1)
      have hS_le : (S : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hS_lt
      nlinarith
    · intro hhalf
      have hS_gt : (0 : ℤ) < S := by exact_mod_cast (by linarith : (0 : ℝ) < (S : ℝ))
      have hS_one : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_gt
      linarith
  have hhigh : (√(S : ℝ) ≤ (k : ℝ) - j + δ) ↔ ((S : ℝ) ≤ ((k : ℝ) - j) ^ 2) := by
    let m : ℕ := (k : ℕ) - (j : ℕ); have hm_le : m ≤ n := by omega
    have hkj_eq : (k : ℝ) - j = (m : ℝ) := by simp [m, Nat.cast_sub (le_of_lt hjk)]
    rw [hkj_eq, ← Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) + δ),
      Real.sqrt_le_sqrt_iff (by positivity)]
    have hnd_sq : ((n : ℝ) + δ) ^ 2 < (n : ℝ) ^ 2 + 1 := by
      have h2 : ((n : ℝ) + δ) ^ 2 < √((n : ℝ) ^ 2 + 1) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hrem_lt : 2 * (m : ℝ) * δ + δ ^ 2 < 1 := by
      have hm_le_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
      nlinarith
    rw [show ((m : ℝ) + δ) ^ 2 = (m : ℝ) ^ 2 + (2 * (m : ℝ) * δ + δ ^ 2) by ring]
    constructor
    · intro hle; by_contra hnle
      have hS_gt : ((m : ℤ) ^ 2 : ℤ) < S := by exact_mod_cast not_le.mp hnle
      have hS_ge : (((m : ℤ) ^ 2 + 1 : ℤ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_gt
      push_cast at hS_ge; linarith
    · intro hle; nlinarith
  exact and_congr hlow hhigh

private lemma psiProd_latticeEmbed_eq (d n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) (σ : IntegerLatticeConfig d n) :
    psiProd d n δ (latticeEmbed d n σ) =
      if sigmaBoxPred d n σ then
        ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
          if j < k then
            Set.indicator (Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℂ))
              (∑ a : Fin d,
                ((coordVertexAt (R := ℤ) σ k a : ℝ) -
                  (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2)
          else 1
      else 0 := by
  split_ifs with hbox
  · trans (∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
        if j < k then psiFactor d n δ j k (latticeEmbed d n σ) else 1)
    · exact prod_orderedPair_eq_double_prod n (fun j k ↦ psiFactor d n δ j k (latticeEmbed d n σ))
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · simp only [psiFactor, hjk, reduceIte]
      have hbox_one : (∏ l : Fin n, if l.succ = k then 1 else ∏ a : Fin d,
          (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
            (fun _ ↦ (1 : ℂ)) (latticeEmbed d n σ (a, l))) = 1 := by
        refine Finset.prod_eq_one fun l _ ↦ ?_
        split_ifs
        · rfl
        · refine Finset.prod_eq_one fun a _ ↦ Set.indicator_of_mem (Set.mem_Icc.mpr ?_) _
          have habs := abs_le.mp (hbox a l)
          have h1 : -((l : ℝ) + 1) ≤ (σ (a, l) : ℝ) := by exact_mod_cast habs.1
          have h2 : (σ (a, l) : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast habs.2
          rw [latticeEmbed_apply]; exact ⟨by linarith, by linarith⟩
      rw [hbox_one, mul_one]
      have hiff := lattice_annulus_mem_iff d n hδ0 hδ1 j k hjk σ
      by_cases hm : (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ k a : ℝ) -
          (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) ∈ Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mpr hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mp hm)]
    · rfl
  · by_contra hne; apply hbox; intro a l
    have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
    have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
    by_cases hn1 : n = 1
    · subst hn1; have hl0 : l = 0 := Subsingleton.elim l 0; subst hl0
      let p₀ : OrderedPair 1 := ⟨(0, 1), by decide⟩
      have hfac0 : psiFactor d 1 δ p₀.1.1 p₀.1.2 (latticeEmbed d 1 σ) ≠ 0 := fun hz ↦
        hne (Finset.prod_eq_zero (Finset.mem_univ p₀) hz)
      simp only [psiFactor, p₀, reduceIte, show (0 : Fin 2) < 1 from by decide] at hfac0
      obtain ⟨h1, _⟩ := not_or.mp (mul_eq_zero.not.mp hfac0)
      have h10 : ((1 : Fin 2) : ℝ) - ((0 : Fin 2) : ℝ) = 1 := by norm_num
      have hann : sigmaVec (latticeEmbed d 1 σ) 1 - sigmaVec (latticeEmbed d 1 σ) 0 ∈
          annulusSet d (1 / 2 - δ) (((1 : Fin 2) : ℝ) - ((0 : Fin 2) : ℝ) + δ) := by
        by_contra hnmem; exact h1 (Set.indicator_of_notMem hnmem _)
      have h2' := ((lattice_annulus_mem_iff d 1 hδ0 hδ1 0 1 (by decide) σ).mp hann).2
      rw [h10, one_pow] at h2'
      have h0 : ∀ b : Fin d, coordVertexAt (R := ℤ) σ 0 b = 0 := fun _ ↦ rfl
      have h1' : ∀ b : Fin d, coordVertexAt (R := ℤ) σ 1 b = σ (b, 0) :=
        fun b ↦ by simp [coordVertexAt]
      simp_rw [h1', h0, Int.cast_zero, sub_zero] at h2'
      have hsq : (σ (a, 0) : ℝ) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun b _ ↦ sq_nonneg (σ (b, 0) : ℝ)) (Finset.mem_univ a)).trans h2'
      have habs : |(σ (a, 0) : ℝ)| ≤ 1 := by
        nlinarith [abs_nonneg (σ (a, 0) : ℝ), sq_abs (σ (a, 0) : ℝ)]
      exact_mod_cast habs
    · have hn2 : 2 ≤ n := by omega
      let k₁ : Fin (n + 1) := if l.succ = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hk₁_pos : (0 : Fin (n + 1)) < k₁ := by
        dsimp only [k₁]; split_ifs <;> simp only [Fin.lt_def, Fin.val_zero] <;> omega
      have hk₁_ne : l.succ ≠ k₁ := by
        dsimp only [k₁]; split_ifs with h
        · rw [h]; intro h12; cases h12
        · exact h
      let p₁ : OrderedPair n := ⟨(0, k₁), hk₁_pos⟩
      have hfac1 : psiFactor d n δ p₁.1.1 p₁.1.2 (latticeEmbed d n σ) ≠ 0 := fun hz ↦
        hne (Finset.prod_eq_zero (Finset.mem_univ p₁) hz)
      simp only [psiFactor, p₁, hk₁_pos, reduceIte] at hfac1
      have h2 := (not_or.mp (mul_eq_zero.not.mp hfac1)).2
      have hmem : latticeEmbed d n σ (a, l) ∈
          Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ) := by
        by_contra hnmem; apply h2
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_; simp only [hk₁_ne, reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem hnmem _)
      rw [latticeEmbed_apply, Set.mem_Icc] at hmem
      have habs : |(σ (a, l) : ℝ)| ≤ (l : ℝ) + 1 + δ := abs_le.mpr hmem
      have hlt_r : ((|σ (a, l)| : ℤ) : ℝ) < (((l : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
      have hlt : |σ (a, l)| < (l : ℤ) + 2 := by exact_mod_cast hlt_r
      omega

/-- Expresses `sawCount d n` as the series over $\mathbb{Z}^{dn}$ of `psiProd d n δ` evaluated
along `latticeEmbed d n` for `0 ≤ δ < √(n^2 + 1) - n`. -/
theorem sawCount_eq_tsum_psiProd (d n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    ((Combinatorics.sawCount d n : ℕ) : ℂ) =
      ∑' σ : IntegerLatticeConfig d n, psiProd d n δ (latticeEmbed d n σ) := by
  have hreal := congrArg ((↑) : ℝ → ℂ) (sawCount_eq_tsum_sigma d n)
  rw [Complex.ofReal_tsum] at hreal
  refine hreal.trans (tsum_congr fun σ ↦ ?_)
  rw [psiProd_latticeEmbed_eq d n δ hδ0 hδ1 σ]
  split_ifs with hbox
  · rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Set.indicator_apply]; split_ifs <;> simp
  · simp

/-- Radius margin around integer lattice points on which `psiProd d n δ` is locally constant. -/
noncomputable def latticeMargin (n : ℕ) (δ : ℝ) : ℝ :=
  min (δ / 2) (min ((1 / 2 - δ) / 4) ((√((n : ℝ) ^ 2 + 1) - n - δ) / 2))

/-- Positivity of `latticeMargin n δ` for `n ≥ 1` and `0 < δ < √(n^2 + 1) - n`. -/
theorem latticeMargin_pos (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    0 < latticeMargin n δ := by
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
  simp only [latticeMargin, lt_min_iff]; refine ⟨by linarith, by linarith, by linarith⟩

private lemma sqrt_sq_add_one_sub_le {m n : ℕ} (hmn : m ≤ n) :
    √((n : ℝ) ^ 2 + 1) - n ≤ √((m : ℝ) ^ 2 + 1) - m := by
  have hsm_pos : 0 < √((m : ℝ) ^ 2 + 1) + m := by positivity
  have hsn_pos : 0 < √((n : ℝ) ^ 2 + 1) + n := by positivity
  have hsm_le : √((m : ℝ) ^ 2 + 1) + m ≤ √((n : ℝ) ^ 2 + 1) + n := by gcongr
  have hprod_m : √((m : ℝ) ^ 2 + 1) - m = 1 / (√((m : ℝ) ^ 2 + 1) + m) :=
    (eq_div_iff hsm_pos.ne').mpr
      (by linear_combination Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) ^ 2 + 1))
  have hprod_n : √((n : ℝ) ^ 2 + 1) - n = 1 / (√((n : ℝ) ^ 2 + 1) + n) :=
    (eq_div_iff hsn_pos.ne').mpr
      (by linear_combination Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) ^ 2 + 1))
  rw [hprod_m, hprod_n]; exact one_div_le_one_div_of_le hsm_pos hsm_le

private lemma norm_sigmaVec_le {d n : ℕ} (z : EuclideanLatticeConfig d n) (k : Fin (n + 1)) :
    ‖sigmaVec z k‖ ≤ ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (sigmaVec z k)), ← Real.sqrt_sq (norm_nonneg z)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  cases k using Fin.cases with
  | zero =>
    simp only [sigmaVec_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  | succ m =>
    have hslice : (∑ a : Fin d, (sigmaVec z m.succ a) ^ 2) = ∑ a : Fin d, z (a, m) ^ 2 := by
      simp [sigmaVec]
    rw [hslice, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (z (a, i))) (Finset.mem_univ m)

/-- Local constancy of `psiProd d n δ` on the ball of radius `latticeMargin n δ` centered at
any integer lattice point `latticeEmbed d n σ`. -/
theorem locallyConstant_at_lattice_psiProd (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) (σ : IntegerLatticeConfig d n)
    (y : EuclideanLatticeConfig d n)
    (hy : y ∈ Metric.ball (latticeEmbed d n σ) (latticeMargin n δ)) :
    psiProd d n δ y = psiProd d n δ (latticeEmbed d n σ) := by
  let x : EuclideanLatticeConfig d n := latticeEmbed d n σ
  let r : ℝ := latticeMargin n δ
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
  have hr1 : 2 * r ≤ δ := by
    have := min_le_left (δ / 2) (min ((1 / 2 - δ) / 4) ((√((n : ℝ) ^ 2 + 1) - n - δ) / 2))
    dsimp only [r, latticeMargin]; linarith
  have hr2 : 2 * r ≤ (1 / 2 - δ) / 2 := by
    have := (min_le_right (δ / 2) _).trans
      (min_le_left ((1 / 2 - δ) / 4) ((√((n : ℝ) ^ 2 + 1) - n - δ) / 2))
    dsimp only [r, latticeMargin]; linarith
  have hr3 : 2 * r ≤ √((n : ℝ) ^ 2 + 1) - n - δ := by
    have := (min_le_right (δ / 2) _).trans
      (min_le_right ((1 / 2 - δ) / 4) ((√((n : ℝ) ^ 2 + 1) - n - δ) / 2))
    dsimp only [r, latticeMargin]; linarith
  have hyx_norm : ‖y - x‖ < r := by simpa [x, r, Metric.mem_ball, dist_eq_norm] using hy
  have hbox_eq : ∀ (l : Fin n) (a : Fin d),
      |y (a, l)| ≤ (l : ℝ) + 1 + δ ↔ |latticeEmbed d n σ (a, l)| ≤ (l : ℝ) + 1 + δ := by
    intro l a
    have hcoord_diff : |y (a, l) - x (a, l)| < r := by
      have h1 : |y (a, l) - x (a, l)| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) (a, l)
      linarith
    have htri1 : |y (a, l)| ≤ |x (a, l)| + |y (a, l) - x (a, l)| := by
      simpa using abs_add_le (x (a, l)) (y (a, l) - x (a, l))
    have htri2 : |x (a, l)| ≤ |y (a, l)| + |y (a, l) - x (a, l)| := by
      simpa [abs_sub_comm] using abs_add_le (y (a, l)) (x (a, l) - y (a, l))
    change |y (a, l)| ≤ (l : ℝ) + 1 + δ ↔ |x (a, l)| ≤ (l : ℝ) + 1 + δ
    constructor
    · intro hy_le; by_contra hx_nle
      have hx_lt : (l : ℤ) + 1 < |σ (a, l)| := by
        by_contra hle; apply hx_nle
        have habs : |(σ (a, l) : ℝ)| ≤ (l : ℝ) + 1 := by exact_mod_cast not_lt.mp hle
        simpa [x, latticeEmbed_apply] using (by linarith : |(σ (a, l) : ℝ)| ≤ (l : ℝ) + 1 + δ)
      have hx_ge : (l : ℝ) + 2 ≤ |x (a, l)| := by
        simpa [x, latticeEmbed_apply] using
          (by exact_mod_cast (by omega : (l : ℤ) + 2 ≤ |σ (a, l)|) :
            ((l : ℤ) + 2 : ℝ) ≤ (|σ (a, l)| : ℝ))
      linarith
    · intro hx_le
      have hx_int_le : |σ (a, l)| ≤ (l : ℤ) + 1 := by
        by_contra hnle
        have hx_ge : (l : ℝ) + 2 ≤ |x (a, l)| := by
          simpa [x, latticeEmbed_apply] using
            (by exact_mod_cast (by omega : (l : ℤ) + 2 ≤ |σ (a, l)|) :
              ((l : ℤ) + 2 : ℝ) ≤ (|σ (a, l)| : ℝ))
        linarith
      have hx_tight : |x (a, l)| ≤ (l : ℝ) + 1 := by
        simpa [x, latticeEmbed_apply] using (by exact_mod_cast hx_int_le : (|σ (a, l)| : ℝ) ≤ _)
      linarith
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rcases p with ⟨⟨j, k⟩, hjk⟩; simp only [psiFactor, hjk, reduceIte]; congr 1
  · have hann_eq :
        (sigmaVec y k - sigmaVec y j ∈ annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)) ↔
          (sigmaVec x k - sigmaVec x j ∈ annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)) := by
      let u : EuclideanSpace ℝ (Fin d) := sigmaVec y k - sigmaVec y j
      let v : EuclideanSpace ℝ (Fin d) := sigmaVec x k - sigmaVec x j
      have huv_sub : u - v = sigmaVec (y - x) k - sigmaVec (y - x) j := by
        ext a
        change (coordVertexAt (WithLp.ofLp y) k a - coordVertexAt (WithLp.ofLp y) j a) -
            (coordVertexAt (WithLp.ofLp x) k a - coordVertexAt (WithLp.ofLp x) j a) =
          coordVertexAt (WithLp.ofLp (y - x)) k a - coordVertexAt (WithLp.ofLp (y - x)) j a
        cases k using Fin.cases with
        | zero => cases j using Fin.cases with | zero => simp | succ => simp; ring
        | succ => cases j using Fin.cases with | zero => simp | succ => simp; ring
      have huv_norm : ‖u - v‖ < 2 * r := by
        rw [huv_sub]
        calc ‖sigmaVec (y - x) k - sigmaVec (y - x) j‖
            ≤ ‖sigmaVec (y - x) k‖ + ‖sigmaVec (y - x) j‖ := norm_sub_le _ _
          _ ≤ ‖y - x‖ + ‖y - x‖ := add_le_add (norm_sigmaVec_le _ k) (norm_sigmaVec_le _ j)
          _ < r + r := add_lt_add hyx_norm hyx_norm
          _ = 2 * r := by ring
      have hu_ge : ‖v‖ - ‖u - v‖ ≤ ‖u‖ := by
        have htri : ‖v‖ ≤ ‖u‖ + ‖v - u‖ := by
          calc ‖v‖ = ‖u + (v - u)‖ := by rw [add_sub_cancel]
            _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le u (v - u)
        rw [norm_sub_rev v u] at htri; linarith
      have hu_le : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by simpa using norm_add_le v (u - v)
      let S : ℤ := ∑ a : Fin d, (coordVertexAt (R := ℤ) σ k a - coordVertexAt (R := ℤ) σ j a) ^ 2
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hv_norm : ‖v‖ = √(S : ℝ) := by
        have hsq : ‖v‖ ^ 2 = (S : ℝ) := by
          rw [norm_sq_sigmaVec_sub]
          have hcoord : ∀ a : Fin d,
              coordVertexAt (WithLp.ofLp x) k a = (coordVertexAt (R := ℤ) σ k a : ℝ) ∧
              coordVertexAt (WithLp.ofLp x) j a = (coordVertexAt (R := ℤ) σ j a : ℝ) := fun a ↦ by
            constructor
            · cases k using Fin.cases <;> simp [x]
            · cases j using Fin.cases <;> simp [x]
          simp_rw [fun a ↦ (hcoord a).1, fun a ↦ (hcoord a).2]
          simp only [S, Int.cast_sum, Int.cast_pow, Int.cast_sub]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hlow : (1 / 2 - δ ≤ ‖u‖) ↔ (1 / 2 - δ ≤ ‖v‖) := by
        rcases le_or_gt S 0 with hS0 | hS1
        · have hv0 : ‖v‖ = 0 := by simp [hv_norm, le_antisymm hS0 hS_nonneg]
          have hu_lt : ‖u‖ < 1 / 2 - δ := by
            have hu0 : ‖u‖ = ‖u - v‖ := by simp [norm_eq_zero.mp hv0]
            linarith
          constructor <;> intro h <;> linarith
        · have hv_ge : 1 ≤ ‖v‖ := by
            rw [hv_norm]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hS1)
          have hu_gt : 1 / 2 - δ < ‖u‖ := by linarith
          constructor <;> intro _ <;> linarith
      let m : ℕ := (k : ℕ) - (j : ℕ); have hm_le : m ≤ n := by omega
      have hkj_eq : (k : ℝ) - j = (m : ℝ) := by simp [m, Nat.cast_sub (le_of_lt hjk)]
      have hhigh : (‖u‖ ≤ (k : ℝ) - j + δ) ↔ (‖v‖ ≤ (k : ℝ) - j + δ) := by
        rw [hkj_eq]
        rcases le_or_gt S ((m : ℤ) ^ 2) with hSm | hSm
        · have hv_le : ‖v‖ ≤ (m : ℝ) := by
            rw [hv_norm]; exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg m, by exact_mod_cast hSm⟩
          have hu_lt : ‖u‖ < (m : ℝ) + δ := by linarith
          constructor <;> intro _ <;> linarith
        · have hS_ge : (((m : ℤ) ^ 2 + 1 : ℤ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSm
          push_cast at hS_ge
          have hv_ge : √((m : ℝ) ^ 2 + 1) ≤ ‖v‖ := by rw [hv_norm]; exact Real.sqrt_le_sqrt hS_ge
          have hsub_le := sqrt_sq_add_one_sub_le hm_le
          have hu_gt : (m : ℝ) + δ < ‖u‖ := by linarith
          have hv_gt : (m : ℝ) + δ < ‖v‖ := by
            have hr_nonneg : 0 ≤ r := (latticeMargin_pos n hn δ hδ0 hδ1).le; linarith
          constructor <;> intro h <;> linarith
      rw [mem_annulusSet_iff, mem_annulusSet_iff]; exact and_congr hlow hhigh
    by_cases hm : sigmaVec x k - sigmaVec x j ∈ annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hann_eq.mpr hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hann_eq.mp hm)]
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    split_ifs
    · rfl
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hmem_eq :
          (y (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)) ↔
            (latticeEmbed d n σ (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)) := by
        rw [Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le]; exact hbox_eq l a
      by_cases hm : latticeEmbed d n σ (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem_eq.mpr hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem_eq.mp hm)]

private def curryFinEquiv (n d : ℕ) : (Fin n × Fin d → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) where
  toFun f l a := f (l, a)
  invFun g q := g q.1 q.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun l ↦
    measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (l, a)
  measurable_invFun := measurable_pi_iff.mpr fun ⟨l, a⟩ ↦
    (measurable_pi_apply a).comp (measurable_pi_apply l)

private lemma volume_preserving_curryFinEquiv (n d : ℕ) :
    MeasureTheory.MeasurePreserving (curryFinEquiv n d)
      MeasureTheory.volume MeasureTheory.volume := by
  induction n with
  | zero =>
    refine MeasureTheory.MeasurePreserving.mk (curryFinEquiv 0 d).measurable ?_
    refine (MeasureTheory.Measure.pi_eq fun s _ ↦ ?_).symm
    have huniv : Set.univ.pi s = Set.univ := by ext f; simp
    rw [huniv, MeasurableEquiv.map_apply, Set.preimage_univ]
    have h1 : (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 × Fin d → ℝ)) Set.univ = 1 :=
      (MeasureTheory.Measure.pi_univ (fun _ : Fin 0 × Fin d ↦
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))).trans (by simp)
    have hrhs : (∏ i : Fin 0, @MeasureTheory.volume (Fin d → ℝ) _ (s i)) = 1 :=
      Fin.prod_univ_zero _
    rw [h1, hrhs]
  | succ m ih =>
    let e₀ : (Fin m ⊕ Unit) × Fin d ≃ (Fin m × Fin d) ⊕ Fin d :=
      (Equiv.sumProdDistrib (Fin m) Unit (Fin d)).trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd (Fin d)))
    let f_idx : ((Fin m × Fin d) ⊕ Fin d) ≃ (Fin (m + 1) × Fin d) :=
      ((Equiv.prodCongrLeft fun _ : Fin d ↦
        (finSuccEquiv m).trans (Equiv.optionEquivSumPUnit (Fin m))).trans e₀).symm
    have hmp₁ := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) f_idx).symm
    have hmp₂ := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin m × Fin d) ⊕ Fin d ↦ ℝ)
    have hmp₃ := ih.prod (MeasureTheory.MeasurePreserving.id
      (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)))
    have hmp_swap : MeasureTheory.MeasurePreserving
        (MeasurableEquiv.prodComm :
          (Fin m → Fin d → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin m → Fin d → ℝ))
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.Measure.measurePreserving_swap
    let e₄ : (Fin m → Fin d → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin (m + 1) → Fin d → ℝ) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin d → ℝ) 0).symm
    have hmp₄ := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ Fin d → ℝ) 0).symm.comp hmp_swap
    have hcomp : ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) f_idx).symm.trans
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m × Fin d) ⊕ Fin d ↦ ℝ)).trans
          ((MeasurableEquiv.prodCongr (curryFinEquiv m d)
            (MeasurableEquiv.refl (Fin d → ℝ))).trans e₄))) = curryFinEquiv (m + 1) d := by
      ext f l a; cases l using Fin.cases <;> rfl
    rw [← hcomp]; exact hmp₄.comp (hmp₃.comp (hmp₂.comp hmp₁))

private def sliceEquiv (d n : ℕ) :
    EuclideanLatticeConfig d n ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun x l := sigmaSlice x l
  invFun y := (WithLp.equiv 2 (Fin d × Fin n → ℝ)).symm (fun p ↦ y p.2 p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun l ↦ (continuous_sigmaSlice d n l).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun ⟨a, l⟩ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).measurable.comp (measurable_pi_apply l))

private lemma volume_preserving_sliceEquiv (d n : ℕ) :
    MeasureTheory.MeasurePreserving (sliceEquiv d n)
      MeasureTheory.volume MeasureTheory.volume :=
  (MeasureTheory.volume_preserving_pi (fun _ : Fin n ↦ PiLp.volume_preserving_toLp (Fin d))).comp
    ((volume_preserving_curryFinEquiv n d).comp
      ((MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : Fin n × Fin d ↦ ℝ) (Equiv.prodComm (Fin d) (Fin n))).comp
        (PiLp.volume_preserving_ofLp (Fin d × Fin n))))

private lemma psiProd_re_eq_prod_re (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) :
    (psiProd d n δ σ).re = ∏ p : OrderedPair n, (psiFactor d n δ p.1.1 p.1.2 σ).re := by
  rw [psiProd_def]
  induction (Finset.univ : Finset (OrderedPair n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.mul_re, ih]
    have him : (psiFactor d n δ a.1.1 a.1.2 σ).im = 0 := by
      rcases psiFactor_eq_zero_or_one d n δ a.1.1 a.1.2 σ with h | h <;> simp [h]
    rw [him, zero_mul, sub_zero]

private lemma psiFactor_re_nonneg (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1))
    (σ : EuclideanLatticeConfig d n) : 0 ≤ (psiFactor d n δ j k σ).re := by
  rcases psiFactor_eq_zero_or_one d n δ j k σ with h | h <;> simp [h]

private lemma psiFactor_re_le_one (d n : ℕ) (δ : ℝ) (j k : Fin (n + 1))
    (σ : EuclideanLatticeConfig d n) : (psiFactor d n δ j k σ).re ≤ 1 := by
  rcases psiFactor_eq_zero_or_one d n δ j k σ with h | h <;> simp [h]

private lemma prod_nonneg_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma integral_annulus_two_eq (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    ∫ v : EuclideanSpace ℝ (Fin 2),
        (annulusSet 2 r₁ r₂).indicator (fun _ ↦ (1 : ℝ)) v =
      Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  rw [MeasureTheory.integral_indicator (measurableSet_annulusSet 2 r₁ r₂),
    MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
    MeasureTheory.measureReal_def, smul_eq_mul, mul_one]
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₁ ⊆ Metric.closedBall 0 r₂ :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁₂)
  rw [annulusSet, MeasureTheory.measure_sdiff hsub measurableSet_ball.nullMeasurableSet
    MeasureTheory.measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsub)
    MeasureTheory.measure_closedBall_lt_top.ne]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have hvol_cb : (MeasureTheory.volume
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂)).toReal = Real.pi * r₂ ^ 2 := by
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_ofNat, hgam, div_one, Real.sq_sqrt Real.pi_pos.le]
    rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow (hr₁.trans hr₁₂),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]; ring
  have hvol_b : (MeasureTheory.volume
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₁)).toReal = Real.pi * r₁ ^ 2 := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat, hgam, div_one, Real.sq_sqrt Real.pi_pos.le]
    rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr₁,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]; ring
  rw [hvol_cb, hvol_b]; ring

/-- Two-dimensional Lebesgue integral upper bound for `(psiProd 2 n δ).re` when `0 ≤ δ < 1 / 2`. -/
theorem volume_psiProd_two_le (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∫ σ : EuclideanLatticeConfig 2 n, (psiProd 2 n δ σ).re ≤
      (Real.pi * ((1 + δ) ^ 2 - (1 / 2 - δ) ^ 2)) ^ n := by
  let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (annulusSet 2 (1 / 2 - δ) (1 + δ)).indicator (fun _ ↦ (1 : ℝ))
  let g : EuclideanLatticeConfig 2 n → ℝ :=
    fun σ ↦ ∏ l : Fin n, h (sigmaVec σ l.succ - sigmaVec σ l.castSucc)
  have h_meas_lt : MeasureTheory.volume (annulusSet 2 (1 / 2 - δ) (1 + δ)) < ⊤ :=
    (MeasureTheory.measure_mono Set.sdiff_subset).trans_lt MeasureTheory.measure_closedBall_lt_top
  have h_int : MeasureTheory.Integrable h MeasureTheory.volume :=
    (MeasureTheory.integrableOn_const h_meas_lt.ne).integrable_indicator
      (measurableSet_annulusSet 2 _ _)
  have hprod_int : MeasureTheory.Integrable
      (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ∏ l : Fin n, h (y l)) MeasureTheory.volume :=
    MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ h) (fun _ ↦ h_int)
  let Φ : EuclideanLatticeConfig 2 n ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    (partialSumEuclideanEquiv 2 n).toHomeomorph.toMeasurableEquiv.symm.trans (sliceEquiv 2 n)
  have hmp_Φ : MeasureTheory.MeasurePreserving Φ MeasureTheory.volume MeasureTheory.volume :=
    (volume_preserving_sliceEquiv 2 n).comp (volume_preserving_partialSum 2 n).symm
  have hg_eq : g = (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ∏ l : Fin n, h (y l)) ∘ Φ := by
    ext σ; change (∏ l : Fin n, h (sigmaVec σ l.succ - sigmaVec σ l.castSucc)) =
      ∏ l : Fin n, h (sliceEquiv 2 n ((partialSumEuclideanEquiv 2 n).symm σ) l)
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hsub := sigmaVec_partialSumEuclideanEquiv_sub 2 n
      ((partialSumEuclideanEquiv 2 n).symm σ) l
    rw [(partialSumEuclideanEquiv 2 n).apply_symm_apply σ] at hsub; rw [hsub]; rfl
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume := by
    rw [hg_eq]; exact (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).mpr hprod_int
  have hf_int : MeasureTheory.Integrable
      (fun σ : EuclideanLatticeConfig 2 n ↦ (psiProd 2 n δ σ).re) MeasureTheory.volume :=
    Complex.reCLM.integrable_comp (integrable_psiProd 2 n δ hδ0)
  have hle : ∀ σ : EuclideanLatticeConfig 2 n, (psiProd 2 n δ σ).re ≤ g σ := by
    intro σ; rw [psiProd_re_eq_prod_re]
    let stepPair : Fin n → OrderedPair n := fun l ↦ ⟨(l.castSucc, l.succ), Fin.castSucc_lt_succ⟩
    have hinj : Function.Injective stepPair := fun l₁ l₂ h12 ↦
      Fin.succ_inj.mp (congrArg (fun p : OrderedPair n ↦ p.1.2) h12)
    let s₁ : Finset (OrderedPair n) := Finset.univ.image stepPair
    rw [← Finset.prod_sdiff (Finset.subset_univ s₁)]
    have hrest : (∏ p ∈ Finset.univ \ s₁, (psiFactor 2 n δ p.1.1 p.1.2 σ).re) ≤ 1 := by
      simpa using prod_nonneg_le_prod (Finset.univ \ s₁)
        (fun p ↦ (psiFactor 2 n δ p.1.1 p.1.2 σ).re) (fun _ ↦ 1)
        (fun p _ ↦ psiFactor_re_nonneg 2 n δ p.1.1 p.1.2 σ)
        (fun p _ ↦ psiFactor_re_le_one 2 n δ p.1.1 p.1.2 σ)
    have hstep_nonneg : 0 ≤ ∏ p ∈ s₁, (psiFactor 2 n δ p.1.1 p.1.2 σ).re :=
      Finset.prod_nonneg fun p _ ↦ psiFactor_re_nonneg 2 n δ p.1.1 p.1.2 σ
    calc (∏ p ∈ Finset.univ \ s₁, (psiFactor 2 n δ p.1.1 p.1.2 σ).re) *
          (∏ p ∈ s₁, (psiFactor 2 n δ p.1.1 p.1.2 σ).re)
        ≤ 1 * (∏ p ∈ s₁, (psiFactor 2 n δ p.1.1 p.1.2 σ).re) :=
          mul_le_mul_of_nonneg_right hrest hstep_nonneg
      _ = ∏ l : Fin n, (psiFactor 2 n δ l.castSucc l.succ σ).re := by
          rw [one_mul, Finset.prod_image (fun l₁ _ l₂ _ h12 ↦ hinj h12)]
      _ ≤ g σ := by
          refine prod_nonneg_le_prod Finset.univ
            (fun l ↦ (psiFactor 2 n δ l.castSucc l.succ σ).re)
            (fun l ↦ h (sigmaVec σ l.succ - sigmaVec σ l.castSucc))
            (fun l _ ↦ psiFactor_re_nonneg 2 n δ l.castSucc l.succ σ) fun (l : Fin n) _ ↦ ?_
          simp only [psiFactor, Fin.castSucc_lt_succ, reduceIte]
          have hsub_eq : ((l.succ : ℝ) - (l.castSucc : ℝ) + δ) = 1 + δ := by
            simp [Fin.val_castSucc]
          rw [hsub_eq]
          let v : EuclideanSpace ℝ (Fin 2) := sigmaVec σ l.succ - sigmaVec σ l.castSucc
          let z₁ : ℂ := (annulusSet 2 (1 / 2 - δ) (1 + δ)).indicator (fun _ ↦ (1 : ℂ)) v
          let z₂ : ℂ := ∏ m : Fin n, if m.succ = l.succ then 1 else ∏ a : Fin 2,
            (Set.Icc (-((m : ℝ) + 1 + δ)) ((m : ℝ) + 1 + δ)).indicator
              (fun _ ↦ (1 : ℂ)) (σ (a, m))
          have hz₂_01 : z₂ = 0 ∨ z₂ = 1 := zero_or_one_prod Finset.univ _ fun m _ ↦ by
            split_ifs
            · exact Or.inr rfl
            · exact zero_or_one_prod Finset.univ _ fun a _ ↦ zero_or_one_indicator _ _
          have hz₂_im : z₂.im = 0 := by rcases hz₂_01 with h0 | h1 <;> [simp [h0]; simp [h1]]
          have hz₂_re : z₂.re ≤ 1 := by rcases hz₂_01 with h0 | h1 <;> [simp [h0]; simp [h1]]
          have hz₁_re : z₁.re = h v := by
            dsimp only [z₁, h]
            by_cases hm : v ∈ annulusSet 2 (1 / 2 - δ) (1 + δ)
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; simp
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]; simp
          change (z₁ * z₂).re ≤ h v
          rw [Complex.mul_re, hz₂_im, mul_zero, sub_zero, hz₁_re]
          exact mul_le_of_le_one_right (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hz₂_re
  calc ∫ σ : EuclideanLatticeConfig 2 n, (psiProd 2 n δ σ).re
      ≤ ∫ σ : EuclideanLatticeConfig 2 n, g σ := MeasureTheory.integral_mono hf_int hg_int hle
    _ = ∫ y : Fin n → EuclideanSpace ℝ (Fin 2), ∏ l : Fin n, h (y l) := by
          rw [hg_eq]; exact hmp_Φ.integral_comp'
            (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ∏ l : Fin n, h (y l))
    _ = (∫ v : EuclideanSpace ℝ (Fin 2), h v) ^ n := by
          rw [MeasureTheory.integral_fintype_prod_volume_eq_pow h, Fintype.card_fin]
    _ = (Real.pi * ((1 + δ) ^ 2 - (1 / 2 - δ) ^ 2)) ^ n := by
          rw [integral_annulus_two_eq (1 / 2 - δ) (1 + δ) (by linarith) (by linarith)]

/-- Two-dimensional Lebesgue integral upper bound at `δ = 0`:
`∫ σ, (psiProd 2 n 0 σ).re ≤ (3 * Real.pi / 4) ^ n`. -/
theorem volume_psiProd_two_zero_le (n : ℕ) :
    ∫ σ : EuclideanLatticeConfig 2 n, (psiProd 2 n 0 σ).re ≤ (3 * Real.pi / 4) ^ n := by
  have h := volume_psiProd_two_le n 0 le_rfl (by norm_num)
  have heq : Real.pi * ((1 + (0 : ℝ)) ^ 2 - (1 / 2 - (0 : ℝ)) ^ 2) = 3 * Real.pi / 4 := by ring
  rwa [heq] at h

/-- Two-dimensional Lebesgue integral upper bound `4 * (3 * Real.pi / 4) ^ (n - 1)` for `1 ≤ n`. -/
theorem volume_psiProd_two_zero_le_four_mul (n : ℕ) (hn : 1 ≤ n) :
    ∫ σ : EuclideanLatticeConfig 2 n, (psiProd 2 n 0 σ).re ≤
      4 * (3 * Real.pi / 4) ^ (n - 1) := by
  have h0 := volume_psiProd_two_zero_le n
  have hpow : (3 * Real.pi / 4) ^ n = (3 * Real.pi / 4) * (3 * Real.pi / 4) ^ (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, pow_succ']
  have hle4 : 3 * Real.pi / 4 ≤ 4 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2; linarith
  have hnonneg : 0 ≤ (3 * Real.pi / 4) ^ (n - 1) := by positivity [Real.pi_pos]
  calc ∫ σ : EuclideanLatticeConfig 2 n, (psiProd 2 n 0 σ).re
      ≤ (3 * Real.pi / 4) ^ n := h0
    _ = (3 * Real.pi / 4) * (3 * Real.pi / 4) ^ (n - 1) := hpow
    _ ≤ 4 * (3 * Real.pi / 4) ^ (n - 1) := mul_le_mul_of_nonneg_right hle4 hnonneg

end Papers.arxiv_2504_13093
