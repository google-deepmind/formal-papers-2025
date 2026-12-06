module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Shyntar, Thomas Hillen, "First
   and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut
   Distributions", arXiv:2503.09851 (v1), https://arxiv.org/abs/2503.09851. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2503_09851.Peanut
public import Papers.arxiv_2503_09851.VonMisesFisher

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Diffusion Tensor Eigenvalues, Fractional Anisotropy, and Anisotropy Ratio

This module formalizes the velocity-jump diffusion tensor $\mathbb{D} = \frac{s^2}{\mu}\Var[q]$,
the two- and three-dimensional fractional anisotropy indices $\mathrm{FA}_2$ and $\mathrm{FA}_3$,
the anisotropy ratio $R$, and their explicit evaluations, uniform bounds, and asymptotic limits for
the $n$-dimensional peanut and bimodal von Mises–Fisher distributions.

## Main declarations

* `Papers.arxiv_2503_09851.diffusionTensor`: the diffusion tensor $\frac{s^2}{\mu}\Var[q]$ of a
  spherical turning distribution $q$.
* `Papers.arxiv_2503_09851.fractionalAnisotropy2`,
  `Papers.arxiv_2503_09851.fractionalAnisotropy3`, and
  `Papers.arxiv_2503_09851.anisotropyRatio`: the fractional anisotropy indices in dimensions $2$
  and $3$ and the maximal-to-minimal eigenvalue ratio $R$.
* `Papers.arxiv_2503_09851.diffusionTensor_peanut`,
  `Papers.arxiv_2503_09851.eigenvalues_diffusionTensor_peanut`,
  `Papers.arxiv_2503_09851.fractionalAnisotropy2_peanut`,
  `Papers.arxiv_2503_09851.fractionalAnisotropy3_peanut`, and
  `Papers.arxiv_2503_09851.anisotropyRatio_peanut`: diffusion tensor, eigenvalues, and uniform
  anisotropy bounds $\mathrm{FA}_2 \le 2/\sqrt{10}$, $\mathrm{FA}_3 \le 2/\sqrt{11}$, and
  $1 \le R \le 3$ for the $n$-dimensional peanut distribution.
* `Papers.arxiv_2503_09851.biVmfAlpha`, `Papers.arxiv_2503_09851.biVmfBeta`,
  `Papers.arxiv_2503_09851.diffusionTensor_bimodalVonMisesFisher`,
  `Papers.arxiv_2503_09851.eigenvalues_diffusionTensor_bimodalVonMisesFisher`,
  `Papers.arxiv_2503_09851.fractionalAnisotropy2_bimodalVonMisesFisher`,
  `Papers.arxiv_2503_09851.fractionalAnisotropy3_bimodalVonMisesFisher`,
  `Papers.arxiv_2503_09851.anisotropyRatio_bimodalVonMisesFisher`, and the small- and
  large-concentration limit theorems `tendsto_biVmfAlpha_nhdsGT`, `tendsto_biVmfBeta_nhdsGT`,
  `tendsto_biVmfAlpha_atTop`, `tendsto_biVmfBeta_atTop`,
  `tendsto_anisotropyRatio_bimodalVonMisesFisher_nhdsGT`,
  `tendsto_anisotropyRatio_bimodalVonMisesFisher_atTop`,
  `tendsto_fractionalAnisotropy2_bimodalVonMisesFisher_nhdsGT`,
  `tendsto_fractionalAnisotropy2_bimodalVonMisesFisher_atTop`,
  `tendsto_fractionalAnisotropy3_bimodalVonMisesFisher_nhdsGT`, and
  `tendsto_fractionalAnisotropy3_bimodalVonMisesFisher_atTop`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2503.09851v1`), Section 4:
* Definition 4.1 (`main.tex:445-452`).
* Definition 4.2 (`main.tex:458-481`).
* Lemma 4.3 (`main.tex:484-511`).
* Theorem 4.4 (`main.tex:517-583`).

## Formalization Notes

* In Eq. (36) (`main.tex:495`), the first squared term in the numerator is printed as
  $(2\hat{\lambda}_1 + \hat{\lambda}_2 - \hat{\lambda}_3)^2$; from
  $\lambda_1 - \bar{\lambda} = \frac{2s^2}{3\mu(n+2)\mathrm{tr}(A)}
  (2\hat{\lambda}_1 - \hat{\lambda}_2 - \hat{\lambda}_3)$ (`main.tex:469, 491`), the sign before
  $\hat{\lambda}_2$ is minus, namely $(2\hat{\lambda}_1 - \hat{\lambda}_2 - \hat{\lambda}_3)^2$.
* In the large-$k$ limit of $\beta(k)$ (`main.tex:568`), the right-hand side is printed as $1$
  instead of $s^2/\mu$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter Topology Polynomial
open scoped ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2503_09851

section Definitions

/-- Definition 4.1: the diffusion tensor
$\mathbb{D} = \frac{s^2}{\mu} \mathrm{Var}[q]$ of a velocity-jump process with speed $s$,
turning rate $\mu$, and spherical turning distribution $q$ on $\mathbb{S}^{n-1}$. -/
@[expose, nolint defsWithUnderscore] def diffusionTensor {n : ℕ} (s μ : ℝ)
    (q : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Matrix (Fin n) (Fin n) ℝ :=
  (s ^ 2 / μ) •
    TauCeti.covMatrix (q.map ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      EuclideanSpace ℝ (Fin n)))

@[simp]
theorem diffusionTensor_def {n : ℕ} (s μ : ℝ)
    (q : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    diffusionTensor s μ q =
      (s ^ 2 / μ) •
        TauCeti.covMatrix (q.map ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Every diffusion tensor `diffusionTensor s μ q` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_diffusionTensor {n : ℕ} (s μ : ℝ)
    (q : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    (diffusionTensor s μ q).IsHermitian := by
  ext i j
  simp only [diffusionTensor_def, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    star_trivial, TauCeti.covMatrix_apply, covariance_comm]

/-- Definition 4.2(1): the two-dimensional fractional anisotropy
$\mathrm{FA}_2 = \sqrt{\frac{2[(\lambda_1 - \bar{\lambda})^2 + (\lambda_2 - \bar{\lambda})^2]}
{\lambda_1^2 + \lambda_2^2}}$ of a symmetric $2 \times 2$ tensor `D`. -/
@[expose, nolint defsWithUnderscore] def fractionalAnisotropy2
    {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsHermitian) : ℝ :=
  let l₁ := hD.eigenvalues 0
  let l₂ := hD.eigenvalues 1
  let lbar := (l₁ + l₂) / 2
  Real.sqrt (2 * ((l₁ - lbar) ^ 2 + (l₂ - lbar) ^ 2) / (l₁ ^ 2 + l₂ ^ 2))

/-- Definition 4.2(2): the three-dimensional fractional anisotropy
$\mathrm{FA}_3 = \sqrt{\frac{3[(\lambda_1 - \bar{\lambda})^2 + (\lambda_2 - \bar{\lambda})^2
+ (\lambda_3 - \bar{\lambda})^2]}{2(\lambda_1^2 + \lambda_2^2 + \lambda_3^2)}}$ of a symmetric
$3 \times 3$ tensor `D`. -/
@[expose, nolint defsWithUnderscore] def fractionalAnisotropy3
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsHermitian) : ℝ :=
  let l₁ := hD.eigenvalues 0
  let l₂ := hD.eigenvalues 1
  let l₃ := hD.eigenvalues 2
  let lbar := (l₁ + l₂ + l₃) / 3
  Real.sqrt (3 * ((l₁ - lbar) ^ 2 + (l₂ - lbar) ^ 2 + (l₃ - lbar) ^ 2) /
    (2 * (l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2)))

/-- Definition 4.2(3): the anisotropy ratio
$R = \frac{\max\{\text{eigenvalues of } D\}}{\min\{\text{eigenvalues of } D\}}$ of a symmetric
$n \times n$ tensor `D` ($n \ge 1$). -/
@[expose, nolint defsWithUnderscore] def anisotropyRatio {n : ℕ} [NeZero n]
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsHermitian) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty hD.eigenvalues) /
    (Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues)

end Definitions

section SpectralHelpers

private lemma multiset_eigenvalues_of_charpoly {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsHermitian) (d : Fin n → ℝ)
    (hchar : D.charpoly = ∏ i : Fin n, (X - C (d i))) :
    Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have h1 : D.charpoly.roots = Multiset.map (RCLike.ofReal ∘ hD.eigenvalues) Finset.univ.val :=
    hD.roots_charpoly_eq_eigenvalues
  rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Polynomial.X_sub_C_ne_zero (d i))] at h1
  simpa [Function.comp_def] using h1.symm

private lemma charpoly_affine_of_isHermitian {n : ℕ} (a b : ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • A).charpoly =
      ∏ i : Fin n, (X - C (a + b * hA.eigenvalues i)) := by
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let diagA := Matrix.diagonal (fun i : Fin n ↦ hA.eigenvalues i)
  let diagD := Matrix.diagonal (fun i : Fin n ↦ a + b * hA.eigenvalues i)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * diagA * star U := by
    simpa [U, diagA, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA.spectral_theorem
  have hdiag_eq : a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • diagA = diagD := by
    ext i j
    simp only [diagA, diagD, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hconj : a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • A = U * diagD * star U := by
    rw [← hdiag_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, hspec]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hstar_U, Matrix.one_mul,
    Matrix.charpoly_diagonal]

private lemma charpoly_rankOne_update {n : ℕ} [NeZero n] (α β : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (α • (1 : Matrix (Fin n) (Fin n) ℝ) +
      β • Matrix.vecMulVec (u : EuclideanSpace ℝ (Fin n)).ofLp
        (u : EuclideanSpace ℝ (Fin n)).ofLp).charpoly =
      ∏ j : Fin n, (X - C (if j = 0 then α + β else α)) := by
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  let v₀ : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ if j = 0 then (u : EuclideanSpace ℝ (Fin n)) else 0
  have hv₀ : Orthonormal ℝ (({(0 : Fin n)} : Set (Fin n)).domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [v₀, hu_norm]
  obtain ⟨b, hb⟩ := hv₀.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = (u : EuclideanSpace ℝ (Fin n)) := by
    have h0 := hb 0 (Set.mem_singleton 0)
    simpa [v₀] using h0
  let U_unit := (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  have hU_mul : U * star U = 1 := by
    simpa [U] using Unitary.coe_mul_star_self ⟨U, U_unit⟩
  have hstar_U : star U * U = 1 := by
    simpa [U] using Unitary.coe_star_mul_self ⟨U, U_unit⟩
  have hU_entry (r j : Fin n) : U r j = (b j) r := by
    simp [U, Module.Basis.toMatrix_apply]
  let diagM := Matrix.diagonal (fun j : Fin n ↦ if j = 0 then α + β else α)
  have hconj : α • (1 : Matrix (Fin n) (Fin n) ℝ) +
      β • Matrix.vecMulVec (u : EuclideanSpace ℝ (Fin n)).ofLp
        (u : EuclideanSpace ℝ (Fin n)).ofLp = U * diagM * star U := by
    ext r c
    have horth : ∑ j : Fin n, U r j * U c j = (1 : Matrix (Fin n) (Fin n) ℝ) r c := by
      have h := congrFun (congrFun hU_mul r) c
      simpa [Matrix.mul_apply, Matrix.star_apply, star_trivial] using h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, diagM, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial]
    have hsum : (∑ j : Fin n, (∑ j_1 : Fin n, U r j_1 *
        if j_1 = j then (if j_1 = 0 then α + β else α) else 0) * U c j) =
        α * (∑ j : Fin n, U r j * U c j) + β * (U r 0 * U c 0) := by
      have h1 : ∀ j : Fin n, (∑ j_1 : Fin n, U r j_1 *
          if j_1 = j then (if j_1 = 0 then α + β else α) else 0) * U c j =
          (if j = 0 then α + β else α) * (U r j * U c j) := by
        intro j
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs <;> ring
      simp_rw [h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin n),
          (if x = 0 then α + β else α) * (U r x * U c x) =
          ∑ x ∈ Finset.univ.erase (0 : Fin n), α * (U r x * U c x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        rw [ite_eq_right]
        exact fun h ↦ absurd h hx0
      rw [hrest]
      simp only [← Finset.mul_sum]
      ring
    rw [hsum, horth, Matrix.one_apply, hU_entry r 0, hU_entry c 0, hb0]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hstar_U, Matrix.one_mul,
    Matrix.charpoly_diagonal]

private lemma fractionalAnisotropy2_of_multiset {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.IsHermitian) {a b : ℝ}
    (hm : Multiset.map hD.eigenvalues Finset.univ.val = {a, b}) :
    let lbar := (a + b) / 2
    fractionalAnisotropy2 hD =
      Real.sqrt (2 * ((a - lbar) ^ 2 + (b - lbar) ^ 2) / (a ^ 2 + b ^ 2)) := by
  have hsum : hD.eigenvalues 0 + hD.eigenvalues 1 = a + b := by
    have hs := congrArg Multiset.sum hm
    have hu : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
    rw [hu] at hs
    simpa [add_assoc] using hs
  have hsq : hD.eigenvalues 0 ^ 2 + hD.eigenvalues 1 ^ 2 = a ^ 2 + b ^ 2 := by
    have hs := congrArg (fun m : Multiset ℝ ↦ (m.map (fun x ↦ x ^ 2)).sum) hm
    have hu : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
    rw [hu] at hs
    simpa [add_assoc] using hs
  dsimp only [fractionalAnisotropy2]
  congr 1
  have hnum : (hD.eigenvalues 0 - (hD.eigenvalues 0 + hD.eigenvalues 1) / 2) ^ 2 +
      (hD.eigenvalues 1 - (hD.eigenvalues 0 + hD.eigenvalues 1) / 2) ^ 2 =
      (a - (a + b) / 2) ^ 2 + (b - (a + b) / 2) ^ 2 := by
    rw [hsum]
    have hdiff : ∀ x y : ℝ,
        (x - (a + b) / 2) ^ 2 + (y - (a + b) / 2) ^ 2 =
          (x ^ 2 + y ^ 2) - 2 * ((a + b) / 2) * (x + y) +
            2 * ((a + b) / 2) ^ 2 := fun x y ↦ by ring
    rw [hdiff, hdiff, hsum, hsq]
  rw [hnum, hsq]

private lemma fractionalAnisotropy3_of_multiset {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D.IsHermitian) {a b c : ℝ}
    (hm : Multiset.map hD.eigenvalues Finset.univ.val = {a, b, c}) :
    let lbar := (a + b + c) / 3
    fractionalAnisotropy3 hD =
      Real.sqrt (3 * ((a - lbar) ^ 2 + (b - lbar) ^ 2 + (c - lbar) ^ 2) /
        (2 * (a ^ 2 + b ^ 2 + c ^ 2))) := by
  have hsum : hD.eigenvalues 0 + hD.eigenvalues 1 + hD.eigenvalues 2 = a + b + c := by
    have hs := congrArg Multiset.sum hm
    have hu : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
    rw [hu] at hs
    simpa [add_assoc] using hs
  have hsq : hD.eigenvalues 0 ^ 2 + hD.eigenvalues 1 ^ 2 + hD.eigenvalues 2 ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 := by
    have hs := congrArg (fun m : Multiset ℝ ↦ (m.map (fun x ↦ x ^ 2)).sum) hm
    have hu : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
    rw [hu] at hs
    simpa [add_assoc] using hs
  dsimp only [fractionalAnisotropy3]
  congr 1
  have hnum :
      (hD.eigenvalues 0 - (hD.eigenvalues 0 + hD.eigenvalues 1 + hD.eigenvalues 2) / 3) ^ 2 +
      (hD.eigenvalues 1 - (hD.eigenvalues 0 + hD.eigenvalues 1 + hD.eigenvalues 2) / 3) ^ 2 +
      (hD.eigenvalues 2 - (hD.eigenvalues 0 + hD.eigenvalues 1 + hD.eigenvalues 2) / 3) ^ 2 =
      (a - (a + b + c) / 3) ^ 2 + (b - (a + b + c) / 3) ^ 2 + (c - (a + b + c) / 3) ^ 2 := by
    rw [hsum]
    have hdiff : ∀ x y z : ℝ,
        (x - (a + b + c) / 3) ^ 2 + (y - (a + b + c) / 3) ^ 2 + (z - (a + b + c) / 3) ^ 2 =
          (x ^ 2 + y ^ 2 + z ^ 2) - 2 * ((a + b + c) / 3) * (x + y + z) +
            3 * ((a + b + c) / 3) ^ 2 := fun x y z ↦ by ring
    rw [hdiff, hdiff, hsum, hsq]
  rw [hnum, hsq]

end SpectralHelpers

section PeanutAnisotropy

/-- Lemma 4.3 (Eq. (34)): for a symmetric positive
definite matrix $A$, the diffusion tensor of the $n$-dimensional peanut distribution is
$\mathbb{D} = \frac{s^2}{\mu(n+2)}\mathbb{I} + \frac{2s^2}{\mu(n+2)\mathrm{tr}(A)}A$. -/
theorem diffusionTensor_peanut {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    diffusionTensor s μ (peanutMeasure A) =
      (s ^ 2 / (μ * ((n : ℝ) + 2))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 * s ^ 2 / (μ * ((n : ℝ) + 2) * A.trace)) • A := by
  have hsymm : Aᵀ = A := hA.isHermitian.eq
  have hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x) :=
    fun _ hx ↦ hA.dotProduct_mulVec_pos hx
  rw [diffusionTensor_def, covMatrix_peanutMeasure hn hpos, hsymm, ← two_smul ℝ A, smul_add,
    smul_smul, smul_smul, smul_smul]
  congr 2 <;> simp only [div_eq_mul_inv, mul_inv] <;> ring

/-- Lemma 4.3: the multiset of eigenvalues of the peanut diffusion tensor
`diffusionTensor s μ (peanutMeasure A)` coincides with
$\lambda_i = \frac{s^2}{\mu(n+2)}\left(1 + \frac{2\hat{\lambda}_i}{\mathrm{tr}(A)}\right)$
where $\hat{\lambda}_i$ are the eigenvalues of $A$. -/
theorem eigenvalues_diffusionTensor_peanut {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Multiset.map (isHermitian_diffusionTensor s μ (peanutMeasure A)).eigenvalues Finset.univ.val =
      Multiset.map
        (fun i : Fin n ↦
          (s ^ 2 / (μ * ((n : ℝ) + 2))) * (1 + 2 * hA.isHermitian.eigenvalues i / A.trace))
        Finset.univ.val := by
  have hD : diffusionTensor s μ (peanutMeasure A) =
      (s ^ 2 / (μ * ((n : ℝ) + 2))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 * s ^ 2 / (μ * ((n : ℝ) + 2) * A.trace)) • A :=
    diffusionTensor_peanut hn s μ hA
  refine multiset_eigenvalues_of_charpoly (isHermitian_diffusionTensor s μ (peanutMeasure A)) _ ?_
  rw [hD, charpoly_affine_of_isHermitian _ _ hA.isHermitian]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Lemma 4.3 (Eq. (35)): in dimension $n = 2$, for $s \ne 0$,
$\mu > 0$, and positive definite $A$ with eigenvalues $\hat{\lambda}_1, \hat{\lambda}_2$,
$0 \le \mathrm{FA}_2 = 2|\hat{\lambda}_1 - \hat{\lambda}_2|
\sqrt{\frac{1}{(\mathrm{tr}(A) + 2\hat{\lambda}_1)^2 +
(\mathrm{tr}(A) + 2\hat{\lambda}_2)^2}} \le \frac{2}{\sqrt{10}}$. -/
theorem fractionalAnisotropy2_peanut {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    let l₁ := hA.isHermitian.eigenvalues 0
    let l₂ := hA.isHermitian.eigenvalues 1
    let fa := fractionalAnisotropy2 (isHermitian_diffusionTensor s μ (peanutMeasure A))
    0 ≤ fa ∧
      fa = 2 * |l₁ - l₂| *
        Real.sqrt (1 / ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2)) ∧
      fa ≤ 2 / Real.sqrt 10 := by
  have hmult := eigenvalues_diffusionTensor_peanut (by decide : 1 ≤ 2) s μ hA
  have hu : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  rw [hu] at hmult
  have hfa := fractionalAnisotropy2_of_multiset
    (isHermitian_diffusionTensor s μ (peanutMeasure A)) hmult
  set l₁ := hA.isHermitian.eigenvalues 0
  set l₂ := hA.isHermitian.eigenvalues 1
  have hl₁_pos : 0 < l₁ := hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA 0
  have hl₂_pos : 0 < l₂ := hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA 1
  have htr : A.trace = l₁ + l₂ := by
    simpa [l₁, l₂, Fin.sum_univ_two] using hA.isHermitian.trace_eq_sum_eigenvalues
  have htr_pos : 0 < A.trace := by linarith
  have hc_pos : 0 < s ^ 2 / (μ * ((2 : ℕ) + 2)) := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    positivity
  have hD_pos : 0 < (A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 := by positivity
  set c := s ^ 2 / (μ * ((2 : ℕ) + 2))
  set a := c * (1 + 2 * l₁ / A.trace)
  set b := c * (1 + 2 * l₂ / A.trace)
  have halg : 2 * ((a - (a + b) / 2) ^ 2 + (b - (a + b) / 2) ^ 2) / (a ^ 2 + b ^ 2) =
      4 * (l₁ - l₂) ^ 2 * (1 / ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2)) := by
    dsimp only [a, b]
    have ha_ne : (A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 ≠ 0 := hD_pos.ne'
    have hnum_ne : (c * (1 + 2 * l₁ / A.trace)) ^ 2 + (c * (1 + 2 * l₂ / A.trace)) ^ 2 ≠ 0 := by
      have h1 : 0 < c * (1 + 2 * l₁ / A.trace) := by positivity
      positivity
    field_simp [htr_pos.ne', hc_pos.ne', ha_ne, hnum_ne]
    ring
  have hformula : fractionalAnisotropy2 (isHermitian_diffusionTensor s μ (peanutMeasure A)) =
      2 * |l₁ - l₂| * Real.sqrt (1 / ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2)) := by
    rw [hfa, halg, Real.sqrt_mul (by positivity)]
    have h4 : Real.sqrt (4 * (l₁ - l₂) ^ 2) = 2 * |l₁ - l₂| := by
      have hsq : 4 * (l₁ - l₂) ^ 2 = (2 * |l₁ - l₂|) ^ 2 := by
        calc 4 * (l₁ - l₂) ^ 2 = 4 * |l₁ - l₂| ^ 2 := by rw [sq_abs]
          _ = (2 * |l₁ - l₂|) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [h4]
  refine ⟨Real.sqrt_nonneg _, hformula, ?_⟩
  rw [hformula]
  have hbound_sq : (2 * |l₁ - l₂| *
      Real.sqrt (1 / ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2))) ^ 2 ≤
      (2 / Real.sqrt 10) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    have hsq_abs : (2 * |l₁ - l₂|) ^ 2 = 4 * (l₁ - l₂) ^ 2 := by
      calc (2 * |l₁ - l₂|) ^ 2 = 4 * |l₁ - l₂| ^ 2 := by ring
        _ = 4 * (l₁ - l₂) ^ 2 := by rw [sq_abs]
    rw [hsq_abs, mul_one_div, div_le_div_iff₀ hD_pos (by norm_num)]
    have hdiff : 4 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2) -
        4 * (l₁ - l₂) ^ 2 * 10 = 128 * (l₁ * l₂) := by
      rw [htr]
      ring
    have hprod : 0 ≤ 128 * (l₁ * l₂) := by positivity
    linarith
  have hnonneg_lhs : 0 ≤ 2 * |l₁ - l₂| *
      Real.sqrt (1 / ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2)) := by positivity
  have hnonneg_rhs : 0 ≤ 2 / Real.sqrt 10 := by positivity
  nlinarith

/-- Lemma 4.3 (Eq. (36), repaired sign): in dimension $n = 3$, for
$s \ne 0$, $\mu > 0$, and positive definite $A$ with eigenvalues
$\hat{\lambda}_1, \hat{\lambda}_2, \hat{\lambda}_3$,
$0 \le \mathrm{FA}_3 = \sqrt{\frac{2[(2\hat{\lambda}_1 - \hat{\lambda}_2 - \hat{\lambda}_3)^2 +
(2\hat{\lambda}_2 - \hat{\lambda}_1 - \hat{\lambda}_3)^2 +
(2\hat{\lambda}_3 - \hat{\lambda}_1 - \hat{\lambda}_2)^2]}
{3[(\mathrm{tr}(A) + 2\hat{\lambda}_1)^2 + (\mathrm{tr}(A) + 2\hat{\lambda}_2)^2 +
(\mathrm{tr}(A) + 2\hat{\lambda}_3)^2]}} \le \frac{2}{\sqrt{11}}$. -/
theorem fractionalAnisotropy3_peanut {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    let l₁ := hA.isHermitian.eigenvalues 0
    let l₂ := hA.isHermitian.eigenvalues 1
    let l₃ := hA.isHermitian.eigenvalues 2
    let fa := fractionalAnisotropy3 (isHermitian_diffusionTensor s μ (peanutMeasure A))
    0 ≤ fa ∧
      fa = Real.sqrt (2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 +
          (2 * l₃ - l₁ - l₂) ^ 2) /
        (3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 + (A.trace + 2 * l₃) ^ 2))) ∧
      fa ≤ 2 / Real.sqrt 11 := by
  have hmult := eigenvalues_diffusionTensor_peanut (by decide : 1 ≤ 3) s μ hA
  have hu : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
  rw [hu] at hmult
  have hfa := fractionalAnisotropy3_of_multiset
    (isHermitian_diffusionTensor s μ (peanutMeasure A)) hmult
  set l₁ := hA.isHermitian.eigenvalues 0
  set l₂ := hA.isHermitian.eigenvalues 1
  set l₃ := hA.isHermitian.eigenvalues 2
  have hl₁_pos : 0 < l₁ := hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA 0
  have hl₂_pos : 0 < l₂ := hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA 1
  have hl₃_pos : 0 < l₃ := hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA 2
  have htr : A.trace = l₁ + l₂ + l₃ := by
    simpa [l₁, l₂, l₃, Fin.sum_univ_three, add_assoc] using
      hA.isHermitian.trace_eq_sum_eigenvalues
  have htr_pos : 0 < A.trace := by linarith
  have hc_pos : 0 < s ^ 2 / (μ * ((3 : ℕ) + 2)) := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    positivity
  have hD_pos : 0 < 3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 +
      (A.trace + 2 * l₃) ^ 2) := by positivity
  set c := s ^ 2 / (μ * ((3 : ℕ) + 2))
  set a := c * (1 + 2 * l₁ / A.trace)
  set b := c * (1 + 2 * l₂ / A.trace)
  set d := c * (1 + 2 * l₃ / A.trace)
  have halg : 3 * ((a - (a + b + d) / 3) ^ 2 + (b - (a + b + d) / 3) ^ 2 +
      (d - (a + b + d) / 3) ^ 2) / (2 * (a ^ 2 + b ^ 2 + d ^ 2)) =
      2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 + (2 * l₃ - l₁ - l₂) ^ 2) /
        (3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 + (A.trace + 2 * l₃) ^ 2)) := by
    dsimp only [a, b, d]
    have hden_ne : 2 * ((c * (1 + 2 * l₁ / A.trace)) ^ 2 + (c * (1 + 2 * l₂ / A.trace)) ^ 2 +
        (c * (1 + 2 * l₃ / A.trace)) ^ 2) ≠ 0 := by
      have h1 : 0 < c * (1 + 2 * l₁ / A.trace) := by positivity
      positivity
    field_simp [htr_pos.ne', hc_pos.ne', hD_pos.ne', hden_ne]
    rw [htr]
    ring
  have hformula : fractionalAnisotropy3 (isHermitian_diffusionTensor s μ (peanutMeasure A)) =
      Real.sqrt (2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 +
          (2 * l₃ - l₁ - l₂) ^ 2) /
        (3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 + (A.trace + 2 * l₃) ^ 2))) := by
    rw [hfa, halg]
  refine ⟨Real.sqrt_nonneg _, hformula, ?_⟩
  rw [hformula]
  have hbound_sq : Real.sqrt (2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 +
      (2 * l₃ - l₁ - l₂) ^ 2) /
      (3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 + (A.trace + 2 * l₃) ^ 2))) ^ 2 ≤
      (2 / Real.sqrt 11) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num),
      div_le_div_iff₀ hD_pos (by norm_num)]
    have hdiff : 4 * (3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 +
        (A.trace + 2 * l₃) ^ 2)) -
        2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 + (2 * l₃ - l₁ - l₂) ^ 2) * 11 =
        300 * (l₁ * l₂ + l₂ * l₃ + l₃ * l₁) := by
      rw [htr]
      ring
    have hprod : 0 ≤ 300 * (l₁ * l₂ + l₂ * l₃ + l₃ * l₁) := by positivity
    linarith
  have hnonneg_rhs : 0 ≤ 2 / Real.sqrt 11 := by positivity
  nlinarith [Real.sqrt_nonneg (2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 +
    (2 * l₃ - l₁ - l₂) ^ 2) /
    (3 * ((A.trace + 2 * l₁) ^ 2 + (A.trace + 2 * l₂) ^ 2 + (A.trace + 2 * l₃) ^ 2)))]

/-- Lemma 4.3: in any dimension $n \ge 1$, for $s \ne 0$, $\mu > 0$, and
positive definite $A$, the anisotropy ratio of the peanut diffusion tensor satisfies
$1 \le R = \frac{\mathrm{tr}(A) + 2\max_i \hat{\lambda}_i}
{\mathrm{tr}(A) + 2\min_i \hat{\lambda}_i} \le 3$. -/
theorem anisotropyRatio_peanut {n : ℕ} [NeZero n] (hn : 1 ≤ n) {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    let lmax := Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues
    let lmin := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    let R := anisotropyRatio (isHermitian_diffusionTensor s μ (peanutMeasure A))
    1 ≤ R ∧ R = (A.trace + 2 * lmax) / (A.trace + 2 * lmin) ∧ R ≤ 3 := by
  have hmult := eigenvalues_diffusionTensor_peanut hn s μ hA
  set hD := isHermitian_diffusionTensor s μ (peanutMeasure A)
  set c := s ^ 2 / (μ * ((n : ℝ) + 2))
  have hc_pos : 0 < c := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    positivity
  have htr_pos : 0 < A.trace := hA.trace_pos
  let f : Fin n → ℝ := fun i ↦ c * (1 + 2 * hA.isHermitian.eigenvalues i / A.trace)
  have hf_mono : Monotone (fun x : ℝ ↦ c * (1 + 2 * x / A.trace)) := by
    intro x y hxy
    dsimp only
    gcongr
  have himg : Finset.univ.image hD.eigenvalues = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hmem : (∃ i : Fin n, hD.eigenvalues i = x) ↔
        x ∈ Multiset.map hD.eigenvalues Finset.univ.val := by
      simp
    have hmem' : (∃ i : Fin n, f i = x) ↔ x ∈ Multiset.map f Finset.univ.val := by
      simp
    rw [hmem, hmem', hmult]
  have hsup : Finset.univ.sup' Finset.univ_nonempty hD.eigenvalues =
      c * (1 + 2 * (Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues) /
        A.trace) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hmem : hD.eigenvalues i ∈ Finset.univ.image f := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      rw [← hj]
      exact hf_mono (Finset.le_sup' _ (Finset.mem_univ j))
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        hA.isHermitian.eigenvalues
      rw [hi₀]
      have hmem : f i₀ ∈ Finset.univ.image hD.eigenvalues := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmem
      change f i₀ ≤ Finset.univ.sup' Finset.univ_nonempty hD.eigenvalues
      rw [← hj₀]
      exact Finset.le_sup' _ (Finset.mem_univ j₀)
  have hinf : Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues =
      c * (1 + 2 * (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues) /
        A.trace) := by
    apply le_antisymm
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        hA.isHermitian.eigenvalues
      rw [hi₀]
      have hmem : f i₀ ∈ Finset.univ.image hD.eigenvalues := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmem
      change Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues ≤ f i₀
      rw [← hj₀]
      exact Finset.inf'_le _ (Finset.mem_univ j₀)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hmem : hD.eigenvalues i ∈ Finset.univ.image f := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      rw [← hj]
      exact hf_mono (Finset.inf'_le _ (Finset.mem_univ j))
  set lmax := Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues
  set lmin := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hlmin_pos : 0 < lmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    dsimp only [lmin]
    rw [hi₀]
    exact hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA i₀
  have hlmin_le_lmax : lmin ≤ lmax := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    dsimp only [lmin, lmax]
    rw [hi₀]
    exact Finset.le_sup' _ (Finset.mem_univ i₀)
  have hlmax_le_tr : lmax ≤ A.trace := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.isHermitian.eigenvalues
    dsimp only [lmax]
    rw [hi₀, hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun i _ ↦
      (hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA i).le) (Finset.mem_univ i₀)
  have hformula : anisotropyRatio hD = (A.trace + 2 * lmax) / (A.trace + 2 * lmin) := by
    dsimp only [anisotropyRatio]
    rw [hsup, hinf]
    have hden_ne : A.trace + 2 * lmin ≠ 0 := by linarith
    field_simp [htr_pos.ne', hc_pos.ne', hden_ne]
  have hden_pos : 0 < A.trace + 2 * lmin := by linarith
  refine ⟨?_, hformula, ?_⟩
  · rw [hformula, one_le_div hden_pos]
    linarith
  · rw [hformula, div_le_iff₀ hden_pos]
    linarith

end PeanutAnisotropy

section BimodalVmfAnisotropy

/-- Coefficient $\alpha(k) = \frac{s^2 I_{n/2}(k)}{\mu k I_{n/2 - 1}(k)}$ of the isotropic part
of the bimodal von Mises–Fisher diffusion tensor (Eq. (38)). -/
@[nolint defsWithUnderscore]
def biVmfAlpha (n : ℕ) (s μ k : ℝ) : ℝ :=
  s ^ 2 * Real.besselI ((n : ℝ) / 2) k / (μ * k * Real.besselI ((n : ℝ) / 2 - 1) k)

/-- Coefficient $\beta(k) = \frac{s^2 I_{n/2 + 1}(k)}{\mu I_{n/2 - 1}(k)}$ of the rank-one
directional part $u u^T$ of the bimodal von Mises–Fisher diffusion tensor
(Eq. (38)). -/
@[nolint defsWithUnderscore]
def biVmfBeta (n : ℕ) (s μ k : ℝ) : ℝ :=
  s ^ 2 * Real.besselI ((n : ℝ) / 2 + 1) k / (μ * Real.besselI ((n : ℝ) / 2 - 1) k)

lemma biVmfAlpha_pos {n : ℕ} (hn : 1 ≤ n) {s μ k : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (hk : 0 < k) :
    0 < biVmfAlpha n s μ k := by
  dsimp only [biVmfAlpha]
  have hn1 : -1 < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have h1 := Real.besselI_pos hn1 hk
  have h2 := Real.besselI_pos hn2 hk
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  positivity

lemma biVmfBeta_pos {n : ℕ} (hn : 1 ≤ n) {s μ k : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (hk : 0 < k) :
    0 < biVmfBeta n s μ k := by
  dsimp only [biVmfBeta]
  have hn1 : -1 < (n : ℝ) / 2 + 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have h1 := Real.besselI_pos hn1 hk
  have h2 := Real.besselI_pos hn2 hk
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  positivity

/-- Theorem 4.4 (Eq. (38)): for $n \ge 1$ and
$k > 0$, the diffusion tensor of the bimodal von Mises–Fisher distribution is
$\mathbb{D} = \alpha(k)\mathbb{I} + \beta(k) u u^T$. -/
theorem diffusionTensor_bimodalVonMisesFisher {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k) :
    diffusionTensor s μ (bimodalVonMisesFisherMeasure u k) =
      biVmfAlpha n s μ k • (1 : Matrix (Fin n) (Fin n) ℝ) +
        biVmfBeta n s μ k •
          Matrix.vecMulVec (u : EuclideanSpace ℝ (Fin n)).ofLp
            (u : EuclideanSpace ℝ (Fin n)).ofLp := by
  rw [diffusionTensor_def, covMatrix_bimodalVonMisesFisherMeasure hn u hk, smul_add, smul_smul,
    smul_smul]
  dsimp only [biVmfAlpha, biVmfBeta]
  congr 2 <;> ring

/-- Theorem 4.4: the multiset of eigenvalues of the bimodal von
Mises–Fisher diffusion tensor consists of $\alpha(k) + \beta(k)$ with multiplicity $1$ and
$\alpha(k)$ with multiplicity $n - 1$. -/
theorem eigenvalues_diffusionTensor_bimodalVonMisesFisher {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (s μ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k) :
    Multiset.map (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)).eigenvalues
        Finset.univ.val =
      Multiset.map (fun j : Fin n ↦
          if j = 0 then biVmfAlpha n s μ k + biVmfBeta n s μ k else biVmfAlpha n s μ k)
        Finset.univ.val := by
  refine multiset_eigenvalues_of_charpoly
    (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)) _ ?_
  rw [diffusionTensor_bimodalVonMisesFisher hn s μ u hk, charpoly_rankOne_update]

/-- Theorem 4.4: in dimension $n = 2$, for $s \ne 0$, $\mu > 0$, and
$k > 0$,
$0 \le \mathrm{FA}_2 = |\beta|\sqrt{\frac{1}{(\alpha + \beta)^2 + \alpha^2}} =
\sqrt{\frac{1}{(\alpha/\beta + 1)^2 + (\alpha/\beta)^2}} \le 1$. -/
theorem fractionalAnisotropy2_bimodalVonMisesFisher {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {k : ℝ} (hk : 0 < k) :
    let α := biVmfAlpha 2 s μ k
    let β := biVmfBeta 2 s μ k
    let fa := fractionalAnisotropy2
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k))
    0 ≤ fa ∧
      fa = |β| * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2)) ∧
      fa = Real.sqrt (1 / ((α / β + 1) ^ 2 + (α / β) ^ 2)) ∧
      fa ≤ 1 := by
  have hmult := eigenvalues_diffusionTensor_bimodalVonMisesFisher (by decide : 1 ≤ 2) s μ u hk
  have hu : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  rw [hu] at hmult
  have hmult' : Multiset.map
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)).eigenvalues
      Finset.univ.val = {biVmfAlpha 2 s μ k + biVmfBeta 2 s μ k, biVmfAlpha 2 s μ k} := by
    simpa [hu] using hmult
  have hfa := fractionalAnisotropy2_of_multiset
    (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)) hmult'
  set α := biVmfAlpha 2 s μ k
  set β := biVmfBeta 2 s μ k
  have hα_pos : 0 < α := biVmfAlpha_pos (by decide) hs hμ hk
  have hβ_pos : 0 < β := biVmfBeta_pos (by decide) hs hμ hk
  have hden1 : 0 < (α + β) ^ 2 + α ^ 2 := by positivity
  have hden2 : 0 < (α / β + 1) ^ 2 + (α / β) ^ 2 := by positivity
  have hf1 : fractionalAnisotropy2
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)) =
      |β| * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2)) := by
    rw [hfa]
    have halg : 2 * (((α + β) - ((α + β) + α) / 2) ^ 2 + (α - ((α + β) + α) / 2) ^ 2) /
        ((α + β) ^ 2 + α ^ 2) = β ^ 2 * (1 / ((α + β) ^ 2 + α ^ 2)) := by
      ring
    rw [halg, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  have hf2 : |β| * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2)) =
      Real.sqrt (1 / ((α / β + 1) ^ 2 + (α / β) ^ 2)) := by
    calc |β| * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2))
      _ = Real.sqrt (β ^ 2) * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2)) := by
          rw [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt (β ^ 2 * (1 / ((α + β) ^ 2 + α ^ 2))) :=
          (Real.sqrt_mul (sq_nonneg β) _).symm
      _ = Real.sqrt (1 / ((α / β + 1) ^ 2 + (α / β) ^ 2)) := by
          congr 1
          field_simp [hβ_pos.ne', hden1.ne', hden2.ne']
  refine ⟨Real.sqrt_nonneg _, hf1, hf1.trans hf2, ?_⟩
  rw [hf1]
  have hsq : (|β| * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), one_pow]
    have hle : β ^ 2 ≤ (α + β) ^ 2 + α ^ 2 := by nlinarith
    calc β ^ 2 * (1 / ((α + β) ^ 2 + α ^ 2)) = β ^ 2 / ((α + β) ^ 2 + α ^ 2) := by ring
      _ ≤ 1 := (div_le_one hden1).mpr hle
  have hnonneg : 0 ≤ |β| * Real.sqrt (1 / ((α + β) ^ 2 + α ^ 2)) := by positivity
  nlinarith

/-- Theorem 4.4: in dimension $n = 3$, for $s \ne 0$, $\mu > 0$, and
$k > 0$,
$0 \le \mathrm{FA}_3 = |\beta|\sqrt{\frac{1}{(\alpha + \beta)^2 + 2\alpha^2}} =
\sqrt{\frac{1}{(\alpha/\beta + 1)^2 + 2(\alpha/\beta)^2}} \le 1$. -/
theorem fractionalAnisotropy3_bimodalVonMisesFisher {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {k : ℝ} (hk : 0 < k) :
    let α := biVmfAlpha 3 s μ k
    let β := biVmfBeta 3 s μ k
    let fa := fractionalAnisotropy3
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k))
    0 ≤ fa ∧
      fa = |β| * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2)) ∧
      fa = Real.sqrt (1 / ((α / β + 1) ^ 2 + 2 * (α / β) ^ 2)) ∧
      fa ≤ 1 := by
  have hmult := eigenvalues_diffusionTensor_bimodalVonMisesFisher (by decide : 1 ≤ 3) s μ u hk
  have hu : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
  rw [hu] at hmult
  have hmult' : Multiset.map
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)).eigenvalues
      Finset.univ.val =
      {biVmfAlpha 3 s μ k + biVmfBeta 3 s μ k, biVmfAlpha 3 s μ k, biVmfAlpha 3 s μ k} := by
    simpa [hu] using hmult
  have hfa := fractionalAnisotropy3_of_multiset
    (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)) hmult'
  set α := biVmfAlpha 3 s μ k
  set β := biVmfBeta 3 s μ k
  have hα_pos : 0 < α := biVmfAlpha_pos (by decide) hs hμ hk
  have hβ_pos : 0 < β := biVmfBeta_pos (by decide) hs hμ hk
  have hden1 : 0 < (α + β) ^ 2 + 2 * α ^ 2 := by positivity
  have hden2 : 0 < (α / β + 1) ^ 2 + 2 * (α / β) ^ 2 := by positivity
  have hf1 : fractionalAnisotropy3
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)) =
      |β| * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2)) := by
    rw [hfa]
    have hnum : 3 * (((α + β) - ((α + β) + α + α) / 3) ^ 2 +
        (α - ((α + β) + α + α) / 3) ^ 2 + (α - ((α + β) + α + α) / 3) ^ 2) = 2 * β ^ 2 := by
      ring
    have hden : 2 * ((α + β) ^ 2 + α ^ 2 + α ^ 2) = 2 * ((α + β) ^ 2 + 2 * α ^ 2) := by ring
    have halg : 3 * (((α + β) - ((α + β) + α + α) / 3) ^ 2 +
        (α - ((α + β) + α + α) / 3) ^ 2 + (α - ((α + β) + α + α) / 3) ^ 2) /
        (2 * ((α + β) ^ 2 + α ^ 2 + α ^ 2)) = β ^ 2 * (1 / ((α + β) ^ 2 + 2 * α ^ 2)) := by
      rw [hnum, hden]
      field_simp [hden1.ne']
    rw [halg, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  have hf2 : |β| * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2)) =
      Real.sqrt (1 / ((α / β + 1) ^ 2 + 2 * (α / β) ^ 2)) := by
    calc |β| * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2))
      _ = Real.sqrt (β ^ 2) * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2)) := by
          rw [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt (β ^ 2 * (1 / ((α + β) ^ 2 + 2 * α ^ 2))) :=
          (Real.sqrt_mul (sq_nonneg β) _).symm
      _ = Real.sqrt (1 / ((α / β + 1) ^ 2 + 2 * (α / β) ^ 2)) := by
          congr 1
          field_simp [hβ_pos.ne', hden1.ne', hden2.ne']
  refine ⟨Real.sqrt_nonneg _, hf1, hf1.trans hf2, ?_⟩
  rw [hf1]
  have hsq : (|β| * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), one_pow]
    have hle : β ^ 2 ≤ (α + β) ^ 2 + 2 * α ^ 2 := by nlinarith
    calc β ^ 2 * (1 / ((α + β) ^ 2 + 2 * α ^ 2)) = β ^ 2 / ((α + β) ^ 2 + 2 * α ^ 2) := by ring
      _ ≤ 1 := (div_le_one hden1).mpr hle
  have hnonneg : 0 ≤ |β| * Real.sqrt (1 / ((α + β) ^ 2 + 2 * α ^ 2)) := by positivity
  nlinarith

/-- Theorem 4.4: in dimension $n \ge 2$, for $s \ne 0$, $\mu > 0$,
and $k > 0$, the anisotropy ratio of the bimodal von Mises–Fisher diffusion tensor satisfies
$1 \le R = 1 + \frac{\beta(k)}{\alpha(k)}$. -/
theorem anisotropyRatio_bimodalVonMisesFisher {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {k : ℝ} (hk : 0 < k) :
    let R := anisotropyRatio
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k))
    1 ≤ R ∧ R = 1 + biVmfBeta n s μ k / biVmfAlpha n s μ k := by
  have hmult := eigenvalues_diffusionTensor_bimodalVonMisesFisher (by omega) s μ u hk
  set hD := isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)
  set α := biVmfAlpha n s μ k
  set β := biVmfBeta n s μ k
  have hα_pos : 0 < α := biVmfAlpha_pos (by omega) hs hμ hk
  have hβ_pos : 0 < β := biVmfBeta_pos (by omega) hs hμ hk
  have himg : Finset.univ.image hD.eigenvalues = {α + β, α} := by
    ext x
    have hmem : x ∈ Finset.univ.image hD.eigenvalues ↔
        x ∈ Multiset.map hD.eigenvalues Finset.univ.val := by
      simp
    rw [hmem, hmult]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        simp
  have hmem_eig (i : Fin n) : hD.eigenvalues i = α + β ∨ hD.eigenvalues i = α := by
    have : hD.eigenvalues i ∈ ({α + β, α} : Finset ℝ) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa using this
  have hsup : Finset.univ.sup' Finset.univ_nonempty hD.eigenvalues = α + β := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases hmem_eig i with h | h <;> linarith
    · have hex : α + β ∈ Finset.univ.image hD.eigenvalues := by
        rw [himg]
        simp
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hex
      rw [← hi₀]
      exact Finset.le_sup' _ (Finset.mem_univ i₀)
  have hinf : Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues = α := by
    apply le_antisymm
    · have hex : α ∈ Finset.univ.image hD.eigenvalues := by
        rw [himg]
        simp
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hex
      rw [← hi₀]
      exact Finset.inf'_le _ (Finset.mem_univ i₀)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rcases hmem_eig i with h | h <;> linarith
  have hformula : anisotropyRatio hD = 1 + β / α := by
    dsimp only [anisotropyRatio]
    rw [hsup, hinf, add_div, div_self hα_pos.ne']
  refine ⟨?_, hformula⟩
  rw [hformula]
  have : 0 ≤ β / α := by positivity
  linarith

section Asymptotics

private lemma biVmfAlpha_eq_ratio {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ) {k : ℝ} (hk : 0 < k) :
    biVmfAlpha n s μ k = (s ^ 2 / μ) * (Real.besselIRatio ((n : ℝ) / 2 - 1) k / k) := by
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hI_pos : 0 < Real.besselI ((n : ℝ) / 2 - 1) k := Real.besselI_pos hn2 hk
  dsimp only [biVmfAlpha]
  rw [Real.besselIRatio_eq_div _ hk, show (n : ℝ) / 2 - 1 + 1 = (n : ℝ) / 2 by ring]
  field_simp [hI_pos.ne', hk.ne']

private lemma biVmfBeta_eq_ratio {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ) {k : ℝ} (hk : 0 < k) :
    biVmfBeta n s μ k =
      (s ^ 2 / μ) *
        (Real.besselIRatio ((n : ℝ) / 2) k * Real.besselIRatio ((n : ℝ) / 2 - 1) k) := by
  have hn1 : -1 < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hI1_pos : 0 < Real.besselI ((n : ℝ) / 2) k := Real.besselI_pos hn1 hk
  have hI2_pos : 0 < Real.besselI ((n : ℝ) / 2 - 1) k := Real.besselI_pos hn2 hk
  dsimp only [biVmfBeta]
  rw [Real.besselIRatio_eq_div _ hk, Real.besselIRatio_eq_div _ hk,
    show (n : ℝ) / 2 - 1 + 1 = (n : ℝ) / 2 by ring]
  field_simp [hI1_pos.ne', hI2_pos.ne']

private lemma biVmfBeta_div_alpha {n : ℕ} (hn : 1 ≤ n) {s μ k : ℝ} (hs : s ≠ 0) (hμ : μ ≠ 0)
    (hk : 0 < k) :
    biVmfBeta n s μ k / biVmfAlpha n s μ k = k * Real.besselIRatio ((n : ℝ) / 2) k := by
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hr_pos : 0 < Real.besselIRatio ((n : ℝ) / 2 - 1) k := Real.besselIRatio_pos hn2 hk
  have hr_ne : Real.besselIRatio (((n : ℝ) - 2) / 2) k ≠ 0 := by
    have heq : (((n : ℝ) - 2) / 2) = (n : ℝ) / 2 - 1 := by ring
    rw [heq]
    exact hr_pos.ne'
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [biVmfAlpha_eq_ratio hn s μ hk, biVmfBeta_eq_ratio hn s μ hk]
  field_simp [hs2, hμ, hr_pos.ne', hr_ne, hk.ne']

/-- Theorem 4.4 (Eq. (41)): $\lim_{k \to 0^+} \alpha(k) = \frac{s^2}{\mu n}$. -/
theorem tendsto_biVmfAlpha_nhdsGT {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ) :
    Tendsto (biVmfAlpha n s μ) (𝓝[>] 0) (𝓝 (s ^ 2 / (μ * (n : ℝ)))) := by
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hlim : Tendsto (fun k : ℝ ↦ Real.besselIRatio ((n : ℝ) / 2 - 1) k / k)
      (𝓝[>] 0) (𝓝 (1 / (n : ℝ))) := by
    have h0 := (Real.tendsto_besselIRatio_div_self_zero hn2).mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))
    have heq : (2 * ((n : ℝ) / 2 - 1 + 1))⁻¹ = 1 / (n : ℝ) := by
      have : 2 * ((n : ℝ) / 2 - 1 + 1) = (n : ℝ) := by ring
      rw [this, one_div]
    rwa [heq] at h0
  have hmul := hlim.const_mul (s ^ 2 / μ)
  rw [show (s ^ 2 / μ) * (1 / (n : ℝ)) = s ^ 2 / (μ * (n : ℝ)) by ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (biVmfAlpha_eq_ratio hn s μ hk).symm

/-- Theorem 4.4 (Eq. (42)): $\lim_{k \to 0^+} \beta(k) = 0$. -/
theorem tendsto_biVmfBeta_nhdsGT {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ) :
    Tendsto (biVmfBeta n s μ) (𝓝[>] 0) (𝓝 0) := by
  have hn1 : -1 < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hn2 : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have h1 : Tendsto (Real.besselIRatio ((n : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← Real.besselIRatio_zero ((n : ℝ) / 2)]
    exact (Real.continuous_besselIRatio hn1).continuousWithinAt
  have h2 : Tendsto (Real.besselIRatio ((n : ℝ) / 2 - 1)) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← Real.besselIRatio_zero ((n : ℝ) / 2 - 1)]
    exact (Real.continuous_besselIRatio hn2).continuousWithinAt
  have hmul : Tendsto (fun k : ℝ ↦ (s ^ 2 / μ) *
      (Real.besselIRatio ((n : ℝ) / 2) k * Real.besselIRatio ((n : ℝ) / 2 - 1) k))
      (𝓝[>] 0) (𝓝 ((s ^ 2 / μ) * (0 * 0))) := (h1.mul h2).const_mul (s ^ 2 / μ)
  rw [mul_zero, mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (biVmfBeta_eq_ratio hn s μ hk).symm

/-- Theorem 4.4 (`main.tex:562`): $\lim_{k \to +\infty} \alpha(k) = 0$. -/
theorem tendsto_biVmfAlpha_atTop {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ) :
    Tendsto (biVmfAlpha n s μ) atTop (𝓝 0) := by
  have hratio := Real.tendsto_besselIRatio_atTop ((n : ℝ) / 2 - 1)
  have hinv : Tendsto (fun k : ℝ ↦ k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hmul : Tendsto (fun k : ℝ ↦ (s ^ 2 / μ) *
      (Real.besselIRatio ((n : ℝ) / 2 - 1) k * k⁻¹)) atTop (𝓝 ((s ^ 2 / μ) * (1 * 0))) :=
    (hratio.mul hinv).const_mul (s ^ 2 / μ)
  rw [mul_zero, mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [biVmfAlpha_eq_ratio hn s μ hk, div_eq_mul_inv]
  ring

/-- Theorem 4.4 (`main.tex:568`, corrected prefactor):
$\lim_{k \to +\infty} \beta(k) = \frac{s^2}{\mu}$. -/
theorem tendsto_biVmfBeta_atTop {n : ℕ} (hn : 1 ≤ n) (s μ : ℝ) :
    Tendsto (biVmfBeta n s μ) atTop (𝓝 (s ^ 2 / μ)) := by
  have h1 := Real.tendsto_besselIRatio_atTop ((n : ℝ) / 2)
  have h2 := Real.tendsto_besselIRatio_atTop ((n : ℝ) / 2 - 1)
  have hmul : Tendsto (fun k : ℝ ↦ (s ^ 2 / μ) *
      (Real.besselIRatio ((n : ℝ) / 2) k * Real.besselIRatio ((n : ℝ) / 2 - 1) k))
      atTop (𝓝 ((s ^ 2 / μ) * (1 * 1))) := (h1.mul h2).const_mul (s ^ 2 / μ)
  rw [mul_one, mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (biVmfBeta_eq_ratio hn s μ hk).symm

/-- Theorem 4.4 (`main.tex:575`): $\lim_{k \to +\infty} \frac{\beta(k)}{\alpha(k)} = +\infty$. -/
theorem tendsto_biVmfBeta_div_alpha_atTop {n : ℕ} (hn : 1 ≤ n) {s μ : ℝ} (hs : s ≠ 0) (hμ : μ ≠ 0) :
    Tendsto (fun k : ℝ ↦ biVmfBeta n s μ k / biVmfAlpha n s μ k) atTop atTop := by
  have h1 := Real.tendsto_besselIRatio_atTop ((n : ℝ) / 2)
  have hmul : Tendsto (fun k : ℝ ↦ k * Real.besselIRatio ((n : ℝ) / 2) k) atTop atTop :=
    Filter.Tendsto.atTop_mul_pos zero_lt_one tendsto_id h1
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (biVmfBeta_div_alpha hn hs hμ hk).symm

/-- Theorem 4.4 (`main.tex:579`): $\lim_{k \to +\infty} \frac{\alpha(k)}{\beta(k)} = 0$. -/
theorem tendsto_biVmfAlpha_div_beta_atTop {n : ℕ} (hn : 1 ≤ n) {s μ : ℝ} (hs : s ≠ 0) (hμ : μ ≠ 0) :
    Tendsto (fun k : ℝ ↦ biVmfAlpha n s μ k / biVmfBeta n s μ k) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℝ ↦ (biVmfBeta n s μ k / biVmfAlpha n s μ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_biVmfBeta_div_alpha_atTop hn hs hμ)
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k _
  rw [inv_div]

/-- Theorem 4.4 (`main.tex:573`): as $k \to 0^+$, the anisotropy ratio $R(k) \to 1$. -/
theorem tendsto_anisotropyRatio_bimodalVonMisesFisher_nhdsGT {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (fun k : ℝ ↦ anisotropyRatio
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)))
      (𝓝[>] 0) (𝓝 1) := by
  have hn1 : 1 ≤ n := by omega
  have hα := tendsto_biVmfAlpha_nhdsGT hn1 s μ
  have hβ := tendsto_biVmfBeta_nhdsGT hn1 s μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hlim_pos : 0 < s ^ 2 / (μ * (n : ℝ)) := by positivity
  have hdiv : Tendsto (fun k : ℝ ↦ biVmfBeta n s μ k / biVmfAlpha n s μ k)
      (𝓝[>] 0) (𝓝 (0 / (s ^ 2 / (μ * (n : ℝ))))) := hβ.div hα hlim_pos.ne'
  rw [zero_div] at hdiv
  have h1 : Tendsto (fun k : ℝ ↦ 1 + biVmfBeta n s μ k / biVmfAlpha n s μ k)
      (𝓝[>] 0) (𝓝 (1 + 0)) := hdiv.const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (anisotropyRatio_bimodalVonMisesFisher hn hs hμ u hk).2.symm

/-- Theorem 4.4 (`main.tex:573`): as $k \to +\infty$, the anisotropy ratio $R(k) \to +\infty$. -/
theorem tendsto_anisotropyRatio_bimodalVonMisesFisher_atTop {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (fun k : ℝ ↦ anisotropyRatio
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)))
      atTop atTop := by
  have h1 : Tendsto (fun k : ℝ ↦ 1 + biVmfBeta n s μ k / biVmfAlpha n s μ k) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop 1
      (tendsto_biVmfBeta_div_alpha_atTop (by omega) hs hμ.ne')
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (anisotropyRatio_bimodalVonMisesFisher hn hs hμ u hk).2.symm

/-- Theorem 4.4 (`main.tex:582`): as $k \to 0^+$, $\mathrm{FA}_2(k) \to 0$. -/
theorem tendsto_fractionalAnisotropy2_bimodalVonMisesFisher_nhdsGT
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Tendsto (fun k : ℝ ↦ fractionalAnisotropy2
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)))
      (𝓝[>] 0) (𝓝 0) := by
  have hα := tendsto_biVmfAlpha_nhdsGT (by decide : 1 ≤ 2) s μ
  have hβ := tendsto_biVmfBeta_nhdsGT (by decide : 1 ≤ 2) s μ
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hα0 : 0 < s ^ 2 / (μ * (2 : ℕ)) := by positivity
  have hden0 : 0 < (s ^ 2 / (μ * (2 : ℕ)) + 0) ^ 2 + (s ^ 2 / (μ * (2 : ℕ))) ^ 2 := by positivity
  have hinside : Tendsto (fun k : ℝ ↦
      |biVmfBeta 2 s μ k| * Real.sqrt (1 / ((biVmfAlpha 2 s μ k + biVmfBeta 2 s μ k) ^ 2 +
        biVmfAlpha 2 s μ k ^ 2)))
      (𝓝[>] 0)
      (𝓝 (|(0 : ℝ)| * Real.sqrt (1 / ((s ^ 2 / (μ * (2 : ℕ)) + 0) ^ 2 +
        (s ^ 2 / (μ * (2 : ℕ))) ^ 2)))) :=
    hβ.abs.mul (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (((hα.add hβ).pow 2).add (hα.pow 2)) hden0.ne'))
  rw [abs_zero, zero_mul] at hinside
  refine hinside.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (fractionalAnisotropy2_bimodalVonMisesFisher hs hμ u hk).2.1.symm

/-- Theorem 4.4 (`main.tex:582`): as $k \to +\infty$, $\mathrm{FA}_2(k) \to 1$. -/
theorem tendsto_fractionalAnisotropy2_bimodalVonMisesFisher_atTop
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Tendsto (fun k : ℝ ↦ fractionalAnisotropy2
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)))
      atTop (𝓝 1) := by
  have hr := tendsto_biVmfAlpha_div_beta_atTop (by decide : 1 ≤ 2) hs hμ.ne'
  have hlim : Tendsto (fun k : ℝ ↦
      Real.sqrt (1 / ((biVmfAlpha 2 s μ k / biVmfBeta 2 s μ k + 1) ^ 2 +
        (biVmfAlpha 2 s μ k / biVmfBeta 2 s μ k) ^ 2)))
      atTop (𝓝 (Real.sqrt (1 / ((0 + 1) ^ 2 + 0 ^ 2)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (((hr.add_const 1).pow 2).add (hr.pow 2)) (by norm_num))
  rw [show Real.sqrt (1 / ((0 + 1) ^ 2 + 0 ^ 2)) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (fractionalAnisotropy2_bimodalVonMisesFisher hs hμ u hk).2.2.1.symm

/-- Theorem 4.4 (`main.tex:582`): as $k \to 0^+$, $\mathrm{FA}_3(k) \to 0$. -/
theorem tendsto_fractionalAnisotropy3_bimodalVonMisesFisher_nhdsGT
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Tendsto (fun k : ℝ ↦ fractionalAnisotropy3
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)))
      (𝓝[>] 0) (𝓝 0) := by
  have hα := tendsto_biVmfAlpha_nhdsGT (by decide : 1 ≤ 3) s μ
  have hβ := tendsto_biVmfBeta_nhdsGT (by decide : 1 ≤ 3) s μ
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hα0 : 0 < s ^ 2 / (μ * (3 : ℕ)) := by positivity
  have hden0 : 0 < (s ^ 2 / (μ * (3 : ℕ)) + 0) ^ 2 + 2 * (s ^ 2 / (μ * (3 : ℕ))) ^ 2 := by
    positivity
  have hinside : Tendsto (fun k : ℝ ↦
      |biVmfBeta 3 s μ k| * Real.sqrt (1 / ((biVmfAlpha 3 s μ k + biVmfBeta 3 s μ k) ^ 2 +
        2 * biVmfAlpha 3 s μ k ^ 2)))
      (𝓝[>] 0)
      (𝓝 (|(0 : ℝ)| * Real.sqrt (1 / ((s ^ 2 / (μ * (3 : ℕ)) + 0) ^ 2 +
        2 * (s ^ 2 / (μ * (3 : ℕ))) ^ 2)))) :=
    hβ.abs.mul (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (((hα.add hβ).pow 2).add ((hα.pow 2).const_mul 2)) hden0.ne'))
  rw [abs_zero, zero_mul] at hinside
  refine hinside.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (fractionalAnisotropy3_bimodalVonMisesFisher hs hμ u hk).2.1.symm

/-- Theorem 4.4 (`main.tex:582`): as $k \to +\infty$, $\mathrm{FA}_3(k) \to 1$. -/
theorem tendsto_fractionalAnisotropy3_bimodalVonMisesFisher_atTop
    {s μ : ℝ} (hs : s ≠ 0) (hμ : 0 < μ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Tendsto (fun k : ℝ ↦ fractionalAnisotropy3
      (isHermitian_diffusionTensor s μ (bimodalVonMisesFisherMeasure u k)))
      atTop (𝓝 1) := by
  have hr := tendsto_biVmfAlpha_div_beta_atTop (by decide : 1 ≤ 3) hs hμ.ne'
  have hlim : Tendsto (fun k : ℝ ↦
      Real.sqrt (1 / ((biVmfAlpha 3 s μ k / biVmfBeta 3 s μ k + 1) ^ 2 +
        2 * (biVmfAlpha 3 s μ k / biVmfBeta 3 s μ k) ^ 2)))
      atTop (𝓝 (Real.sqrt (1 / ((0 + 1) ^ 2 + 2 * 0 ^ 2)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (((hr.add_const 1).pow 2).add ((hr.pow 2).const_mul 2))
        (by norm_num))
  rw [show Real.sqrt (1 / ((0 + 1) ^ 2 + 2 * 0 ^ 2)) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (fractionalAnisotropy3_bimodalVonMisesFisher hs hμ u hk).2.2.1.symm

end Asymptotics

end BimodalVmfAnisotropy

end Papers.arxiv_2503_09851
