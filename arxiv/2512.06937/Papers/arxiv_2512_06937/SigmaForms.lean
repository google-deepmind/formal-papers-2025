module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Binary $\sigma$-Forms, Matrix $\sigma$-Congruence, and Hermitian Quadratic Polynomials

Self-contained development under standard Lean axioms of the algebraic and quantitative matrix
machinery for binary $\sigma$-forms ($\sigma \in \{\mathrm{id}, \mathrm{conj}\}$) over $\mathbb{C}$
and Hermitian quadratic polynomials from S. G. Dani and Ojas Sahasrabudhe, *Continued fraction
expansions of complex numbers, Lagrange's theorem, and badly approximable numbers*
(`Lagrange.tex`, `arXiv:2512.06937v1`).

## Main declarations

- **Involutive ring endomorphisms $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$** (`Complex`):
  - `Papers.arxiv_2512_06937.IsConjOrId`, `Papers.arxiv_2512_06937.isConjOrId_def`,
    `Papers.arxiv_2512_06937.isConjOrId_iff`,
    `Papers.arxiv_2512_06937.isConjOrId_id`, `Papers.arxiv_2512_06937.isConjOrId_starRingEnd`.
  - `Papers.arxiv_2512_06937.IsConjOrId.apply_apply`,
    `Papers.arxiv_2512_06937.IsConjOrId.norm_map`,
    `Papers.arxiv_2512_06937.IsConjOrId.norm_mul_self`,
    `Papers.arxiv_2512_06937.IsConjOrId.norm_self_mul`,
    `Papers.arxiv_2512_06937.IsConjOrId.mul_eq_one_of_pm_one`.
- **$2 \times 2$ matrices, $\sigma$-symmetry, $\sigma$-congruence, and $\sigma$-forms** (`Matrix`):
  - `Papers.arxiv_2512_06937.twoByTwo`, `Papers.arxiv_2512_06937.twoByTwo_def`,
    `Papers.arxiv_2512_06937.twoByTwo_zero_zero`,
    `Papers.arxiv_2512_06937.twoByTwo_zero_one`, `Papers.arxiv_2512_06937.twoByTwo_one_zero`,
    `Papers.arxiv_2512_06937.twoByTwo_one_one`,
    `Papers.arxiv_2512_06937.det_twoByTwo`.
  - `Papers.arxiv_2512_06937.IsSigmaSymm`, `Papers.arxiv_2512_06937.isSigmaSymm_def`,
    `Papers.arxiv_2512_06937.isSigmaSymm_iff`,
    `Papers.arxiv_2512_06937.isSigmaSymm_id_iff_isSymm`,
    `Papers.arxiv_2512_06937.isSigmaSymm_starRingEnd_iff_isHermitian`,
    `Papers.arxiv_2512_06937.IsSigmaSymm.apply_one_zero`,
    `Papers.arxiv_2512_06937.IsSigmaSymm.det_eq`.
  - `Papers.arxiv_2512_06937.sigmaCongr`, `Papers.arxiv_2512_06937.sigmaCongr_def`,
    `Papers.arxiv_2512_06937.sigmaCongr_one`,
    `Papers.arxiv_2512_06937.sigmaCongr_mul`, `Papers.arxiv_2512_06937.IsSigmaSymm.sigmaCongr`,
    `Papers.arxiv_2512_06937.det_sigmaCongr`,
    `Papers.arxiv_2512_06937.det_sigmaCongr_of_det_pm_one`.
  - `Papers.arxiv_2512_06937.sigmaForm`, `Papers.arxiv_2512_06937.sigmaForm_def`,
    `Papers.arxiv_2512_06937.sigmaForm_eq_oneByOne_entry`,
    `Papers.arxiv_2512_06937.sigmaForm_mul`,
    `Papers.arxiv_2512_06937.sigmaForm_eq_zero_iff_div_one`,
    `Papers.arxiv_2512_06937.sigmaForm_sigmaCongr`,
    `Papers.arxiv_2512_06937.sigmaCongr_zero_zero`,
    `Papers.arxiv_2512_06937.sigmaCongr_one_one`.
- **Quantitative entry bounds for $\sigma$-congruent matrices** (`Matrix`):
  - `Papers.arxiv_2512_06937.norm_sigmaForm_le_of_zero`,
    `Papers.arxiv_2512_06937.norm_mul_root_le_of_sigmaForm_zero`.
  - `Papers.arxiv_2512_06937.sigmaCongrEntryBound`,
    `Papers.arxiv_2512_06937.sigmaCongrEntryBound_def`,
    `Papers.arxiv_2512_06937.sigmaCongrEntryBound_nonneg`,
    `Papers.arxiv_2512_06937.norm_sigmaCongr_entry_le_sigmaCongrEntryBound`.
- **Additive matrix subgroups $\mathrm{M}(2, \Gamma)$ and $\mathrm{M}(2, k^{-1}\Gamma)$**
  (`Matrix`):
  - `Papers.arxiv_2512_06937.subringMatrixAddSubgroup`,
    `Papers.arxiv_2512_06937.mem_subringMatrixAddSubgroup_iff`,
    `Papers.arxiv_2512_06937.mul_mem_subringMatrixAddSubgroup`.
  - `Papers.arxiv_2512_06937.invScaleMatrixAddSubgroup`,
    `Papers.arxiv_2512_06937.mem_invScaleMatrixAddSubgroup_iff`,
    `Papers.arxiv_2512_06937.mem_invScaleMatrixAddSubgroup_iff_nsmul_mem`,
    `Papers.arxiv_2512_06937.subringMatrixAddSubgroup_le_invScaleMatrixAddSubgroup`,
    `Papers.arxiv_2512_06937.sigmaCongr_mem_invScaleMatrixAddSubgroup`.
- **Hermitian quadratic polynomials and circle/line zero loci** (`Complex`):
  - `Papers.arxiv_2512_06937.hermitianQuadPoly`,
    `Papers.arxiv_2512_06937.hermitianQuadPoly_def`,
    `Papers.arxiv_2512_06937.hermitianQuadPoly_eq_sigmaForm`,
    `Papers.arxiv_2512_06937.isSigmaSymm_hermitianMatrix`.
  - `Papers.arxiv_2512_06937.hermitianQuadPoly_eq_zero_iff_of_ne_zero`,
    `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_eq_zero_eq_empty_iff`,
    `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_eq_zero_eq_singleton_iff`,
    `Papers.arxiv_2512_06937.norm_le_of_hermitianQuadPoly_eq_zero`,
    `Papers.arxiv_2512_06937.hermitianQuadPoly_zero_left`,
    `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_zero_left_eq_affineLine`,
    `Papers.arxiv_2512_06937.exists_affineSubspace_hermitianQuadPoly_zero_left`,
    `Papers.arxiv_2512_06937.hermitianQuadPoly_remark_denom_counterexample`.

## Source correspondence

Coverage of the algebraic and analytic matrix foundations in Section 3 of
`Lagrange.tex` (`arXiv:2512.06937v1`):
- Standing map $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$ (`line 352`):
  `Papers.arxiv_2512_06937.IsConjOrId` and basic norm/involution lemmas.
- Subgroups $\mathrm{M}(2, \Gamma)$ and $\mathrm{M}(2, k^{-1}\Gamma)$, $\sigma$-symmetry
  $X^t = X^\sigma$, and $\sigma$-forms $f(\xi, \eta)$ with $1 \times 1$ matrix representation
  (`lines 358–363`): `Papers.arxiv_2512_06937.subringMatrixAddSubgroup`,
  `Papers.arxiv_2512_06937.invScaleMatrixAddSubgroup`,
  `Papers.arxiv_2512_06937.IsSigmaSymm`, `Papers.arxiv_2512_06937.sigmaForm`,
  `Papers.arxiv_2512_06937.sigmaForm_eq_oneByOne_entry`.
- Matrix $\sigma$-congruence $X_{g,\sigma} = (g^t)^\sigma X g$ and quantitative bounds in the proof
  of Theorem 3.1 (`lines 367–399`) and Remark 3.2 (`lines 401–403`):
  `Papers.arxiv_2512_06937.sigmaCongr`,
  `Papers.arxiv_2512_06937.norm_sigmaForm_le_of_zero`,
  `Papers.arxiv_2512_06937.norm_mul_root_le_of_sigmaForm_zero`,
  `Papers.arxiv_2512_06937.sigmaCongrEntryBound`,
  `Papers.arxiv_2512_06937.norm_sigmaCongr_entry_le_sigmaCongrEntryBound`,
  `Papers.arxiv_2512_06937.sigmaCongr_mem_invScaleMatrixAddSubgroup`.
- Hermitian quadratic polynomials $P(z) = a z \bar{z} + b \bar{z} + \bar{b} z + c$ and their circle,
  singleton, empty, and affine-line zero sets in Section 3.3, Remark 3.8 (`lines 468–470`):
  `Papers.arxiv_2512_06937.hermitianQuadPoly`,
  `Papers.arxiv_2512_06937.hermitianQuadPoly_eq_zero_iff_of_ne_zero`,
  `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_eq_zero_eq_empty_iff`,
  `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_eq_zero_eq_singleton_iff`,
  `Papers.arxiv_2512_06937.norm_le_of_hermitianQuadPoly_eq_zero`,
  `Papers.arxiv_2512_06937.hermitianQuadPoly_zero_left`,
  `Papers.arxiv_2512_06937.setOf_hermitianQuadPoly_zero_left_eq_affineLine`,
  `Papers.arxiv_2512_06937.exists_affineSubspace_hermitianQuadPoly_zero_left`.

## Formalization Notes

Two minor typographical slips in `Lagrange.tex`
(`arXiv:2512.06937v1`) are repaired in the statements proved here:
- In Remark 3.8 (`line 469`), for $a \neq 0$ with $a, c \in \mathbb{R}$, the
  right-hand side of the circle equation $|z + b/a|^2 = (|b|^2 - ac)/a^2$ is printed with
  denominator $a$ rather than $a^2$.
  `Papers.arxiv_2512_06937.hermitianQuadPoly_eq_zero_iff_of_ne_zero` establishes
  the exact $(|b|^2 - ac)/a^2$ formula, and
  `Papers.arxiv_2512_06937.hermitianQuadPoly_remark_denom_counterexample`
  exhibits integer coefficients ($a = -1$, $b = 0$, $c = 2$) with a real irrational root
  $z = \sqrt{2}$ for which $(|b|^2 - ac)/a < 0$.
- In the proof of Theorem 3.1 (`line 392`), the quadratic error term in the upper
  bound for $|D_n| = |f(p_{n-1}, q_{n-1})|$ is printed as $|Az|\,|\delta_{n-1}|^2$ rather than
  $|A|\,|\delta_{n-1}|^2$ (cf. `line 390` for $|A_n|$).
  `Papers.arxiv_2512_06937.norm_sigmaForm_le_of_zero` proves
  the uniform bound with quadratic coefficient $\|X_{00}\|$.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex Matrix

/-- Predicate asserting that a complex ring endomorphism $\sigma : \mathbb{C} \to+* \mathbb{C}$ is
either the identity map or complex conjugation. -/
def IsConjOrId (σ : ℂ →+* ℂ) : Prop :=
  σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ

/-- Definitional unfolding of `IsConjOrId`. -/
theorem isConjOrId_def (σ : ℂ →+* ℂ) :
    IsConjOrId σ = (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) := by
  rfl

/-- Logical characterization of `IsConjOrId`. -/
@[grind =]
theorem isConjOrId_iff {σ : ℂ →+* ℂ} :
    IsConjOrId σ ↔ σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ :=
  Iff.rfl

/-- The identity ring endomorphism of $\mathbb{C}$ satisfies `IsConjOrId`. -/
@[simp]
theorem isConjOrId_id : IsConjOrId (RingHom.id ℂ) :=
  Or.inl rfl

/-- Complex conjugation `starRingEnd ℂ` satisfies `IsConjOrId`. -/
@[simp]
theorem isConjOrId_starRingEnd : IsConjOrId (starRingEnd ℂ) :=
  Or.inr rfl

/-- Every $\sigma$ satisfying `IsConjOrId` is an involution on $\mathbb{C}$. -/
theorem IsConjOrId.apply_apply {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ) (z : ℂ) :
    σ (σ z) = z := by
  rcases hσ with rfl | rfl
  · rfl
  · exact starRingEnd_self_apply z

/-- Every $\sigma$ satisfying `IsConjOrId` preserves the complex norm. -/
theorem IsConjOrId.norm_map {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ) (z : ℂ) :
    ‖σ z‖ = ‖z‖ := by
  rcases hσ with rfl | rfl
  · rfl
  · exact norm_conj z

/-- Norm identity $\|z \, \sigma(z)\| = \|z\|^2$ for $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$. -/
theorem IsConjOrId.norm_mul_self {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ) (z : ℂ) :
    ‖z * σ z‖ = ‖z‖ ^ 2 := by
  rw [norm_mul, hσ.norm_map, sq]

/-- Norm identity $\|\sigma(z) \, z\| = \|z\|^2$ for $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$. -/
theorem IsConjOrId.norm_self_mul {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ) (z : ℂ) :
    ‖σ z * z‖ = ‖z‖ ^ 2 := by
  rw [norm_mul, hσ.norm_map, sq]

/-- If $w = \pm 1$ and $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$, then $\sigma(w) \, w = 1$. -/
theorem IsConjOrId.mul_eq_one_of_pm_one {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ) {w : ℂ}
    (hw : w = 1 ∨ w = -1) :
    σ w * w = 1 := by
  rcases hσ with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

/-- Explicit $2 \times 2$ matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ built via
`Matrix.of` without nested matrix notation. -/
@[expose] def twoByTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

/-- Definitional unfolding of `twoByTwo`. -/
theorem twoByTwo_def {R : Type*} (a b c d : R) :
    twoByTwo a b c d = Matrix.of ![![a, b], ![c, d]] :=
  rfl

/-- Top-left $(0, 0)$ entry of `twoByTwo a b c d`. -/
@[simp, grind =]
theorem twoByTwo_zero_zero {R : Type*} (a b c d : R) :
    twoByTwo a b c d 0 0 = a :=
  rfl

/-- Top-right $(0, 1)$ entry of `twoByTwo a b c d`. -/
@[simp, grind =]
theorem twoByTwo_zero_one {R : Type*} (a b c d : R) :
    twoByTwo a b c d 0 1 = b :=
  rfl

/-- Bottom-left $(1, 0)$ entry of `twoByTwo a b c d`. -/
@[simp, grind =]
theorem twoByTwo_one_zero {R : Type*} (a b c d : R) :
    twoByTwo a b c d 1 0 = c :=
  rfl

/-- Bottom-right $(1, 1)$ entry of `twoByTwo a b c d`. -/
@[simp, grind =]
theorem twoByTwo_one_one {R : Type*} (a b c d : R) :
    twoByTwo a b c d 1 1 = d :=
  rfl

/-- Determinant formula $\det \begin{pmatrix} a & b \\ c & d \end{pmatrix} = ad - bc$. -/
@[simp, grind =]
theorem det_twoByTwo {R : Type*} [CommRing R] (a b c d : R) :
    (twoByTwo a b c d).det = a * d - b * c := by
  rw [det_fin_two]
  rfl

/-- Predicate that $X \in \mathrm{M}(2, \mathbb{C})$ is $\sigma$-symmetric: $X^t = X^\sigma$. -/
def IsSigmaSymm (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Xᵀ = X.map σ

/-- Definitional unfolding of `IsSigmaSymm`. -/
theorem isSigmaSymm_def (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSigmaSymm σ X = (Xᵀ = X.map σ) := by
  rfl

/-- Logical characterization of `IsSigmaSymm`. -/
@[grind =]
theorem isSigmaSymm_iff {σ : ℂ →+* ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ} :
    IsSigmaSymm σ X ↔ Xᵀ = X.map σ :=
  Iff.rfl

/-- For $\sigma = \mathrm{id}$, $\sigma$-symmetry coincides with matrix symmetry `Matrix.IsSymm`. -/
theorem isSigmaSymm_id_iff_isSymm (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSigmaSymm (RingHom.id ℂ) X ↔ X.IsSymm := by
  rw [isSigmaSymm_iff, IsSymm]
  have hmap : X.map (RingHom.id ℂ) = X := by
    ext i j
    rfl
  rw [hmap]

/-- For $\sigma = \mathrm{conj}$, $\sigma$-symmetry coincides with `Matrix.IsHermitian`. -/
theorem isSigmaSymm_starRingEnd_iff_isHermitian (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSigmaSymm (starRingEnd ℂ) X ↔ X.IsHermitian := by
  rw [isSigmaSymm_iff, IsHermitian]
  constructor <;> intro h <;> ext i j
  · calc
      Xᴴ i j = (X.map (starRingEnd ℂ)) j i := by
        rw [conjTranspose_apply, map_apply, RCLike.star_def]
      _ = Xᵀ j i := congr_fun (congr_fun h.symm j) i
      _ = X i j := transpose_apply X j i
  · calc
      Xᵀ i j = X j i := transpose_apply X i j
      _ = Xᴴ j i := congr_fun (congr_fun h.symm j) i
      _ = (X.map (starRingEnd ℂ)) i j := by
        rw [conjTranspose_apply, map_apply, RCLike.star_def]

/-- Off-diagonal relation $X_{10} = \sigma(X_{01})$ for a $\sigma$-symmetric $2 \times 2$ matrix. -/
theorem IsSigmaSymm.apply_one_zero {σ : ℂ →+* ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsSigmaSymm σ X) :
    X 1 0 = σ (X 0 1) := by
  calc
    X 1 0 = Xᵀ 0 1 := (transpose_apply X 0 1).symm
    _ = (X.map σ) 0 1 := congr_fun (congr_fun hX 0) 1
    _ = σ (X 0 1) := rfl

/-- Determinant formula $\det X = X_{00} X_{11} - X_{01} \sigma(X_{01})$ for a $\sigma$-symmetric
$2 \times 2$ matrix. -/
theorem IsSigmaSymm.det_eq {σ : ℂ →+* ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsSigmaSymm σ X) :
    X.det = X 0 0 * X 1 1 - X 0 1 * σ (X 0 1) := by
  rw [det_fin_two, hX.apply_one_zero]

/-- Matrix $\sigma$-congruence $X_{g, \sigma} = (g^t)^\sigma X g$ for $g, X \in
\mathrm{M}(2, \mathbb{C})$. -/
def sigmaCongr (σ : ℂ →+* ℂ) (g X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (gᵀ).map σ * X * g

/-- Definitional unfolding of `sigmaCongr`. -/
theorem sigmaCongr_def (σ : ℂ →+* ℂ) (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaCongr σ g X = (gᵀ).map σ * X * g := by
  rfl

/-- Matrix $\sigma$-congruence by the identity matrix $1$ fixes $X$. -/
@[simp]
theorem sigmaCongr_one (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaCongr σ 1 X = X := by
  rw [sigmaCongr_def, transpose_one, Matrix.map_one σ (map_zero σ) (_root_.map_one σ), one_mul,
    mul_one]

/-- Contravariant composition law $X_{g h, \sigma} = (X_{g, \sigma})_{h, \sigma}$ for
`sigmaCongr`. -/
theorem sigmaCongr_mul (σ : ℂ →+* ℂ) (g h X : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaCongr σ (g * h) X = sigmaCongr σ h (sigmaCongr σ g X) := by
  rw [sigmaCongr_def, sigmaCongr_def, sigmaCongr_def, transpose_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

/-- If $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$ and $X$ is $\sigma$-symmetric, then
$X_{g, \sigma}$ is $\sigma$-symmetric for every $g \in \mathrm{M}(2, \mathbb{C})$. -/
theorem IsSigmaSymm.sigmaCongr {σ : ℂ →+* ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : IsConjOrId σ) (hX : IsSigmaSymm σ X) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSigmaSymm σ (sigmaCongr σ g X) := by
  rw [isSigmaSymm_iff, sigmaCongr_def]
  have hmap_invol : ((gᵀ).map σ).map σ = gᵀ := by
    ext i j
    exact hσ.apply_apply (g j i)
  calc
    ((gᵀ).map σ * X * g)ᵀ = gᵀ * (Xᵀ * ((gᵀ).map σ)ᵀ) := by
      rw [transpose_mul, transpose_mul]
    _ = ((gᵀ).map σ).map σ * (X.map σ * g.map σ) := by
      rw [hmap_invol, hX, ← transpose_map, transpose_transpose]
    _ = ((gᵀ).map σ * X * g).map σ := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]

/-- Determinant transformation $\det(X_{g, \sigma}) = \sigma(\det g) \det(X) \det(g)$. -/
theorem det_sigmaCongr (σ : ℂ →+* ℂ) (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    (sigmaCongr σ g X).det = σ g.det * X.det * g.det := by
  rw [sigmaCongr_def, det_mul, det_mul, ← RingHom.mapMatrix_apply, ← σ.map_det, det_transpose]

/-- Determinant invariance $\det(X_{g, \sigma}) = \det X$ when $\sigma \in \{\mathrm{id},
\mathrm{conj}\}$ and $\det g = \pm 1$. -/
theorem det_sigmaCongr_of_det_pm_one {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ)
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.det = 1 ∨ g.det = -1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (sigmaCongr σ g X).det = X.det := by
  rw [det_sigmaCongr]
  calc
    σ g.det * X.det * g.det = (σ g.det * g.det) * X.det := by ring
    _ = 1 * X.det := by rw [hσ.mul_eq_one_of_pm_one hg]
    _ = X.det := one_mul X.det

/-- Binary $\sigma$-form $f(\xi, \eta) = X_{00} \sigma(\xi)\xi + X_{01} \sigma(\xi)\eta +
X_{10} \sigma(\eta)\xi + X_{11} \sigma(\eta)\eta$ associated with $X \in \mathrm{M}(2, \mathbb{C})$.
-/
def sigmaForm (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (ξ η : ℂ) : ℂ :=
  X 0 0 * σ ξ * ξ + X 0 1 * σ ξ * η + X 1 0 * σ η * ξ + X 1 1 * σ η * η

/-- Definitional unfolding of `sigmaForm`. -/
theorem sigmaForm_def (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (ξ η : ℂ) :
    sigmaForm σ X ξ η =
      X 0 0 * σ ξ * ξ + X 0 1 * σ ξ * η + X 1 0 * σ η * ξ + X 1 1 * σ η * η := by
  rfl

/-- Matrix-product representation of `sigmaForm` as the unique entry of the $1 \times 1$
product $(\sigma(\xi), \sigma(\eta)) \, X \, (\xi, \eta)^t$. -/
theorem sigmaForm_eq_oneByOne_entry (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (ξ η : ℂ) :
    ((Matrix.of fun (_ : Fin 1) j ↦ σ (![ξ, η] j)) * X *
      (Matrix.of fun i (_ : Fin 1) ↦ ![ξ, η] i)) 0 0 = sigmaForm σ X ξ η := by
  simp only [sigmaForm_def, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one]
  ring

/-- Homogeneous scaling identity $f(c\xi, c\eta) = \sigma(c) c \, f(\xi, \eta)$ for
`sigmaForm`. -/
theorem sigmaForm_mul (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (c ξ η : ℂ) :
    sigmaForm σ X (c * ξ) (c * η) = σ c * c * sigmaForm σ X ξ η := by
  simp only [sigmaForm_def, map_mul]
  ring

/-- Projective dehomogenization equivalence: for $\eta \neq 0$, $f(\xi, \eta) = 0$ if and only if
$f(\xi / \eta, 1) = 0$. -/
theorem sigmaForm_eq_zero_iff_div_one {σ : ℂ →+* ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ} {ξ η : ℂ}
    (hη : η ≠ 0) :
    sigmaForm σ X ξ η = 0 ↔ sigmaForm σ X (ξ / η) 1 = 0 := by
  have hscale : sigmaForm σ X ξ η = σ η * η * sigmaForm σ X (ξ / η) 1 := by
    have hξ : η * (ξ / η) = ξ := mul_div_cancel₀ ξ hη
    have hη1 : η * 1 = η := mul_one η
    calc
      sigmaForm σ X ξ η = sigmaForm σ X (η * (ξ / η)) (η * 1) := by rw [hξ, hη1]
      _ = σ η * η * sigmaForm σ X (ξ / η) 1 := sigmaForm_mul σ X η (ξ / η) 1
  have hσ_ne : σ η ≠ 0 := by
    simpa only [map_zero] using (RingHom.injective σ).ne hη
  rw [hscale, mul_eq_zero, mul_eq_zero]
  simp only [hσ_ne, hη, or_self, false_or]

/-- Action of `sigmaCongr` on `sigmaForm` by linear change of variables
$(\xi, \eta)^t \mapsto g (\xi, \eta)^t$. -/
theorem sigmaForm_sigmaCongr (σ : ℂ →+* ℂ) (g X : Matrix (Fin 2) (Fin 2) ℂ) (ξ η : ℂ) :
    sigmaForm σ (sigmaCongr σ g X) ξ η =
      sigmaForm σ X (g 0 0 * ξ + g 0 1 * η) (g 1 0 * ξ + g 1 1 * η) := by
  simp only [sigmaForm_def, sigmaCongr_def, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
    map_apply, map_add, map_mul]
  ring

/-- Top-left entry $(X_{g, \sigma})_{00}$ equals $f(g_{00}, g_{10})$. -/
theorem sigmaCongr_zero_zero (σ : ℂ →+* ℂ) (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaCongr σ g X 0 0 = sigmaForm σ X (g 0 0) (g 1 0) := by
  have h := sigmaForm_sigmaCongr σ g X 1 0
  simpa only [sigmaForm_def, map_one, map_zero, mul_one, mul_zero, add_zero] using h

/-- Bottom-right entry $(X_{g, \sigma})_{11}$ equals $f(g_{01}, g_{11})$. -/
theorem sigmaCongr_one_one (σ : ℂ →+* ℂ) (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaCongr σ g X 1 1 = sigmaForm σ X (g 0 1) (g 1 1) := by
  have h := sigmaForm_sigmaCongr σ g X 0 1
  simpa only [sigmaForm_def, map_one, map_zero, mul_one, mul_zero, zero_add, add_zero] using h

/-- Quantitative upper bound on $\|f(p, q)\|$ at any pair $(p, q) \in \mathbb{C}^2$ with
$1 \le \|q\|$ in terms of the relative error $\delta = q(qz - p)$ from a dehomogenized root
$f(z, 1) = 0$. -/
theorem norm_sigmaForm_le_of_zero {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} {z p q : ℂ}
    (hz : sigmaForm σ X z 1 = 0) (hq : 1 ≤ ‖q‖) :
    ‖sigmaForm σ X p q‖ ≤
      (‖2 * X 0 0 * z‖ + ‖X 0 1‖ + ‖X 1 0‖) * ‖q * (q * z - p)‖ +
        ‖X 0 0‖ * ‖q * (q * z - p)‖ ^ 2 := by
  let u : ℂ := p - q * z
  let δ : ℂ := q * (q * z - p)
  have hp : p = q * z + u := by ring
  have hδ_eq : δ = -(q * u) := by ring
  have hδ_norm : ‖δ‖ = ‖q‖ * ‖u‖ := by rw [hδ_eq, norm_neg, norm_mul]
  have hexpand : sigmaForm σ X p q =
      (X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)) +
        X 0 1 * (σ u * q) + X 1 0 * (σ q * u) + X 0 0 * (σ u * u) := by
    calc
      sigmaForm σ X p q = sigmaForm σ X (q * z + u) q - σ q * q * sigmaForm σ X z 1 := by
        rw [← hp, hz, mul_zero, sub_zero]
      _ = (X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)) +
            X 0 1 * (σ u * q) + X 1 0 * (σ q * u) + X 0 0 * (σ u * u) := by
        simp only [sigmaForm_def, map_add, map_mul, map_one, mul_one]
        ring
  have hσqu : ‖σ q * u‖ = ‖δ‖ := by rw [norm_mul, hσ.norm_map, hδ_norm]
  have hσuq : ‖σ u * q‖ = ‖δ‖ := by rw [norm_mul, hσ.norm_map, mul_comm, hδ_norm]
  have hu_le : ‖u‖ ≤ ‖δ‖ := by
    rw [hδ_norm]
    exact le_mul_of_one_le_left (norm_nonneg u) hq
  have hu_sq : ‖σ u * u‖ ≤ ‖δ‖ ^ 2 := by
    rw [hσ.norm_self_mul]
    exact pow_le_pow_left₀ (norm_nonneg u) hu_le 2
  have hfirst : ‖X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)‖ ≤
      ‖2 * X 0 0 * z‖ * ‖δ‖ := by
    calc
      ‖X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)‖ ≤
          ‖X 0 0 * σ z * (σ q * u)‖ + ‖X 0 0 * z * (σ u * q)‖ := norm_add_le _ _
      _ = ‖X 0 0‖ * ‖z‖ * ‖δ‖ + ‖X 0 0‖ * ‖z‖ * ‖δ‖ := by
          simp only [norm_mul, hσ.norm_map, hσqu, hσuq]
      _ = ‖2 * X 0 0 * z‖ * ‖δ‖ := by
          simp only [norm_mul, Complex.norm_ofNat]
          ring
  rw [hexpand]
  calc
    ‖(X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)) +
        X 0 1 * (σ u * q) + X 1 0 * (σ q * u) + X 0 0 * (σ u * u)‖ ≤
        ‖(X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)) +
          X 0 1 * (σ u * q) + X 1 0 * (σ q * u)‖ + ‖X 0 0 * (σ u * u)‖ := norm_add_le _ _
    _ ≤ (‖(X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)) + X 0 1 * (σ u * q)‖ +
          ‖X 1 0 * (σ q * u)‖) + ‖X 0 0 * (σ u * u)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ((‖X 0 0 * σ z * (σ q * u) + X 0 0 * z * (σ u * q)‖ + ‖X 0 1 * (σ u * q)‖) +
          ‖X 1 0 * (σ q * u)‖) + ‖X 0 0 * (σ u * u)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ((‖2 * X 0 0 * z‖ * ‖δ‖ + ‖X 0 1‖ * ‖δ‖) + ‖X 1 0‖ * ‖δ‖) +
          ‖X 0 0‖ * ‖δ‖ ^ 2 := by
        rw [norm_mul (X 0 1), hσuq, norm_mul (X 1 0), hσqu, norm_mul (X 0 0)]
        gcongr
    _ = (‖2 * X 0 0 * z‖ + ‖X 0 1‖ + ‖X 1 0‖) * ‖δ‖ + ‖X 0 0‖ * ‖δ‖ ^ 2 := by ring

/-- A priori root bound $\|X_{00} z\| \le \|X_{01}\| + \|X_{10}\| + \sqrt{\|X_{00}\| \|X_{11}\|}$
for any dehomogenized root $f(z, 1) = 0$ with $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$,
eliminating the dependence on $z$ in quantitative $\sigma$-form estimates. -/
theorem norm_mul_root_le_of_sigmaForm_zero {σ : ℂ →+* ℂ} (hσ : IsConjOrId σ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} (hz : sigmaForm σ X z 1 = 0) :
    ‖X 0 0 * z‖ ≤ ‖X 0 1‖ + ‖X 1 0‖ + Real.sqrt (‖X 0 0‖ * ‖X 1 1‖) := by
  have heq : (X 0 0 * z) * (X 0 0 * σ z) =
      -(X 0 1 * (X 0 0 * σ z) + X 1 0 * (X 0 0 * z) + X 0 0 * X 1 1) := by
    have hz' : X 0 0 * σ z * z + X 0 1 * σ z + X 1 0 * z + X 1 1 = 0 := by
      simpa only [sigmaForm_def, map_one, mul_one] using hz
    linear_combination X 0 0 * hz'
  let t : ℝ := ‖X 0 0 * z‖
  let b : ℝ := ‖X 0 1‖ + ‖X 1 0‖
  let c : ℝ := Real.sqrt (‖X 0 0‖ * ‖X 1 1‖)
  have ht : 0 ≤ t := norm_nonneg _
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hσ_norm : ‖X 0 0 * σ z‖ = t := by
    simp only [t, norm_mul, hσ.norm_map]
  have hsq : t ^ 2 ≤ b * t + c ^ 2 := by
    have h1 : t ^ 2 = ‖(X 0 0 * z) * (X 0 0 * σ z)‖ := by
      rw [norm_mul, hσ_norm, sq]
    have h2 : c ^ 2 = ‖X 0 0‖ * ‖X 1 1‖ :=
      Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [h1, heq, norm_neg, h2]
    calc
      ‖X 0 1 * (X 0 0 * σ z) + X 1 0 * (X 0 0 * z) + X 0 0 * X 1 1‖ ≤
          ‖X 0 1 * (X 0 0 * σ z) + X 1 0 * (X 0 0 * z)‖ + ‖X 0 0 * X 1 1‖ := norm_add_le _ _
      _ ≤ ‖X 0 1 * (X 0 0 * σ z)‖ + ‖X 1 0 * (X 0 0 * z)‖ + ‖X 0 0 * X 1 1‖ := by
          gcongr
          exact norm_add_le _ _
      _ = b * t + ‖X 0 0‖ * ‖X 1 1‖ := by
          simp only [b, t, norm_mul, hσ_norm]
          ring
  by_contra! hlt
  have hct : c ^ 2 ≤ c * t := by
    have hcle : c ≤ t := by linarith
    rw [sq]
    exact mul_le_mul_of_nonneg_left hcle hc
  have ht_pos : 0 < t := by linarith
  have hstrict : (b + c) * t < t ^ 2 := by nlinarith
  linarith

/-- Explicit entrywise norm bound depending solely on $X \in \mathrm{M}(2, \mathbb{C})$ and the
relative-error bound $M \in \mathbb{R}$, controlling every entry of $X_{g, \sigma}$. -/
noncomputable def sigmaCongrEntryBound (X : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) : ℝ :=
  Real.sqrt
    (((3 * (‖X 0 1‖ + ‖X 1 0‖) + 2 * Real.sqrt (‖X 0 0‖ * ‖X 1 1‖)) * (M + 1) +
        ‖X 0 0‖ * (M + 1) ^ 2) ^ 2 +
      ‖X.det‖)

/-- Definitional unfolding of `sigmaCongrEntryBound`. -/
theorem sigmaCongrEntryBound_def (X : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) :
    sigmaCongrEntryBound X M =
      Real.sqrt
        (((3 * (‖X 0 1‖ + ‖X 1 0‖) + 2 * Real.sqrt (‖X 0 0‖ * ‖X 1 1‖)) * (M + 1) +
            ‖X 0 0‖ * (M + 1) ^ 2) ^ 2 +
          ‖X.det‖) := by
  rfl

/-- Nonnegativity of `sigmaCongrEntryBound`. -/
theorem sigmaCongrEntryBound_nonneg (X : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) :
    0 ≤ sigmaCongrEntryBound X M :=
  Real.sqrt_nonneg _

/-- Uniform entrywise bound on $X_{g, \sigma}$ depending only on $X$ and $M$: if $\sigma \in
\{\mathrm{id}, \mathrm{conj}\}$, $X$ is $\sigma$-symmetric, $f(z, 1) = 0$, $\det g = \pm 1$,
$\|g_{10}\| \ge 1$, $\|g_{11}\| \ge 1$, $M \ge 0$, $\|g_{10}(g_{10} z - g_{00})\| \le M$, and
$\|g_{11}(g_{11} z - g_{01})\| \le M + 1$, then every entry of $X_{g, \sigma}$ has norm at most
`sigmaCongrEntryBound X M`. -/
theorem norm_sigmaCongr_entry_le_sigmaCongrEntryBound {σ : ℂ →+* ℂ}
    (hσ : IsConjOrId σ) {X g : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} {M : ℝ}
    (hX : IsSigmaSymm σ X) (hz : sigmaForm σ X z 1 = 0)
    (hg : g.det = 1 ∨ g.det = -1) (hq0 : 1 ≤ ‖g 1 0‖) (hq1 : 1 ≤ ‖g 1 1‖)
    (hM : 0 ≤ M) (hδ0 : ‖g 1 0 * (g 1 0 * z - g 0 0)‖ ≤ M)
    (hδ1 : ‖g 1 1 * (g 1 1 * z - g 0 1)‖ ≤ M + 1) (i j : Fin 2) :
    ‖sigmaCongr σ g X i j‖ ≤ sigmaCongrEntryBound X M := by
  let L : ℝ := 3 * (‖X 0 1‖ + ‖X 1 0‖) + 2 * Real.sqrt (‖X 0 0‖ * ‖X 1 1‖)
  let D : ℝ := L * (M + 1) + ‖X 0 0‖ * (M + 1) ^ 2
  have hL_nonneg : 0 ≤ L := by positivity
  have hD_nonneg : 0 ≤ D := by positivity
  have hlin : ‖2 * X 0 0 * z‖ + ‖X 0 1‖ + ‖X 1 0‖ ≤ L := by
    have hroot := norm_mul_root_le_of_sigmaForm_zero hσ hz
    have h2 : ‖2 * X 0 0 * z‖ = 2 * ‖X 0 0 * z‖ := by
      rw [mul_assoc, norm_mul, Complex.norm_ofNat]
    linarith
  have hD_le_bound : D ≤ sigmaCongrEntryBound X M := by
    rw [sigmaCongrEntryBound_def, ← Real.sqrt_sq hD_nonneg]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg X.det))
  have h00_D : ‖sigmaCongr σ g X 0 0‖ ≤ D := by
    rw [sigmaCongr_zero_zero]
    have hb0 := norm_sigmaForm_le_of_zero hσ (p := g 0 0) hz hq0
    let d0 := ‖g 1 0 * (g 1 0 * z - g 0 0)‖
    have hd0_nonneg : 0 ≤ d0 := norm_nonneg _
    have hd0_le : d0 ≤ M + 1 := by linarith
    have hd0_sq : d0 ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ hd0_nonneg hd0_le 2
    calc
      ‖sigmaForm σ X (g 0 0) (g 1 0)‖ ≤
          (‖2 * X 0 0 * z‖ + ‖X 0 1‖ + ‖X 1 0‖) * d0 + ‖X 0 0‖ * d0 ^ 2 := hb0
      _ ≤ L * (M + 1) + ‖X 0 0‖ * (M + 1) ^ 2 := by
          gcongr
  have h11_D : ‖sigmaCongr σ g X 1 1‖ ≤ D := by
    rw [sigmaCongr_one_one]
    have hb1 := norm_sigmaForm_le_of_zero hσ (p := g 0 1) hz hq1
    let d1 := ‖g 1 1 * (g 1 1 * z - g 0 1)‖
    have hd1_nonneg : 0 ≤ d1 := norm_nonneg _
    have hd1_sq : d1 ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ hd1_nonneg hδ1 2
    calc
      ‖sigmaForm σ X (g 0 1) (g 1 1)‖ ≤
          (‖2 * X 0 0 * z‖ + ‖X 0 1‖ + ‖X 1 0‖) * d1 + ‖X 0 0‖ * d1 ^ 2 := hb1
      _ ≤ L * (M + 1) + ‖X 0 0‖ * (M + 1) ^ 2 := by
          gcongr
  have hY_symm : IsSigmaSymm σ (sigmaCongr σ g X) := hX.sigmaCongr hσ g
  have h01_bound : ‖sigmaCongr σ g X 0 1‖ ≤ sigmaCongrEntryBound X M := by
    let Y := sigmaCongr σ g X
    have hdet_eq : Y.det = X.det := det_sigmaCongr_of_det_pm_one hσ hg X
    have hY_det : Y.det = Y 0 0 * Y 1 1 - Y 0 1 * σ (Y 0 1) := hY_symm.det_eq
    have hoff_eq : Y 0 1 * σ (Y 0 1) = Y 0 0 * Y 1 1 - X.det := by
      linear_combination hY_det - hdet_eq
    have hsq_le : ‖Y 0 1‖ ^ 2 ≤ D ^ 2 + ‖X.det‖ := by
      calc
        ‖Y 0 1‖ ^ 2 = ‖Y 0 1 * σ (Y 0 1)‖ := (hσ.norm_mul_self (Y 0 1)).symm
        _ = ‖Y 0 0 * Y 1 1 - X.det‖ := by rw [hoff_eq]
        _ ≤ ‖Y 0 0 * Y 1 1‖ + ‖X.det‖ := norm_sub_le _ _
        _ = ‖Y 0 0‖ * ‖Y 1 1‖ + ‖X.det‖ := by rw [norm_mul]
        _ ≤ D * D + ‖X.det‖ := by gcongr
        _ = D ^ 2 + ‖X.det‖ := by ring
    rw [sigmaCongrEntryBound_def, ← Real.sqrt_sq (norm_nonneg (Y 0 1))]
    exact Real.sqrt_le_sqrt hsq_le
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact h00_D.trans hD_le_bound
  · exact h01_bound
  · rw [hY_symm.apply_one_zero, hσ.norm_map]
    exact h01_bound
  · exact h11_D.trans hD_le_bound

/-- Additive subgroup $\mathrm{M}(2, \Gamma) \le \mathrm{M}(2, \mathbb{C})$ consisting of $2 \times
2$ complex matrices with all entries in the subring $\Gamma$. -/
def subringMatrixAddSubgroup (Γ : Subring ℂ) : AddSubgroup (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | ∀ i j, X i j ∈ Γ}
  zero_mem' _ _ := Γ.zero_mem
  add_mem' hX hY i j := Γ.add_mem (hX i j) (hY i j)
  neg_mem' hX i j := Γ.neg_mem (hX i j)

/-- Entrywise membership characterization of `subringMatrixAddSubgroup`. -/
@[simp, grind =]
theorem mem_subringMatrixAddSubgroup_iff {Γ : Subring ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ subringMatrixAddSubgroup Γ ↔ ∀ i j, X i j ∈ Γ :=
  Iff.rfl

/-- `subringMatrixAddSubgroup Γ` is closed under matrix multiplication. -/
theorem mul_mem_subringMatrixAddSubgroup {Γ : Subring ℂ} {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ subringMatrixAddSubgroup Γ) (hB : B ∈ subringMatrixAddSubgroup Γ) :
    A * B ∈ subringMatrixAddSubgroup Γ := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact Γ.add_mem (Γ.mul_mem (hA i 0) (hB 0 j)) (Γ.mul_mem (hA i 1) (hB 1 j))

/-- Additive subgroup $\mathrm{M}(2, k^{-1}\Gamma) \le \mathrm{M}(2, \mathbb{C})$ consisting of
$2 \times 2$ complex matrices whose entries are of the form $\gamma / k$ with $\gamma \in \Gamma$.
-/
def invScaleMatrixAddSubgroup (Γ : Subring ℂ) (k : ℕ) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | ∀ i j, ∃ a : Γ, X i j = (a : ℂ) / (k : ℂ)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' hX hY i j := by
    obtain ⟨a, ha⟩ := hX i j
    obtain ⟨b, hb⟩ := hY i j
    refine ⟨a + b, ?_⟩
    rw [Matrix.add_apply, ha, hb, Subring.coe_add, add_div]
  neg_mem' hX i j := by
    obtain ⟨a, ha⟩ := hX i j
    refine ⟨-a, ?_⟩
    rw [Matrix.neg_apply, ha, Subring.coe_neg, neg_div]

/-- Entrywise membership characterization of `invScaleMatrixAddSubgroup`. -/
@[simp, grind =]
theorem mem_invScaleMatrixAddSubgroup_iff {Γ : Subring ℂ} {k : ℕ}
    {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ invScaleMatrixAddSubgroup Γ k ↔ ∀ i j, ∃ a : Γ, X i j = (a : ℂ) / (k : ℂ) :=
  Iff.rfl

/-- For $0 < k$, $X \in \mathrm{M}(2, k^{-1}\Gamma)$ if and only if $k \cdot X \in
\mathrm{M}(2, \Gamma)$. -/
theorem mem_invScaleMatrixAddSubgroup_iff_nsmul_mem {Γ : Subring ℂ} {k : ℕ} (hk : 0 < k)
    {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ invScaleMatrixAddSubgroup Γ k ↔ k • X ∈ subringMatrixAddSubgroup Γ := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [mem_invScaleMatrixAddSubgroup_iff, mem_subringMatrixAddSubgroup_iff]
  constructor
  · intro hX i j
    obtain ⟨a, ha⟩ := hX i j
    have hmul : (k • X) i j = (a : ℂ) := by
      rw [Matrix.smul_apply, nsmul_eq_mul, ha, mul_div_cancel₀ _ hk_ne]
    rw [hmul]
    exact a.2
  · intro hX i j
    refine ⟨⟨(k • X) i j, hX i j⟩, ?_⟩
    change X i j = (k • X) i j / (k : ℂ)
    rw [Matrix.smul_apply, nsmul_eq_mul, mul_div_cancel_left₀ _ hk_ne]

/-- Inclusion $\mathrm{M}(2, \Gamma) \le \mathrm{M}(2, k^{-1}\Gamma)$ for every positive integer
$k > 0$. -/
theorem subringMatrixAddSubgroup_le_invScaleMatrixAddSubgroup (Γ : Subring ℂ) {k : ℕ}
    (hk : 0 < k) :
    subringMatrixAddSubgroup Γ ≤ invScaleMatrixAddSubgroup Γ k := by
  intro X hX
  rw [mem_invScaleMatrixAddSubgroup_iff_nsmul_mem hk]
  exact AddSubgroup.nsmul_mem (subringMatrixAddSubgroup Γ) hX k

/-- Invariance of $\mathrm{M}(2, k^{-1}\Gamma)$ under `sigmaCongr` by matrices with entries
in a $\sigma$-invariant subring $\Gamma$ when $k > 0$. -/
theorem sigmaCongr_mem_invScaleMatrixAddSubgroup {σ : ℂ →+* ℂ} {Γ : Subring ℂ}
    {g X : Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ}
    (hσΓ : ∀ γ ∈ Γ, σ γ ∈ Γ) (hg : ∀ i j, g i j ∈ Γ) (hk : 0 < k)
    (hX : X ∈ invScaleMatrixAddSubgroup Γ k) :
    sigmaCongr σ g X ∈ invScaleMatrixAddSubgroup Γ k := by
  rw [mem_invScaleMatrixAddSubgroup_iff_nsmul_mem hk] at hX ⊢
  have hg_left : (gᵀ).map σ ∈ subringMatrixAddSubgroup Γ := fun i j ↦ hσΓ (g j i) (hg j i)
  have hnsmul : k • sigmaCongr σ g X = (gᵀ).map σ * (k • X) * g := by
    rw [sigmaCongr_def, ← smul_mul_assoc, ← mul_smul_comm]
  rw [hnsmul]
  exact mul_mem_subringMatrixAddSubgroup (mul_mem_subringMatrixAddSubgroup hg_left hX) hg

/-- Hermitian quadratic polynomial $P(z) = a z \bar{z} + b \bar{z} + \bar{b} z + c$ on
$\mathbb{C}$. -/
def hermitianQuadPoly (a b c z : ℂ) : ℂ :=
  a * z * starRingEnd ℂ z + b * starRingEnd ℂ z + starRingEnd ℂ b * z + c

/-- Definitional unfolding of `hermitianQuadPoly`. -/
theorem hermitianQuadPoly_def (a b c z : ℂ) :
    hermitianQuadPoly a b c z =
      a * z * starRingEnd ℂ z + b * starRingEnd ℂ z + starRingEnd ℂ b * z + c := by
  rfl

/-- Representation of `hermitianQuadPoly` as the dehomogenized conjugation $\sigma$-form
of the $2 \times 2$ matrix $\begin{pmatrix} a & b \\ \bar{b} & c \end{pmatrix}$ at $(z, 1)$. -/
theorem hermitianQuadPoly_eq_sigmaForm (a b c z : ℂ) :
    hermitianQuadPoly a b c z =
      sigmaForm (starRingEnd ℂ) (twoByTwo a b (starRingEnd ℂ b) c) z 1 := by
  simp only [hermitianQuadPoly_def, sigmaForm_def, twoByTwo_zero_zero,
    twoByTwo_zero_one, twoByTwo_one_zero, twoByTwo_one_one, map_one, mul_one]
  ring

/-- When $a, c \in \mathbb{R}$ (i.e., $\mathrm{Im}(a) = \mathrm{Im}(c) = 0$), the coefficient
matrix $\begin{pmatrix} a & b \\ \bar{b} & c \end{pmatrix}$ is conjugation-symmetric. -/
theorem isSigmaSymm_hermitianMatrix {a c : ℂ} (ha : a.im = 0) (hc : c.im = 0) (b : ℂ) :
    IsSigmaSymm (starRingEnd ℂ) (twoByTwo a b (starRingEnd ℂ b) c) := by
  rw [isSigmaSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.transpose_apply, Matrix.map_apply, twoByTwo_zero_zero]
    exact (conj_eq_iff_im.mpr ha).symm
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.transpose_apply, Matrix.map_apply,
      twoByTwo_zero_one, twoByTwo_one_zero, starRingEnd_self_apply]
  · simp only [Fin.mk_one, Matrix.transpose_apply, Matrix.map_apply, twoByTwo_one_one]
    exact (conj_eq_iff_im.mpr hc).symm

/-- Exact circle equation for the zeroes of $P(z) = a z \bar{z} + b \bar{z} + \bar{b} z + c$ when
$a, c \in \mathbb{R}$ and $a \neq 0$: $P(z) = 0$ if and only if
$\|z + b/a\|^2 = (\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c)) / \mathrm{Re}(a)^2$. -/
theorem hermitianQuadPoly_eq_zero_iff_of_ne_zero {a b c z : ℂ}
    (ha_im : a.im = 0) (hc_im : c.im = 0) (ha : a ≠ 0) :
    hermitianQuadPoly a b c z = 0 ↔
      ‖z + b / a‖ ^ 2 = (‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2 := by
  have ha_eq : (a.re : ℂ) = a := Complex.ext rfl ha_im.symm
  have hc_eq : (c.re : ℂ) = c := Complex.ext rfl hc_im.symm
  have ha_re : a.re ≠ 0 := by
    intro hre
    apply ha
    rw [← ha_eq, hre, ofReal_zero]
  have hconj_a : starRingEnd ℂ a = a := conj_eq_iff_im.mpr ha_im
  have hident : hermitianQuadPoly a b c z =
      ((a.re * (‖z + b / a‖ ^ 2 - (‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [ha_eq, hc_eq, ← mul_conj' (z + b / a), ← mul_conj' b, map_add, map_div₀, hconj_a,
      hermitianQuadPoly_def]
    field_simp [ha]
    ring
  rw [hident, ofReal_eq_zero, mul_eq_zero, or_iff_right ha_re, sub_eq_zero]

/-- For $a, c \in \mathbb{R}$ with $a \neq 0$, the zero set of `hermitianQuadPoly a b c` is
empty if and only if $\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c) < 0$. -/
theorem setOf_hermitianQuadPoly_eq_zero_eq_empty_iff {a b c : ℂ}
    (ha_im : a.im = 0) (hc_im : c.im = 0) (ha : a ≠ 0) :
    {z : ℂ | hermitianQuadPoly a b c z = 0} = ∅ ↔ ‖b‖ ^ 2 - a.re * c.re < 0 := by
  have ha_re : a.re ≠ 0 := by
    intro hre
    exact ha (Complex.ext hre ha_im)
  have hden_pos : 0 < a.re ^ 2 := sq_pos_of_ne_zero ha_re
  constructor
  · intro hempty
    by_contra! hnonneg
    let R : ℝ := (‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2
    have hR : 0 ≤ R := div_nonneg hnonneg hden_pos.le
    let z₀ : ℂ := (Real.sqrt R : ℂ) - b / a
    have hz₀ : z₀ ∈ {z : ℂ | hermitianQuadPoly a b c z = 0} := by
      rw [Set.mem_ofPred_eq, hermitianQuadPoly_eq_zero_iff_of_ne_zero ha_im hc_im ha]
      have hadd : z₀ + b / a = (Real.sqrt R : ℂ) := sub_add_cancel _ _
      rw [hadd, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg R), Real.sq_sqrt hR]
    rw [hempty] at hz₀
    exact hz₀
  · intro hneg
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [hermitianQuadPoly_eq_zero_iff_of_ne_zero ha_im hc_im ha]
    intro hsq
    have hlt : (‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2 < 0 := div_neg_of_neg_of_pos hneg hden_pos
    have hnn : 0 ≤ ‖z + b / a‖ ^ 2 := sq_nonneg _
    linarith

/-- For $a, c \in \mathbb{R}$ with $a \neq 0$, the zero set of `hermitianQuadPoly a b c` is
the singleton $\{-b / a\}$ if and only if $\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c) = 0$. -/
theorem setOf_hermitianQuadPoly_eq_zero_eq_singleton_iff {a b c : ℂ}
    (ha_im : a.im = 0) (hc_im : c.im = 0) (ha : a ≠ 0) :
    {z : ℂ | hermitianQuadPoly a b c z = 0} = {-b / a} ↔ ‖b‖ ^ 2 - a.re * c.re = 0 := by
  have ha_re : a.re ≠ 0 := by
    intro hre
    exact ha (Complex.ext hre ha_im)
  have hden_ne : a.re ^ 2 ≠ 0 := pow_ne_zero 2 ha_re
  constructor
  · intro hsing
    have hmem : -b / a ∈ {z : ℂ | hermitianQuadPoly a b c z = 0} := by
      rw [hsing]
      exact Set.mem_singleton _
    have hzero : hermitianQuadPoly a b c (-b / a) = 0 := hmem
    rw [hermitianQuadPoly_eq_zero_iff_of_ne_zero ha_im hc_im ha] at hzero
    have hadd : -b / a + b / a = 0 := by ring
    rw [hadd, norm_zero, sq, mul_zero, eq_comm, div_eq_zero_iff, or_iff_left hden_ne] at hzero
    exact hzero
  · intro hdisc
    ext z
    simp only [Set.mem_singleton_iff]
    change hermitianQuadPoly a b c z = 0 ↔ z = -b / a
    rw [hermitianQuadPoly_eq_zero_iff_of_ne_zero ha_im hc_im ha, hdisc, zero_div, sq_eq_zero_iff,
      norm_eq_zero]
    constructor
    · intro hz
      linear_combination hz
    · intro hz
      rw [hz]
      ring

/-- Every root $z$ of $P(z) = a z \bar{z} + b \bar{z} + \bar{b} z + c$ with $a, c \in \mathbb{R}$
and $a \neq 0$ satisfies $\|z\| \le \|b / a\| +
\sqrt{(\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c)) / \mathrm{Re}(a)^2}$. -/
theorem norm_le_of_hermitianQuadPoly_eq_zero {a b c z : ℂ}
    (ha_im : a.im = 0) (hc_im : c.im = 0) (ha : a ≠ 0)
    (hz : hermitianQuadPoly a b c z = 0) :
    ‖z‖ ≤ ‖b / a‖ + Real.sqrt ((‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2) := by
  have hsq := (hermitianQuadPoly_eq_zero_iff_of_ne_zero ha_im hc_im ha).mp hz
  have hrad : ‖z + b / a‖ = Real.sqrt ((‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖z‖ = ‖(z + b / a) - b / a‖ := by ring_nf
    _ ≤ ‖z + b / a‖ + ‖b / a‖ := norm_sub_le _ _
    _ = ‖b / a‖ + Real.sqrt ((‖b‖ ^ 2 - a.re * c.re) / a.re ^ 2) := by rw [hrad, add_comm]

/-- Degenerate $a = 0$ formula $P(z) = 2\,\mathrm{Re}(\bar{b} z) + c$ describing an affine line in
$\mathbb{C}$ when $b \neq 0$ and $c \in \mathbb{R}$. -/
theorem hermitianQuadPoly_zero_left (b c z : ℂ) :
    hermitianQuadPoly 0 b c z = (2 * (starRingEnd ℂ b * z).re : ℂ) + c := by
  have h2 : starRingEnd ℂ b * z + b * starRingEnd ℂ z = (2 * (starRingEnd ℂ b * z).re : ℂ) := by
    simpa only [map_mul, starRingEnd_self_apply, ofReal_mul, ofReal_ofNat] using
      add_conj (starRingEnd ℂ b * z)
  rw [hermitianQuadPoly_def]
  linear_combination h2

/-- For $a = 0$, $b \neq 0$, and $c \in \mathbb{R}$, the zero set of `hermitianQuadPoly 0 b c`
is the parametric affine line
$\{ -(\mathrm{Re}(c) / (2 \|b\|^2)) b + t (i b) \mid t \in \mathbb{R} \} \subseteq \mathbb{C}$.
-/
theorem setOf_hermitianQuadPoly_zero_left_eq_affineLine {b c : ℂ} (hb : b ≠ 0) (hc : c.im = 0) :
    {z : ℂ | hermitianQuadPoly 0 b c z = 0} =
      Set.range (fun t : ℝ ↦
        (-((c.re / (2 * ‖b‖ ^ 2) : ℝ) : ℂ)) * b + (t : ℂ) * (Complex.I * b)) := by
  have hc_eq : (c.re : ℂ) = c := Complex.ext rfl hc.symm
  have hb_norm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb2_ne : (2 * ‖b‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hmul_re : ∀ w : ℂ, (starRingEnd ℂ b * (w * b)).re = ‖b‖ ^ 2 * w.re := fun w ↦ by
    have h : starRingEnd ℂ b * (w * b) = ((‖b‖ ^ 2 : ℝ) : ℂ) * w := by
      rw [show starRingEnd ℂ b * (w * b) = (b * starRingEnd ℂ b) * w by ring, mul_conj',
        ← ofReal_pow]
    rw [h, re_ofReal_mul]
  have hzero_iff : ∀ z : ℂ, hermitianQuadPoly 0 b c z = 0 ↔
      2 * (starRingEnd ℂ b * z).re + c.re = 0 := fun z ↦ by
    rw [show hermitianQuadPoly 0 b c z = ((2 * (starRingEnd ℂ b * z).re + c.re : ℝ) : ℂ) by
      rw [hermitianQuadPoly_zero_left, ← hc_eq]; push_cast; rfl, ofReal_eq_zero]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_range, hzero_iff]
  constructor
  · intro hz
    let w : ℂ := z / b
    have hzb : z = w * b := (div_mul_cancel₀ z hb).symm
    rw [hzb, hmul_re] at hz
    have hw_re : w.re = -(c.re / (2 * ‖b‖ ^ 2)) := by field_simp [hb2_ne]; linarith
    refine ⟨w.im, ?_⟩
    have hw_eq : w = (-((c.re / (2 * ‖b‖ ^ 2) : ℝ) : ℂ)) + (w.im : ℂ) * Complex.I := by
      simpa only [hw_re, ofReal_neg] using (Complex.re_add_im w).symm
    rw [hzb]; linear_combination -b * hw_eq
  · rintro ⟨t, rfl⟩
    rw [show (-((c.re / (2 * ‖b‖ ^ 2) : ℝ) : ℂ)) * b + (t : ℂ) * (Complex.I * b) =
        ((-((c.re / (2 * ‖b‖ ^ 2) : ℝ) : ℂ)) + (t : ℂ) * Complex.I) * b by ring, hmul_re]
    simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    field_simp [hb2_ne]; ring

/-- For $a = 0$, $b \neq 0$, and $c \in \mathbb{R}$, the zero set of `hermitianQuadPoly 0 b c`
is the carrier of a one-dimensional real affine subspace of $\mathbb{C}$ (an affine line). -/
theorem exists_affineSubspace_hermitianQuadPoly_zero_left {b c : ℂ} (hb : b ≠ 0) (hc : c.im = 0) :
    ∃ L : AffineSubspace ℝ ℂ,
      (L : Set ℂ) = {z : ℂ | hermitianQuadPoly 0 b c z = 0} ∧ Module.finrank ℝ L.direction = 1 := by
  let p₀ : ℂ := (-((c.re / (2 * ‖b‖ ^ 2) : ℝ) : ℂ)) * b
  let v : ℂ := Complex.I * b
  refine ⟨AffineSubspace.mk' p₀ (Submodule.span ℝ {v}), ?_, ?_⟩
  · rw [setOf_hermitianQuadPoly_zero_left_eq_affineLine hb hc]
    ext z
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
      Complex.real_smul, Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by linear_combination ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, by linear_combination ht⟩⟩
  · rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (mul_ne_zero Complex.I_ne_zero hb)

/-- Concrete integer-coefficient witness ($a = -1$, $b = 0$, $c = 2$, $z = \sqrt{2}$) showing that
the circle right-hand side requires denominator $\mathrm{Re}(a)^2$ rather than $\mathrm{Re}(a)$:
$P(\sqrt{2}) = 0$ is inhabited, whereas $(\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c)) / \mathrm{Re}(a)
= -2 < 0$. -/
theorem hermitianQuadPoly_remark_denom_counterexample :
    (-1 : ℂ).im = 0 ∧ (2 : ℂ).im = 0 ∧ (-1 : ℂ) ≠ 0 ∧
      hermitianQuadPoly (-1) 0 2 (Real.sqrt 2 : ℂ) = 0 ∧
      (‖(0 : ℂ)‖ ^ 2 - (-1 : ℂ).re * (2 : ℂ).re) / (-1 : ℂ).re < 0 := by
  refine ⟨by simp, by simp, by norm_num, ?_, ?_⟩
  · rw [hermitianQuadPoly_eq_zero_iff_of_ne_zero (by simp) (by simp) (by norm_num)]
    simp only [zero_div, add_zero, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_zero]
    norm_num
  · norm_num

end Papers.arxiv_2512_06937
