module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miriam Manoel, Leandro Nery, "On affine
   homogeneous polynomial centrosymmetric matrices", arXiv:2503.20141v1,
   https://arxiv.org/abs/2503.20141. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20141.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Split-Complex Hyperbolic Rotations and Invariant Polynomial Ring

This module formalizes Section 4.1 of Manoel and Nery
(`arXiv:2503.20141v1`), establishing the identification between the real Minkowski plane
`\mathbb{R}^{1+1}` and the split-complex algebra `SplitComplex ℝ`, the action of hyperbolic
rotations `e^{h\theta} = \cosh\theta + h\sinh\theta`, and Proposition 4.1:
the invariant polynomial ring under a nontrivial hyperbolic rotation (`\alpha^2 - \beta^2 = 1`,
`\beta \neq 0`) is generated as an `\mathbb{R}`-algebra by the Minkowski quadratic norm
`x^2 - y^2`.

## Main declarations

* `Papers.arxiv_2503_20141.minkowskiToSplitComplex`: the `\mathbb{R}`-linear isomorphism
  `(\mathbb{R} \times \mathbb{R}) \simeqₗ[\mathbb{R}] SplitComplex \mathbb{R}` matching the
  split-complex quadratic norm with `x^2 - y^2` (`norm_minkowskiToSplitComplex`).
* `Papers.arxiv_2503_20141.hyperbolicExp`: the split-complex hyperbolic exponential
  `\cosh\theta + \omega\sinh\theta`, whose left multiplication intertwines with
  `lorentzRotReal \theta` (`hyperbolicExp_mul_minkowskiToSplitComplex`) and preserves
  `QuadraticAlgebra.norm` (`norm_hyperbolicExp_mul`).
* `Papers.arxiv_2503_20141.minkowskiNormPoly`: the bivariate polynomial `X 0 ^ 2 - X 1 ^ 2` in
  `MvPolynomial (Fin 2) R`, transformed by `linAction2x2 \alpha \beta` via scaling by
  `\alpha^2 - \beta^2` (`linAction2x2_minkowskiNormPoly`).
* `Papers.arxiv_2503_20141.invariant_subalgebra_eq_adjoin_minkowskiNormPoly` and
  `Papers.arxiv_2503_20141.lorentz_invariant_subalgebra_eq_adjoin`: Hilbert basis characterization
  showing that `linAction2x2 \alpha \beta f = f` holds if and only if
  `f \in Algebra.adjoin \mathbb{R} {minkowskiNormPoly}` whenever `\alpha^2 - \beta^2 = 1` and
  `\beta \neq 0`.
* `Papers.arxiv_2503_20141.homog_invariant_odd_eq_zero` and
  `Papers.arxiv_2503_20141.homog_invariant_even_exists`: graded consequences showing that every
  invariant homogeneous polynomial of odd degree vanishes, while every invariant homogeneous
  polynomial of even degree `n` is a unique scalar multiple of `minkowskiNormPoly ^ (n / 2)`.

## Source correspondence

Corresponds to `centrosymetric_matrices.tex` (`arXiv:2503.20141v1`), Subsection 4.1
(lines 462–485):
* Minkowski plane and split-complex norm (Eq. (6)): `minkowskiToSplitComplex`,
  `norm_minkowskiToSplitComplex`, `hyperbolicExp`, `hyperbolicExp_mul_minkowskiToSplitComplex`,
  `norm_hyperbolicExp_mul`.
* Null-coordinate diagonalization and Hilbert basis (Proposition 4.1, lines 479–484):
  `minkowskiNormPoly`, `linAction2x2_minkowskiNormPoly`, `mem_adjoin_minkowskiNormPoly_fixed`,
  `invariant_subalgebra_eq_adjoin_minkowskiNormPoly`, `lorentz_invariant_subalgebra_eq_adjoin`,
  `homog_invariant_odd_eq_zero`, `homog_invariant_even_exists`.
-/

public section

namespace Papers.arxiv_2503_20141

open MvPolynomial

/-! ### 1. Minkowski plane and split-complex hyperbolic rotations -/

section SplitComplexMinkowski

/-- The canonical `\mathbb{R}`-linear isomorphism identifying the Minkowski plane
`\mathbb{R} \times \mathbb{R}` with the split-complex algebra `SplitComplex \mathbb{R}` via
`(x, y) \mapsto x + \omega y`. -/
@[nolint defsWithUnderscore]
def minkowskiToSplitComplex : (ℝ × ℝ) ≃ₗ[ℝ] SplitComplex ℝ where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re, z.im)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  left_inv p := by ext <;> rfl
  right_inv z := by ext <;> rfl

/-- Evaluation of `minkowskiToSplitComplex` on `(x, y) : ℝ × ℝ`. -/
@[simp]
theorem minkowskiToSplitComplex_apply (p : ℝ × ℝ) :
    minkowskiToSplitComplex p = ⟨p.1, p.2⟩ := by
  unfold minkowskiToSplitComplex; rfl

/-- Evaluation of `minkowskiToSplitComplex.symm` on `z : SplitComplex ℝ`. -/
@[simp]
theorem minkowskiToSplitComplex_symm_apply (z : SplitComplex ℝ) :
    minkowskiToSplitComplex.symm z = (z.re, z.im) := by
  unfold minkowskiToSplitComplex; rfl

/-- Under `minkowskiToSplitComplex`, the quadratic norm on `SplitComplex ℝ` coincides with the
squared Minkowski norm `x^2 - y^2` (Eq. (6)). -/
theorem norm_minkowskiToSplitComplex (p : ℝ × ℝ) :
    QuadraticAlgebra.norm (minkowskiToSplitComplex p) = p.1 ^ 2 - p.2 ^ 2 := by
  rw [SplitComplex.norm_eq_re_sq_sub_im_sq, minkowskiToSplitComplex_apply]

/-- The split-complex hyperbolic exponential `e^{h\theta} = \cosh\theta + \omega\sinh\theta`
representing a Lorentz boost of rapidity `\theta : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def hyperbolicExp (θ : ℝ) : SplitComplex ℝ :=
  ⟨Real.cosh θ, Real.sinh θ⟩

/-- Definitional expansion of `hyperbolicExp`. -/
theorem hyperbolicExp_def (θ : ℝ) :
    hyperbolicExp θ = ⟨Real.cosh θ, Real.sinh θ⟩ := by
  unfold hyperbolicExp; rfl

/-- Real part of `hyperbolicExp θ`. -/
@[simp]
theorem hyperbolicExp_re (θ : ℝ) : (hyperbolicExp θ).re = Real.cosh θ := by
  unfold hyperbolicExp; rfl

/-- Split-imaginary part of `hyperbolicExp θ`. -/
@[simp]
theorem hyperbolicExp_im (θ : ℝ) : (hyperbolicExp θ).im = Real.sinh θ := by
  unfold hyperbolicExp; rfl

/-- At `\theta = 0`, `hyperbolicExp 0 = 1`. -/
@[simp]
theorem hyperbolicExp_zero : hyperbolicExp 0 = 1 := by
  unfold hyperbolicExp
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Split-complex conjugation sends `hyperbolicExp θ` to `hyperbolicExp (-θ)`. -/
theorem star_hyperbolicExp (θ : ℝ) :
    star (hyperbolicExp θ) = hyperbolicExp (-θ) := by
  rw [hyperbolicExp_def, SplitComplex.star_mk, hyperbolicExp_def]
  simp

/-- Addition law `hyperbolicExp (θ₁ + θ₂) = hyperbolicExp θ₁ * hyperbolicExp θ₂`. -/
theorem hyperbolicExp_add (θ₁ θ₂ : ℝ) :
    hyperbolicExp (θ₁ + θ₂) = hyperbolicExp θ₁ * hyperbolicExp θ₂ := by
  ext
  · simp [Real.cosh_add]
  · simp [Real.sinh_add]
    ring

/-- Inverse relation `hyperbolicExp θ * hyperbolicExp (-θ) = 1`. -/
theorem hyperbolicExp_mul_neg (θ : ℝ) :
    hyperbolicExp θ * hyperbolicExp (-θ) = 1 := by
  rw [← hyperbolicExp_add, add_neg_cancel, hyperbolicExp_zero]

/-- The split-complex quadratic norm of `hyperbolicExp θ` equals `1`. -/
@[simp]
theorem norm_hyperbolicExp (θ : ℝ) :
    QuadraticAlgebra.norm (hyperbolicExp θ) = 1 := by
  rw [SplitComplex.norm_eq_re_sq_sub_im_sq]
  simp [Real.cosh_sq_sub_sinh_sq]

/-- Left multiplication by `hyperbolicExp θ` preserves `QuadraticAlgebra.norm` on
`SplitComplex ℝ`. -/
theorem norm_hyperbolicExp_mul (θ : ℝ) (z : SplitComplex ℝ) :
    QuadraticAlgebra.norm (hyperbolicExp θ * z) = QuadraticAlgebra.norm z := by
  rw [map_mul, norm_hyperbolicExp, one_mul]

/-- Left multiplication by `hyperbolicExp θ` in `SplitComplex ℝ` corresponds under
`minkowskiToSplitComplex` to matrix-vector multiplication by `lorentzRotReal θ` on a vector
`v : Fin 2 → ℝ`. -/
theorem hyperbolicExp_mul_minkowskiToSplitComplex_vec (θ : ℝ) (v : Fin 2 → ℝ) :
    hyperbolicExp θ * minkowskiToSplitComplex (v 0, v 1) =
      minkowskiToSplitComplex
        ((lorentzRotReal θ).mulVec v 0, (lorentzRotReal θ).mulVec v 1) := by
  ext <;> simp [lorentzRotReal_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- Left multiplication by `hyperbolicExp θ` in `SplitComplex ℝ` corresponds under
`minkowskiToSplitComplex` to the action of `lorentzRotReal θ` on `(p.1, p.2) : ℝ × ℝ`. -/
theorem hyperbolicExp_mul_minkowskiToSplitComplex (θ : ℝ) (p : ℝ × ℝ) :
    hyperbolicExp θ * minkowskiToSplitComplex p =
      minkowskiToSplitComplex
        ((lorentzRotReal θ).mulVec ![p.1, p.2] 0, (lorentzRotReal θ).mulVec ![p.1, p.2] 1) := by
  simpa using hyperbolicExp_mul_minkowskiToSplitComplex_vec θ ![p.1, p.2]

/-- The Lorentz rotation `lorentzRotReal θ` preserves the Minkowski quadratic form
`v 0 ^ 2 - v 1 ^ 2`. -/
theorem norm_lorentzRotReal_mulVec (θ : ℝ) (v : Fin 2 → ℝ) :
    ((lorentzRotReal θ).mulVec v 0) ^ 2 - ((lorentzRotReal θ).mulVec v 1) ^ 2 =
      v 0 ^ 2 - v 1 ^ 2 := by
  have h1 := norm_minkowskiToSplitComplex
    ((lorentzRotReal θ).mulVec v 0, (lorentzRotReal θ).mulVec v 1)
  have h2 := norm_minkowskiToSplitComplex (v 0, v 1)
  rw [← h1, ← h2, ← hyperbolicExp_mul_minkowskiToSplitComplex_vec, norm_hyperbolicExp_mul]

end SplitComplexMinkowski

/-! ### 2. The Minkowski quadratic norm polynomial and invariant subalgebra -/

section MinkowskiNormPoly

/-- The bivariate Minkowski norm polynomial `x^2 - y^2` in `MvPolynomial (Fin 2) R`
(Eq. (6)). -/
@[nolint defsWithUnderscore]
noncomputable def minkowskiNormPoly {R : Type*} [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 - X 1 ^ 2

/-- Definitional expansion of `minkowskiNormPoly`. -/
theorem minkowskiNormPoly_def {R : Type*} [CommRing R] :
    (minkowskiNormPoly : MvPolynomial (Fin 2) R) = X 0 ^ 2 - X 1 ^ 2 := by
  unfold minkowskiNormPoly; rfl

/-- `minkowskiNormPoly` is homogeneous of total degree `2`. -/
theorem minkowskiNormPoly_isHomogeneous {R : Type*} [CommRing R] :
    (minkowskiNormPoly (R := R)).IsHomogeneous 2 :=
  ((isHomogeneous_X R (0 : Fin 2)).pow 2).sub ((isHomogeneous_X R (1 : Fin 2)).pow 2)

/-- The `k`-th power `minkowskiNormPoly ^ k` is homogeneous of total degree `2 * k`. -/
theorem minkowskiNormPoly_pow_isHomogeneous {R : Type*} [CommRing R] (k : ℕ) :
    ((minkowskiNormPoly (R := R)) ^ k).IsHomogeneous (2 * k) := by
  simpa [mul_comm] using (minkowskiNormPoly_isHomogeneous (R := R)).pow k

/-- Over any nontrivial commutative ring `R`, `minkowskiNormPoly` is nonzero. -/
theorem minkowskiNormPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (minkowskiNormPoly (R := R)) ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 2)) h0
  rw [minkowskiNormPoly_def, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero,
    Finsupp.sub_apply, Finsupp.zero_apply] at hcoeff
  have h00 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ 2).coeff (Finsupp.single 0 2) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial]
    simp
  have h10 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ 2).coeff (Finsupp.single 0 2) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial]
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := by
      intro heq
      have hval := DFunLike.congr_fun heq 1
      simp at hval
    simp [hne]
  rw [h00, h10, sub_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- Under the linear plane action `linAction2x2 α β`, `minkowskiNormPoly` scales by
`\alpha^2 - \beta^2`. -/
theorem linAction2x2_minkowskiNormPoly {R : Type*} [CommRing R] (α β : R) :
    linAction2x2 α β minkowskiNormPoly = C (α ^ 2 - β ^ 2) * minkowskiNormPoly := by
  rw [minkowskiNormPoly_def]
  simp only [map_sub, map_pow, linAction2x2_X_zero, linAction2x2_X_one]
  ring

/-- When `\alpha^2 - \beta^2 = 1`, `minkowskiNormPoly` is fixed by `linAction2x2 α β`. -/
theorem linAction2x2_minkowskiNormPoly_of_hyperbolic {R : Type*} [CommRing R] {α β : R}
    (h : α ^ 2 - β ^ 2 = 1) :
    linAction2x2 α β minkowskiNormPoly = minkowskiNormPoly := by
  rw [linAction2x2_minkowskiNormPoly, h, map_one, one_mul]

/-- Every polynomial in the `R`-subalgebra generated by `minkowskiNormPoly` is fixed by
`linAction2x2 α β` whenever `\alpha^2 - \beta^2 = 1`. -/
theorem mem_adjoin_minkowskiNormPoly_fixed {R : Type*} [CommRing R] {α β : R}
    (h : α ^ 2 - β ^ 2 = 1) {f : MvPolynomial (Fin 2) R}
    (hf : f ∈ Algebra.adjoin R {minkowskiNormPoly}) :
    linAction2x2 α β f = f := by
  have hle :
      Algebra.adjoin R {minkowskiNormPoly} ≤
        AlgHom.equalizer (linAction2x2 α β) (AlgHom.id R (MvPolynomial (Fin 2) R)) := by
    refine Algebra.adjoin_le fun p hp ↦ ?_
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact linAction2x2_minkowskiNormPoly_of_hyperbolic h
  exact hle hf

end MinkowskiNormPoly

/-! ### 3. Null coordinates and Hilbert basis for hyperbolic-rotation invariants -/

section NullCoordsAndHilbertBasis

/-- Null-coordinate forward `\mathbb{R}`-algebra endomorphism sending `X 0 \mapsto X 0 + X 1`
and `X 1 \mapsto X 0 - X 1`. -/
private noncomputable def nullToEndo : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![X 0 + X 1, X 0 - X 1]

/-- Null-coordinate inverse `\mathbb{R}`-algebra endomorphism sending
`X 0 \mapsto \frac{1}{2}(X 0 + X 1)` and `X 1 \mapsto \frac{1}{2}(X 0 - X 1)`. -/
private noncomputable def nullInvEndo : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![C (1 / 2 : ℝ) * (X 0 + X 1), C (1 / 2 : ℝ) * (X 0 - X 1)]

private lemma nullToEndo_X_zero : nullToEndo (X 0) = X 0 + X 1 := by
  simp [nullToEndo]

private lemma nullToEndo_X_one : nullToEndo (X 1) = X 0 - X 1 := by
  simp [nullToEndo]

private lemma nullInvEndo_X_zero : nullInvEndo (X 0) = C (1 / 2 : ℝ) * (X 0 + X 1) := by
  simp [nullInvEndo]

private lemma nullInvEndo_X_one : nullInvEndo (X 1) = C (1 / 2 : ℝ) * (X 0 - X 1) := by
  simp [nullInvEndo]

private lemma nullToEndo_comp_nullInvEndo :
    nullToEndo.comp nullInvEndo = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, AlgHom.coe_comp, Function.comp_apply,
      AlgHom.coe_id, id_eq]
    rw [nullInvEndo_X_zero, map_mul, map_add, nullToEndo_X_zero, nullToEndo_X_one,
      ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    have h2 :
        C (1 / 2 : ℝ) * (X (0 : Fin 2) + X 1 + (X 0 - X 1)) =
          C (1 / 2 : ℝ) * C (2 : ℝ) * X 0 := by
      rw [map_ofNat]; ring
    rw [h2, ← C_mul]
    norm_num
  · simp only [Fin.mk_one, Fin.isValue, AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    rw [nullInvEndo_X_one, map_mul, map_sub, nullToEndo_X_zero, nullToEndo_X_one,
      ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    have h2 :
        C (1 / 2 : ℝ) * (X (0 : Fin 2) + X 1 - (X 0 - X 1)) =
          C (1 / 2 : ℝ) * C (2 : ℝ) * X 1 := by
      rw [map_ofNat]; ring
    rw [h2, ← C_mul]
    norm_num

private lemma nullInvEndo_comp_nullToEndo :
    nullInvEndo.comp nullToEndo = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, AlgHom.coe_comp, Function.comp_apply,
      AlgHom.coe_id, id_eq]
    rw [nullToEndo_X_zero, map_add, nullInvEndo_X_zero, nullInvEndo_X_one]
    have h2 :
        C (1 / 2 : ℝ) * (X (0 : Fin 2) + X 1) + C (1 / 2 : ℝ) * (X 0 - X 1) =
          C (1 / 2 : ℝ) * C (2 : ℝ) * X 0 := by
      rw [map_ofNat]; ring
    rw [h2, ← C_mul]
    norm_num
  · simp only [Fin.mk_one, Fin.isValue, AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    rw [nullToEndo_X_one, map_sub, nullInvEndo_X_zero, nullInvEndo_X_one]
    have h2 :
        C (1 / 2 : ℝ) * (X (0 : Fin 2) + X 1) - C (1 / 2 : ℝ) * (X 0 - X 1) =
          C (1 / 2 : ℝ) * C (2 : ℝ) * X 1 := by
      rw [map_ofNat]; ring
    rw [h2, ← C_mul]
    norm_num

/-- The null-coordinate `\mathbb{R}`-algebra automorphism of `MvPolynomial (Fin 2) ℝ` sending
`X 0 \mapsto X 0 + X 1` and `X 1 \mapsto X 0 - X 1`. -/
private noncomputable def nullAlgEquiv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom nullToEndo nullInvEndo nullToEndo_comp_nullInvEndo nullInvEndo_comp_nullToEndo

private lemma nullAlgEquiv_X_zero : nullAlgEquiv (X 0) = X 0 + X 1 :=
  nullToEndo_X_zero

private lemma nullAlgEquiv_X_one : nullAlgEquiv (X 1) = X 0 - X 1 :=
  nullToEndo_X_one

private lemma nullAlgEquiv_C (r : ℝ) : nullAlgEquiv (C r) = C r := by
  simp [nullAlgEquiv, nullToEndo]

private lemma nullAlgEquiv_mul_X : nullAlgEquiv (X 0 * X 1) = minkowskiNormPoly := by
  rw [map_mul, nullAlgEquiv_X_zero, nullAlgEquiv_X_one, minkowskiNormPoly_def]
  ring

/-- Diagonal scaling `\mathbb{R}`-algebra endomorphism `(X 0, X 1) \mapsto (u X 0, v X 1)`. -/
private noncomputable def diagScalingEndo (u v : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![C u * X 0, C v * X 1]

private lemma diagScalingEndo_X_zero (u v : ℝ) : diagScalingEndo u v (X 0) = C u * X 0 := by
  simp [diagScalingEndo]

private lemma diagScalingEndo_X_one (u v : ℝ) : diagScalingEndo u v (X 1) = C v * X 1 := by
  simp [diagScalingEndo]

/-- Under `nullAlgEquiv`, `linAction2x2 α β` conjugates to diagonal scaling by
`(\alpha + \beta, \alpha - \beta)`. -/
private lemma nullAlgEquiv_diagScalingEndo (α β : ℝ) (g : MvPolynomial (Fin 2) ℝ) :
    nullAlgEquiv (diagScalingEndo (α + β) (α - β) g) = linAction2x2 α β (nullAlgEquiv g) := by
  have hcomp :
      nullAlgEquiv.toAlgHom.comp (diagScalingEndo (α + β) (α - β)) =
        (linAction2x2 α β).comp nullAlgEquiv.toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i
    · simp [diagScalingEndo_X_zero, nullAlgEquiv_X_zero, nullAlgEquiv_C,
        linAction2x2_X_zero, linAction2x2_X_one]
      ring
    · simp [diagScalingEndo_X_one, nullAlgEquiv_X_one, nullAlgEquiv_C,
        linAction2x2_X_zero, linAction2x2_X_one]
      ring
  exact DFunLike.congr_fun hcomp g

/-- Monomial action of `diagScalingEndo u v`. -/
private lemma diagScalingEndo_monomial (u v : ℝ) (d : Fin 2 →₀ ℕ) (c : ℝ) :
    diagScalingEndo u v (monomial d c) = monomial d (c * u ^ d 0 * v ^ d 1) := by
  have hmon :
      (monomial d c : MvPolynomial (Fin 2) ℝ) = C c * (X 0 ^ d 0 * X 1 ^ d 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  have hmon' :
      (monomial d (c * u ^ d 0 * v ^ d 1) : MvPolynomial (Fin 2) ℝ) =
        C (c * u ^ d 0 * v ^ d 1) * (X 0 ^ d 0 * X 1 ^ d 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [hmon, hmon', map_mul, map_mul, map_pow, map_pow, diagScalingEndo_X_zero,
    diagScalingEndo_X_one, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
    mul_pow, mul_pow, ← C_pow, ← C_pow, map_mul, map_mul]
  ring

/-- Coefficient formula for `diagScalingEndo u v g`. -/
private lemma diagScalingEndo_coeff (u v : ℝ) (g : MvPolynomial (Fin 2) ℝ) (d : Fin 2 →₀ ℕ) :
    (diagScalingEndo u v g).coeff d = g.coeff d * u ^ d 0 * v ^ d 1 := by
  conv_lhs => rw [g.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single d]
  · simp [diagScalingEndo_monomial, coeff_monomial]
  · intro e _ hed
    simp [diagScalingEndo_monomial, coeff_monomial, hed]
  · intro hd
    rw [notMem_support_iff.mp hd]
    simp

/-- Over `ℝ`, if `\alpha^2 - \beta^2 = 1` and `\beta \neq 0`, then `(\alpha + \beta)^a =
(\alpha + \beta)^b` forces `a = b`. -/
private lemma hyperbolic_eigenvalue_pow_inj {α β : ℝ} (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0)
    {a b : ℕ} (hpow : (α + β) ^ a = (α + β) ^ b) :
    a = b := by
  have hprod : (α + β) * (α - β) = 1 := by linear_combination hdet
  have hr_ne : α + β ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hnot_one : α + β ≠ 1 := by
    intro h1
    have hsub1 : α - β = 1 := by
      rw [h1, one_mul] at hprod
      exact hprod
    apply hβ
    linarith
  have hnot_neg_one : α + β ≠ -1 := by
    intro h1
    have hsub1 : α - β = -1 := by
      rw [h1, neg_one_mul] at hprod
      linarith
    apply hβ
    linarith
  have hsq_ne : (α + β) ^ 2 ≠ 1 := by
    intro hsq
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact hnot_one h1
    · exact hnot_neg_one h1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    rw [pow_add] at hpow
    have hk1 : (α + β) ^ (k + 1) = 1 :=
      mul_left_cancel₀ (pow_ne_zero a hr_ne) (by simpa using hpow.symm)
    have habs : |(α + β) ^ (k + 1)| = 1 := by rw [hk1, abs_one]
    rw [abs_pow] at habs
    have habs1 : |α + β| = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact ne_of_lt (pow_lt_one₀ (abs_nonneg _) hlt1 (Nat.succ_ne_zero k)) habs
      · exact ne_of_gt (one_lt_pow₀ hgt1 (Nat.succ_ne_zero k)) habs
    have hsq1 : (α + β) ^ 2 = 1 := by
      rw [← sq_abs, habs1, one_pow]
    exact hsq_ne hsq1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
    rw [pow_add] at hpow
    have hk1 : (α + β) ^ (k + 1) = 1 :=
      mul_left_cancel₀ (pow_ne_zero b hr_ne) (by simpa using hpow)
    have habs : |(α + β) ^ (k + 1)| = 1 := by rw [hk1, abs_one]
    rw [abs_pow] at habs
    have habs1 : |α + β| = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact ne_of_lt (pow_lt_one₀ (abs_nonneg _) hlt1 (Nat.succ_ne_zero k)) habs
      · exact ne_of_gt (one_lt_pow₀ hgt1 (Nat.succ_ne_zero k)) habs
    have hsq1 : (α + β) ^ 2 = 1 := by
      rw [← sq_abs, habs1, one_pow]
    exact hsq_ne hsq1

/-- **Proposition 4.1 of Manoel–Nery**: For any hyperbolic parameters
`\alpha, \beta \in \mathbb{R}` with `\alpha^2 - \beta^2 = 1` and `\beta \neq 0`, a bivariate
polynomial `f \in \mathbb{R}[x, y]` is invariant under `linAction2x2 α β` if and only if it lies
in the `\mathbb{R}`-subalgebra generated by `minkowskiNormPoly = x^2 - y^2`. -/
theorem invariant_subalgebra_eq_adjoin_minkowskiNormPoly {α β : ℝ}
    (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0) (f : MvPolynomial (Fin 2) ℝ) :
    linAction2x2 α β f = f ↔ f ∈ Algebra.adjoin ℝ {minkowskiNormPoly} := by
  refine ⟨fun hinv ↦ ?_, mem_adjoin_minkowskiNormPoly_fixed hdet⟩
  set g : MvPolynomial (Fin 2) ℝ := nullAlgEquiv.symm f
  have hg_inv : diagScalingEndo (α + β) (α - β) g = g := by
    apply nullAlgEquiv.injective
    rw [nullAlgEquiv_diagScalingEndo]
    simpa [g] using hinv
  have hprod : (α + β) * (α - β) = 1 := by linear_combination hdet
  have hg_mem : g ∈ Algebra.adjoin ℝ {X (0 : Fin 2) * X 1} := by
    rw [g.as_sum]
    refine Subalgebra.sum_mem _ fun d hd ↦ ?_
    have hcoeff_ne : g.coeff d ≠ 0 := mem_support_iff.mp hd
    have hcoeff_eq := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff d) hg_inv
    rw [diagScalingEndo_coeff] at hcoeff_eq
    have heig : (α + β) ^ d 0 * (α - β) ^ d 1 = 1 :=
      mul_left_cancel₀ hcoeff_ne (by simpa [mul_assoc] using hcoeff_eq)
    have hpow_eq : (α + β) ^ d 0 = (α + β) ^ d 1 := by
      calc
        (α + β) ^ d 0 = (α + β) ^ d 0 * ((α + β) * (α - β)) ^ d 1 := by rw [hprod, one_pow, mul_one]
        _ = ((α + β) ^ d 0 * (α - β) ^ d 1) * (α + β) ^ d 1 := by rw [mul_pow]; ring
        _ = (α + β) ^ d 1 := by rw [heig, one_mul]
    have hd_eq : d 0 = d 1 := hyperbolic_eigenvalue_pow_inj hdet hβ hpow_eq
    have hmon_eq :
        (monomial d (g.coeff d) : MvPolynomial (Fin 2) ℝ) =
          C (g.coeff d) * (X 0 * X 1) ^ d 0 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, hd_eq, mul_pow]
    rw [hmon_eq]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (g.coeff d)) ?_
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) (d 0)
  have hmap := AlgHom.map_adjoin
    (nullAlgEquiv : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ)
    ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℝ))
  rw [Set.image_singleton] at hmap
  have hnull_mul :
      (nullAlgEquiv : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ) (X 0 * X 1) =
        minkowskiNormPoly :=
    nullAlgEquiv_mul_X
  rw [hnull_mul] at hmap
  have hf_mem : nullAlgEquiv g ∈ Algebra.adjoin ℝ {minkowskiNormPoly} := by
    rw [← hmap]
    exact Subalgebra.mem_map.mpr ⟨g, hg_mem, rfl⟩
  simpa [g] using hf_mem

/-- Subalgebra form of `invariant_subalgebra_eq_adjoin_minkowskiNormPoly`: the equalizer subalgebra
of `linAction2x2 α β` and the identity equals `Algebra.adjoin ℝ {minkowskiNormPoly}`. -/
theorem invariantSubalgebra_eq_adjoin {α β : ℝ} (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0) :
    AlgHom.equalizer (linAction2x2 α β) (AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ)) =
      Algebra.adjoin ℝ {minkowskiNormPoly} := by
  ext f
  exact invariant_subalgebra_eq_adjoin_minkowskiNormPoly hdet hβ f

/-- Lorentz-rotation specialization of Proposition 4.1: for any nonzero
rapidity `\theta \neq 0`, the invariant polynomials under `(\cosh\theta, \sinh\theta)` are
precisely the polynomials in `minkowskiNormPoly = x^2 - y^2`. -/
theorem lorentz_invariant_subalgebra_eq_adjoin {θ : ℝ} (hθ : θ ≠ 0) (f : MvPolynomial (Fin 2) ℝ) :
    linAction2x2 (Real.cosh θ) (Real.sinh θ) f = f ↔
      f ∈ Algebra.adjoin ℝ {minkowskiNormPoly} :=
  invariant_subalgebra_eq_adjoin_minkowskiNormPoly
    (Real.cosh_sq_sub_sinh_sq θ) (Real.sinh_ne_zero.mpr hθ) f

/-- Every polynomial in `Algebra.adjoin R {minkowskiNormPoly}` that is homogeneous of odd degree `n`
must vanish. -/
theorem homog_mem_adjoin_odd_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    {f : MvPolynomial (Fin 2) R} (hdeg : f.IsHomogeneous n)
    (hf : f ∈ Algebra.adjoin R {minkowskiNormPoly}) :
    f = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  rcases hf with ⟨P, rfl⟩
  rw [← MvPolynomial.homogeneousComponent_eq_self hdeg]
  change homogeneousComponent n (Polynomial.aeval minkowskiNormPoly P) = 0
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul]
  have hne : n ≠ 2 * k := by
    rcases hn with ⟨m, rfl⟩
    omega
  rw [MvPolynomial.homogeneousComponent_of_mem (minkowskiNormPoly_pow_isHomogeneous k),
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]

/-- Every polynomial in `Algebra.adjoin R {minkowskiNormPoly}` that is homogeneous of even
degree `n` is a scalar multiple of `minkowskiNormPoly ^ (n / 2)`. -/
theorem homog_mem_adjoin_even_exists {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    {f : MvPolynomial (Fin 2) R} (hdeg : f.IsHomogeneous n)
    (hf : f ∈ Algebra.adjoin R {minkowskiNormPoly}) :
    ∃ a : R, f = C a * minkowskiNormPoly ^ (n / 2) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  rcases hf with ⟨P, rfl⟩
  refine ⟨P.coeff (n / 2), ?_⟩
  rw [← MvPolynomial.homogeneousComponent_eq_self hdeg]
  change homogeneousComponent n (Polynomial.aeval minkowskiNormPoly P) =
    C (P.coeff (n / 2)) * minkowskiNormPoly ^ (n / 2)
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  by_cases hmem : n / 2 ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single (n / 2)]
    · have h2 : 2 * (n / 2) = n := by
        rcases hn with ⟨m, rfl⟩
        omega
      have hcomp :
          homogeneousComponent n ((minkowskiNormPoly (R := R)) ^ (n / 2)) =
            minkowskiNormPoly ^ (n / 2) :=
        MvPolynomial.homogeneousComponent_eq_self
          (Eq.subst
            (motive := fun d ↦ ((minkowskiNormPoly (R := R)) ^ (n / 2)).IsHomogeneous d)
            h2 (minkowskiNormPoly_pow_isHomogeneous (R := R) (n / 2)))
      rw [map_smul, hcomp, Algebra.smul_def]
      rfl
    · intro k _ hk
      have hne : n ≠ 2 * k := by
        rcases hn with ⟨m, rfl⟩
        omega
      rw [map_smul,
        MvPolynomial.homogeneousComponent_of_mem (minkowskiNormPoly_pow_isHomogeneous k),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero]
    · have hcoeff0 : P.coeff (n / 2) = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        simp only [Finset.mem_range, not_lt] at hmem
        omega
      simp [hcoeff0]
    · intro k hk
      have hk_ne : k ≠ n / 2 := fun h ↦ hmem (h ▸ hk)
      have hne : n ≠ 2 * k := by
        rcases hn with ⟨m, rfl⟩
        omega
      rw [map_smul,
        MvPolynomial.homogeneousComponent_of_mem (minkowskiNormPoly_pow_isHomogeneous k),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]

/-- **Graded odd-degree corollary of Proposition 4.1**: when `\alpha^2 - \beta^2 = 1` and
`\beta \neq 0`, the only homogeneous polynomial of odd degree `n` invariant under
`linAction2x2 α β` is `0`. -/
theorem homog_invariant_odd_eq_zero {α β : ℝ} (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0)
    {n : ℕ} (hn : Odd n) {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.IsHomogeneous n)
    (hinv : linAction2x2 α β f = f) :
    f = 0 :=
  homog_mem_adjoin_odd_eq_zero hn hdeg
    ((invariant_subalgebra_eq_adjoin_minkowskiNormPoly hdet hβ f).mp hinv)

/-- **Graded even-degree corollary of Proposition 4.1**: when `\alpha^2 - \beta^2 = 1` and
`\beta \neq 0`, every homogeneous polynomial `f` of even degree `n` invariant under
`linAction2x2 α β` equals `C a * minkowskiNormPoly ^ (n / 2)` for a unique scalar `a : ℝ`. -/
theorem homog_invariant_even_exists {α β : ℝ} (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0)
    {n : ℕ} (hn : Even n) {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.IsHomogeneous n)
    (hinv : linAction2x2 α β f = f) :
    ∃! a : ℝ, f = C a * minkowskiNormPoly ^ (n / 2) := by
  obtain ⟨a, ha⟩ := homog_mem_adjoin_even_exists hn hdeg
    ((invariant_subalgebra_eq_adjoin_minkowskiNormPoly hdet hβ f).mp hinv)
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have heq : C (b - a) * minkowskiNormPoly ^ (n / 2) = 0 := by
    rw [map_sub, sub_mul, ← hb, ← ha, sub_self]
  rcases mul_eq_zero.mp heq with hc | hpow
  · have hba : b - a = 0 := MvPolynomial.C_injective (Fin 2) ℝ (by simpa using hc)
    exact sub_eq_zero.mp hba
  · exact False.elim (pow_ne_zero (n / 2) minkowskiNormPoly_ne_zero hpow)

/-- Lorentz-rotation specialization of `homog_invariant_odd_eq_zero` for `\theta \neq 0`. -/
theorem lorentz_homog_invariant_odd_eq_zero {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ} (hn : Odd n)
    {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.IsHomogeneous n)
    (hinv : linAction2x2 (Real.cosh θ) (Real.sinh θ) f = f) :
    f = 0 :=
  homog_invariant_odd_eq_zero (Real.cosh_sq_sub_sinh_sq θ) (Real.sinh_ne_zero.mpr hθ) hn hdeg hinv

/-- Lorentz-rotation specialization of `homog_invariant_even_exists` for `\theta \neq 0`. -/
theorem lorentz_homog_invariant_even_exists {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ} (hn : Even n)
    {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.IsHomogeneous n)
    (hinv : linAction2x2 (Real.cosh θ) (Real.sinh θ) f = f) :
    ∃! a : ℝ, f = C a * minkowskiNormPoly ^ (n / 2) :=
  homog_invariant_even_exists (Real.cosh_sq_sub_sinh_sq θ) (Real.sinh_ne_zero.mpr hθ) hn hdeg hinv

/-- Coefficient-vector specialization of `homog_invariant_odd_eq_zero` for `homogPolyOfVec n c`. -/
theorem homogPolyOfVec_invariant_odd_eq_zero {α β : ℝ} (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0)
    {n : ℕ} (hn : Odd n) (c : Fin (n + 1) → ℝ)
    (hinv : linAction2x2 α β (homogPolyOfVec n c) = homogPolyOfVec n c) :
    c = 0 := by
  have h0 : homogPolyOfVec n c = 0 :=
    homog_invariant_odd_eq_zero hdet hβ hn (homogPolyOfVec_isHomogeneous n c) hinv
  rw [← homogPolyOfVec_zero (R := ℝ) n] at h0
  exact homogPolyOfVec_injective n h0

/-- Coefficient-vector specialization of `homog_invariant_even_exists` for `homogPolyOfVec n c`. -/
theorem homogPolyOfVec_invariant_even_exists {α β : ℝ} (hdet : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0)
    {n : ℕ} (hn : Even n) (c : Fin (n + 1) → ℝ)
    (hinv : linAction2x2 α β (homogPolyOfVec n c) = homogPolyOfVec n c) :
    ∃! a : ℝ, homogPolyOfVec n c = C a * minkowskiNormPoly ^ (n / 2) :=
  homog_invariant_even_exists hdet hβ hn (homogPolyOfVec_isHomogeneous n c) hinv

end NullCoordsAndHilbertBasis

end Papers.arxiv_2503_20141
