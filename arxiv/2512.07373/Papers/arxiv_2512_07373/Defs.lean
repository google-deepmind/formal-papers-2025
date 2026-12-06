module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Subdivision
public import PaperLib.Geometry.RealAlgebraic.PositiveDiscriminantBase
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.PathConnected

/-!
# Signomials, Copositivity, Face Truncations, and Monomial Maps

Foundational carriers, evaluation, face truncations, and copositivity results for sparse real
signomials and Laurent polynomials on the positive orthant $\mathbb{R}^n_{>0}$
(`Signomial.posOrthant n`), formalized in Lean with standard Lean axioms:

- **Coordinate exponential/logarithm and monomial maps**: `coordExp`, `coordLog`,
  `coordExpHomeomorph`, integer/complex monomials `zpowMonomial`, `complexMonomial`,
  `complexTorus`, and matrix monomial maps `monomialMap`.
- **Signomials, Laurent polynomials, and signed supports**: `RealSignomial`, `LaurentPoly`,
  `castExp`, `castSupport`, `laurentToSignomial`, `evalSignomial`, `evalLaurent`,
  `evalComplexLaurent`, `posZeroSet`, `posSupport`, `negSupport`, `HasSignedSupport`,
  `signomialSet`, `posCoeffOrthant`, `signVec`, `tauInvolution`, `nonsignedCoeff`,
  `signedCoeffOfNonsigned`, `signomialOfNonsigned`, and bridges to
  `Signomial.signomialEval`, `Signomial.signomialTruncEval`, and `Signomial.positiveZeroLocus`.
- **Copositivity and face truncations**: `IsCopositiveOn`, `IsCopositive`, `supportHull`,
  `supportDim`, `IsFullDim`, `polytopeVertices`, `truncSupport`, `truncation`, `restrictCoeff`,
  face sign inheritance (`exists_posOrthant_sign_eq_truncation`), vertex-negativity obstruction to
  copositivity (`not_isCopositive_of_vertex_mem_negSupport`), and functional injectivity of
  signomial evaluation on $\mathbb{R}^n_{>0}$ (`evalSignomial_eq_on_posOrthant_iff`).

## Main declarations

- `Papers.arxiv_2512_07373.coordExpHomeomorph`, `Papers.arxiv_2512_07373.monomialMap`.
- `Papers.arxiv_2512_07373.RealSignomial`, `Papers.arxiv_2512_07373.LaurentPoly`,
  `Papers.arxiv_2512_07373.HasSignedSupport`,
  `Papers.arxiv_2512_07373.signedCoeffOfNonsigned`,
  `Papers.arxiv_2512_07373.signomialOfNonsigned`, `Papers.arxiv_2512_07373.signVec`,
  `Papers.arxiv_2512_07373.tauInvolution`.
- `Papers.arxiv_2512_07373.IsCopositive`, `Papers.arxiv_2512_07373.truncation`,
  `Papers.arxiv_2512_07373.exists_posOrthant_sign_eq_truncation`,
  `Papers.arxiv_2512_07373.not_isCopositive_of_vertex_mem_negSupport`,
  `Papers.arxiv_2512_07373.evalSignomial_eq_on_posOrthant_iff`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`, updated
2026-07-07).

- Eq. (2.1), Eq. (2.4):
  `RealSignomial`, `HasSignedSupport`, `signomialOfNonsigned`, `signVec`, `tauInvolution`,
  `truncation`.
- Lemma 2.1:
  `exists_posOrthant_sign_eq_truncation`, `not_isCopositive_of_vertex_mem_negSupport`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Positive orthant, coordinate exponential/logarithm, and monomial maps -/

section PosOrthantAndMonomials

theorem mul_inv_cancel_of_mem_posOrthant {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) : x * x⁻¹ = 1 := by
  ext i; exact mul_inv_cancel₀ (Signomial.mem_posOrthant_iff.mp hx i).ne'

theorem inv_mul_cancel_of_mem_posOrthant {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) : x⁻¹ * x = 1 := by
  ext i; exact inv_mul_cancel₀ (Signomial.mem_posOrthant_iff.mp hx i).ne'

/-- The positive orthant $\mathbb{R}^n_{>0}$ is path-connected. -/
theorem isPathConnected_posOrthant (n : ℕ) : IsPathConnected (Signomial.posOrthant n) :=
  (Signomial.convex_posOrthant n).isPathConnected (Signomial.posOrthant_nonempty n)

/-- Componentwise exponential map $\mathrm{Exp} \colon \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def coordExp {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ := fun i ↦ Real.exp (w i)

theorem coordExp_def {n : ℕ} (w : Fin n → ℝ) : coordExp w = fun i ↦ Real.exp (w i) := by rfl

@[simp, grind =]
theorem coordExp_apply {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    coordExp w i = Real.exp (w i) := by rfl

/-- Componentwise natural logarithm $\mathrm{Log} \colon \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def coordLog {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ Real.log (x i)

theorem coordLog_def {n : ℕ} (x : Fin n → ℝ) : coordLog x = fun i ↦ Real.log (x i) := by rfl

@[simp, grind =]
theorem coordLog_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    coordLog x i = Real.log (x i) := by rfl

theorem coordExp_mem_posOrthant {n : ℕ} (w : Fin n → ℝ) : coordExp w ∈ Signomial.posOrthant n :=
  Signomial.exp_mem_posOrthant w

@[simp]
theorem coordExp_zero (n : ℕ) : coordExp (0 : Fin n → ℝ) = 1 := by
  ext i; simp

theorem coordExp_add {n : ℕ} (u v : Fin n → ℝ) :
    coordExp (u + v) = coordExp u * coordExp v := by
  ext i; simp [Real.exp_add]

theorem coordExp_neg {n : ℕ} (u : Fin n → ℝ) :
    coordExp (-u) = (coordExp u)⁻¹ := by
  ext i; simp [Real.exp_neg]

@[simp]
theorem coordLog_coordExp {n : ℕ} (w : Fin n → ℝ) : coordLog (coordExp w) = w := by
  ext i; simp

theorem coordExp_coordLog {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    coordExp (coordLog x) = x := by
  ext i; exact Real.exp_log (Signomial.mem_posOrthant_iff.mp hx i)

theorem coordLog_mul {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) (hy : y ∈ Signomial.posOrthant n) :
    coordLog (x * y) = coordLog x + coordLog y := by
  ext i
  exact Real.log_mul (Signomial.mem_posOrthant_iff.mp hx i).ne'
    (Signomial.mem_posOrthant_iff.mp hy i).ne'

theorem continuous_coordExp (n : ℕ) : Continuous (coordExp (n := n)) :=
  continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)

theorem continuousOn_coordLog (n : ℕ) :
    ContinuousOn (coordLog (n := n)) (Signomial.posOrthant n) :=
  continuousOn_pi.mpr fun i ↦
    (Real.continuousOn_log.mono fun _ ht ↦ ht).comp (continuous_apply i).continuousOn
      fun _ hx ↦ mem_compl_singleton_iff.mpr (Signomial.mem_posOrthant_iff.mp hx i).ne'

/-- Componentwise exponentiation is a homeomorphism
$\mathbb{R}^n \simeq_{\mathrm{t}} \mathbb{R}^n_{>0}$. -/
noncomputable def coordExpHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ Signomial.posOrthant n where
  toFun w := ⟨coordExp w, coordExp_mem_posOrthant w⟩
  invFun x := coordLog x.1
  left_inv w := coordLog_coordExp w
  right_inv x := Subtype.ext (coordExp_coordLog x.2)
  continuous_toFun := (continuous_coordExp n).subtype_mk _
  continuous_invFun := (continuousOn_coordLog n).comp_continuous continuous_subtype_val fun x ↦ x.2

/-- Integer-exponent monomial $x^a = \prod_{i=1}^n x_i^{a_i}$ for $a \in \mathbb{Z}^n$,
$x \in \mathbb{R}^n$. -/
noncomputable def zpowMonomial {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (a i)

theorem zpowMonomial_def {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    zpowMonomial a x = ∏ i : Fin n, (x i) ^ (a i) := by rfl

/-- Complex algebraic torus $(\mathbb{C}^*)^n = (\mathbb{C} \setminus \{0\})^n$. -/
def complexTorus (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, z i ≠ 0}

theorem complexTorus_def (n : ℕ) : complexTorus n = {z | ∀ i, z i ≠ 0} := by rfl

@[simp, grind =]
theorem mem_complexTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ complexTorus n ↔ ∀ i, z i ≠ 0 := Iff.rfl

/-- Complex Laurent monomial $z^a = \prod_{i=1}^n z_i^{a_i}$ for $a \in \mathbb{Z}^n$,
$z \in \mathbb{C}^n$. -/
noncomputable def complexMonomial {n : ℕ} (a : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, (z i) ^ (a i)

theorem complexMonomial_def {n : ℕ} (a : Fin n → ℤ) (z : Fin n → ℂ) :
    complexMonomial a z = ∏ i : Fin n, (z i) ^ (a i) := by rfl

theorem monomialRpow_coordExp {n : ℕ} (a w : Fin n → ℝ) :
    Signomial.monomialRpow a (coordExp w) = Real.exp (∑ i : Fin n, a i * w i) :=
  Signomial.monomialRpow_exp a w

theorem monomialRpow_eq_exp_coordLog {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    Signomial.monomialRpow a x = Real.exp (∑ i : Fin n, a i * coordLog x i) :=
  Signomial.monomialRpow_eq_exp_sum_log a hx

theorem monomialRpow_intCast {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    Signomial.monomialRpow (fun i ↦ (a i : ℝ)) x = zpowMonomial a x := by
  simp [Signomial.monomialRpow_def, zpowMonomial_def, Real.rpow_intCast]

theorem zpowMonomial_zero_left {n : ℕ} (x : Fin n → ℝ) : zpowMonomial 0 x = 1 := by
  simp [zpowMonomial]

theorem zpowMonomial_add {n : ℕ} (a b : Fin n → ℤ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    zpowMonomial (a + b) x = zpowMonomial a x * zpowMonomial b x := by
  simp only [← monomialRpow_intCast]
  rw [show (fun i ↦ ((a + b) i : ℝ)) = (fun i ↦ (a i : ℝ)) + (fun i ↦ (b i : ℝ)) by ext; simp]
  exact Signomial.monomialRpow_add _ _ hx

/-- Matrix monomial map $x^M \colon \mathbb{R}^n \to \mathbb{R}^k$ whose $j$-th coordinate is the
monomial $x^{m_j} = \prod_{i=1}^n x_i^{M_{ij}}$ corresponding to the $j$-th column of $M$. -/
noncomputable def monomialMap {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) :
    Fin k → ℝ :=
  fun j ↦ Signomial.monomialRpow (fun i ↦ M i j) x

theorem monomialMap_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) :
    monomialMap M x = fun j ↦ Signomial.monomialRpow (fun i ↦ M i j) x := by rfl

@[simp, grind =]
theorem monomialMap_apply {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) (j : Fin k) :
    monomialMap M x j = Signomial.monomialRpow (fun i ↦ M i j) x := by rfl

theorem monomialMap_coordExp {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) :
    monomialMap M (coordExp w) = coordExp (M.transpose *ᵥ w) := by
  ext _
  rw [monomialMap_apply, monomialRpow_coordExp, coordExp_apply, Matrix.mulVec, dotProduct]
  simp [Matrix.transpose_apply]

theorem monomialMap_mem_posOrthant {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    monomialMap M x ∈ Signomial.posOrthant k :=
  Signomial.mem_posOrthant_iff.mpr fun _ ↦ Signomial.monomialRpow_pos _ hx

theorem monomialMap_comp {n k m : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin m) ℝ) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    monomialMap N (monomialMap M x) = monomialMap (M * N) x := by
  rw [← coordExp_coordLog hx, monomialMap_coordExp, monomialMap_coordExp, monomialMap_coordExp,
    Matrix.transpose_mul, Matrix.mulVec_mulVec]

theorem monomialMap_one {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    monomialMap (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  rw [← coordExp_coordLog hx, monomialMap_coordExp, Matrix.transpose_one, Matrix.one_mulVec,
    coordExp_coordLog hx]

theorem monomialRpow_mulVec {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (a : Fin k → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    Signomial.monomialRpow (M *ᵥ a) x = Signomial.monomialRpow a (monomialMap M x) := by
  rw [← coordExp_coordLog hx, monomialMap_coordExp, monomialRpow_coordExp, monomialRpow_coordExp]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Affine exponent identity $x^{M a + v} = x^v \cdot (x^M)^a$ on $\mathbb{R}^n_{>0}$. -/
theorem monomialRpow_mulVec_add {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (a : Fin k → ℝ)
    (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    Signomial.monomialRpow (M *ᵥ a + v) x =
      Signomial.monomialRpow v x * Signomial.monomialRpow a (monomialMap M x) := by
  rw [Signomial.monomialRpow_add _ _ hx, monomialRpow_mulVec M a hx, mul_comm]

end PosOrthantAndMonomials

/-! ### 2. Signomials, Laurent polynomials, signed supports, copositivity, and Lemma 2.1 -/

section SignomialsAndCopositivity

/-- The real vector space $\mathcal{S}_n$ of $n$-variate signomials, represented canonically as
finitely supported formal linear combinations `(Fin n → ℝ) →₀ ℝ` of real exponent vectors. -/
abbrev RealSignomial (n : ℕ) : Type := (Fin n → ℝ) →₀ ℝ

/-- The commutative $R$-algebra $R[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ of $n$-variate Laurent
polynomials over a semiring $R$, represented as `AddMonoidAlgebra R (Fin n → ℤ)`. -/
abbrev LaurentPoly (n : ℕ) (R : Type*) [Semiring R] : Type _ :=
  AddMonoidAlgebra R (Fin n → ℤ)

/-- Canonical inclusion of integer exponent vectors $\mathbb{Z}^n \hookrightarrow \mathbb{R}^n$. -/
def castExp {n : ℕ} (a : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (a i : ℝ)

theorem castExp_def {n : ℕ} (a : Fin n → ℤ) : castExp a = fun i ↦ (a i : ℝ) := by rfl

@[simp, grind =]
theorem castExp_apply {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : castExp a i = (a i : ℝ) := by rfl

theorem castExp_injective (n : ℕ) : Function.Injective (castExp (n := n)) := by
  intro a b h; ext i; exact Int.cast_injective (congrFun h i)

@[simp]
theorem castExp_zero (n : ℕ) : castExp (0 : Fin n → ℤ) = 0 := by ext; simp

theorem castExp_add {n : ℕ} (a b : Fin n → ℤ) : castExp (a + b) = castExp a + castExp b := by
  ext; simp

/-- Image of a finite integer exponent support $S \subseteq \mathbb{Z}^n$ in $\mathbb{R}^n$. -/
noncomputable def castSupport {n : ℕ} (S : Finset (Fin n → ℤ)) : Finset (Fin n → ℝ) := by
  classical exact S.image castExp

theorem castSupport_def {n : ℕ} (S : Finset (Fin n → ℤ)) :
    castSupport S = by classical exact S.image castExp := by rfl

@[simp, grind =]
theorem mem_castSupport_iff {n : ℕ} {S : Finset (Fin n → ℤ)} {x : Fin n → ℝ} :
    x ∈ castSupport S ↔ ∃ a ∈ S, castExp a = x := by
  classical simp [castSupport_def]

theorem mem_castSupport_castExp_iff {n : ℕ} {S : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    castExp a ∈ castSupport S ↔ a ∈ S := by
  rw [mem_castSupport_iff]
  exact ⟨fun ⟨b, hb, heq⟩ ↦ castExp_injective n heq ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

@[simp]
theorem card_castSupport {n : ℕ} (S : Finset (Fin n → ℤ)) : (castSupport S).card = S.card := by
  classical exact Finset.card_image_of_injective S (castExp_injective n)

theorem castSupport_union {n : ℕ} (A B : Finset (Fin n → ℤ)) :
    castSupport (A ∪ B) = castSupport A ∪ castSupport B := by
  classical simp [castSupport_def, Finset.image_union]

@[simp]
theorem disjoint_castSupport_iff {n : ℕ} {A B : Finset (Fin n → ℤ)} :
    Disjoint (castSupport A) (castSupport B) ↔ Disjoint A B := by
  classical simp [Finset.disjoint_left, (castExp_injective n).eq_iff]

/-- Canonical bijection between an integer support $S$ and `castSupport S`. -/
noncomputable def castSupportEquiv {n : ℕ} (S : Finset (Fin n → ℤ)) :
    ↑S ≃ ↑(castSupport S) :=
  Equiv.ofBijective (fun a ↦ ⟨castExp a.1, mem_castSupport_castExp_iff.mpr a.2⟩)
    ⟨fun a b h ↦ Subtype.ext (castExp_injective n (Subtype.ext_iff.mp h)),
     fun y ↦ by
       obtain ⟨a, ha, heq⟩ := mem_castSupport_iff.mp y.2
       exact ⟨⟨a, ha⟩, Subtype.ext heq⟩⟩

/-- Canonical $\mathbb{R}$-linear embedding of real Laurent polynomials into signomials. -/
noncomputable def laurentToSignomial {n : ℕ} : LaurentPoly n ℝ →ₗ[ℝ] RealSignomial n where
  toFun p := p.coeff.mapDomain castExp
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' r p := by
    change (r • p).coeff.mapDomain castExp = r • p.coeff.mapDomain castExp
    rw [show (r • p).coeff = r • p.coeff from rfl, Finsupp.mapDomain_smul]

theorem laurentToSignomial_injective (n : ℕ) :
    Function.Injective (laurentToSignomial (n := n)) := fun _ _ h ↦
  AddMonoidAlgebra.ext (Finsupp.mapDomain_injective (castExp_injective n) h)

@[simp]
theorem laurentToSignomial_apply_castExp {n : ℕ} (p : LaurentPoly n ℝ) (a : Fin n → ℤ) :
    laurentToSignomial p (castExp a) = p.coeff a :=
  Finsupp.mapDomain_apply_of_injective (castExp_injective n) p.coeff a

/-- Evaluation of a signomial $f \in \mathcal{S}_n$ at $x \in \mathbb{R}^n$:
$\sum_{a \in \mathrm{supp}(f)} f(a) x^a$. -/
noncomputable def evalSignomial {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) : ℝ :=
  f.sum fun a coeff ↦ coeff * Signomial.monomialRpow a x

theorem evalSignomial_def {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) :
    evalSignomial f x = f.sum fun a coeff ↦ coeff * Signomial.monomialRpow a x := by rfl

theorem evalSignomial_eq_sum_support {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) :
    evalSignomial f x = ∑ a ∈ f.support, f a * Signomial.monomialRpow a x := by rfl

@[simp]
theorem evalSignomial_zero {n : ℕ} (x : Fin n → ℝ) : evalSignomial (0 : RealSignomial n) x = 0 := by
  simp [evalSignomial]

@[simp]
theorem evalSignomial_single {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    evalSignomial (Finsupp.single a c) x = c * Signomial.monomialRpow a x := by
  simp [evalSignomial]

theorem evalSignomial_add {n : ℕ} (f g : RealSignomial n) (x : Fin n → ℝ) :
    evalSignomial (f + g) x = evalSignomial f x + evalSignomial g x :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem evalSignomial_neg {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) :
    evalSignomial (-f) x = -evalSignomial f x := by
  rw [evalSignomial_def, Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
  rw [evalSignomial_def, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem evalSignomial_sub {n : ℕ} (f g : RealSignomial n) (x : Fin n → ℝ) :
    evalSignomial (f - g) x = evalSignomial f x - evalSignomial g x := by
  rw [sub_eq_add_neg, evalSignomial_add, evalSignomial_neg, sub_eq_add_neg]

theorem evalSignomial_smul {n : ℕ} (r : ℝ) (f : RealSignomial n) (x : Fin n → ℝ) :
    evalSignomial (r • f) x = r * evalSignomial f x := by
  rw [evalSignomial_def, Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
  rw [evalSignomial_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change r * f a * Signomial.monomialRpow a x = r * (f a * Signomial.monomialRpow a x)
  ring

theorem evalSignomial_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (q : ι → RealSignomial n)
    (x : Fin n → ℝ) :
    evalSignomial (∑ i ∈ s, q i) x = ∑ i ∈ s, evalSignomial (q i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, evalSignomial_add, ih, Finset.sum_insert hnot]

theorem continuousOn_evalSignomial {n : ℕ} (f : RealSignomial n) :
    ContinuousOn (evalSignomial f) (Signomial.posOrthant n) := by
  classical
  have heq : evalSignomial f = fun x ↦ ∑ a ∈ f.support, f a * Signomial.monomialRpow a x := by rfl
  rw [heq]
  exact continuousOn_finsetSum _ fun a _ ↦
    continuousOn_const.mul (Signomial.continuousOn_monomialRpow a)

/-- Evaluation of a real Laurent polynomial $p \in \mathbb{R}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ at
$x \in \mathbb{R}^n$. -/
noncomputable def evalLaurent {n : ℕ} (p : LaurentPoly n ℝ) (x : Fin n → ℝ) : ℝ :=
  p.coeff.sum fun a coeff ↦ coeff * zpowMonomial a x

theorem evalLaurent_def {n : ℕ} (p : LaurentPoly n ℝ) (x : Fin n → ℝ) :
    evalLaurent p x = p.coeff.sum fun a coeff ↦ coeff * zpowMonomial a x := by rfl

theorem evalSignomial_laurentToSignomial {n : ℕ} (p : LaurentPoly n ℝ) (x : Fin n → ℝ) :
    evalSignomial (laurentToSignomial p) x = evalLaurent p x := by
  rw [evalSignomial_def]
  change (p.coeff.mapDomain castExp).sum (fun a coeff ↦ coeff * Signomial.monomialRpow a x) =
    evalLaurent p x
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  simp only [castExp_def, monomialRpow_intCast, evalLaurent_def]

@[simp]
theorem evalLaurent_one {n : ℕ} (x : Fin n → ℝ) :
    evalLaurent (1 : LaurentPoly n ℝ) x = 1 := by
  change (AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : ℝ)).coeff.sum _ = 1
  simp [zpowMonomial_zero_left]

theorem evalLaurent_add {n : ℕ} (p q : LaurentPoly n ℝ) (x : Fin n → ℝ) :
    evalLaurent (p + q) x = evalLaurent p x + evalLaurent q x :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem evalLaurent_mul {n : ℕ} (p q : LaurentPoly n ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    evalLaurent (p * q) x = evalLaurent p x * evalLaurent q x := by
  let φ : AddMonoidAlgebra ℝ (Fin n → ℤ) →ₙₐ[ℝ] ℝ :=
    AddMonoidAlgebra.liftMagma ℝ
      { toFun := fun a : Multiplicative (Fin n → ℤ) ↦ zpowMonomial a.toAdd x
        map_mul' := fun a b ↦ zpowMonomial_add a.toAdd b.toAdd hx }
  change φ (p * q) = φ p * φ q
  exact map_mul φ p q

theorem evalLaurent_pow {n : ℕ} (p : LaurentPoly n ℝ) (k : ℕ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    evalLaurent (p ^ k) x = (evalLaurent p x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, evalLaurent_mul _ _ hx, ih, pow_succ]

/-- Evaluation of a complex Laurent polynomial $p \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$
at $z \in \mathbb{C}^n$. -/
noncomputable def evalComplexLaurent {n : ℕ} (p : LaurentPoly n ℂ) (z : Fin n → ℂ) : ℂ :=
  p.coeff.sum fun a coeff ↦ coeff * complexMonomial a z

theorem evalComplexLaurent_def {n : ℕ} (p : LaurentPoly n ℂ) (z : Fin n → ℂ) :
    evalComplexLaurent p z = p.coeff.sum fun a coeff ↦ coeff * complexMonomial a z := by rfl

/-- The positive zero set $V_{>0}(f) = \{x \in \mathbb{R}^n_{>0} \mid f(x) = 0\}$. -/
def posZeroSet {n : ℕ} (f : RealSignomial n) : Set (Fin n → ℝ) :=
  {x ∈ Signomial.posOrthant n | evalSignomial f x = 0}

theorem posZeroSet_def {n : ℕ} (f : RealSignomial n) :
    posZeroSet f = {x ∈ Signomial.posOrthant n | evalSignomial f x = 0} := by rfl

@[simp, grind =]
theorem mem_posZeroSet_iff {n : ℕ} {f : RealSignomial n} {x : Fin n → ℝ} :
    x ∈ posZeroSet f ↔ x ∈ Signomial.posOrthant n ∧ evalSignomial f x = 0 := Iff.rfl

/-- Positive exponent support $\mathcal{A}_+(f) = \{a \in \mathrm{supp}(f) \mid 0 < f(a)\}$. -/
noncomputable def posSupport {n : ℕ} (f : RealSignomial n) : Finset (Fin n → ℝ) := by
  classical exact f.support.filter fun a ↦ 0 < f a

theorem posSupport_def {n : ℕ} (f : RealSignomial n) :
    posSupport f = by classical exact f.support.filter fun a ↦ 0 < f a := by rfl

@[simp, grind =]
theorem mem_posSupport_iff {n : ℕ} {f : RealSignomial n} {a : Fin n → ℝ} :
    a ∈ posSupport f ↔ 0 < f a := by
  classical
  rw [posSupport_def, Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- Negative exponent support $\mathcal{A}_-(f) = \{a \in \mathrm{supp}(f) \mid f(a) < 0\}$. -/
noncomputable def negSupport {n : ℕ} (f : RealSignomial n) : Finset (Fin n → ℝ) := by
  classical exact f.support.filter fun a ↦ f a < 0

theorem negSupport_def {n : ℕ} (f : RealSignomial n) :
    negSupport f = by classical exact f.support.filter fun a ↦ f a < 0 := by rfl

@[simp, grind =]
theorem mem_negSupport_iff {n : ℕ} {f : RealSignomial n} {a : Fin n → ℝ} :
    a ∈ negSupport f ↔ f a < 0 := by
  classical
  rw [negSupport_def, Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

theorem disjoint_posSupport_negSupport {n : ℕ} (f : RealSignomial n) :
    Disjoint (posSupport f) (negSupport f) := by
  classical
  rw [Finset.disjoint_left]
  intro a hpos hneg
  exact lt_asymm (mem_posSupport_iff.mp hpos) (mem_negSupport_iff.mp hneg)

theorem posSupport_union_negSupport {n : ℕ} (f : RealSignomial n) :
    (by classical exact posSupport f ∪ negSupport f) = f.support := by
  classical
  ext a
  simp only [Finset.mem_union, mem_posSupport_iff, mem_negSupport_iff, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ h.lt_or_gt.symm⟩

/-- `HasSignedSupport f Apos Aneg` states that the signomial $f$ has exact signed support
$(\mathcal{A}_+, \mathcal{A}_-)$, i.e., $f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$. -/
def HasSignedSupport {n : ℕ} (f : RealSignomial n) (Apos Aneg : Finset (Fin n → ℝ)) : Prop :=
  posSupport f = Apos ∧ negSupport f = Aneg

theorem hasSignedSupport_def {n : ℕ} (f : RealSignomial n) (Apos Aneg : Finset (Fin n → ℝ)) :
    HasSignedSupport f Apos Aneg = (posSupport f = Apos ∧ negSupport f = Aneg) := by rfl

theorem hasSignedSupport_iff {n : ℕ} {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)} :
    HasSignedSupport f Apos Aneg ↔
      Disjoint Apos Aneg ∧ (∀ a ∈ Apos, 0 < f a) ∧ (∀ b ∈ Aneg, f b < 0) ∧
        ∀ x, x ∉ Apos → x ∉ Aneg → f x = 0 := by
  classical
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨disjoint_posSupport_negSupport f, fun _ h ↦ mem_posSupport_iff.mp h,
      fun _ h ↦ mem_negSupport_iff.mp h, fun x hx₁ hx₂ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx₂ (mem_negSupport_iff.mpr hlt)
    · exact hx₁ (mem_posSupport_iff.mpr hgt)
  · rintro ⟨hdisj, hpos, hneg, hzero⟩
    refine ⟨Finset.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ mem_posSupport_iff.mpr (hpos a ha)⟩,
      Finset.ext fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ mem_negSupport_iff.mpr (hneg b hb)⟩⟩
    · have hfa := mem_posSupport_iff.mp ha
      by_contra hnot
      by_cases hb : a ∈ Aneg
      · exact lt_asymm hfa (hneg a hb)
      · exact hfa.ne' (hzero a hnot hb)
    · have hfb := mem_negSupport_iff.mp hb
      by_contra hnot
      by_cases ha : b ∈ Apos
      · exact lt_asymm (hpos b ha) hfb
      · exact hfb.ne (hzero b ha hnot)

theorem HasSignedSupport.disjoint {n : ℕ} {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)}
    (hf : HasSignedSupport f Apos Aneg) : Disjoint Apos Aneg :=
  (hasSignedSupport_iff.mp hf).1

theorem HasSignedSupport.support_eq {n : ℕ} {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)}
    [DecidableEq (Fin n → ℝ)] (hf : HasSignedSupport f Apos Aneg) :
    f.support = Apos ∪ Aneg := by
  have hu := posSupport_union_negSupport f
  rw [hf.1, hf.2] at hu
  convert hu.symm

theorem evalSignomial_of_hasSignedSupport {n : ℕ} {f : RealSignomial n}
    {Apos Aneg : Finset (Fin n → ℝ)} (hf : HasSignedSupport f Apos Aneg) (x : Fin n → ℝ) :
    evalSignomial f x =
      (∑ a ∈ Apos, f a * Signomial.monomialRpow a x) -
        ∑ b ∈ Aneg, (-f b) * Signomial.monomialRpow b x := by
  classical
  rw [evalSignomial_eq_sum_support, hf.support_eq, Finset.sum_union hf.disjoint, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- The set $\mathcal{S}(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathcal{S}_n$ of signomials with
signed support $(\mathcal{A}_+, \mathcal{A}_-)$. -/
def signomialSet {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) : Set (RealSignomial n) :=
  {f | HasSignedSupport f Apos Aneg}

theorem signomialSet_def {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) :
    signomialSet Apos Aneg = {f | HasSignedSupport f Apos Aneg} := by rfl

@[simp, grind =]
theorem mem_signomialSet_iff {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} :
    f ∈ signomialSet Apos Aneg ↔ HasSignedSupport f Apos Aneg := Iff.rfl

/-- Open positive coefficient orthant
$\mathbb{R}^I_{>0} = \{c \in \mathbb{R}^I \mid \forall a,\; 0 < c_a\}$. -/
def posCoeffOrthant (I : Type*) : Set (I → ℝ) := {c | ∀ a, 0 < c a}

theorem posCoeffOrthant_def (I : Type*) : posCoeffOrthant I = {c | ∀ a, 0 < c a} := by rfl

@[simp, grind =]
theorem mem_posCoeffOrthant_iff {I : Type*} {c : I → ℝ} :
    c ∈ posCoeffOrthant I ↔ ∀ a, 0 < c a := Iff.rfl

/-- Sign distribution $\sigma \in \{-1, +1\}^{\mathcal{A}}$ with $\sigma_a = +1$ on $\mathcal{A}_+$
and $\sigma_a = -1$ on $\mathcal{A}_-$. -/
noncomputable def signVec {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (a : ↑(Apos ∪ Aneg)) : ℝ :=
  if a.1 ∈ Apos then 1 else -1

theorem signVec_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (a : ↑(Apos ∪ Aneg)) :
    signVec Apos Aneg a = if a.1 ∈ Apos then 1 else -1 := by rfl

theorem signVec_of_mem_left {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {a : ↑(Apos ∪ Aneg)} (ha : a.1 ∈ Apos) :
    signVec Apos Aneg a = 1 := by
  rw [signVec_def, ite_eq_left ha]

theorem signVec_of_mem_right {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    {a : ↑(Apos ∪ Aneg)} (ha : a.1 ∈ Aneg) :
    signVec Apos Aneg a = -1 := by
  rw [signVec_def, ite_eq_right (Finset.disjoint_right.mp hdisj ha)]

@[simp]
theorem signVec_mul_self {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (a : ↑(Apos ∪ Aneg)) :
    signVec Apos Aneg a * signVec Apos Aneg a = 1 := by
  rw [signVec_def]; split_ifs <;> norm_num

@[simp]
theorem abs_signVec {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (a : ↑(Apos ∪ Aneg)) :
    |signVec Apos Aneg a| = 1 := by
  rw [signVec_def]; split_ifs <;> norm_num

/-- Complex coefficient sign involution
$\tau \colon \mathbb{C}^{\mathcal{A}} \to \mathbb{C}^{\mathcal{A}}$, $z \mapsto z \star \sigma$. -/
noncomputable def tauInvolution {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (z : ↑(Apos ∪ Aneg) → ℂ) : ↑(Apos ∪ Aneg) → ℂ :=
  fun a ↦ z a * (signVec Apos Aneg a : ℂ)

theorem tauInvolution_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (z : ↑(Apos ∪ Aneg) → ℂ) :
    tauInvolution Apos Aneg z = fun a ↦ z a * (signVec Apos Aneg a : ℂ) := by rfl

@[simp, grind =]
theorem tauInvolution_apply {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (z : ↑(Apos ∪ Aneg) → ℂ) (a : ↑(Apos ∪ Aneg)) :
    tauInvolution Apos Aneg z a = z a * (signVec Apos Aneg a : ℂ) := by rfl

theorem tauInvolution_involutive {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    Function.Involutive (tauInvolution Apos Aneg) := fun z ↦ by
  ext a
  simp only [tauInvolution_apply, mul_assoc]
  norm_cast
  rw [signVec_mul_self, Complex.ofReal_one, mul_one]

/-- `tauInvolution` packaged as a $\mathbb{C}$-linear automorphism of $\mathbb{C}^{\mathcal{A}}$. -/
noncomputable def tauInvolutionLinearEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    (↑(Apos ∪ Aneg) → ℂ) ≃ₗ[ℂ] (↑(Apos ∪ Aneg) → ℂ) where
  toFun := tauInvolution Apos Aneg
  map_add' x y := by ext a; simp [add_mul]
  map_smul' r x := by ext a; simp [mul_assoc]
  invFun := tauInvolution Apos Aneg
  left_inv := tauInvolution_involutive Apos Aneg
  right_inv := tauInvolution_involutive Apos Aneg

/-- Nonsigned coefficient vector $c \in \mathbb{R}^{\mathcal{A}}$ of a signomial $f$, given by
$c_a = |f(a)|$. -/
noncomputable def nonsignedCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (f : RealSignomial n) : ↑(Apos ∪ Aneg) → ℝ :=
  fun a ↦ |f a.1|

theorem nonsignedCoeff_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (f : RealSignomial n) :
    nonsignedCoeff Apos Aneg f = fun a ↦ |f a.1| := by rfl

@[simp, grind =]
theorem nonsignedCoeff_apply {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (f : RealSignomial n) (a : ↑(Apos ∪ Aneg)) :
    nonsignedCoeff Apos Aneg f a = |f a.1| := by rfl

/-- Signomial $\sum_{a \in \mathcal{A}_+} c_a x^a - \sum_{b \in \mathcal{A}_-} c_b x^b$ constructed
from a nonsigned coefficient vector $c \in \mathbb{R}^{\mathcal{A}}$. -/
noncomputable def signomialOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) : RealSignomial n :=
  ∑ a : ↑(Apos ∪ Aneg), Finsupp.single a.1 (signVec Apos Aneg a * c a)

theorem signomialOfNonsigned_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) :
    signomialOfNonsigned Apos Aneg c =
      ∑ a : ↑(Apos ∪ Aneg), Finsupp.single a.1 (signVec Apos Aneg a * c a) := by rfl

@[simp]
theorem signomialOfNonsigned_apply_mem {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (a : ↑(Apos ∪ Aneg)) :
    signomialOfNonsigned Apos Aneg c a.1 = signVec Apos Aneg a * c a := by
  rw [signomialOfNonsigned_def, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Subtype.val_inj, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem signomialOfNonsigned_apply_of_mem_left {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (c : ↑(Apos ∪ Aneg) → ℝ) {a : Fin n → ℝ} (ha : a ∈ Apos) :
    signomialOfNonsigned Apos Aneg c a = c ⟨a, Finset.mem_union_left _ ha⟩ := by
  have h := signomialOfNonsigned_apply_mem Apos Aneg c ⟨a, Finset.mem_union_left _ ha⟩
  rwa [signVec_of_mem_left ha, one_mul] at h

theorem signomialOfNonsigned_apply_of_mem_right {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (c : ↑(Apos ∪ Aneg) → ℝ) {b : Fin n → ℝ} (hb : b ∈ Aneg) :
    signomialOfNonsigned Apos Aneg c b = -c ⟨b, Finset.mem_union_right _ hb⟩ := by
  have h := signomialOfNonsigned_apply_mem Apos Aneg c ⟨b, Finset.mem_union_right _ hb⟩
  rwa [signVec_of_mem_right hdisj hb, neg_one_mul] at h

theorem signomialOfNonsigned_apply_of_notMem {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (c : ↑(Apos ∪ Aneg) → ℝ)
    {x : Fin n → ℝ} (hx : x ∉ Apos ∪ Aneg) :
    signomialOfNonsigned Apos Aneg c x = 0 := by
  rw [signomialOfNonsigned_def, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun a _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hx (h ▸ a.2))

theorem hasSignedSupport_signomialOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg)) :
    HasSignedSupport (signomialOfNonsigned Apos Aneg c) Apos Aneg := by
  rw [hasSignedSupport_iff]
  refine ⟨hdisj, fun a ha ↦ ?_, fun b hb ↦ ?_, fun x hx₁ hx₂ ↦ ?_⟩
  · rw [signomialOfNonsigned_apply_of_mem_left c ha]; exact hc _
  · rw [signomialOfNonsigned_apply_of_mem_right hdisj c hb]; exact neg_neg_of_pos (hc _)
  · exact signomialOfNonsigned_apply_of_notMem c (Finset.notMem_union.mpr ⟨hx₁, hx₂⟩)

theorem nonsignedCoeff_signomialOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) {c : ↑(Apos ∪ Aneg) → ℝ} (hc : ∀ a, 0 ≤ c a) :
    nonsignedCoeff Apos Aneg (signomialOfNonsigned Apos Aneg c) = c := by
  ext a
  rw [nonsignedCoeff_apply, signomialOfNonsigned_apply_mem, abs_mul, abs_signVec, one_mul,
    abs_of_nonneg (hc a)]

theorem signomialOfNonsigned_nonsignedCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : HasSignedSupport f Apos Aneg) :
    signomialOfNonsigned Apos Aneg (nonsignedCoeff Apos Aneg f) = f := by
  obtain ⟨hdisj, hpos, hneg, hzero⟩ := hasSignedSupport_iff.mp hf
  ext x
  by_cases hx : x ∈ Apos ∪ Aneg
  · rcases Finset.mem_union.mp hx with hxpos | hxneg
    · rw [signomialOfNonsigned_apply_of_mem_left _ hxpos, nonsignedCoeff_apply,
        abs_of_pos (hpos x hxpos)]
    · rw [signomialOfNonsigned_apply_of_mem_right hdisj _ hxneg, nonsignedCoeff_apply,
        abs_of_neg (hneg x hxneg), neg_neg]
  · rw [signomialOfNonsigned_apply_of_notMem _ hx]
    exact (hzero x (Finset.notMem_union.mp hx).1 (Finset.notMem_union.mp hx).2).symm

theorem evalSignomial_signomialOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    evalSignomial (signomialOfNonsigned Apos Aneg c) x =
      (∑ a : Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x) -
        ∑ b : Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x := by
  rw [signomialOfNonsigned_def, evalSignomial_finset_sum]
  simp only [evalSignomial_single]
  have hsum : ∀ g : ↑(Apos ∪ Aneg) → ℝ,
      ∑ u : ↑(Apos ∪ Aneg), g u =
        (∑ a : Apos, g ⟨a.1, Finset.mem_union_left _ a.2⟩) +
          ∑ b : Aneg, g ⟨b.1, Finset.mem_union_right _ b.2⟩ := fun g ↦ by
    have ha : ∑ a : Apos, g ⟨a.1, Finset.mem_union_left _ a.2⟩ =
        ∑ a ∈ Apos.attach, g ⟨a.1, Finset.mem_union_left _ a.2⟩ := by rfl
    have hb : ∑ b : Aneg, g ⟨b.1, Finset.mem_union_right _ b.2⟩ =
        ∑ b ∈ Aneg.attach, g ⟨b.1, Finset.mem_union_right _ b.2⟩ := by rfl
    have hcoe : ∑ u : ↑(Apos ∪ Aneg), g u =
        ∑ u ∈ (Apos ∪ Aneg).attach, g u := by rfl
    rw [hcoe, ha, hb]
    let fext : (Fin n → ℝ) → ℝ := fun y ↦ if hy : y ∈ Apos ∪ Aneg then g ⟨y, hy⟩ else 0
    have hleft : ∑ u ∈ (Apos ∪ Aneg).attach, g u = ∑ y ∈ Apos ∪ Aneg, fext y := by
      rw [← Finset.sum_attach (Apos ∪ Aneg) fext]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp [fext]; rw [ite_eq_left u.2]
    have ha' : ∑ a ∈ Apos.attach, g ⟨a.1, Finset.mem_union_left _ a.2⟩ = ∑ y ∈ Apos, fext y := by
      rw [← Finset.sum_attach Apos fext]
      exact Finset.sum_congr rfl fun a _ ↦ by
        dsimp [fext]; rw [dite_eq_left (Finset.mem_union_left Aneg a.2)]
    have hb' : ∑ b ∈ Aneg.attach, g ⟨b.1, Finset.mem_union_right _ b.2⟩ =
        ∑ y ∈ Aneg, fext y := by
      rw [← Finset.sum_attach Aneg fext]
      exact Finset.sum_congr rfl fun b _ ↦ by
        dsimp [fext]; rw [dite_eq_left (Finset.mem_union_right Apos b.2)]
    rw [hleft, ha', hb', Finset.sum_union hdisj]
  rw [hsum]
  have h₁ : ∑ a : Apos,
      signVec Apos Aneg ⟨a.1, Finset.mem_union_left _ a.2⟩ *
        c ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x =
      ∑ a : Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x :=
    Finset.sum_congr rfl fun a _ ↦ by rw [signVec_of_mem_left a.2, one_mul]
  have h₂ : ∑ b : Aneg,
      signVec Apos Aneg ⟨b.1, Finset.mem_union_right _ b.2⟩ *
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x =
      -∑ b : Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [signVec_of_mem_right hdisj b.2]; ring
  rw [h₁, h₂, sub_eq_add_neg]

/-- A real-valued function on a domain $U \subseteq \mathbb{R}^n$ containing $\mathbb{R}^n_{>0}$ is
**copositive** if $f(x) \ge 0$ for all $x \in \mathbb{R}^n_{>0}$. -/
def IsCopositiveOn {n : ℕ} (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  Signomial.posOrthant n ⊆ U ∧ ∀ x ∈ Signomial.posOrthant n, 0 ≤ f x

theorem isCopositiveOn_def {n : ℕ} (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsCopositiveOn U f =
      (Signomial.posOrthant n ⊆ U ∧ ∀ x ∈ Signomial.posOrthant n, 0 ≤ f x) := by rfl

@[simp, grind =]
theorem isCopositiveOn_iff {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    IsCopositiveOn U f ↔
      Signomial.posOrthant n ⊆ U ∧ ∀ x ∈ Signomial.posOrthant n, 0 ≤ f x := Iff.rfl

/-- A signomial $f \in \mathcal{S}_n$ is **copositive** if $f(x) \ge 0$ for all
$x \in \mathbb{R}^n_{>0}$. -/
def IsCopositive {n : ℕ} (f : RealSignomial n) : Prop :=
  ∀ x ∈ Signomial.posOrthant n, 0 ≤ evalSignomial f x

theorem isCopositive_def {n : ℕ} (f : RealSignomial n) :
    IsCopositive f = ∀ x ∈ Signomial.posOrthant n, 0 ≤ evalSignomial f x := by rfl

@[simp, grind =]
theorem isCopositive_iff {n : ℕ} {f : RealSignomial n} :
    IsCopositive f ↔ ∀ x ∈ Signomial.posOrthant n, 0 ≤ evalSignomial f x := Iff.rfl

theorem isCopositive_zero (n : ℕ) : IsCopositive (0 : RealSignomial n) := by simp

theorem IsCopositive.add {n : ℕ} {f g : RealSignomial n}
    (hf : IsCopositive f) (hg : IsCopositive g) : IsCopositive (f + g) :=
  fun x hx ↦ by rw [evalSignomial_add]; exact add_nonneg (hf x hx) (hg x hx)

theorem IsCopositive.smul {n : ℕ} {f : RealSignomial n} {r : ℝ}
    (hr : 0 ≤ r) (hf : IsCopositive f) : IsCopositive (r • f) :=
  fun x hx ↦ by rw [evalSignomial_smul]; exact mul_nonneg hr (hf x hx)

theorem isCopositive_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {q : ι → RealSignomial n}
    (hq : ∀ i ∈ s, IsCopositive (q i)) : IsCopositive (∑ i ∈ s, q i) :=
  fun x hx ↦ by rw [evalSignomial_finset_sum]; exact Finset.sum_nonneg fun i hi ↦ hq i hi x hx

theorem isCopositive_of_negSupport_empty {n : ℕ} {f : RealSignomial n} (hf : negSupport f = ∅) :
    IsCopositive f := by
  intro x hx
  rw [evalSignomial_eq_sum_support]
  refine Finset.sum_nonneg fun a ha ↦ mul_nonneg ?_ (Signomial.monomialRpow_pos a hx).le
  by_contra hlt; push Not at hlt
  have hmem : a ∈ negSupport f := mem_negSupport_iff.mpr hlt
  rw [hf] at hmem; exact Finset.notMem_empty a hmem

/-- Convex hull $\mathrm{conv}(\mathcal{A}) \subseteq \mathbb{R}^n$ of a finite exponent set. -/
def supportHull {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (A : Set (Fin n → ℝ))

theorem supportHull_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    supportHull A = convexHull ℝ (A : Set (Fin n → ℝ)) := by rfl

theorem isPolytope_supportHull {n : ℕ} (A : Finset (Fin n → ℝ)) :
    Convex.IsPolytope (supportHull A) := ⟨A, rfl⟩

theorem subset_supportHull {n : ℕ} (A : Finset (Fin n → ℝ)) :
    (A : Set (Fin n → ℝ)) ⊆ supportHull A :=
  subset_convexHull ℝ (A : Set (Fin n → ℝ))

/-- Affine dimension $\dim(\mathrm{conv}(\mathcal{A}))$ of a finite exponent set. -/
noncomputable def supportDim {n : ℕ} (A : Finset (Fin n → ℝ)) : ℕ :=
  Convex.affineDim (supportHull A)

theorem supportDim_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    supportDim A = Convex.affineDim (supportHull A) := by rfl

theorem supportDim_eq_affineDim_coe {n : ℕ} (A : Finset (Fin n → ℝ)) :
    supportDim A = Convex.affineDim (A : Set (Fin n → ℝ)) := by
  rw [supportDim_def, supportHull_def, Convex.affineDim_eq_finrank_direction_affineSpan,
    Convex.affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull]

theorem supportDim_le (n : ℕ) (A : Finset (Fin n → ℝ)) : supportDim A ≤ n := by
  simpa [supportDim_def, Convex.affineDim_def, Module.finrank_fin_fun] using
    Submodule.finrank_le (vectorSpan ℝ (supportHull A))

/-- A finite exponent support $\mathcal{A} \subseteq \mathbb{R}^n$ is **full dimensional** if
$\dim(\mathrm{conv}(\mathcal{A})) = n$. -/
def IsFullDim {n : ℕ} (A : Finset (Fin n → ℝ)) : Prop := supportDim A = n

theorem isFullDim_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    IsFullDim A = (supportDim A = n) := by rfl

@[simp, grind =]
theorem isFullDim_iff {n : ℕ} {A : Finset (Fin n → ℝ)} :
    IsFullDim A ↔ supportDim A = n := Iff.rfl

/-- Vertex set $\mathrm{vert}(P) = \mathrm{ext}_{\mathbb{R}}(P)$ of a polytope
$P \subseteq \mathbb{R}^n$. -/
def polytopeVertices {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := P.extremePoints ℝ

theorem polytopeVertices_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    polytopeVertices P = P.extremePoints ℝ := by rfl

@[simp, grind =]
theorem mem_polytopeVertices_iff {n : ℕ} {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ polytopeVertices P ↔ x ∈ P.extremePoints ℝ := Iff.rfl

theorem polytopeVertices_supportHull_subset {n : ℕ} (A : Finset (Fin n → ℝ)) :
    polytopeVertices (supportHull A) ⊆ (A : Set (Fin n → ℝ)) :=
  extremePoints_convexHull_subset

/-- Finite vertex set of a polytope $P \subseteq \mathbb{R}^n$ (empty if $\mathrm{ext}(P)$ is
infinite). -/
noncomputable def polytopeVerticesFinset {n : ℕ} (P : Set (Fin n → ℝ)) :
    Finset (Fin n → ℝ) := by
  classical exact if h : (polytopeVertices P).Finite then h.toFinset else ∅

theorem coe_polytopeVerticesFinset_of_isPolytope {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Convex.IsPolytope P) :
    (polytopeVerticesFinset P : Set (Fin n → ℝ)) = polytopeVertices P := by
  classical
  have hfin : (polytopeVertices P).Finite := hP.extremePoints_finite
  rw [polytopeVerticesFinset, dite_eq_left_of_eq_true (eq_true hfin), Set.Finite.coe_toFinset]

theorem mem_polytopeVerticesFinset_iff_of_isPolytope {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Convex.IsPolytope P) {v : Fin n → ℝ} :
    v ∈ polytopeVerticesFinset P ↔ v ∈ polytopeVertices P := by
  rw [← Finset.mem_coe, coe_polytopeVerticesFinset_of_isPolytope hP]

/-- Truncated support $\mathcal{A}^\Gamma = \mathcal{A} \cap \Gamma$. -/
noncomputable def truncSupport {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ)) :
    Finset (Fin n → ℝ) := by
  classical exact A.filter (· ∈ Γ)

theorem truncSupport_def {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ)) :
    truncSupport A Γ = by classical exact A.filter (· ∈ Γ) := by rfl

@[simp, grind =]
theorem mem_truncSupport_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {Γ : Set (Fin n → ℝ)}
    {a : Fin n → ℝ} :
    a ∈ truncSupport A Γ ↔ a ∈ A ∧ a ∈ Γ := by
  classical simp [truncSupport_def]

/-- Truncated signomial $f^\Gamma = \sum_{a \in \mathrm{supp}(f) \cap \Gamma} f(a) x^a$. -/
noncomputable def truncation {n : ℕ} (f : RealSignomial n) (Γ : Set (Fin n → ℝ)) :
    RealSignomial n := by
  classical exact f.filter (· ∈ Γ)

theorem truncation_def {n : ℕ} (f : RealSignomial n) (Γ : Set (Fin n → ℝ)) :
    truncation f Γ = by classical exact f.filter (· ∈ Γ) := by rfl

theorem truncation_apply {n : ℕ} (f : RealSignomial n) (Γ : Set (Fin n → ℝ))
    [DecidablePred (· ∈ Γ)] (a : Fin n → ℝ) :
    truncation f Γ a = if a ∈ Γ then f a else 0 := by
  rw [truncation_def]
  simp only [Finsupp.filter_apply]
  split_ifs <;> rfl

@[simp]
theorem truncation_apply_of_mem {n : ℕ} (f : RealSignomial n) {Γ : Set (Fin n → ℝ)}
    {a : Fin n → ℝ} (ha : a ∈ Γ) :
    truncation f Γ a = f a := by
  classical rw [truncation_def, Finsupp.filter_apply_pos (p := (· ∈ Γ)) f ha]

@[simp]
theorem truncation_apply_of_notMem {n : ℕ} (f : RealSignomial n) {Γ : Set (Fin n → ℝ)}
    {a : Fin n → ℝ} (ha : a ∉ Γ) :
    truncation f Γ a = 0 := by
  classical rw [truncation_def, Finsupp.filter_apply_neg (p := (· ∈ Γ)) f ha]

theorem truncation_add {n : ℕ} (f g : RealSignomial n) (Γ : Set (Fin n → ℝ)) :
    truncation (f + g) Γ = truncation f Γ + truncation g Γ := by
  classical exact Finsupp.filter_add

theorem truncation_smul {n : ℕ} (r : ℝ) (f : RealSignomial n) (Γ : Set (Fin n → ℝ)) :
    truncation (r • f) Γ = r • truncation f Γ := by
  classical exact Finsupp.filter_smul

@[simp]
theorem posSupport_truncation {n : ℕ} (f : RealSignomial n) (Γ : Set (Fin n → ℝ)) :
    posSupport (truncation f Γ) = truncSupport (posSupport f) Γ := by
  ext a
  by_cases ha : a ∈ Γ <;> simp [ha]

@[simp]
theorem negSupport_truncation {n : ℕ} (f : RealSignomial n) (Γ : Set (Fin n → ℝ)) :
    negSupport (truncation f Γ) = truncSupport (negSupport f) Γ := by
  ext a
  by_cases ha : a ∈ Γ <;> simp [ha]

theorem HasSignedSupport.truncation {n : ℕ} {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)}
    (hf : HasSignedSupport f Apos Aneg) (Γ : Set (Fin n → ℝ)) :
    HasSignedSupport (truncation f Γ) (truncSupport Apos Γ) (truncSupport Aneg Γ) :=
  ⟨by rw [posSupport_truncation, hf.1], by rw [negSupport_truncation, hf.2]⟩

/-- Natural coordinate projection $\pi_\Gamma \colon R^{\mathcal{A}} \to R^{\mathcal{A}^\Gamma}$. -/
def restrictCoeff {n : ℕ} {A : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ))
    {R : Type*} (c : ↑A → R) : ↑(truncSupport A Γ) → R :=
  fun a ↦ c ⟨a.1, (mem_truncSupport_iff.mp a.2).1⟩

@[simp, grind =]
theorem restrictCoeff_apply {n : ℕ} {A : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ))
    {R : Type*} (c : ↑A → R) (a : ↑(truncSupport A Γ)) :
    restrictCoeff Γ c a = c ⟨a.1, (mem_truncSupport_iff.mp a.2).1⟩ := by rfl

theorem continuous_restrictCoeff {n : ℕ} {A : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ))
    {R : Type*} [TopologicalSpace R] :
    Continuous (restrictCoeff (A := A) Γ (R := R)) :=
  continuous_pi fun a ↦ continuous_apply (⟨a.1, (mem_truncSupport_iff.mp a.2).1⟩ : ↑A)

/-- **Sign inheritance from face truncations**: if $\Gamma$ is a nonempty exposed face of a
containing polytope $\mathrm{conv}(\mathcal{A})$ ($\mathrm{supp}(f) \subseteq \mathcal{A}$) and
$x \in \mathbb{R}^n_{>0}$ satisfies $f^\Gamma(x) \neq 0$, then there exists
$y \in \mathbb{R}^n_{>0}$ such that $\mathrm{sign}(f^\Gamma(x)) = \mathrm{sign}(f(y))$. -/
theorem exists_posOrthant_sign_eq_truncation_of_subset {n : ℕ} {f : RealSignomial n}
    {A : Finset (Fin n → ℝ)} (hsupp : (f.support : Set (Fin n → ℝ)) ⊆ (A : Set (Fin n → ℝ)))
    {Γ : Set (Fin n → ℝ)} (hΓ : Convex.IsFace (supportHull A) Γ) (hΓne : Γ.Nonempty)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) (hne : evalSignomial (truncation f Γ) x ≠ 0) :
    ∃ y ∈ Signomial.posOrthant n,
      Real.sign (evalSignomial (truncation f Γ) x) = Real.sign (evalSignomial f y) := by
  classical
  obtain ⟨l, hl⟩ := hΓ hΓne
  obtain ⟨z₀, hz₀⟩ := hΓne
  have hz₀_pair : z₀ ∈ supportHull A ∧ ∀ w ∈ supportHull A, l w ≤ l z₀ := by rwa [hl] at hz₀
  set m : ℝ := l z₀
  let u : Fin n → ℝ := fun i ↦ l (Pi.single i 1)
  have hl_eq (z : Fin n → ℝ) : l z = ∑ i : Fin n, z i * u i := by
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : Pi.single i (z i) = z i • Pi.single i (1 : ℝ) := by
      ext j; by_cases hij : j = i <;> simp [hij]
    rw [hpi, map_smul, smul_eq_mul]
  have hl_on_Γ {a : Fin n → ℝ} (haA : a ∈ A) (haΓ : a ∈ Γ) : l a = m := by
    have ha_pair : a ∈ supportHull A ∧ ∀ w ∈ supportHull A, l w ≤ l a := by rwa [hl] at haΓ
    exact le_antisymm (hz₀_pair.2 a (subset_supportHull A haA)) (ha_pair.2 z₀ hz₀_pair.1)
  have hl_off_Γ {a : Fin n → ℝ} (haA : a ∈ A) (haΓ : a ∉ Γ) : l a - m < 0 := by
    refine sub_neg.mpr (lt_of_le_of_ne (hz₀_pair.2 a (subset_supportHull A haA)) fun heq ↦ haΓ ?_)
    rw [hl]
    exact ⟨subset_supportHull A haA, fun w hw ↦ heq ▸ hz₀_pair.2 w hw⟩
  let y : ℝ → (Fin n → ℝ) := fun t ↦ x * coordExp (t • u)
  have hy_mem (t : ℝ) : y t ∈ Signomial.posOrthant n :=
    Signomial.mul_mem_posOrthant hx (coordExp_mem_posOrthant (t • u))
  have hscale (t : ℝ) :
      Real.exp (-t * m) * evalSignomial f (y t) =
        evalSignomial (truncation f Γ) x +
          ∑ a ∈ f.support.filter (· ∉ Γ),
            f a * Signomial.monomialRpow a x * Real.exp (t * (l a - m)) := by
    have hmon (a : Fin n → ℝ) :
        Real.exp (-t * m) * (f a * Signomial.monomialRpow a (y t)) =
          f a * Signomial.monomialRpow a x * Real.exp (t * (l a - m)) := by
      rw [Signomial.monomialRpow_mul_right a hx (coordExp_mem_posOrthant (t • u)),
        monomialRpow_coordExp]
      have hsum_tu : ∑ i : Fin n, a i * (t • u) i = t * l a := by
        rw [hl_eq a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, mul_left_comm]
      rw [hsum_tu]
      have hexp : Real.exp (-t * m) * Real.exp (t * l a) = Real.exp (t * (l a - m)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-t * m) * (f a * (Signomial.monomialRpow a x * Real.exp (t * l a)))
          = f a * Signomial.monomialRpow a x * (Real.exp (-t * m) * Real.exp (t * l a)) := by ring
        _ = f a * Signomial.monomialRpow a x * Real.exp (t * (l a - m)) := by rw [hexp]
    rw [evalSignomial_eq_sum_support, Finset.mul_sum]
    simp_rw [hmon, ← Finset.sum_filter_add_sum_filter_not f.support (· ∈ Γ)]
    congr 1
    rw [evalSignomial_eq_sum_support]
    have hsupp_trunc : (truncation f Γ).support = f.support.filter (· ∈ Γ) := by
      ext a
      by_cases ha : a ∈ Γ <;> simp [ha]
    rw [hsupp_trunc]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨haf, haΓ⟩ := Finset.mem_filter.mp ha
    rw [truncation_apply_of_mem f haΓ, hl_on_Γ (hsupp haf) haΓ, sub_self, mul_zero, Real.exp_zero,
      mul_one]
  have htend_rem :
      Tendsto (fun t : ℝ ↦ ∑ a ∈ f.support.filter (· ∉ Γ),
        f a * Signomial.monomialRpow a x * Real.exp (t * (l a - m))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ f.support.filter (· ∉ Γ), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun a ha ↦ ?_
    obtain ⟨haf, haΓ⟩ := Finset.mem_filter.mp ha
    have hneg_slope : l a - m < 0 := hl_off_Γ (hsupp haf) haΓ
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (t * (l a - m))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg_slope)
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
  have htend :
      Tendsto (fun t : ℝ ↦ Real.exp (-t * m) * evalSignomial f (y t)) atTop
        (𝓝 (evalSignomial (truncation f Γ) x)) := by
    simp_rw [hscale]
    simpa only [add_zero] using tendsto_const_nhds.add htend_rem
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds hlt)).exists
    have hy_neg : evalSignomial f (y t) < 0 := by
      by_contra hnn; push Not at hnn
      exact not_le_of_gt ht (mul_nonneg (Real.exp_pos _).le hnn)
    exact ⟨y t, hy_mem t, by rw [Real.sign_of_neg hlt, Real.sign_of_neg hy_neg]⟩
  · obtain ⟨t, ht⟩ := (htend.eventually (lt_mem_nhds hgt)).exists
    have hy_pos : 0 < evalSignomial f (y t) := by
      by_contra hnp; push Not at hnp
      exact not_le_of_gt ht (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp)
    exact ⟨y t, hy_mem t, by rw [Real.sign_of_pos hgt, Real.sign_of_pos hy_pos]⟩

/-- **Sign inheritance for signed supports**: for disjoint finite sets
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{R}^n$,
$\mathcal{A} = \mathcal{A}_+ \cup \mathcal{A}_-$,
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$, and a nonempty face $\Gamma$ of
$\mathrm{conv}(\mathcal{A})$, any strict sign attained by $f^\Gamma$ on $\mathbb{R}^n_{>0}$ is
also attained by $f$ on $\mathbb{R}^n_{>0}$. -/
theorem exists_posOrthant_sign_eq_truncation {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : HasSignedSupport f Apos Aneg)
    {Γ : Set (Fin n → ℝ)} (hΓ : Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ) (hΓne : Γ.Nonempty)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) (hne : evalSignomial (truncation f Γ) x ≠ 0) :
    ∃ y ∈ Signomial.posOrthant n,
      Real.sign (evalSignomial (truncation f Γ) x) = Real.sign (evalSignomial f y) :=
  exists_posOrthant_sign_eq_truncation_of_subset (by rw [hf.support_eq]) hΓ hΓne hx hne

/-- **Vertex-negativity obstruction to copositivity**: if $\mathrm{vert}(\mathrm{conv}(\mathcal{A}))
\cap \mathcal{A}_- \neq \varnothing$ for $f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$, then $f$
is not copositive. -/
theorem not_isCopositive_of_vertex_mem_negSupport {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : HasSignedSupport f Apos Aneg)
    (hvert : (polytopeVertices (supportHull (Apos ∪ Aneg)) ∩ (Aneg : Set (Fin n → ℝ))).Nonempty) :
    ¬ IsCopositive f := by
  obtain ⟨v, hv_ext, hv_neg⟩ := hvert
  have hface : Convex.IsFace (supportHull (Apos ∪ Aneg)) {v} :=
    ((isPolytope_supportHull (Apos ∪ Aneg)).isFace_iff_isExtreme (convex_singleton v)).mpr
      (isExtreme_singleton.mpr hv_ext)
  have htrunc : truncation f {v} = Finsupp.single v (f v) := by
    ext a
    by_cases ha : a = v
    · subst ha; simp
    · rw [truncation_apply_of_notMem f ha, Finsupp.single_eq_of_ne ha]
  have hfv_neg : f v < 0 := (hasSignedSupport_iff.mp hf).2.2.1 v hv_neg
  have heval1 : evalSignomial (truncation f {v}) 1 = f v := by
    rw [htrunc, evalSignomial_single, Signomial.monomialRpow_one, mul_one]
  obtain ⟨y, hy_pos, hsign⟩ := exists_posOrthant_sign_eq_truncation hf hface ⟨v, rfl⟩
    (Signomial.one_mem_posOrthant n) (heval1 ▸ hfv_neg.ne)
  rw [heval1, Real.sign_of_neg hfv_neg] at hsign
  intro hcopos
  have hnn := hcopos y hy_pos
  rcases lt_or_eq_of_le hnn with hgt | heq0
  · rw [Real.sign_of_pos hgt] at hsign; norm_num at hsign
  · rw [← heq0, Real.sign_zero] at hsign; norm_num at hsign

theorem isCopositive_truncation_of_isCopositive {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : HasSignedSupport f Apos Aneg)
    (hcopos : IsCopositive f) {Γ : Set (Fin n → ℝ)}
    (hΓ : Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ) (hΓne : Γ.Nonempty) :
    IsCopositive (truncation f Γ) := by
  intro x hx
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy, hsign⟩ := exists_posOrthant_sign_eq_truncation hf hΓ hΓne hx hlt.ne
  rw [Real.sign_of_neg hlt] at hsign
  have hnn := hcopos y hy
  rcases lt_or_eq_of_le hnn with hgt | heq0
  · rw [Real.sign_of_pos hgt] at hsign; norm_num at hsign
  · rw [← heq0, Real.sign_zero] at hsign; norm_num at hsign

theorem isCopositive_iff_truncation_of_negSupport_subset {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : HasSignedSupport f Apos Aneg)
    {Γ : Set (Fin n → ℝ)} (hΓ : Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ) (hΓne : Γ.Nonempty)
    (hsub : (Aneg : Set (Fin n → ℝ)) ⊆ Γ) :
    IsCopositive f ↔ IsCopositive (truncation f Γ) := by
  refine ⟨fun hc ↦ isCopositive_truncation_of_isCopositive hf hc hΓ hΓne, fun hc x hx ↦ ?_⟩
  have hdiff : evalSignomial f x =
      evalSignomial (truncation f Γ) x + evalSignomial (f - truncation f Γ) x := by
    rw [evalSignomial_sub]; ring
  rw [hdiff]
  refine add_nonneg (hc x hx) (isCopositive_of_negSupport_empty ?_ x hx)
  ext a
  simp only [mem_negSupport_iff, Finsupp.coe_sub, Pi.sub_apply, Finset.notMem_empty, iff_false,
    not_lt]
  by_cases haΓ : a ∈ Γ
  · rw [truncation_apply_of_mem f haΓ, sub_self]
  · rw [truncation_apply_of_notMem f haΓ, sub_zero]
    have ha_not_neg : a ∉ Aneg := fun h ↦ haΓ (hsub h)
    by_contra hlt; push Not at hlt
    exact ha_not_neg (hf.2 ▸ mem_negSupport_iff.mpr hlt)

/-- **Functional injectivity of signomial evaluation on $\mathbb{R}^n_{>0}$**: two signomials
$f, g \in \mathcal{S}_n$ have identical evaluations on $\mathbb{R}^n_{>0}$ if and only if
$f = g$. -/
theorem evalSignomial_eq_on_posOrthant_iff {n : ℕ} {f g : RealSignomial n} :
    (∀ x ∈ Signomial.posOrthant n, evalSignomial f x = evalSignomial g x) ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ h ▸ rfl⟩
  by_contra hne
  let d : RealSignomial n := f - g
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hsupp_ne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd_ne
  have hP := isPolytope_supportHull d.support
  have hPne : (supportHull d.support).Nonempty := (Finset.coe_nonempty.mpr hsupp_ne).convexHull
  have hext_ne : (polytopeVertices (supportHull d.support)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hconv := hP.convexHull_extremePoints
    rw [← polytopeVertices_def, hemp, convexHull_empty] at hconv
    exact hPne.ne_empty hconv
  obtain ⟨v, hv⟩ := hext_ne
  have hv_supp : v ∈ d.support := polytopeVertices_supportHull_subset d.support hv
  have hface : Convex.IsFace (supportHull d.support) {v} :=
    (hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  have htrunc : truncation d {v} = Finsupp.single v (d v) := by
    ext a
    by_cases ha : a = v
    · subst ha; simp
    · rw [truncation_apply_of_notMem d ha, Finsupp.single_eq_of_ne ha]
  have hev1 : evalSignomial (truncation d {v}) 1 = d v := by
    rw [htrunc, evalSignomial_single, Signomial.monomialRpow_one, mul_one]
  obtain ⟨y, hy, hsign⟩ := exists_posOrthant_sign_eq_truncation_of_subset Set.Subset.rfl
    hface ⟨v, rfl⟩ (Signomial.one_mem_posOrthant n) (hev1 ▸ Finsupp.mem_support_iff.mp hv_supp)
  have hdy : evalSignomial d y = 0 := by rw [evalSignomial_sub, h y hy, sub_self]
  rw [hdy, Real.sign_zero, Real.sign_eq_zero_iff, hev1] at hsign
  exact Finsupp.mem_support_iff.mp hv_supp hsign

end SignomialsAndCopositivity

/-! ### 3. Bridges to `Signomial` carriers in `PositiveDiscriminantBase` -/

section SignomialBridge

/-- Signed coefficient vector $a \mapsto \sigma_a c_a$ on $\mathcal{A} = \mathcal{A}_+ \cup
\mathcal{A}_-$ associated with a nonsigned coefficient vector $c \in \mathbb{R}^{\mathcal{A}}$. -/
noncomputable def signedCoeffOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) : ↑(Apos ∪ Aneg) → ℝ :=
  fun a ↦ signVec Apos Aneg a * c a

theorem signedCoeffOfNonsigned_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) :
    signedCoeffOfNonsigned Apos Aneg c = fun a ↦ signVec Apos Aneg a * c a := by rfl

@[simp, grind =]
theorem signedCoeffOfNonsigned_apply {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (a : ↑(Apos ∪ Aneg)) :
    signedCoeffOfNonsigned Apos Aneg c a = signVec Apos Aneg a * c a := by rfl

theorem continuous_signedCoeffOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    Continuous (signedCoeffOfNonsigned Apos Aneg) :=
  continuous_pi fun a ↦ continuous_const.mul (continuous_apply a)

theorem signedCoeffOfNonsigned_mem_nonzeroCoeffSpace {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg)) :
    signedCoeffOfNonsigned Apos Aneg c ∈ Signomial.nonzeroCoeffSpace (Apos ∪ Aneg) := by
  rw [Signomial.mem_nonzeroCoeffSpace_iff]
  intro a
  rw [signedCoeffOfNonsigned_apply, mul_ne_zero_iff]
  refine ⟨?_, (hc a).ne'⟩
  rw [signVec_def]
  split_ifs <;> norm_num

theorem evalSignomial_eq_signomialEval_of_subset {n : ℕ} {f : RealSignomial n}
    {A : Finset (Fin n → ℝ)} (hsub : (f.support : Set (Fin n → ℝ)) ⊆ (A : Set (Fin n → ℝ)))
    (x : Fin n → ℝ) :
    evalSignomial f x = Signomial.signomialEval A (fun a : ↑A ↦ f a.1) x := by
  classical
  rw [evalSignomial_eq_sum_support, Signomial.signomialEval_def]
  have hsub' : f.support ⊆ A := Finset.coe_subset.mp hsub
  change ∑ a ∈ f.support, f a * Signomial.monomialRpow a x =
    ∑ a ∈ A.attach, f a.1 * Signomial.monomialRpow a.1 x
  rw [Finset.sum_attach A (fun a ↦ f a * Signomial.monomialRpow a x)]
  exact Finset.sum_subset hsub' fun a _ ha ↦ by
    simp [Finsupp.notMem_support_iff.mp ha]

@[simp]
theorem evalSignomial_signomialOfNonsigned_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    evalSignomial (signomialOfNonsigned Apos Aneg c) x =
      Signomial.signomialEval (Apos ∪ Aneg) (signedCoeffOfNonsigned Apos Aneg c) x := by
  rw [signomialOfNonsigned_def, evalSignomial_finset_sum, Signomial.signomialEval_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [evalSignomial_single, signedCoeffOfNonsigned_apply]

@[simp]
theorem posZeroSet_signomialOfNonsigned_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) :
    posZeroSet (signomialOfNonsigned Apos Aneg c) =
      Signomial.positiveZeroLocus (Apos ∪ Aneg) (signedCoeffOfNonsigned Apos Aneg c) := by
  ext x
  simp [posZeroSet_def, Signomial.positiveZeroLocus_def]

@[simp]
theorem evalSignomial_truncation_signomialOfNonsigned_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ)
    (x : Fin n → ℝ) :
    evalSignomial (truncation (signomialOfNonsigned Apos Aneg c) Γ) x =
      Signomial.signomialTruncEval (Apos ∪ Aneg) Γ (signedCoeffOfNonsigned Apos Aneg c) x := by
  classical
  rw [Signomial.signomialTruncEval_eq_sum_ite, evalSignomial_eq_sum_support]
  have hsub : (truncation (signomialOfNonsigned Apos Aneg c) Γ).support ⊆ Apos ∪ Aneg := by
    intro a ha
    have ha0 := Finsupp.mem_support_iff.mp ha
    by_contra hnot
    rw [truncation_def, Finsupp.filter_apply] at ha0
    split_ifs at ha0
    · exact ha0 (signomialOfNonsigned_apply_of_notMem c hnot)
    · exact ha0 rfl
  change ∑ a ∈ (truncation (signomialOfNonsigned Apos Aneg c) Γ).support,
      truncation (signomialOfNonsigned Apos Aneg c) Γ a * Signomial.monomialRpow a x =
    ∑ a ∈ (Apos ∪ Aneg).attach,
      (if a.1 ∈ Γ then signedCoeffOfNonsigned Apos Aneg c a else 0) *
        Signomial.monomialRpow a.1 x
  have hsub2 : ∑ a ∈ (truncation (signomialOfNonsigned Apos Aneg c) Γ).support,
        truncation (signomialOfNonsigned Apos Aneg c) Γ a * Signomial.monomialRpow a x =
      ∑ a ∈ Apos ∪ Aneg,
        truncation (signomialOfNonsigned Apos Aneg c) Γ a * Signomial.monomialRpow a x :=
    Finset.sum_subset hsub fun a _ ha ↦ by simp [Finsupp.notMem_support_iff.mp ha]
  rw [hsub2, ← Finset.sum_attach (Apos ∪ Aneg)
    (fun a ↦ truncation (signomialOfNonsigned Apos Aneg c) Γ a * Signomial.monomialRpow a x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases haΓ : a.1 ∈ Γ
  · simp [haΓ]
  · simp [haΓ]

end SignomialBridge

end Papers.arxiv_2512_07373
