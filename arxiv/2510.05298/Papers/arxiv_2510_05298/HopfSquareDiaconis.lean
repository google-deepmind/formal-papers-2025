module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donovan Snyder, "A Markov Chain Arising
   from the Hopf Square Map on a Non-cocommutative Quantum Group", arXiv:2510.05298,
   https://arxiv.org/abs/2510.05298. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.LinearAlgebra.TensorCoalgebra.PrimitiveHopf.Bialgebra
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The Hopf Square Operator and Repaired Diaconis–Pang–Ram Markov Chain Theorems

Formalization of Section 2 (Theorem 3) of Donovan Snyder, *A Markov Chain Arising from
the Hopf Square Map on a Non-cocommutative Quantum Group*
(`Hopf-Square.tex`, arXiv:2510.05298v1):

1. **Hopf square and graded comultiplication (`namespace Bialgebra`)**: defines
   `Bialgebra.hopfSquare R H := LinearMap.mul' R H ∘ₗ Coalgebra.comul`, relates it to convolution
   multiplication (`Bialgebra.hopfSquare_eq_convMul`), proves multiplicativity on commutative
   bialgebras (`Bialgebra.hopfSquare_mul`), introduces `Bialgebra.IsGradedComul`, and constructs
   `Bialgebra.gradedHopfSquare R ℬ n : ℬ n →ₗ[R] ℬ n`.
2. **Markov basis representation (`namespace Bialgebra`)**: defines `Bialgebra.IsMarkovBasisMap T b`
   via `ProbabilityTheory.Kernel.IsStochasticMatrix` on `fun i j ↦ (b.repr (T (b i))) j`, proves
   equivalence with nonnegative finite-support row sums totaling `1`, gives row-finiteness and
   `ProbabilityTheory.IsMarkovKernel` bridges, and proves `Bialgebra.isMarkovBasisMap_of_eq_sum`.
3. **Counterexample to Theorem 3 as stated (`namespace Polynomial`)**: equips `ℝ[X]`
   with `Polynomial.degTwoGrading k` (`monomialSubmodule ℝ (k / 2)` when `Even k`, else `⊥`),
   proves `GradedAlgebra`, `Bialgebra.IsGradedComul`, and `Bialgebra.IsConnectedGraded`, shows
   `((1 / (2 : ℝ) ^ 2) • Bialgebra.gradedHopfSquare ℝ (degTwoGrading ℝ) 2)` equals
   `(1 / 2 : ℝ) • LinearMap.id`, and proves no countable basis (nor any basis) makes it Markov.
4. **Repaired Diaconis–Pang–Ram theorems**:
   - *Eigenvalue criterion* (`Bialgebra.eigenBasisToMarkov`,
     `Bialgebra.exists_isMarkovBasisMap_of_eigenbasis`): any operator diagonalized by a basis with
     eigenvalues in `[0, 1]` containing `1` admits an explicit Markov basis.
   - *Degree-`1` polynomial Hopf algebra* (`namespace MvPolynomial`): equips `MvPolynomial σ ℝ`
     with `MvPolynomial.primitiveBialgebra` and homogeneous degree grading, proving
     `Bialgebra.IsMarkovBasisMap` on `MvPolynomial.homogeneousMonomialBasis σ ℝ n`.
   - *Degree-`1` cocommutative free associative Hopf algebra (riffle-shuffle chain)*
     (`namespace TensorAlgebra`): establishes `Bialgebra.IsGradedComul` for `TensorAlgebra ℝ V`,
     constructs `TensorAlgebra.wordBasis e n` indexed by `Fin n → ι`, computes `gradedHopfSquare`
     as the uniform riffle-shuffle sum over `Fin n → Bool`, and proves `Bialgebra.IsMarkovBasisMap`.

## Main declarations

- `Bialgebra.hopfSquare`, `Bialgebra.hopfSquare_def`, `Bialgebra.hopfSquare_apply`,
  `Bialgebra.hopfSquare_one`, `Bialgebra.hopfSquare_eq_convMul`, `Bialgebra.hopfSquare_mul`,
  `Bialgebra.IsGradedComul`, `Bialgebra.hopfSquare_mem_grade`, `Bialgebra.gradedHopfSquare`.
- `Bialgebra.IsMarkovBasisMap`, `Bialgebra.isMarkovBasisMap_iff`,
  `Bialgebra.basis_apply_eq_sum_repr`, `Bialgebra.isMarkovBasisMap_of_eq_sum`,
  `Bialgebra.IsMarkovBasisMap.isMarkovKernel`.
- `Polynomial.degTwoGrading`, `Polynomial.instGradedAlgebraDegTwoGrading`,
  `Polynomial.instIsGradedComulDegTwoGrading`, `Polynomial.instIsConnectedGradedDegTwoGrading`,
  `Polynomial.gradedHopfSquare_degTwoGrading_two`,
  `Polynomial.normalizedGradedHopfSquare_degTwoGrading_two`,
  `Polynomial.not_exists_countable_basis_isMarkovBasisMap_degTwoGrading_two`,
  `Polynomial.diaconis_pang_ram_ungraded_counterexample`.
- `Bialgebra.eigenBasisToMarkov`, `Bialgebra.isMarkovBasisMap_eigenBasisToMarkov`,
  `Bialgebra.exists_isMarkovBasisMap_of_eigenbasis`,
  `Bialgebra.exists_isMarkovBasisMap_and_isMarkovKernel_of_eigenbasis`.
- `MvPolynomial.primitiveBialgebra`, `MvPolynomial.primitiveIsCocomm`,
  `MvPolynomial.primitiveHopfAlgebra`, `MvPolynomial.primitiveIsGradedComul`,
  `MvPolynomial.primitiveIsConnectedGraded`, `MvPolynomial.homogeneousMonomialBasis`,
  `MvPolynomial.isMarkovBasisMap_gradedHopfSquare_homogeneousMonomialBasis`,
  `MvPolynomial.isMarkovKernel_gradedHopfSquare_homogeneousMonomialBasis`.
- `TensorAlgebra.instIsGradedComul`, `TensorAlgebra.instIsConnectedGraded`,
  `TensorAlgebra.tensorPowerEquivGrade`, `TensorAlgebra.wordBasis`,
  `TensorAlgebra.hopfSquare_tprod`, `TensorAlgebra.gradedHopfSquare_wordBasis`,
  `TensorAlgebra.isMarkovBasisMap_gradedHopfSquare_wordBasis`,
  `TensorAlgebra.isMarkovKernel_gradedHopfSquare_wordBasis`.

## Source correspondence

- `Hopf-Square.tex` (arXiv:2510.05298v1), Section 2
  (lines 196–235):
  - Hopf square $\Psi^2 := \mu \circ \Delta$: `Bialgebra.hopfSquare`, `Bialgebra.IsGradedComul`,
    `Bialgebra.hopfSquare_mem_grade`, `Bialgebra.gradedHopfSquare`.
  - Markov basis representation: `Bialgebra.IsMarkovBasisMap`, `Bialgebra.isMarkovBasisMap_iff`,
    `Bialgebra.basis_apply_eq_sum_repr`.
  - Theorem 3 counterexample and repaired statements:
    `Polynomial.not_exists_countable_basis_isMarkovBasisMap_degTwoGrading_two`,
    `Polynomial.diaconis_pang_ram_ungraded_counterexample`,
    `Bialgebra.exists_isMarkovBasisMap_of_eigenbasis`,
    `MvPolynomial.isMarkovBasisMap_gradedHopfSquare_homogeneousMonomialBasis`,
    `TensorAlgebra.isMarkovBasisMap_gradedHopfSquare_wordBasis`.

## Formalization notes

- Statement discrepancy in Theorem 3 (`arXiv:2510.05298v1`, Section 2, lines 221–229):
  the theorem assumes only that $H = \bigoplus_n H_n$ is a graded Hopf algebra over $\mathbb{R}$
  whose underlying algebra is a polynomial algebra or cocommutative free associative algebra,
  without requiring the primitive generators to lie in degree $1$ (or matching the grading to the
  coproduct). On `Polynomial ℝ` equipped with `Polynomial.degTwoGrading` (placing $X$ in degree
  $2$), all stated hypotheses hold, yet $\frac{1}{2^2} \Psi^2 = \frac{1}{2} \mathrm{id}$ on
  $H_2 = \mathbb{R} X$ has row sum $1/2 \neq 1$ in every basis. Under the degree-$1$ primitive
  grading (for `MvPolynomial σ ℝ` and `TensorAlgebra ℝ V`), and more generally for any
  diagonalizable operator with spectrum in $[0, 1]$ containing $1$, the conclusion holds under
  standard Lean axioms.
-/

public section
namespace Papers.arxiv_2510_05298

open scoped BigOperators DirectSum TensorProduct

/-! ### 1. The Hopf square operator and graded comultiplication -/

namespace Bialgebra

open _root_.Bialgebra

section HopfSquare

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The Hopf square operator `Ψ² = μ ∘ Δ : H →ₗ[R] H` of an `R`-bialgebra `H`. -/
@[expose] def hopfSquare : H →ₗ[R] H := LinearMap.mul' R H ∘ₗ Coalgebra.comul

/-- Definitional unfolding of `Bialgebra.hopfSquare`. -/
theorem hopfSquare_def : hopfSquare R H = LinearMap.mul' R H ∘ₗ Coalgebra.comul := rfl

variable {R H}

/-- Pointwise evaluation of `Bialgebra.hopfSquare`. -/
@[grind =]
theorem hopfSquare_apply (x : H) :
    hopfSquare R H x = LinearMap.mul' R H (Coalgebra.comul (R := R) x) := rfl

/-- The Hopf square fixes `1 : H`. -/
@[simp]
theorem hopfSquare_one : hopfSquare R H (1 : H) = 1 := by
  simp [hopfSquare_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]

/-- The Hopf square fixes scalar images `algebraMap R H r`. -/
@[simp]
theorem hopfSquare_algebraMap (r : R) :
    hopfSquare R H (algebraMap R H r) = algebraMap R H r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hopfSquare_one]

/-- The Hopf square is the convolution square `id * id` in `WithConv (H →ₗ[R] H)`. -/
theorem hopfSquare_eq_convMul :
    hopfSquare R H =
      (WithConv.toConv (LinearMap.id : H →ₗ[R] H) *
        WithConv.toConv (LinearMap.id : H →ₗ[R] H)).ofConv := by
  rw [hopfSquare_def, LinearMap.convMul_def]
  simp

/-- On `x` satisfying `Δ(x) = x ⊗ 1 + 1 ⊗ x`, the Hopf square equals `2 • x`. -/
theorem hopfSquare_of_comul_eq {x : H}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    hopfSquare R H x = (2 : ℕ) • x := by
  rw [hopfSquare_apply, hx, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul,
    two_nsmul]

/-- On a primitive element `x`, the Hopf square equals `2 • x`. -/
theorem hopfSquare_of_isPrimitiveElem {x : H} (hx : IsPrimitiveElem R x) :
    hopfSquare R H x = (2 : ℕ) • x :=
  hopfSquare_of_comul_eq ((hx.comul_eq_tmul_add_tmul).trans (add_comm _ _))

end HopfSquare

section CommHopfSquare

variable (R H : Type*) [CommSemiring R] [CommSemiring H] [Bialgebra R H]

/-- The Hopf square of a commutative `R`-bialgebra as an `R`-algebra endomorphism. -/
noncomputable def hopfSquareAlgHom : H →ₐ[R] H :=
  (WithConv.toConv (AlgHom.id R H) * WithConv.toConv (AlgHom.id R H)).ofConv

variable {R H}

/-- Evaluation of `Bialgebra.hopfSquareAlgHom` agrees with `Bialgebra.hopfSquare`. -/
@[simp, grind =]
theorem hopfSquareAlgHom_apply (x : H) :
    hopfSquareAlgHom R H x = hopfSquare R H x := by
  have hlin : (hopfSquareAlgHom R H).toLinearMap = hopfSquare R H := by
    change (WithConv.toConv (AlgHom.id R H) *
      WithConv.toConv (AlgHom.id R H)).ofConv.toLinearMap = _
    apply WithConv.toConv_injective
    rw [AlgHom.toLinearMap_convMul, hopfSquare_eq_convMul]
    rfl
  exact DFunLike.congr_fun hlin x

/-- On a commutative `R`-bialgebra `H`, `Bialgebra.hopfSquare` is multiplicative. -/
theorem hopfSquare_mul (x y : H) :
    hopfSquare R H (x * y) = hopfSquare R H x * hopfSquare R H y := by
  simp only [← hopfSquareAlgHom_apply, map_mul]

/-- On a commutative `R`-bialgebra `H`, `Bialgebra.hopfSquare` preserves powers. -/
theorem hopfSquare_pow (x : H) (n : ℕ) :
    hopfSquare R H (x ^ n) = hopfSquare R H x ^ n := by
  simp only [← hopfSquareAlgHom_apply, map_pow]

/-- On a commutative `R`-bialgebra `H`, `Bialgebra.hopfSquare` preserves finite products. -/
theorem hopfSquare_prod {α : Type*} (s : Finset α) (f : α → H) :
    hopfSquare R H (∏ a ∈ s, f a) = ∏ a ∈ s, hopfSquare R H (f a) := by
  simp only [← hopfSquareAlgHom_apply, map_prod]

end CommHopfSquare

section SubmoduleSumHelpers

private lemma sum_submodule_le_iff {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {s : Finset ι} {F : ι → Submodule R M} {K : Submodule R M} :
    ∑ i ∈ s, F i ≤ K ↔ ∀ i ∈ s, F i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih, Finset.forall_mem_insert]

private lemma le_sum_submodule_of_mem {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_sup_left
    · exact (ih his).trans le_sup_right

end SubmoduleSumHelpers

section GradedComul

variable (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- An `ℕ`-graded `R`-bialgebra `(H, ℬ)` has graded comultiplication if `Δ(ℬ n)` lies in
the antidiagonal sum `∑_{i + j = n} im(ℬ i ⊗ ℬ j)`. -/
class IsGradedComul (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] : Prop where
  /-- Homogeneous degree-`n` elements have coproduct in the antidiagonal degree-`n` submodule. -/
  comul_mem_antidiagonal : ∀ ⦃n : ℕ⦄ ⦃x : H⦄, x ∈ ℬ n →
    Coalgebra.comul (R := R) x ∈
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype)

variable {R}

/-- Characterization of `Bialgebra.IsGradedComul`. -/
@[grind =]
theorem isGradedComul_iff (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] :
    IsGradedComul R ℬ ↔ ∀ ⦃n : ℕ⦄ ⦃x : H⦄, x ∈ ℬ n →
      Coalgebra.comul (R := R) x ∈
        ∑ ij ∈ Finset.antidiagonal n,
          LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

private lemma range_map_subtype_mul_mem (ℬ : ℕ → Submodule R H) [SetLike.GradedMul ℬ]
    {p₁ p₂ q₁ q₂ : ℕ} {u v : H ⊗[R] H}
    (hu : u ∈ LinearMap.range (_root_.TensorProduct.map (ℬ p₁).subtype (ℬ p₂).subtype))
    (hv : v ∈ LinearMap.range (_root_.TensorProduct.map (ℬ q₁).subtype (ℬ q₂).subtype)) :
    u * v ∈ LinearMap.range
      (_root_.TensorProduct.map (ℬ (p₁ + q₁)).subtype (ℬ (p₂ + q₂)).subtype) := by
  rcases hu with ⟨t₁, rfl⟩
  rcases hv with ⟨t₂, rfl⟩
  induction t₁ using _root_.TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | tmul a₁ b₁ =>
    induction t₂ using _root_.TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | tmul a₂ b₂ =>
      simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      exact ⟨⟨a₁.1 * a₂.1, SetLike.mul_mem_graded a₁.2 a₂.2⟩ ⊗ₜ[R]
        ⟨b₁.1 * b₂.1, SetLike.mul_mem_graded b₁.2 b₂.2⟩, rfl⟩

/-- If `a` and `b` have graded comultiplication in degrees `p` and `q`, then `a * b` has graded
comultiplication in degree `p + q`. -/
theorem comul_mul_mem_antidiagonal (ℬ : ℕ → Submodule R H) [SetLike.GradedMul ℬ]
    {p q : ℕ} {a b : H}
    (ha : Coalgebra.comul (R := R) a ∈ ∑ ij ∈ Finset.antidiagonal p,
      LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype))
    (hb : Coalgebra.comul (R := R) b ∈ ∑ kl ∈ Finset.antidiagonal q,
      LinearMap.range (_root_.TensorProduct.map (ℬ kl.1).subtype (ℬ kl.2).subtype)) :
    Coalgebra.comul (R := R) (a * b) ∈ ∑ mn ∈ Finset.antidiagonal (p + q),
      LinearMap.range (_root_.TensorProduct.map (ℬ mn.1).subtype (ℬ mn.2).subtype) := by
  rw [Bialgebra.comul_mul]
  let T : ℕ → Submodule R (H ⊗[R] H) := fun n ↦ ∑ mn ∈ Finset.antidiagonal n,
    LinearMap.range (_root_.TensorProduct.map (ℬ mn.1).subtype (ℬ mn.2).subtype)
  have hsingle : ∀ {ij kl : ℕ × ℕ}, ij ∈ Finset.antidiagonal p → kl ∈ Finset.antidiagonal q →
      ∀ {u v : H ⊗[R] H},
        u ∈ LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) →
        v ∈ LinearMap.range (_root_.TensorProduct.map (ℬ kl.1).subtype (ℬ kl.2).subtype) →
        u * v ∈ T (p + q) := by
    intro ij kl hij hkl u v hu hv
    rw [Finset.mem_antidiagonal] at hij hkl
    refine le_sum_submodule_of_mem (Finset.mem_antidiagonal.mpr
      (show (ij.1 + kl.1, ij.2 + kl.2).1 + (ij.1 + kl.1, ij.2 + kl.2).2 = p + q by omega)) ?_
    exact range_map_subtype_mul_mem ℬ hu hv
  have hleft : ∀ {kl : ℕ × ℕ}, kl ∈ Finset.antidiagonal q → ∀ {u v : H ⊗[R] H},
      u ∈ T p →
      v ∈ LinearMap.range (_root_.TensorProduct.map (ℬ kl.1).subtype (ℬ kl.2).subtype) →
      u * v ∈ T (p + q) := by
    intro kl hkl u v hu hv
    have hle : T p ≤ (T (p + q)).comap ((LinearMap.mul R (H ⊗[R] H)).flip v) :=
      sum_submodule_le_iff.mpr fun _ hij _ hu' ↦ hsingle hij hkl hu' hv
    exact hle hu
  have hright : T q ≤ (T (p + q)).comap (LinearMap.mul R (H ⊗[R] H) (Coalgebra.comul a)) :=
    sum_submodule_le_iff.mpr fun _ hkl _ hv' ↦ hleft hkl ha hv'
  exact hright hb

/-- In a bialgebra with graded comultiplication `ℬ`, `Bialgebra.hopfSquare R H` preserves every
homogeneous component `ℬ n`. -/
theorem hopfSquare_mem_grade (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsGradedComul R ℬ]
    {n : ℕ} {x : H} (hx : x ∈ ℬ n) : hopfSquare R H x ∈ ℬ n := by
  have hsum : ∑ ij ∈ Finset.antidiagonal n,
      LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) ≤
      (ℬ n).comap (LinearMap.mul' R H) := by
    refine sum_submodule_le_iff.mpr fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rintro _ ⟨t, rfl⟩
    rw [Submodule.mem_comap]
    induction t using _root_.TensorProduct.inductionOn with
    | add _ _ hz₁ hz₂ => rw [map_add, map_add]; exact add_mem hz₁ hz₂
    | tmul u v =>
      simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.mul'_apply]
      exact hij ▸ SetLike.mul_mem_graded u.2 v.2
  rw [hopfSquare_apply]
  exact hsum (IsGradedComul.comul_mem_antidiagonal (R := R) (ℬ := ℬ) hx)

variable (R) in
/-- Restriction of `Bialgebra.hopfSquare R H` to the degree-`n` homogeneous component `ℬ n`. -/
@[expose] def gradedHopfSquare (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsGradedComul R ℬ]
    (n : ℕ) : ℬ n →ₗ[R] ℬ n :=
  (hopfSquare R H ∘ₗ (ℬ n).subtype).codRestrict (ℬ n) fun x ↦ hopfSquare_mem_grade ℬ x.2

variable (R) in
/-- Definitional unfolding of `Bialgebra.gradedHopfSquare`. -/
theorem gradedHopfSquare_def (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsGradedComul R ℬ]
    (n : ℕ) :
    gradedHopfSquare R ℬ n =
      (hopfSquare R H ∘ₗ (ℬ n).subtype).codRestrict (ℬ n) fun x ↦ hopfSquare_mem_grade ℬ x.2 :=
  rfl

/-- Coercing `Bialgebra.gradedHopfSquare R ℬ n x` into `H` yields `Bialgebra.hopfSquare R H x`. -/
@[simp, grind =]
theorem coe_gradedHopfSquare_apply (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsGradedComul R ℬ]
    (n : ℕ) (x : ℬ n) :
    (gradedHopfSquare R ℬ n x : H) = hopfSquare R H (x : H) := rfl

end GradedComul

section ConnectedToGradedComul

/-- Every connected `ℕ`-graded `R`-bialgebra has graded comultiplication. -/
theorem IsConnectedGraded.isGradedComul {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]
    (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsConnectedGraded R ℬ] :
    IsGradedComul R ℬ :=
  ⟨fun _ _ hx ↦ IsConnectedGraded.comul_mem_antidiagonal (ℬ := ℬ) hx⟩

end ConnectedToGradedComul

/-! ### 2. Markov basis representation -/

section MarkovBasis

/-- A real linear operator `T : V →ₗ[ℝ] V` is a **Markov basis map** with respect to a basis
`b : Module.Basis ι ℝ V` if the transposed matrix `fun i j ↦ (b.repr (T (b i))) j` is
row-stochastic (`ProbabilityTheory.Kernel.IsStochasticMatrix`). -/
@[expose] def IsMarkovBasisMap {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (b : Module.Basis ι ℝ V) : Prop :=
  ProbabilityTheory.Kernel.IsStochasticMatrix fun i j ↦ (b.repr (T (b i))) j

/-- Definitional unfolding of `Bialgebra.IsMarkovBasisMap`. -/
theorem isMarkovBasisMap_def {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (b : Module.Basis ι ℝ V) :
    IsMarkovBasisMap T b =
      ProbabilityTheory.Kernel.IsStochasticMatrix fun i j ↦ (b.repr (T (b i))) j := rfl

private lemma summable_finsupp {ι : Type*} (f : ι →₀ ℝ) : Summable f :=
  summable_of_ne_finset_zero (s := f.support) fun _ hj ↦ Finsupp.notMem_support_iff.mp hj

private lemma tsum_finsupp_eq_sum {ι : Type*} (f : ι →₀ ℝ) :
    ∑' j : ι, f j = ∑ j ∈ f.support, f j :=
  tsum_eq_sum fun _ hj ↦ Finsupp.notMem_support_iff.mp hj

/-- Equivalence between `Bialgebra.IsMarkovBasisMap T b` and explicit nonnegative entries with
finite-support row sums equal to `1`. -/
@[simp, grind =]
theorem isMarkovBasisMap_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : V →ₗ[ℝ] V} {b : Module.Basis ι ℝ V} :
    IsMarkovBasisMap T b ↔
      (∀ i j, 0 ≤ b.repr (T (b i)) j) ∧
        ∀ i, ∑ j ∈ (b.repr (T (b i))).support, b.repr (T (b i)) j = 1 := by
  rw [isMarkovBasisMap_def, ProbabilityTheory.Kernel.isStochasticMatrix_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [tsum_finsupp_eq_sum]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨summable_finsupp _, h⟩⟩

/-- Finite-support basis expansion `T (b i) = ∑ j ∈ (b.repr (T (b i))).support, T_mat i j • b j`.
-/
theorem basis_apply_eq_sum_repr {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (b : Module.Basis ι ℝ V) (i : ι) :
    T (b i) = ∑ j ∈ (b.repr (T (b i))).support, b.repr (T (b i)) j • b j := by
  conv_lhs => rw [← b.linearCombination_repr (T (b i)), Finsupp.linearCombination_apply,
    Finsupp.sum]

/-- Any `Bialgebra.IsMarkovBasisMap` has a row-finite transition matrix. -/
theorem IsMarkovBasisMap.isRowFiniteMatrix {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : V →ₗ[ℝ] V} {b : Module.Basis ι ℝ V} (_ : IsMarkovBasisMap T b) :
    ProbabilityTheory.Kernel.IsRowFiniteMatrix fun i j ↦ (b.repr (T (b i))) j := by
  rw [ProbabilityTheory.Kernel.isRowFiniteMatrix_iff]
  intro i
  exact (b.repr (T (b i))).support.finite_toSet.subset fun _ hj ↦ Finsupp.mem_support_iff.mpr hj

/-- On a countable index type, a `Bialgebra.IsMarkovBasisMap` induces a genuine Markov kernel
via `ProbabilityTheory.Kernel.transitionKernelOfMatrix`. -/
theorem IsMarkovBasisMap.isMarkovKernel {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : V →ₗ[ℝ] V} {b : Module.Basis ι ℝ V} (hT : IsMarkovBasisMap T b) :
    ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.Kernel.transitionKernelOfMatrix fun i j ↦ (b.repr (T (b i))) j) :=
  ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix hT

/-- **Convex-combination criterion for `Bialgebra.IsMarkovBasisMap`**: if each `T (b i)` expands as
a finite convex combination of basis elements `b (f i a)` (`a ∈ S i`), then `T` is a Markov basis
map in `b`. -/
theorem isMarkovBasisMap_of_eq_sum {ι α V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : V →ₗ[ℝ] V} {b : Module.Basis ι ℝ V}
    (S : ι → Finset α) (c : ι → α → ℝ) (f : ι → α → ι)
    (hc_nonneg : ∀ i, ∀ a ∈ S i, 0 ≤ c i a)
    (hc_sum : ∀ i, ∑ a ∈ S i, c i a = 1)
    (hT : ∀ i, T (b i) = ∑ a ∈ S i, c i a • b (f i a)) :
    IsMarkovBasisMap T b := by
  classical
  rw [isMarkovBasisMap_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · change 0 ≤ (Finsupp.applyAddHom (M := ℝ) j) (b.repr (T (b i)))
    rw [hT i, map_sum, map_sum]
    refine Finset.sum_nonneg fun a ha ↦ ?_
    change 0 ≤ b.repr (c i a • b (f i a)) j
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (hc_nonneg i a ha) zero_le_one
    · rw [mul_zero]
  · let sumCoord : V →ₗ[ℝ] ℝ := b.constr ℝ fun _ ↦ (1 : ℝ)
    have hcoord : ∀ x : V, sumCoord x = ∑ j ∈ (b.repr x).support, b.repr x j := fun x ↦ by
      conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, show sumCoord (b j) = 1 from b.constr_basis ℝ _ j, mul_one]
    rw [← hcoord (T (b i)), hT i, map_sum]
    calc ∑ a ∈ S i, sumCoord (c i a • b (f i a))
        = ∑ a ∈ S i, c i a := Finset.sum_congr rfl fun a _ ↦ by
          rw [map_smul, smul_eq_mul, show sumCoord (b (f i a)) = 1 from b.constr_basis ℝ _ _,
            mul_one]
      _ = 1 := hc_sum i

/-- The identity linear map is a Markov basis map in every basis. -/
theorem isMarkovBasisMap_id {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) :
    IsMarkovBasisMap (LinearMap.id : V →ₗ[ℝ] V) b :=
  isMarkovBasisMap_of_eq_sum (fun _ ↦ {()}) (fun _ _ ↦ 1) (fun i _ ↦ i)
    (fun _ _ _ ↦ zero_le_one) (fun _ ↦ Finset.sum_singleton _ _) (fun _ ↦ by simp)

/-- On any nontrivial real vector space, a scalar multiple `c • LinearMap.id` with `c ≠ 1` cannot
be a Markov basis map in any basis. -/
theorem not_isMarkovBasisMap_smul_id {ι V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    {c : ℝ} (hc : c ≠ 1) (b : Module.Basis ι ℝ V) :
    ¬ IsMarkovBasisMap (c • (LinearMap.id : V →ₗ[ℝ] V)) b := by
  classical
  intro hM
  obtain ⟨i⟩ := b.index_nonempty
  have htsum := hM.tsum_eq_one i
  have hfun : (fun j ↦ (b.repr ((c • (LinearMap.id : V →ₗ[ℝ] V)) (b i))) j) =
      fun j ↦ if i = j then c else 0 := by
    ext j
    simp [LinearMap.smul_apply, LinearMap.id_apply, map_smul, b.repr_self, Finsupp.single_apply]
  rw [hfun, tsum_ite_eq'] at htsum
  exact hc htsum

end MarkovBasis

/-! ### 3. Eigenvalue criterion for Markov basis existence -/

section EigenvalueCriterion

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Given a basis `b₀ : Module.Basis ι ℝ V` and a distinguished index `i₀ : ι`, construct the
modified basis sending `i₀ ↦ b₀ i₀` and `i ≠ i₀ ↦ b₀ i₀ + b₀ i`. -/
noncomputable def eigenBasisToMarkov (b₀ : Module.Basis ι ℝ V) (i₀ : ι) : Module.Basis ι ℝ V := by
  classical
  let φ : V →ₗ[ℝ] V := b₀.constr ℝ fun i ↦ if i = i₀ then b₀ i₀ else b₀ i₀ + b₀ i
  let ψ : V →ₗ[ℝ] V := b₀.constr ℝ fun i ↦ if i = i₀ then b₀ i₀ else b₀ i - b₀ i₀
  have hleft : ψ.comp φ = LinearMap.id := b₀.ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [φ, ψ]
    · simp [φ, ψ, hi, map_add]
  have hright : φ.comp ψ = LinearMap.id := b₀.ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [φ, ψ]
    · simp [φ, ψ, hi, map_sub]
  exact b₀.map (LinearEquiv.ofLinearMap φ ψ hright hleft)

/-- Pointwise evaluation of `Bialgebra.eigenBasisToMarkov`. -/
@[simp, grind =]
theorem eigenBasisToMarkov_apply (b₀ : Module.Basis ι ℝ V) (i₀ i : ι) :
    eigenBasisToMarkov b₀ i₀ i =
      @ite V (i = i₀) (Classical.propDecidable (i = i₀)) (b₀ i₀) (b₀ i₀ + b₀ i) := by
  classical
  change (b₀.constr ℝ (fun j ↦ if j = i₀ then b₀ i₀ else b₀ i₀ + b₀ j)) (b₀ i) = _
  rw [b₀.constr_basis ℝ]

/-- Explicit eigenvalue-to-Markov basis construction: if `T` acts diagonally on `b₀` with
eigenvalues `lam i ∈ [0, 1]` and `lam i₀ = 1`, then `T` is a Markov basis map in
`Bialgebra.eigenBasisToMarkov b₀ i₀`. -/
theorem isMarkovBasisMap_eigenBasisToMarkov
    {T : V →ₗ[ℝ] V} {b₀ : Module.Basis ι ℝ V} {lam : ι → ℝ} {i₀ : ι}
    (hdiag : ∀ i, T (b₀ i) = lam i • b₀ i)
    (hbounds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (hone : lam i₀ = 1) :
    IsMarkovBasisMap T (eigenBasisToMarkov b₀ i₀) := by
  classical
  let b := eigenBasisToMarkov b₀ i₀
  have hb_apply : ∀ i, b i = if i = i₀ then b₀ i₀ else b₀ i₀ + b₀ i := fun i ↦ by simp [b]
  refine isMarkovBasisMap_of_eq_sum (b := b) (α := Bool) (fun _ ↦ Finset.univ)
    (fun i flag ↦ if flag then lam i else 1 - lam i) (fun i flag ↦ if flag then i else i₀)
    (fun i flag _ ↦ by
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg]; exact (hbounds i).2
      · simp only [↓reduceIte]; exact (hbounds i).1)
    (fun i ↦ by simp) (fun i ↦ ?_)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [hb_apply i, ite_eq_left rfl, hdiag i, hone, one_smul, sub_self, zero_smul, add_zero]
  · rw [hb_apply i, ite_eq_right hi, hb_apply i₀, ite_eq_left rfl, map_add, hdiag i₀, hdiag i,
      hone, one_smul, smul_add]
    have hcomb : lam i • b₀ i₀ + lam i • b₀ i + (1 - lam i) • b₀ i₀ =
        b₀ i₀ + lam i • b₀ i := by
      rw [add_right_comm, ← add_smul]
      simp [add_sub_cancel, one_smul]
    exact hcomb.symm

/-- Existential eigenvalue criterion: if a real linear operator `T` has an eigenbasis `b₀` whose
eigenvalues all lie in `[0, 1]` and at least one equals `1`, then there exists a basis `b` for
which `Bialgebra.IsMarkovBasisMap T b` holds. -/
theorem exists_isMarkovBasisMap_of_eigenbasis
    {T : V →ₗ[ℝ] V} {b₀ : Module.Basis ι ℝ V} {lam : ι → ℝ}
    (hdiag : ∀ i, T (b₀ i) = lam i • b₀ i)
    (hbounds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (hone : ∃ i₀, lam i₀ = 1) :
    ∃ b : Module.Basis ι ℝ V, IsMarkovBasisMap T b :=
  let ⟨i₀, hi₀⟩ := hone
  ⟨eigenBasisToMarkov b₀ i₀, isMarkovBasisMap_eigenBasisToMarkov hdiag hbounds hi₀⟩

/-- Countable-state Markov kernel version of the eigenvalue criterion: when `ι` is countable and
measurably discrete, `T` admits a basis `b` satisfying both `Bialgebra.IsMarkovBasisMap T b` and
`ProbabilityTheory.IsMarkovKernel` on the induced transition kernel. -/
theorem exists_isMarkovBasisMap_and_isMarkovKernel_of_eigenbasis
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : V →ₗ[ℝ] V} {b₀ : Module.Basis ι ℝ V} {lam : ι → ℝ}
    (hdiag : ∀ i, T (b₀ i) = lam i • b₀ i)
    (hbounds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (hone : ∃ i₀, lam i₀ = 1) :
    ∃ b : Module.Basis ι ℝ V, IsMarkovBasisMap T b ∧
      ProbabilityTheory.IsMarkovKernel
        (ProbabilityTheory.Kernel.transitionKernelOfMatrix fun i j ↦ (b.repr (T (b i))) j) := by
  obtain ⟨b, hb⟩ := exists_isMarkovBasisMap_of_eigenbasis hdiag hbounds hone
  exact ⟨b, hb, hb.isMarkovKernel⟩

end EigenvalueCriterion

end Bialgebra

/-! ### 4. Counterexample on `Polynomial ℝ` with the degree-2 grading -/

namespace Polynomial

open _root_.Polynomial

section DegTwoGrading

open _root_.Papers.arxiv_2510_05298.Bialgebra _root_.Bialgebra DirectSum

/-- Degree-`2` grading on univariate polynomials `R[X]`: even degrees `2m` hold degree-`m`
monomials `Polynomial.monomialSubmodule R m`, and odd degrees are `⊥`. -/
@[expose] noncomputable def degTwoGrading (R : Type*) [Semiring R] (k : ℕ) : Submodule R R[X] :=
  if Even k then monomialSubmodule R (k / 2) else ⊥

/-- Definitional unfolding of `Polynomial.degTwoGrading`. -/
theorem degTwoGrading_def (R : Type*) [Semiring R] (k : ℕ) :
    degTwoGrading R k = if Even k then monomialSubmodule R (k / 2) else ⊥ := rfl

/-- On even degrees `k`, `Polynomial.degTwoGrading R k` equals `Polynomial.monomialSubmodule R
(k / 2)`. -/
@[simp]
theorem degTwoGrading_even {R : Type*} [Semiring R] {k : ℕ} (hk : Even k) :
    degTwoGrading R k = monomialSubmodule R (k / 2) := by
  simp [degTwoGrading_def, hk]

/-- On odd degrees `k`, `Polynomial.degTwoGrading R k` is `⊥`. -/
@[simp]
theorem degTwoGrading_odd {R : Type*} [Semiring R] {k : ℕ} (hk : ¬ Even k) :
    degTwoGrading R k = ⊥ := by
  simp [degTwoGrading_def, hk]

/-- On doubled degrees `2 * m`, `Polynomial.degTwoGrading R (2 * m)` equals
`Polynomial.monomialSubmodule R m`. -/
@[grind =]
theorem degTwoGrading_two_mul (R : Type*) [Semiring R] (m : ℕ) :
    degTwoGrading R (2 * m) = monomialSubmodule R m := by
  rw [degTwoGrading_even (even_two_mul m), Nat.mul_div_right m two_pos]

/-- Multiplicative `SetLike.GradedMonoid` instance on `Polynomial.degTwoGrading R`. -/
instance instSetLikeGradedMonoidDegTwoGrading (R : Type*) [Semiring R] :
    SetLike.GradedMonoid (degTwoGrading R) where
  one_mem := by
    rw [degTwoGrading_even (by decide : Even (0 : ℕ)), Nat.zero_div]
    exact SetLike.one_mem_graded (monomialSubmodule R)
  mul_mem i j a b ha hb := by
    by_cases hi : Even i
    · by_cases hj : Even j
      · rw [degTwoGrading_even hi] at ha
        rw [degTwoGrading_even hj] at hb
        rw [degTwoGrading_even (hi.add hj)]
        have hdiv : (i + j) / 2 = i / 2 + j / 2 := by
          have hi' := Nat.two_mul_div_two_of_even hi
          have hj' := Nat.two_mul_div_two_of_even hj
          omega
        rw [hdiv]
        exact SetLike.mul_mem_graded ha hb
      · rw [degTwoGrading_odd hj, Submodule.mem_bot] at hb
        subst hb; rw [mul_zero]; exact zero_mem _
    · rw [degTwoGrading_odd hi, Submodule.mem_bot] at ha
      subst ha; rw [zero_mul]; exact zero_mem _

/-- The indeterminate `X` lies in degree `2` of `Polynomial.degTwoGrading R`. -/
theorem X_mem_degTwoGrading_two (R : Type*) [Semiring R] :
    (X : R[X]) ∈ degTwoGrading R 2 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, degTwoGrading_two_mul]
  exact X_mem_monomialSubmodule R

/-- Canonical `R`-algebra decomposition homomorphism `R[X] →ₐ[R] ⨁ k : ℕ, degTwoGrading R k`
sending `X` to degree `2`. -/
noncomputable def decomposeAlgHomTwo (R : Type*) [CommSemiring R] :
    R[X] →ₐ[R] ⨁ k : ℕ, degTwoGrading R k :=
  aeval (DirectSum.of (fun k ↦ degTwoGrading R k) 2 ⟨X, X_mem_degTwoGrading_two R⟩)

/-- Internal `GradedAlgebra` instance on `R[X]` for `Polynomial.degTwoGrading R`. -/
noncomputable instance instGradedAlgebraDegTwoGrading (R : Type*) [CommSemiring R] :
    GradedAlgebra (degTwoGrading R) :=
  GradedAlgebra.ofAlgHom (degTwoGrading R) (decomposeAlgHomTwo R)
    (Polynomial.algHom_ext <| by simp [decomposeAlgHomTwo])
    (by
      intro k ⟨x, hx⟩
      by_cases hk : Even k
      · rw [degTwoGrading_even hk] at hx
        rcases hx with ⟨r, rfl⟩
        set m := k / 2
        have hkm : 2 * m = k := Nat.two_mul_div_two_of_even hk
        have hpow : (DirectSum.of (fun j ↦ degTwoGrading R j) 2
            ⟨X, X_mem_degTwoGrading_two R⟩) ^ m =
            DirectSum.of (fun j ↦ degTwoGrading R j) (2 * m)
              ⟨X ^ m, by rw [degTwoGrading_two_mul]; exact X_pow_mem_monomialSubmodule R m⟩ := by
          induction m with
          | zero =>
            rw [pow_zero]
            exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl rfl)
          | succ n ih =>
            rw [pow_succ, ih, DirectSum.of_mul_of]
            exact DirectSum.of_eq_of_gradedMonoid_eq
              (Sigma.subtype_ext (by omega : 2 * n + 2 = 2 * (n + 1)) (pow_succ X n).symm)
        simp only [decomposeAlgHomTwo, aeval_monomial]
        rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← DirectSum.of_smul]
        have hsmul : (r • (⟨X ^ m, by
              rw [degTwoGrading_two_mul]; exact X_pow_mem_monomialSubmodule R m⟩ :
            degTwoGrading R (2 * m)) : degTwoGrading R (2 * m)) =
            ⟨monomial m r, by
              rw [degTwoGrading_two_mul]; exact monomial_mem_monomialSubmodule R m r⟩ :=
          Subtype.ext (by rw [SetLike.val_smul, smul_eq_C_mul, C_mul_X_pow_eq_monomial])
        rw [hsmul]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hkm rfl)
      · have hx0 : x = 0 := by rwa [degTwoGrading_odd hk, Submodule.mem_bot] at hx
        subst hx0
        have h0 : (⟨0, hx⟩ : degTwoGrading R k) = 0 := rfl
        rw [map_zero, h0, map_zero])

/-- `R[X]` graded by `Polynomial.degTwoGrading R` satisfies `Bialgebra.IsGradedComul`. -/
instance instIsGradedComulDegTwoGrading (R : Type*) [CommSemiring R] :
    IsGradedComul R (degTwoGrading R) where
  comul_mem_antidiagonal := by
    intro k x hx
    by_cases hk : Even k
    · rw [degTwoGrading_even hk] at hx
      rcases hx with ⟨r, rfl⟩
      have hkm : 2 * (k / 2) = k := Nat.two_mul_div_two_of_even hk
      rw [← smul_X_eq_monomial, map_smul, comul_X_pow]
      refine Submodule.smul_mem _ r (sum_mem fun ij hij ↦ nsmul_mem ?_ _)
      rw [Finset.mem_antidiagonal] at hij
      refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
        LinearMap.range (_root_.TensorProduct.map (degTwoGrading R kl.1).subtype
          (degTwoGrading R kl.2).subtype)) (fun _ _ ↦ zero_le)
        (Finset.mem_antidiagonal.mpr
          (show (2 * ij.1, 2 * ij.2).1 + (2 * ij.1, 2 * ij.2).2 = k by omega))) ?_
      exact ⟨⟨X ^ ij.1, by
          rw [degTwoGrading_two_mul]; exact X_pow_mem_monomialSubmodule R ij.1⟩ ⊗ₜ[R]
        ⟨X ^ ij.2, by rw [degTwoGrading_two_mul]; exact X_pow_mem_monomialSubmodule R ij.2⟩, rfl⟩
    · have hx0 : x = 0 := by rwa [degTwoGrading_odd hk, Submodule.mem_bot] at hx
      subst hx0; simp

/-- Over any commutative ring `R`, `R[X]` graded by `Polynomial.degTwoGrading R` is a connected
`ℕ`-graded `R`-bialgebra. -/
instance instIsConnectedGradedDegTwoGrading (R : Type*) [CommRing R] :
    IsConnectedGraded R (degTwoGrading R) where
  grade_zero_le_range := by
    intro x hx
    rw [degTwoGrading_even (by decide : Even (0 : ℕ)), Nat.zero_div] at hx
    rcases hx with ⟨r, rfl⟩
    exact ⟨r, by simp [algebraMap_eq]⟩
  counit_eq_zero_of_mem_pos := by
    intro n hn x hx
    by_cases he : Even n
    · rw [degTwoGrading_even he] at hx
      rcases hx with ⟨r, rfl⟩
      have hndiv : n / 2 ≠ 0 := by have h := Nat.two_mul_div_two_of_even he; omega
      simp [hndiv]
    · rw [degTwoGrading_odd he, Submodule.mem_bot] at hx
      subst hx; simp
  comul_mem_antidiagonal := IsGradedComul.comul_mem_antidiagonal

/-- On degree `2` of `Polynomial.degTwoGrading ℝ`, `Bialgebra.gradedHopfSquare` equals
`2 • LinearMap.id`. -/
theorem gradedHopfSquare_degTwoGrading_two :
    gradedHopfSquare ℝ (degTwoGrading ℝ) 2 = (2 : ℝ) • LinearMap.id := by
  ext ⟨p, hp⟩
  rw [show (2 : ℕ) = 2 * 1 by rfl, degTwoGrading_two_mul] at hp
  rcases hp with ⟨r, rfl⟩
  have hX : hopfSquare ℝ ℝ[X] (X : ℝ[X]) = (2 : ℝ) • (X : ℝ[X]) := by
    rw [hopfSquare_of_comul_eq comul_X, ← Nat.cast_smul_eq_nsmul ℝ 2]
    norm_num
  simp only [coe_gradedHopfSquare_apply, LinearMap.smul_apply, LinearMap.id_apply,
    SetLike.val_smul]
  rw [← smul_X_eq_monomial, pow_one, map_smul, hX, smul_comm]

/-- On degree `2` of `Polynomial.degTwoGrading ℝ`, the normalized Hopf square
`((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2)` equals `(1 / 2 : ℝ) • LinearMap.id`.
-/
theorem normalizedGradedHopfSquare_degTwoGrading_two :
    ((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2) =
      (1 / 2 : ℝ) • LinearMap.id := by
  rw [gradedHopfSquare_degTwoGrading_two, smul_smul]; norm_num

/-- In any basis `b` of `Polynomial.degTwoGrading ℝ 2` (countable or uncountable),
`((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2)` is not a Markov basis map. -/
theorem not_isMarkovBasisMap_degTwoGrading_two {ι : Type*}
    (b : Module.Basis ι ℝ (degTwoGrading ℝ 2)) :
    ¬ IsMarkovBasisMap ((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2) b := by
  have : Nontrivial (degTwoGrading ℝ 2) :=
    ⟨⟨⟨X, X_mem_degTwoGrading_two ℝ⟩, 0, fun h ↦ X_ne_zero (congrArg Subtype.val h)⟩⟩
  rw [normalizedGradedHopfSquare_degTwoGrading_two]
  exact not_isMarkovBasisMap_smul_id (by norm_num) b

/-- Counterexample to Theorem 3 as stated: there exists no countable basis of
`Polynomial.degTwoGrading ℝ 2` in which `((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ)
2)` is a Markov basis map. -/
theorem not_exists_countable_basis_isMarkovBasisMap_degTwoGrading_two :
    ¬ ∃ (ι : Type) (_ : Countable ι) (b : Module.Basis ι ℝ (degTwoGrading ℝ 2)),
      IsMarkovBasisMap ((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2) b := by
  rintro ⟨ι, _, b, hb⟩
  exact not_isMarkovBasisMap_degTwoGrading_two b hb

/-- Full counterexample witness on `ℝ[X]` with `Polynomial.degTwoGrading ℝ`: it carries a
cocommutative `ℝ`-Hopf algebra structure (`Bialgebra.hopfAlgebraOfTakeuchiConilpotent`), a
connected `ℕ`-grading (`GradedAlgebra`, `IsConnectedGraded`, `IsGradedComul`), yet no countable
basis of degree `2` makes `((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2)` a Markov
basis map. -/
theorem diaconis_pang_ram_ungraded_counterexample :
    (∃ _ : HopfAlgebra ℝ ℝ[X],
      Coalgebra.IsCocomm ℝ ℝ[X] ∧
      IsConnectedGraded ℝ (degTwoGrading ℝ) ∧
      IsGradedComul ℝ (degTwoGrading ℝ)) ∧
    ¬ ∃ (ι : Type) (_ : Countable ι) (b : Module.Basis ι ℝ (degTwoGrading ℝ 2)),
      IsMarkovBasisMap ((1 / (2 : ℝ) ^ 2) • gradedHopfSquare ℝ (degTwoGrading ℝ) 2) b :=
  ⟨⟨hopfAlgebraOfTakeuchiConilpotent ℝ ℝ[X], inferInstance, inferInstance, inferInstance⟩,
    not_exists_countable_basis_isMarkovBasisMap_degTwoGrading_two⟩

end DegTwoGrading

end Polynomial

/-! ### 5. Repaired degree-1 polynomial Hopf algebra on `MvPolynomial σ ℝ` -/

namespace MvPolynomial

open _root_.MvPolynomial
open _root_.Papers.arxiv_2510_05298.Bialgebra _root_.Bialgebra _root_.Coalgebra

section PrimitiveBialgebra

variable (σ R : Type*) [CommSemiring R]

/-- Primitive cocommutative `R`-bialgebra structure on `MvPolynomial σ R`, where each
indeterminate `X s` satisfies `Δ(X s) = X s ⊗ 1 + 1 ⊗ X s` and `ε(X s) = 0`. -/
@[expose, instance_reducible]
noncomputable def primitiveBialgebra : Bialgebra R (MvPolynomial σ R) :=
  Bialgebra.ofAlgHom
    (aeval fun s ↦ X s ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X s)
    (aeval 0)
    (MvPolynomial.algHom_ext fun s ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.one_def,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add]
      abel)
    (MvPolynomial.algHom_ext fun s ↦ by simp)
    (MvPolynomial.algHom_ext fun s ↦ by simp)

/-- Underlying `R`-coalgebra structure of `MvPolynomial.primitiveBialgebra`. -/
@[expose, instance_reducible]
noncomputable def primitiveCoalgebra : Coalgebra R (MvPolynomial σ R) :=
  (primitiveBialgebra σ R).toCoalgebra

attribute [local instance 2000] primitiveBialgebra primitiveCoalgebra

variable {σ R}

/-- Comultiplication of the primitive indeterminate `X s : MvPolynomial σ R`. -/
@[simp, grind =]
theorem primitive_comul_X (s : σ) :
    comul (R := R) (X s : MvPolynomial σ R) = X s ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X s :=
  aeval_X _ s

/-- Counit of the primitive indeterminate `X s : MvPolynomial σ R`. -/
@[simp, grind =]
theorem primitive_counit_X (s : σ) :
    counit (R := R) (X s : MvPolynomial σ R) = 0 :=
  aeval_X _ s

/-- Every indeterminate `X s : MvPolynomial σ R` is primitive under `primitiveBialgebra`. -/
theorem primitive_isPrimitiveElem_X (s : σ) :
    Bialgebra.IsPrimitiveElem R (X s : MvPolynomial σ R) where
  counit_eq_zero := primitive_counit_X s
  comul_eq_tmul_add_tmul := (primitive_comul_X s).trans (add_comm _ _)

/-- Counit of a constant `C r` under `MvPolynomial.primitiveBialgebra`. -/
@[simp]
theorem primitive_counit_C (r : R) :
    counit (R := R) (C r : MvPolynomial σ R) = r := by
  rw [← algebraMap_eq, Bialgebra.counit_algebraMap]

private lemma primitive_counit_monomial_zero (r : R) :
    counit (R := R) (monomial 0 r : MvPolynomial σ R) = r := by
  rw [← C_apply, primitive_counit_C]

/-- Counit of a nonconstant monomial `monomial d r` (`d ≠ 0`) under
`MvPolynomial.primitiveBialgebra` is `0`. -/
theorem primitive_counit_monomial_of_ne_zero {d : σ →₀ ℕ} (hd : d ≠ 0) (r : R) :
    counit (R := R) (monomial d r) = 0 := by
  classical
  have hmon : (monomial d r : MvPolynomial σ R) =
      algebraMap R (MvPolynomial σ R) r * ∏ s ∈ d.support, X s ^ d s := by
    rw [algebraMap_eq, prod_X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hmon, Bialgebra.counit_mul, Bialgebra.counit_algebraMap, ← Bialgebra.counitAlgHom_apply,
    map_prod]
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
  have hzero : (Bialgebra.counitAlgHom R (MvPolynomial σ R)) (X s ^ d s) = 0 := by
    rw [map_pow, Bialgebra.counitAlgHom_apply, primitive_counit_X,
      zero_pow (Finsupp.mem_support_iff.mp hs)]
  rw [Finset.prod_eq_zero hs hzero, mul_zero]

/-- `MvPolynomial σ R` is cocommutative under `MvPolynomial.primitiveBialgebra`. -/
theorem primitiveIsCocomm : IsCocomm R (MvPolynomial σ R) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (MvPolynomial σ R) (MvPolynomial σ R)).toAlgHom.comp
          (Bialgebra.comulAlgHom R (MvPolynomial σ R)) =
        Bialgebra.comulAlgHom R (MvPolynomial σ R) := MvPolynomial.algHom_ext fun s ↦ by
      change (Algebra.TensorProduct.comm R (MvPolynomial σ R) (MvPolynomial σ R))
          (comul (R := R) (X s)) = comul (R := R) (X s)
      rw [primitive_comul_X, map_add, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.comm_tmul, add_comm]
    exact congrArg AlgHom.toLinearMap h

end PrimitiveBialgebra

section PrimitiveHopfAlgebra

variable (σ R : Type*) [CommRing R]

attribute [local instance 2000] primitiveBialgebra primitiveCoalgebra

/-- Over a commutative ring `R`, `MvPolynomial σ R` equipped with `MvPolynomial.primitiveBialgebra`
is a cocommutative `R`-Hopf algebra with antipode `X s ↦ -X s`. -/
@[expose, instance_reducible]
noncomputable def primitiveHopfAlgebra : HopfAlgebra R (MvPolynomial σ R) :=
  HopfAlgebra.ofAlgHom (aeval fun s ↦ -X s)
    (MvPolynomial.algHom_ext fun s ↦ by simp [Algebra.TensorProduct.lift, primitive_comul_X])
    (MvPolynomial.algHom_ext fun s ↦ by simp [Algebra.TensorProduct.lift, primitive_comul_X])

attribute [local instance 2000] primitiveHopfAlgebra

/-- Antipode on an indeterminate `X s : MvPolynomial σ R` under `primitiveHopfAlgebra`. -/
@[simp, grind =]
theorem primitive_antipode_X (s : σ) :
    HopfAlgebra.antipode R (X s : MvPolynomial σ R) = -X s :=
  aeval_X _ s

end PrimitiveHopfAlgebra

section GradedAndMarkov

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] primitiveBialgebra primitiveCoalgebra

private lemma one_comul_mem_antidiagonal_zero (σ R : Type*) [CommSemiring R] :
    comul (R := R) (1 : MvPolynomial σ R) ∈ ∑ ij ∈ Finset.antidiagonal 0,
      LinearMap.range (_root_.TensorProduct.map
        (homogeneousSubmodule σ R ij.1).subtype (homogeneousSubmodule σ R ij.2).subtype) := by
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
    LinearMap.range (_root_.TensorProduct.map
      (homogeneousSubmodule σ R kl.1).subtype (homogeneousSubmodule σ R kl.2).subtype))
    (fun _ _ ↦ zero_le) (Finset.mem_antidiagonal.mpr (rfl : (0, 0).1 + (0, 0).2 = 0))) ?_
  exact ⟨⟨1, isHomogeneous_one σ R⟩ ⊗ₜ[R] ⟨1, isHomogeneous_one σ R⟩, rfl⟩

private lemma comul_X_pow_mem_antidiagonal {σ R : Type*} [CommSemiring R] (s : σ) (k : ℕ) :
    (X s : MvPolynomial σ R) ^ k ∈ homogeneousSubmodule σ R k ∧
      comul (R := R) ((X s : MvPolynomial σ R) ^ k) ∈ ∑ ij ∈ Finset.antidiagonal k,
        LinearMap.range (_root_.TensorProduct.map
          (homogeneousSubmodule σ R ij.1).subtype (homogeneousSubmodule σ R ij.2).subtype) := by
  induction k with
  | zero =>
    exact ⟨isHomogeneous_one σ R, by rw [pow_zero]; exact one_comul_mem_antidiagonal_zero σ R⟩
  | succ k ih =>
    have hX1 : (X s : MvPolynomial σ R) ∈ homogeneousSubmodule σ R 1 := isHomogeneous_X R s
    have hX_comul : comul (R := R) (X s : MvPolynomial σ R) ∈ ∑ ij ∈ Finset.antidiagonal 1,
        LinearMap.range (_root_.TensorProduct.map
          (homogeneousSubmodule σ R ij.1).subtype (homogeneousSubmodule σ R ij.2).subtype) := by
      rw [primitive_comul_X]
      refine add_mem ?_ ?_
      · refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
          LinearMap.range (_root_.TensorProduct.map
            (homogeneousSubmodule σ R kl.1).subtype (homogeneousSubmodule σ R kl.2).subtype))
          (fun _ _ ↦ zero_le)
          (Finset.mem_antidiagonal.mpr (show (1, 0).1 + (1, 0).2 = 1 by omega))) ?_
        exact ⟨⟨X s, hX1⟩ ⊗ₜ[R] ⟨1, isHomogeneous_one σ R⟩, rfl⟩
      · refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
          LinearMap.range (_root_.TensorProduct.map
            (homogeneousSubmodule σ R kl.1).subtype (homogeneousSubmodule σ R kl.2).subtype))
          (fun _ _ ↦ zero_le)
          (Finset.mem_antidiagonal.mpr (show (0, 1).1 + (0, 1).2 = 1 by omega))) ?_
        exact ⟨⟨1, isHomogeneous_one σ R⟩ ⊗ₜ[R] ⟨X s, hX1⟩, rfl⟩
    rw [pow_succ', Nat.add_comm k 1]
    exact ⟨SetLike.mul_mem_graded hX1 ih.1,
      comul_mul_mem_antidiagonal (homogeneousSubmodule σ R) hX_comul ih.2⟩

private lemma comul_prod_X_pow_mem_antidiagonal {σ R : Type*} [CommSemiring R]
    (d : σ →₀ ℕ) (t : Finset σ) :
    (∏ s ∈ t, (X s : MvPolynomial σ R) ^ d s) ∈ homogeneousSubmodule σ R (∑ s ∈ t, d s) ∧
      comul (R := R) (∏ s ∈ t, (X s : MvPolynomial σ R) ^ d s) ∈
        ∑ ij ∈ Finset.antidiagonal (∑ s ∈ t, d s),
          LinearMap.range (_root_.TensorProduct.map
            (homogeneousSubmodule σ R ij.1).subtype
            (homogeneousSubmodule σ R ij.2).subtype) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact ⟨isHomogeneous_one σ R, one_comul_mem_antidiagonal_zero σ R⟩
  | insert s t hst ih =>
    rw [Finset.prod_insert hst, Finset.sum_insert hst]
    have hs := comul_X_pow_mem_antidiagonal (R := R) s (d s)
    exact ⟨SetLike.mul_mem_graded hs.1 ih.1,
      comul_mul_mem_antidiagonal (homogeneousSubmodule σ R) hs.2 ih.2⟩

/-- `MvPolynomial σ R` with `MvPolynomial.primitiveBialgebra` and degree grading
`MvPolynomial.homogeneousSubmodule σ R` satisfies `Bialgebra.IsGradedComul`. -/
theorem primitiveIsGradedComul (σ R : Type*) [CommSemiring R] :
    IsGradedComul R (homogeneousSubmodule σ R) where
  comul_mem_antidiagonal := by
    classical
    intro n p hp
    rw [p.as_sum, map_sum]
    refine sum_mem fun d hd ↦ ?_
    have hdeg : d.degree = n := by
      have hm := hp (mem_support_iff.mp hd); rwa [Finsupp.degree_eq_weight_one]
    have hmon : (monomial d (p.coeff d) : MvPolynomial σ R) =
        p.coeff d • ∏ s ∈ d.support, X s ^ d s := by
      rw [prod_X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
    refine Submodule.smul_mem _ (p.coeff d) ?_
    have hprod := (comul_prod_X_pow_mem_antidiagonal (R := R) d d.support).2
    rwa [← Finsupp.degree_apply, hdeg] at hprod

attribute [local instance 2000] primitiveIsGradedComul

/-- Over a commutative ring `R`, `MvPolynomial σ R` with `MvPolynomial.primitiveBialgebra` and
degree grading `MvPolynomial.homogeneousSubmodule σ R` is a connected `ℕ`-graded `R`-bialgebra.
-/
theorem primitiveIsConnectedGraded (σ R : Type*) [CommRing R] :
    IsConnectedGraded R (homogeneousSubmodule σ R) where
  grade_zero_le_range := by
    intro p hp
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hp
    exact ⟨p.coeff 0, by rw [Algebra.linearMap_apply, algebraMap_eq, ← hp]⟩
  counit_eq_zero_of_mem_pos := by
    intro n hn p hp
    rw [p.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdeg : d.degree = n := by
      have hm := hp (mem_support_iff.mp hd); rwa [Finsupp.degree_eq_weight_one]
    have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
    exact primitive_counit_monomial_of_ne_zero hd0 _
  comul_mem_antidiagonal := IsGradedComul.comul_mem_antidiagonal

/-- Degree-`n` homogeneous monomial basis of `MvPolynomial.homogeneousSubmodule σ R n`, indexed by
exponent vectors `{d : σ →₀ ℕ // d.degree = n}`. -/
noncomputable def homogeneousMonomialBasis (σ R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Basis {d : σ →₀ ℕ // d.degree = n} R (homogeneousSubmodule σ R n) :=
  (basisRestrictSupport R {d : σ →₀ ℕ | d.degree = n}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ R n).symm)

/-- Underlying polynomial coercion of `MvPolynomial.homogeneousMonomialBasis σ R n d` is
`MvPolynomial.monomial d.1 1`. -/
@[simp, grind =]
theorem coe_homogeneousMonomialBasis (σ R : Type*) [CommSemiring R] (n : ℕ)
    (d : {d : σ →₀ ℕ // d.degree = n}) :
    (homogeneousMonomialBasis σ R n d : MvPolynomial σ R) = monomial d.1 1 := by
  classical
  let s : Set (σ →₀ ℕ) := {d : σ →₀ ℕ | d.degree = n}
  have hm : (monomial d.1 (1 : R) : MvPolynomial σ R) ∈ restrictSupport R s := by
    rw [monomial_mem_restrictSupport]; exact Or.inl d.2
  have hrepr : (basisRestrictSupport R s).repr ⟨monomial d.1 1, hm⟩ = Finsupp.single d 1 := by
    ext e
    change (Finsupp.restrictSupportEquiv s R ⟨(monomial d.1 (1 : R)).coeff, hm⟩) e =
      Finsupp.single d (1 : R) e
    simp [Finsupp.restrictSupportEquiv_apply, Finsupp.single_apply, Subtype.ext_iff]
  have hsub : basisRestrictSupport R s d = ⟨monomial d.1 1, hm⟩ :=
    (basisRestrictSupport R s).repr.injective (by simp [hrepr])
  have hval : ((basisRestrictSupport R s d : restrictSupport R s) : MvPolynomial σ R) =
      monomial d.1 1 := congrArg Subtype.val hsub
  change ((basisRestrictSupport R s d : restrictSupport R s) : MvPolynomial σ R) = monomial d.1 1
  exact hval

/-- On a primitive variable `X s : MvPolynomial σ R`, the Hopf square equals `2 • X s`. -/
@[simp]
theorem hopfSquare_X {σ R : Type*} [CommSemiring R] (s : σ) :
    hopfSquare R (MvPolynomial σ R) (X s) = (2 : ℕ) • (X s : MvPolynomial σ R) :=
  hopfSquare_of_comul_eq (primitive_comul_X s)

/-- On a monomial `monomial d r` in `MvPolynomial σ R`, the Hopf square scales by `2 ^ d.degree`.
-/
theorem hopfSquare_monomial {σ R : Type*} [CommSemiring R] (d : σ →₀ ℕ) (r : R) :
    hopfSquare R (MvPolynomial σ R) (monomial d r) =
      (2 ^ d.degree : ℕ) • (monomial d r : MvPolynomial σ R) := by
  have hmon : (monomial d r : MvPolynomial σ R) = r • ∏ s ∈ d.support, X s ^ d s := by
    rw [prod_X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, hopfSquare_prod]
  have hprod_smul : ∀ (t : Finset σ) (c : σ → ℕ) (g : σ → MvPolynomial σ R),
      (∏ s ∈ t, c s • g s) = (∏ s ∈ t, c s) • ∏ s ∈ t, g s := by
    classical
    intro t c g
    induction t using Finset.induction_on with
    | empty => simp
    | insert s t hst ih =>
      rw [Finset.prod_insert hst, Finset.prod_insert hst, Finset.prod_insert hst, ih,
        smul_mul_smul_comm]
  have hprod : (∏ s ∈ d.support, hopfSquare R (MvPolynomial σ R) (X s ^ d s)) =
      (2 ^ d.degree : ℕ) • ∏ s ∈ d.support, (X s : MvPolynomial σ R) ^ d s := by
    calc (∏ s ∈ d.support, hopfSquare R (MvPolynomial σ R) (X s ^ d s))
        = ∏ s ∈ d.support, (2 ^ d s : ℕ) • (X s : MvPolynomial σ R) ^ d s := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [hopfSquare_pow, hopfSquare_X, ← Nat.cast_smul_eq_nsmul R 2, smul_pow,
            ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      _ = (∏ s ∈ d.support, 2 ^ d s) • ∏ s ∈ d.support, (X s : MvPolynomial σ R) ^ d s :=
          hprod_smul _ _ _
      _ = (2 ^ d.degree : ℕ) • ∏ s ∈ d.support, (X s : MvPolynomial σ R) ^ d s := by
          rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  rw [hprod, smul_comm]

/-- On `MvPolynomial.homogeneousSubmodule σ R n`, `Bialgebra.gradedHopfSquare` equals
`(2 ^ n : ℕ) • LinearMap.id`. -/
theorem gradedHopfSquare_homogeneousSubmodule_eq (σ R : Type*) [CommSemiring R] (n : ℕ) :
    gradedHopfSquare R (homogeneousSubmodule σ R) n = (2 ^ n : ℕ) • LinearMap.id := by
  apply LinearMap.ext; rintro ⟨p, hp⟩; apply Subtype.ext
  simp only [coe_gradedHopfSquare_apply, LinearMap.smul_apply, LinearMap.id_apply]
  conv_lhs => rw [p.as_sum, map_sum]
  calc ∑ d ∈ p.support, hopfSquare R (MvPolynomial σ R) (monomial d (p.coeff d))
      = ∑ d ∈ p.support, (2 ^ n : ℕ) • monomial d (p.coeff d) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdeg : d.degree = n := by
          have hm := hp (mem_support_iff.mp hd); rwa [Finsupp.degree_eq_weight_one]
        rw [hopfSquare_monomial, hdeg]
    _ = (2 ^ n : ℕ) • p := by rw [← Finset.smul_sum, ← p.as_sum]

/-- Over `ℝ`, normalizing `Bialgebra.gradedHopfSquare` on `MvPolynomial.homogeneousSubmodule σ ℝ n`
by `1 / 2 ^ n` gives `LinearMap.id`. -/
theorem normalizedGradedHopfSquare_homogeneousSubmodule_eq (σ : Type*) (n : ℕ) :
    ((1 / (2 : ℝ) ^ n) • gradedHopfSquare ℝ (homogeneousSubmodule σ ℝ) n) = LinearMap.id := by
  rw [gradedHopfSquare_homogeneousSubmodule_eq, ← Nat.cast_smul_eq_nsmul ℝ (2 ^ n), smul_smul]
  push_cast
  rw [one_div_mul_cancel (pow_ne_zero n two_ne_zero), one_smul]

/-- **Repaired Diaconis–Pang–Ram theorem (degree-`1` polynomial Hopf algebra)**: on
`MvPolynomial σ ℝ` with its primitive bialgebra structure (`MvPolynomial.primitiveBialgebra`) and
degree-`1` homogeneous grading, `((1 / (2 : ℝ) ^ n) • gradedHopfSquare)` is a Markov basis map on
the homogeneous monomial basis `MvPolynomial.homogeneousMonomialBasis σ ℝ n`. -/
theorem isMarkovBasisMap_gradedHopfSquare_homogeneousMonomialBasis (σ : Type*) (n : ℕ) :
    IsMarkovBasisMap
      ((1 / (2 : ℝ) ^ n) • gradedHopfSquare ℝ (homogeneousSubmodule σ ℝ) n)
      (homogeneousMonomialBasis σ ℝ n) := by
  rw [normalizedGradedHopfSquare_homogeneousSubmodule_eq]
  exact isMarkovBasisMap_id _

/-- When `σ` is countable, the homogeneous monomial transition matrix of `MvPolynomial σ ℝ` in
degree `n` defines a genuine Markov kernel (`ProbabilityTheory.IsMarkovKernel`). -/
theorem isMarkovKernel_gradedHopfSquare_homogeneousMonomialBasis
    (σ : Type*) [Countable σ] (n : ℕ)
    [MeasurableSpace {d : σ →₀ ℕ // d.degree = n}]
    [MeasurableSingletonClass {d : σ →₀ ℕ // d.degree = n}] :
    ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.Kernel.transitionKernelOfMatrix fun i j ↦
        ((homogeneousMonomialBasis σ ℝ n).repr
          (((1 / (2 : ℝ) ^ n) • gradedHopfSquare ℝ (homogeneousSubmodule σ ℝ) n)
            (homogeneousMonomialBasis σ ℝ n i))) j) :=
  (isMarkovBasisMap_gradedHopfSquare_homogeneousMonomialBasis σ n).isMarkovKernel

end GradedAndMarkov

end MvPolynomial

/-! ### 6. Repaired degree-1 free associative Hopf algebra (riffle-shuffle Markov chain) -/

namespace TensorAlgebra
open _root_.TensorAlgebra
open _root_.Papers.arxiv_2510_05298.Bialgebra _root_.Bialgebra _root_.Coalgebra
section RiffleShuffleWords

/-- Keep the subword of `v : Fin n → α` at positions `k` where `p k = true`, preserving order. -/
@[expose] def subList {α : Type*} : ∀ {n : ℕ}, (Fin n → Bool) → (Fin n → α) → List α
  | 0, _, _ => []
  | _ + 1, p, v =>
    if p 0 then v 0 :: subList (p ∘ Fin.succ) (v ∘ Fin.succ)
    else subList (p ∘ Fin.succ) (v ∘ Fin.succ)

/-- `TensorAlgebra.subList` on length `0` is empty. -/
@[simp]
theorem subList_zero {α : Type*} (p : Fin 0 → Bool) (v : Fin 0 → α) : subList p v = [] := rfl

/-- Mapping a function over a tuple commutes with taking a `TensorAlgebra.subList`. -/
theorem subList_map {α β : Type*} (f : α → β) :
    ∀ {n : ℕ} (p : Fin n → Bool) (v : Fin n → α),
      subList p (f ∘ v) = (subList p v).map f
  | 0, _, _ => rfl
  | _ + 1, p, v => by
    have ih : subList (p ∘ Fin.succ) (f ∘ (v ∘ Fin.succ)) =
        (subList (p ∘ Fin.succ) (v ∘ Fin.succ)).map f := subList_map f _ _
    by_cases hp : p 0
    · simp only [subList, hp, ↓reduceIte, Function.comp_apply, List.map_cons]
      exact congrArg (f (v 0) :: ·) ih
    · simp only [subList, hp, Bool.false_eq_true, ↓reduceIte]; exact ih

/-- Inverse riffle-shuffle word of `w : Fin n → α` with respect to boolean cut `p : Fin n → Bool`:
places the `p`-selected letters before the `(!p)`-selected letters, preserving relative order in
each pile. -/
def riffleList {α : Type*} {n : ℕ} (p : Fin n → Bool) (w : Fin n → α) : List α :=
  subList p w ++ subList (fun i ↦ !p i) w

private lemma subList_length_add_not {α : Type*} :
    ∀ {n : ℕ} (p : Fin n → Bool) (w : Fin n → α),
      (subList p w).length + (subList (fun i ↦ !p i) w).length = n
  | 0, _, _ => rfl
  | n + 1, p, w => by
    have ih : (subList (p ∘ Fin.succ) (w ∘ Fin.succ)).length +
        (subList ((fun i ↦ !p i) ∘ Fin.succ) (w ∘ Fin.succ)).length = n :=
      subList_length_add_not (p ∘ Fin.succ) (w ∘ Fin.succ)
    cases hp : p 0
    · simp only [subList, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
      omega
    · simp only [subList, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
      omega

/-- Every riffle-shuffled list `TensorAlgebra.riffleList p w` has length `n`. -/
theorem riffleList_length {α : Type*} {n : ℕ} (p : Fin n → Bool) (w : Fin n → α) :
    (riffleList p w).length = n := by
  rw [riffleList, List.length_append, subList_length_add_not]

/-- The `Fin n → α` tuple obtained by reindexing `TensorAlgebra.riffleList p w`. -/
def riffleWord {α : Type*} {n : ℕ} (p : Fin n → Bool) (w : Fin n → α) : Fin n → α :=
  fun i ↦ (riffleList p w)[Fin.cast (riffleList_length p w).symm i]

private def finBoolEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun bq := Fin.cons (α := fun _ ↦ Bool) bq.1 bq.2
  invFun p := (p 0, p ∘ Fin.succ)
  left_inv bq := by
    rcases bq with ⟨b, q⟩
    ext1
    · exact Fin.cons_zero (α := fun _ ↦ Bool) b q
    · exact funext fun i ↦ Fin.cons_succ (α := fun _ ↦ Bool) b q i
  right_inv p := funext fun i ↦ by
    cases i using Fin.cases with
    | zero => exact Fin.cons_zero (α := fun _ ↦ Bool) _ _
    | succ j => exact Fin.cons_succ (α := fun _ ↦ Bool) _ _ j

end RiffleShuffleWords

section GradedComulAndBasis

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Every pure tensor word `TensorAlgebra.tprod R M n x` lies in `LinearMap.range (ι R) ^ n`. -/
theorem tprod_mem_pow_range :
    ∀ (n : ℕ) (x : Fin n → M),
      tprod R M n x ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ n
  | 0, x => by
    rw [tprod_apply, List.ofFn_zero, List.prod_nil, pow_zero, Submodule.mem_one]
    exact ⟨1, map_one _⟩
  | n + 1, x => by
    rw [tprod_apply, List.ofFn_succ, List.prod_cons, pow_succ']
    refine Submodule.mul_mem_mul (LinearMap.mem_range_self (ι R) (x 0)) ?_
    simpa only [tprod_apply] using tprod_mem_pow_range n (fun i ↦ x i.succ)

/-- Comultiplication of a pure tensor word `tprod R M n v` in `TensorAlgebra R M` splits over all
boolean subword partitions `p : Fin n → Bool`. -/
theorem comul_tprod :
    ∀ (n : ℕ) (v : Fin n → M),
      comul (R := R) (tprod R M n v) =
        ∑ p : Fin n → Bool,
          ((subList p v).map (ι R)).prod ⊗ₜ[R] ((subList (fun i ↦ !p i) v).map (ι R)).prod
  | 0, v => by
    rw [tprod_apply, List.ofFn_zero, List.prod_nil, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    simp [subList]
  | n + 1, v => by
    have hprod : tprod R M (n + 1) v = ι R (v 0) * tprod R M n (v ∘ Fin.succ) := by
      simp [tprod_apply, List.ofFn_succ]
    rw [hprod, Bialgebra.comul_mul, comul_ι, comul_tprod n (v ∘ Fin.succ), Finset.mul_sum]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have hsplit : (∑ p : Fin (n + 1) → Bool,
        ((subList p v).map (ι R)).prod ⊗ₜ[R] ((subList (fun i ↦ !p i) v).map (ι R)).prod) =
        (∑ q : Fin n → Bool,
          ((subList (Fin.cons (α := fun _ ↦ Bool) true q) v).map (ι R)).prod ⊗ₜ[R]
            ((subList (fun i ↦ !(Fin.cons (α := fun _ ↦ Bool) true q i)) v).map (ι R)).prod) +
        (∑ q : Fin n → Bool,
          ((subList (Fin.cons (α := fun _ ↦ Bool) false q) v).map (ι R)).prod ⊗ₜ[R]
            ((subList (fun i ↦ !(Fin.cons (α := fun _ ↦ Bool) false q i)) v).map (ι R)).prod) := by
      rw [← Fintype.sum_equiv (finBoolEquiv n)
        (fun bq ↦ ((subList (Fin.cons (α := fun _ ↦ Bool) bq.1 bq.2) v).map (ι R)).prod ⊗ₜ[R]
          ((subList (fun i ↦ !(Fin.cons (α := fun _ ↦ Bool) bq.1 bq.2 i)) v).map (ι R)).prod)
        (fun p ↦ ((subList p v).map (ι R)).prod ⊗ₜ[R]
          ((subList (fun i ↦ !p i) v).map (ι R)).prod)
        (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hs1 : subList (Fin.cons (α := fun _ ↦ Bool) true q) v =
          v 0 :: subList q (v ∘ Fin.succ) := by
        simp [subList, Function.comp_def]
      have hs2 : subList (fun i ↦ !(Fin.cons (α := fun _ ↦ Bool) true q i)) v =
          subList (fun i ↦ !q i) (v ∘ Fin.succ) := by
        simp [subList, Function.comp_def]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hs1, hs2, List.map_cons,
        List.prod_cons]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hs1 : subList (Fin.cons (α := fun _ ↦ Bool) false q) v = subList q (v ∘ Fin.succ) := by
        simp [subList, Function.comp_def]
      have hs2 : subList (fun i ↦ !(Fin.cons (α := fun _ ↦ Bool) false q i)) v =
          v 0 :: subList (fun i ↦ !q i) (v ∘ Fin.succ) := by
        simp [subList, Function.comp_def]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hs1, hs2, List.map_cons,
        List.prod_cons]

/-- The Hopf square of a pure tensor word `tprod R M n v` in `TensorAlgebra R M` is the sum over
all `2^n` riffle cuts `p : Fin n → Bool` of `tprod R M n (riffleWord p v)`. -/
theorem hopfSquare_tprod (n : ℕ) (v : Fin n → M) :
    hopfSquare R (TensorAlgebra R M) (tprod R M n v) =
      ∑ p : Fin n → Bool, tprod R M n (riffleWord p v) := by
  rw [hopfSquare_apply, comul_tprod, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LinearMap.mul'_apply, ← List.prod_append, ← List.map_append]
  change ((riffleList p v).map (ι R)).prod = tprod R M n (riffleWord p v)
  rw [tprod_apply]
  have hof : List.ofFn (fun i : Fin n ↦ ι R (riffleWord p v i)) = (riffleList p v).map (ι R) := by
    rw [← List.ofFn_getElem_eq_map (riffleList p v) (ι R)]
    exact (List.ofFn_congr (riffleList_length p v)
      (fun i : Fin (riffleList p v).length ↦ ι R (riffleList p v)[i])).symm
  rw [hof]

/-- `TensorAlgebra R M` equipped with its canonical grading `fun n ↦ LinearMap.range (ι R) ^ n`
satisfies `Bialgebra.IsGradedComul`. -/
instance instIsGradedComul :
    IsGradedComul R (fun n : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ n) where
  comul_mem_antidiagonal := by
    intro n x hx
    let ℬ : ℕ → Submodule R (TensorAlgebra R M) := fun k ↦
      LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ k
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def]
      refine Submodule.smul_mem _ r ?_
      refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
        LinearMap.range (_root_.TensorProduct.map (ℬ kl.1).subtype (ℬ kl.2).subtype))
        (fun _ _ ↦ zero_le) (Finset.mem_antidiagonal.mpr (rfl : (0, 0).1 + (0, 0).2 = 0))) ?_
      exact ⟨⟨1, SetLike.one_mem_graded ℬ⟩ ⊗ₜ[R] ⟨1, SetLike.one_mem_graded ℬ⟩, rfl⟩
    | add u v k _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
    | mem_mul m hm k y _ ihy =>
      obtain ⟨v, rfl⟩ := hm
      have hv1 : ι R v ∈ ℬ 1 := by simpa only [ℬ, pow_one] using LinearMap.mem_range_self (ι R) v
      have hv_comul : comul (R := R) (ι R v) ∈ ∑ ij ∈ Finset.antidiagonal 1,
          LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) := by
        rw [comul_ι]
        refine add_mem ?_ ?_
        · refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
            LinearMap.range (_root_.TensorProduct.map (ℬ kl.1).subtype (ℬ kl.2).subtype))
            (fun _ _ ↦ zero_le)
            (Finset.mem_antidiagonal.mpr (show (1, 0).1 + (1, 0).2 = 1 by omega))) ?_
          exact ⟨⟨ι R v, hv1⟩ ⊗ₜ[R] ⟨1, SetLike.one_mem_graded ℬ⟩, rfl⟩
        · refine IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
            LinearMap.range (_root_.TensorProduct.map (ℬ kl.1).subtype (ℬ kl.2).subtype))
            (fun _ _ ↦ zero_le)
            (Finset.mem_antidiagonal.mpr (show (0, 1).1 + (0, 1).2 = 1 by omega))) ?_
          exact ⟨⟨1, SetLike.one_mem_graded ℬ⟩ ⊗ₜ[R] ⟨ι R v, hv1⟩, rfl⟩
      rw [Nat.succ_eq_add_one, Nat.add_comm k 1]
      exact comul_mul_mem_antidiagonal ℬ hv_comul ihy

private lemma exists_toTensorAlgebra_eq (n : ℕ) {x : TensorAlgebra R M}
    (hx : x ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ n) :
    ∃ z : TensorPower R n M, TensorPower.toTensorAlgebra z = x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨r • PiTensorProduct.tprod R Fin.elim0, ?_⟩
    rw [map_smul, TensorPower.toTensorAlgebra_tprod, tprod_apply, List.ofFn_zero, List.prod_nil,
      Algebra.algebraMap_eq_smul_one]
  | add _ _ _ _ _ ihu ihv =>
    obtain ⟨zu, rfl⟩ := ihu; obtain ⟨zv, rfl⟩ := ihv; exact ⟨zu + zv, map_add _ _ _⟩
  | mem_mul m hm k y _ ihy =>
    obtain ⟨v, rfl⟩ := hm; obtain ⟨zy, rfl⟩ := ihy
    let z₁ : TensorPower R 1 M := PiTensorProduct.tprod R fun _ : Fin 1 ↦ v
    let zprod : TensorPower R (1 + k) M :=
      @GradedMonoid.GMul.mul ℕ (fun d ↦ TensorPower R d M) _ _ 1 k z₁ zy
    refine ⟨TensorPower.cast R M (Nat.add_comm 1 k) zprod, ?_⟩
    have hcast : ∀ {a b : ℕ} (h : a = b) (w : TensorPower R a M),
        TensorPower.toTensorAlgebra (TensorPower.cast R M h w) =
          TensorPower.toTensorAlgebra w := by
      rintro a b rfl w
      rw [TensorPower.cast_refl, LinearEquiv.refl_apply]
    rw [hcast, TensorPower.toTensorAlgebra_gMul, TensorPower.toTensorAlgebra_tprod]
    simp [tprod_apply]

/-- Every element of `TensorPower R n M` maps into `LinearMap.range (ι R) ^ n` under
`TensorPower.toTensorAlgebra`. -/
theorem toTensorAlgebra_mem_pow_range (n : ℕ) (z : TensorPower R n M) :
    TensorPower.toTensorAlgebra z ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ n := by
  induction z using PiTensorProduct.induction_on with
  | add _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul_tprod r x =>
    rw [map_smul, TensorPower.toTensorAlgebra_tprod]
    exact Submodule.smul_mem _ r (tprod_mem_pow_range n x)

end GradedComulAndBasis

section EquivAndConnected

/-- Canonical `R`-linear equivalence between the `n`-th tensor power `TensorPower R n M` and the
degree-`n` homogeneous component `LinearMap.range (ι R) ^ n` of `TensorAlgebra R M`. -/
noncomputable def tensorPowerEquivGrade (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R M] (n : ℕ) :
    TensorPower R n M ≃ₗ[R] ↥(LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ n) :=
  LinearEquiv.ofLinearMap
    (TensorPower.toTensorAlgebra.codRestrict _ (toTensorAlgebra_mem_pow_range n))
    (tensorPowerProjection n ∘ₗ
      (LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ n).subtype)
    (LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      obtain ⟨z, rfl⟩ := exists_toTensorAlgebra_eq n hx
      have hproj : tensorPowerProjection (R := R) n (TensorPower.toTensorAlgebra z) = z := by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
          LinearMap.congr_fun (tensorPowerProjection_comp_toTensorAlgebra (R := R) (M := M) n) z
      simp [hproj])
    (LinearMap.ext fun z ↦ by
      change tensorPowerProjection (R := R) n (TensorPower.toTensorAlgebra z) = z
      rw [← LinearMap.comp_apply, tensorPowerProjection_comp_toTensorAlgebra, LinearMap.id_apply])

/-- Coercing `TensorAlgebra.tensorPowerEquivGrade R M n (PiTensorProduct.tprod R x)` into
`TensorAlgebra R M` yields `TensorAlgebra.tprod R M n x`. -/
@[simp, grind =]
theorem coe_tensorPowerEquivGrade_tprod {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (n : ℕ) (x : Fin n → M) :
    (tensorPowerEquivGrade R M n (PiTensorProduct.tprod R x) : TensorAlgebra R M) =
      tprod R M n x := by
  simp [tensorPowerEquivGrade]

/-- Over a commutative ring `R`, `TensorAlgebra R M` with its canonical grading is a connected
`ℕ`-graded `R`-bialgebra. -/
instance instIsConnectedGraded {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    IsConnectedGraded R
      (fun n : ℕ ↦ LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n) where
  grade_zero_le_range := by
    intro x hx; rw [pow_zero, Submodule.mem_one] at hx; exact hx
  counit_eq_zero_of_mem_pos := by
    intro n hn x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap _ => omega
    | add _ _ _ _ _ ihu ihv => rw [map_add, ihu hn, ihv hn, add_zero]
    | mem_mul m hm _ _ _ _ => obtain ⟨v, rfl⟩ := hm; rw [Bialgebra.counit_mul, counit_ι, zero_mul]
  comul_mem_antidiagonal := IsGradedComul.comul_mem_antidiagonal

end EquivAndConnected

section WordBasisAndMarkov

/-- Degree-`n` word basis on `LinearMap.range (TensorAlgebra.ι R : V →ₗ[R] TensorAlgebra R V) ^ n`
induced by a basis `e : Module.Basis ι R V`, indexed by length-`n` words `Fin n → ι`. -/
noncomputable def wordBasis {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (e : Module.Basis ι R V) (n : ℕ) :
    Module.Basis (Fin n → ι) R
      ↥(LinearMap.range (TensorAlgebra.ι R : V →ₗ[R] TensorAlgebra R V) ^ n) :=
  (_root_.Basis.piTensorProduct fun _ : Fin n ↦ e).map (tensorPowerEquivGrade R V n)

/-- Underlying tensor-algebra element of `TensorAlgebra.wordBasis e n w` is
`TensorAlgebra.tprod R V n (e ∘ w)`. -/
@[simp, grind =]
theorem coe_wordBasis {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (e : Module.Basis ι R V) (n : ℕ) (w : Fin n → ι) :
    (wordBasis e n w : TensorAlgebra R V) = tprod R V n (e ∘ w) := by
  simp [wordBasis, _root_.Basis.piTensorProduct_apply, Function.comp_def]

/-- In `TensorAlgebra R V`, `Bialgebra.gradedHopfSquare` acts on the word basis
`TensorAlgebra.wordBasis e n w` as the sum over all `2^n` riffle cuts `p : Fin n → Bool`. -/
theorem gradedHopfSquare_wordBasis {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (e : Module.Basis ι R V) (n : ℕ) (w : Fin n → ι) :
    gradedHopfSquare R
        (fun k ↦ LinearMap.range (TensorAlgebra.ι R : V →ₗ[R] TensorAlgebra R V) ^ k) n
        (wordBasis e n w) =
      ∑ p : Fin n → Bool, wordBasis e n (riffleWord p w) := by
  apply Subtype.ext
  simp only [coe_gradedHopfSquare_apply, coe_wordBasis, hopfSquare_tprod,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcomp : riffleWord p (e ∘ w) = e ∘ riffleWord p w := by
    ext i
    simp only [riffleWord, riffleList, subList_map e, Function.comp_apply, ← List.map_append]
    exact List.getElem_map e
  exact congrArg (tprod R V n) hcomp

/-- **Repaired Diaconis–Pang–Ram theorem (degree-`1` cocommutative free associative Hopf algebra /
riffle-shuffle Markov chain)**: on `TensorAlgebra ℝ V` with basis `e : Module.Basis ι ℝ V`,
`((1 / (2 : ℝ) ^ n) • gradedHopfSquare)` is a Markov basis map on the degree-`n` word basis
`TensorAlgebra.wordBasis e n`. -/
theorem isMarkovBasisMap_gradedHopfSquare_wordBasis {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis ι ℝ V) (n : ℕ) :
    IsMarkovBasisMap
      ((1 / (2 : ℝ) ^ n) • gradedHopfSquare ℝ
        (fun k ↦ LinearMap.range (TensorAlgebra.ι ℝ : V →ₗ[ℝ] TensorAlgebra ℝ V) ^ k) n)
      (wordBasis e n) := by
  refine isMarkovBasisMap_of_eq_sum (b := wordBasis e n) (α := Fin n → Bool)
    (fun _ ↦ Finset.univ)
    (fun _ _ ↦ 1 / (2 : ℝ) ^ n)
    (fun w p ↦ riffleWord p w)
    (fun _ _ _ ↦ by positivity)
    (fun _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_one_div_cancel (pow_ne_zero n two_ne_zero)])
    (fun w ↦ by rw [LinearMap.smul_apply, gradedHopfSquare_wordBasis, Finset.smul_sum])

/-- Countable-state Markov kernel version of the riffle-shuffle theorem: when `ι` is countable, the
normalized Hopf square on the degree-`n` word basis of `TensorAlgebra ℝ V` induces a genuine
`ProbabilityTheory.IsMarkovKernel`. -/
theorem isMarkovKernel_gradedHopfSquare_wordBasis {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Countable ι] (e : Module.Basis ι ℝ V) (n : ℕ)
    [MeasurableSpace (Fin n → ι)] [MeasurableSingletonClass (Fin n → ι)] :
    ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.Kernel.transitionKernelOfMatrix fun i j ↦
        ((wordBasis e n).repr
          (((1 / (2 : ℝ) ^ n) • gradedHopfSquare ℝ
            (fun k ↦ LinearMap.range (TensorAlgebra.ι ℝ : V →ₗ[ℝ] TensorAlgebra ℝ V) ^ k) n)
            (wordBasis e n i))) j) :=
  IsMarkovBasisMap.isMarkovKernel (ι := Fin n → ι) (isMarkovBasisMap_gradedHopfSquare_wordBasis e n)

end WordBasisAndMarkov

end TensorAlgebra
end Papers.arxiv_2510_05298
