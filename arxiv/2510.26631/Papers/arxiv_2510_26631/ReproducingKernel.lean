module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import Papers.arxiv_2510_26631.Preliminaries
import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Reproducing Kernel Hilbert Spaces and the Moore-Aronszajn Theorem

This module formalizes Subsection 3.2.1 (Reproducing kernel Hilbert space) of *Natural methods of
unsupervised topological alignment* (`arXiv:2510.26631v2`) under standard Lean axioms: the
first-slot-linear complex Hilbert-space inner product, the bounded point-evaluation criterion for
existence of a reproducing kernel, an explicit complete complex Hilbert space of functions without
a reproducing kernel, and the Moore-Aronszajn existence, uniqueness, and norm-convergent kernel
section series representation theorems.

## Main declarations

- `Papers.arxiv_2510_26631.hInner`: first-slot-linear complex Hilbert-space inner product.
- `Papers.arxiv_2510_26631.IsReproducingKernelFor`,
  `Papers.arxiv_2510_26631.HasReproducingKernel`,
  `Papers.arxiv_2510_26631.hasReproducingKernel_iff_forall_exists_bound`,
  `Papers.arxiv_2510_26631.exists_rkhs_coe_eq_iff_forall_exists_bound`,
  `Papers.arxiv_2510_26631.hasReproducingKernel_iff_exists_rkhs`,
  `Papers.arxiv_2510_26631.exists_injective_linearMap_not_hasReproducingKernel`: bounded
  point-evaluation criterion for RKHS and an explicit non-RKHS Hilbert space of functions.
- `Papers.arxiv_2510_26631.MooreAronszajnSpace`,
  `Papers.arxiv_2510_26631.kernelSection`,
  `Papers.arxiv_2510_26631.inner_kernelSection_left`,
  `Papers.arxiv_2510_26631.exists_tendsto_sum_kernelSection`,
  `Papers.arxiv_2510_26631.mooreAronszajn_unique_isometry`,
  `Papers.arxiv_2510_26631.mooreAronszajn_set_ext`,
  `Papers.arxiv_2510_26631.mooreAronszajn_nonDiagonal_witness`: Moore-Aronszajn existence,
  uniqueness, norm-convergent series expansion `f = ∑_{j=1}^∞ α_j K_{x_j}`, and non-diagonal
  complex kernel witness.

## Source correspondence

- Subsection 3.2.1 (Reproducing kernel Hilbert space, lines 934–977 of `Aligh-arXive.tex`):
  - First-slot-linear inner product `(f, g)_{\mathfrak{H}}` (lines 940–946): `hInner`,
    `hInner_eq_inner`, `cInner_eq_hInner`.
  - Bounded point-evaluation criterion (lines 956–960) and non-RKHS remark (line 947):
    `IsReproducingKernelFor`, `HasReproducingKernel`,
    `hasReproducingKernel_iff_forall_exists_bound`, `exists_rkhs_coe_eq_iff_forall_exists_bound`,
    `hasReproducingKernel_iff_exists_rkhs`, `exists_injective_linearMap_not_hasReproducingKernel`.
  - Moore-Aronszajn theorem (`\label{T22}`, lines 966–976) and norm-convergent series expansion
    (line 974): `MooreAronszajnSpace`, `kernelSection`, `kernelSection_apply`,
    `inner_kernelSection_left`, `hInner_kernelSection_right`, `hInner_kernelSection_self`,
    `hInner_sum_kernelSection`, `topologicalClosure_span_kernelSection`,
    `exists_tendsto_sum_kernelSection`, `isReproducingKernelFor_mooreAronszajnSpace`,
    `mooreAronszajn_unique_isometry`, `mooreAronszajn_set_ext`,
    `mooreAronszajn_nonDiagonal_witness`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2510_26631

/-! ### First-Slot-Linear Hilbert Space Inner Product -/

/-- Complex Hilbert-space inner product `(f, g)_{\mathfrak{H}} = ⟪g, f⟫_ℂ`, linear in the first
argument and conjugate-linear in the second argument. -/
noncomputable def hInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g : H) : ℂ := ⟪g, f⟫_ℂ

/-- Definitional unfolding of `hInner`. -/
theorem hInner_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    hInner f g = ⟪g, f⟫_ℂ := by rfl

/-- Bridge between `hInner f g` and Mathlib's second-slot-linear inner product `⟪g, f⟫_ℂ`. -/
@[simp, grind =]
theorem hInner_eq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    hInner f g = ⟪g, f⟫_ℂ := by rfl

/-- Additivity of `hInner` in the first slot. -/
theorem hInner_add_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f₁ f₂ g : H) : hInner (f₁ + f₂) g = hInner f₁ g + hInner f₂ g := by simp [inner_add_right]

/-- Homogeneity of `hInner` in the first slot. -/
theorem hInner_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (f g : H) : hInner (c • f) g = c * hInner f g := by simp [inner_smul_right]

/-- Additivity of `hInner` in the second slot. -/
theorem hInner_add_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f g₁ g₂ : H) : hInner f (g₁ + g₂) = hInner f g₁ + hInner f g₂ := by simp [inner_add_left]

/-- Conjugate-linearity of `hInner` in the second slot. -/
theorem hInner_smul_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (f g : H) :
    hInner f (c • g) = starRingEnd ℂ c * hInner f g := by simp [inner_smul_left]

/-- `hInner` vanishes when the first argument is zero. -/
theorem hInner_zero_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : H) : hInner 0 g = 0 := by simp

/-- `hInner` vanishes when the second argument is zero. -/
theorem hInner_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) : hInner f 0 = 0 := by simp

/-- Conjugate symmetry of `hInner`. -/
theorem hInner_conj_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    starRingEnd ℂ (hInner f g) = hInner g f := by simp

/-- Self inner product `hInner f f` equals the squared norm `‖f‖ ^ 2`. -/
theorem hInner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) : hInner f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]

/-- Finite sums pull linearly out of the first slot of `hInner`. -/
theorem hInner_sum_left {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (f : ι → H) (g : H) :
    hInner (∑ j ∈ s, f j) g = ∑ j ∈ s, hInner (f j) g := by simp [inner_sum]

/-- Finite sums pull linearly out of the second slot of `hInner`. -/
theorem hInner_sum_right {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (f : H) (g : ι → H) :
    hInner f (∑ k ∈ s, g k) = ∑ k ∈ s, hInner f (g k) := by simp [sum_inner]

/-- On `EuclideanSpace ℂ n`, `cInner` agrees with `hInner`. -/
theorem cInner_eq_hInner {n : Type*} [Fintype n] (x y : EuclideanSpace ℂ n) :
    cInner x y = hInner x y := by rw [cInner_eq_inner, hInner_eq_inner]

/-! ### Subsection 3.2.1: Reproducing Kernel Criterion and Non-RKHS Witness -/

/-- A kernel `K : Matrix 𝔄 𝔄 ℂ` is a reproducing kernel for a linear function realization
`ι : H →ₗ[ℂ] (𝔄 → ℂ)` if every row `x ↦ K x` lies in the image of `ι` via some `kx : H`
implementing point evaluation `ι f x = hInner f kx`. -/
def IsReproducingKernelFor {𝔄 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : H →ₗ[ℂ] (𝔄 → ℂ)) (K : Matrix 𝔄 𝔄 ℂ) : Prop :=
  ∀ x : 𝔄, ∃ kx : H, (∀ y : 𝔄, ι kx y = K x y) ∧ ∀ f : H, ι f x = hInner f kx

/-- Definitional unfolding of `IsReproducingKernelFor`. -/
theorem isReproducingKernelFor_def {𝔄 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : H →ₗ[ℂ] (𝔄 → ℂ)) (K : Matrix 𝔄 𝔄 ℂ) : IsReproducingKernelFor ι K ↔
      ∀ x : 𝔄, ∃ kx : H, (∀ y : 𝔄, ι kx y = K x y) ∧ ∀ f : H, ι f x = hInner f kx := Iff.rfl

/-- A linear function realization `ι : H →ₗ[ℂ] (𝔄 → ℂ)` admits a reproducing kernel if there exists
some kernel `K : Matrix 𝔄 𝔄 ℂ` with `IsReproducingKernelFor ι K`. -/
def HasReproducingKernel {𝔄 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : H →ₗ[ℂ] (𝔄 → ℂ)) : Prop := ∃ K : Matrix 𝔄 𝔄 ℂ, IsReproducingKernelFor ι K

/-- Definitional unfolding of `HasReproducingKernel`. -/
theorem hasReproducingKernel_def {𝔄 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : H →ₗ[ℂ] (𝔄 → ℂ)) :
    HasReproducingKernel ι ↔ ∃ K : Matrix 𝔄 𝔄 ℂ, IsReproducingKernelFor ι K := Iff.rfl

/-- Bounded point-evaluation criterion for reproducing kernels: a complete complex Hilbert space
`H` realized as functions via `ι : H →ₗ[ℂ] (𝔄 → ℂ)` has a reproducing kernel if and only if every
point evaluation `f ↦ ι f y` is bounded relative to `‖f‖`. -/
theorem hasReproducingKernel_iff_forall_exists_bound {𝔄 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ι : H →ₗ[ℂ] (𝔄 → ℂ)) :
    HasReproducingKernel ι ↔ ∀ y : 𝔄, ∃ Cy : ℝ, ∀ f : H, ‖ι f y‖ ≤ Cy * ‖f‖ := by
  constructor
  · rintro ⟨K, hK⟩ y; obtain ⟨ky, _, hrep⟩ := hK y
    refine ⟨‖ky‖, fun f ↦ ?_⟩; rw [hrep f, hInner_eq_inner]; exact norm_inner_le_norm ky f
  · intro hbd
    have hkx : ∀ x : 𝔄, ∃ kx : H, ∀ f : H, ι f x = hInner f kx := fun x ↦ by
      obtain ⟨Cx, hCx⟩ := hbd x
      let Cx' := max Cx 0; let evalx : H →ₗ[ℂ] ℂ := (LinearMap.proj x).comp ι
      have hCx' : ∀ f : H, ‖evalx f‖ ≤ Cx' * ‖f‖ := fun f ↦
        (hCx f).trans (mul_le_mul_of_nonneg_right (le_max_left Cx 0) (norm_nonneg f))
      refine ⟨(InnerProductSpace.toDual ℂ H).symm (evalx.mkContinuous Cx' hCx'), fun f ↦ ?_⟩
      rw [hInner_eq_inner, InnerProductSpace.toDual_symm_apply]; rfl
    choose kx hkx using hkx
    exact ⟨Matrix.of fun x y ↦ ι (kx x) y, fun x ↦ ⟨kx x, fun y ↦ by rw [Matrix.of_apply], hkx x⟩⟩

/-- For an injective linear function realization `ι : H →ₗ[ℂ] (𝔄 → ℂ)` on a complex inner product
space `H`, existence of a compatible `RKHS ℂ H 𝔄 ℂ` instance is equivalent to boundedness of every
point evaluation `f ↦ ι f y`. -/
theorem exists_rkhs_coe_eq_iff_forall_exists_bound {𝔄 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : H →ₗ[ℂ] (𝔄 → ℂ)) (hι : Function.Injective ι) :
    (∃ inst : RKHS ℂ H 𝔄 ℂ, ∀ f : H,
        (@DFunLike.coe H 𝔄 (fun _ ↦ ℂ) (@RKHS.instFunLike ℂ H 𝔄 ℂ _ _ _ _ _ inst) f) = ι f) ↔
      ∀ y : 𝔄, ∃ Cy : ℝ, ∀ f : H, ‖ι f y‖ ≤ Cy * ‖f‖ := by
  constructor
  · rintro ⟨inst, hcoe⟩ y
    refine ⟨‖@RKHS.eval ℂ _ 𝔄 ℂ _ _ H _ _ inst y‖, fun f ↦ ?_⟩
    have hval : ι f y = (@RKHS.eval ℂ _ 𝔄 ℂ _ _ H _ _ inst y) f := by
      rw [← hcoe f]; exact (@RKHS.eval_apply ℂ _ 𝔄 ℂ _ _ H _ _ inst y f).symm
    rw [hval]; exact ContinuousLinearMap.le_opNorm _ f
  · intro hbd
    have hcont : Continuous ι := by
      rw [continuous_pi_iff]; intro y; obtain ⟨Cy, hCy⟩ := hbd y
      let evaly : H →ₗ[ℂ] ℂ := (LinearMap.proj y).comp ι
      have hCy' : ∀ f : H, ‖evaly f‖ ≤ max Cy 0 * ‖f‖ := fun f ↦
        (hCy f).trans (mul_le_mul_of_nonneg_right (le_max_left Cy 0) (norm_nonneg f))
      exact (evaly.mkContinuous (max Cy 0) hCy').continuous
    let inst : RKHS ℂ H 𝔄 ℂ := ⟨⟨ι, hcont⟩, hι⟩
    exact ⟨inst, fun f ↦ (@RKHS.coeCLM_apply ℂ _ 𝔄 ℂ _ _ H _ _ inst f).symm⟩

/-- Equivalence between `HasReproducingKernel ι` and compatibility with an `RKHS ℂ H 𝔄 ℂ`
instance when `H` is complete and `ι` is injective. -/
theorem hasReproducingKernel_iff_exists_rkhs {𝔄 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ι : H →ₗ[ℂ] (𝔄 → ℂ))
    (hι : Function.Injective ι) :
    HasReproducingKernel ι ↔ ∃ inst : RKHS ℂ H 𝔄 ℂ, ∀ f : H,
        (@DFunLike.coe H 𝔄 (fun _ ↦ ℂ) (@RKHS.instFunLike ℂ H 𝔄 ℂ _ _ _ _ _ inst) f) = ι f :=
  (hasReproducingKernel_iff_forall_exists_bound ι).trans
    (exists_rkhs_coe_eq_iff_forall_exists_bound ι hι).symm

/-- Non-RKHS Hilbert-space witness: there exists a nontrivial complete complex Hilbert space `H`
and an injective linear embedding `ι : H →ₗ[ℂ] (X → ℂ)` as complex functions on a set `X` that
admits no reproducing kernel because point evaluation at an element of `X` is unbounded. -/
theorem exists_injective_linearMap_not_hasReproducingKernel :
    ∃ (X H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ι : H →ₗ[ℂ] (X → ℂ)), Nontrivial H ∧ Function.Injective ι ∧ ¬ HasReproducingKernel ι := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp [e]
    · have h0 : e j i = 0 := by
        change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) i = 0
        rw [lp.single_apply, Pi.single_eq_of_ne hij]
      rw [h0]; simp [hij]
  let p : Submodule ℂ H := Submodule.span ℂ (Set.range e)
  let b₀ : Module.Basis ℕ ℂ p := Module.Basis.span he_orth.linearIndependent
  let φ₀ : p →ₗ[ℂ] ℂ := b₀.constr ℂ (fun n : ℕ ↦ (n : ℂ))
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend φ₀
  have hφ_e (n : ℕ) : φ (e n) = (n : ℂ) := by
    have hmem : e n ∈ p := Submodule.subset_span ⟨n, rfl⟩
    have hb : b₀ n = ⟨e n, hmem⟩ := Module.Basis.span_apply he_orth.linearIndependent n
    calc φ (e n) = φ (p.subtype ⟨e n, hmem⟩) := rfl
      _ = φ₀ ⟨e n, hmem⟩ := congrArg (fun T : p →ₗ[ℂ] ℂ ↦ T ⟨e n, hmem⟩) hφ
      _ = φ₀ (b₀ n) := by rw [hb]
      _ = (n : ℂ) := b₀.constr_basis ℂ (fun k : ℕ ↦ (k : ℂ)) n
  let ι : H →ₗ[ℂ] (Option ℕ → ℂ) :=
    { toFun := fun u x ↦ match x with | none => φ u | some n => u n
      map_add' := fun u v ↦ by
        ext x; cases x with | none => exact φ.map_add u v | some n => rfl
      map_smul' := fun c u ↦ by
        ext x; cases x with | none => exact φ.map_smul c u | some n => rfl }
  have hι_inj : Function.Injective ι := fun u v huv ↦ lp.ext (funext fun n ↦ congrFun huv (some n))
  have h_nontriv : Nontrivial H := ⟨⟨e 0, 0, fun h0 ↦ by
    have hnorm := congrArg norm h0
    rw [he_orth.norm_eq_one 0, norm_zero] at hnorm; exact one_ne_zero hnorm⟩⟩
  refine ⟨Option ℕ, H, inferInstance, inferInstance, inferInstance, ι, h_nontriv, hι_inj, ?_⟩
  rw [hasReproducingKernel_iff_forall_exists_bound]; push Not
  refine ⟨none, fun C ↦ ?_⟩; obtain ⟨n, hn⟩ := exists_nat_gt C; refine ⟨e n, ?_⟩
  have hval : ‖ι (e n) none‖ = (n : ℝ) := by change ‖φ (e n)‖ = (n : ℝ); rw [hφ_e n]; simp
  rw [hval, he_orth.norm_eq_one n, mul_one]; exact hn

/-! ### Subsection 3.2.1: Moore-Aronszajn Theorem and Norm-Convergent Series Expansion -/

/-- Transpose of a positive semidefinite complex matrix is positive semidefinite. -/
theorem posSemidef_transpose_of_posSemidef {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) :
    Kᵀ.PosSemidef := hK.transpose

/-- Canonical Moore-Aronszajn reproducing kernel Hilbert space `H_K` associated with a positive
semidefinite complex kernel `K : Matrix 𝔄 𝔄 ℂ`. -/
noncomputable abbrev MooreAronszajnSpace {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) :
    Type _ :=
  Matrix.PosSemidef.KolmogorovSpace (K := fun x y ↦ K y x) (posSemidef_transpose_of_posSemidef hK)

/-- Canonical reproducing kernel section `K_x` in `MooreAronszajnSpace hK`. -/
noncomputable def kernelSection {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) (x : 𝔄) :
    MooreAronszajnSpace hK := RKHS.kerFun (MooreAronszajnSpace hK) x 1

/-- Definitional unfolding of `kernelSection`. -/
theorem kernelSection_def {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) (x : 𝔄) :
    kernelSection hK x = RKHS.kerFun (MooreAronszajnSpace hK) x 1 := by rfl

/-- Evaluation of the kernel section `K_x` at `y` gives `K(x, y)`. -/
@[simp, grind =]
theorem kernelSection_apply {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) (x y : 𝔄) :
    kernelSection hK x y = K x y := by
  have : Fact (TauCeti.positiveDefiniteKernelOperator (fun a b ↦ K b a)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_transpose_of_posSemidef hK)⟩
  rw [kernelSection_def, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Reproducing property `⟪kernelSection hK x, f⟫_ℂ = f x` in Mathlib inner-product slot order. -/
@[simp, grind =]
theorem inner_kernelSection_left {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef)
    (f : MooreAronszajnSpace hK) (x : 𝔄) : ⟪kernelSection hK x, f⟫_ℂ = f x := by
  rw [kernelSection_def, RKHS.kerFun_inner]; simp

/-- Reproducing property `f(x) = (f, K_x)_{\mathfrak{H}}` in `MooreAronszajnSpace hK`. -/
theorem hInner_kernelSection_right {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef)
    (f : MooreAronszajnSpace hK) (x : 𝔄) : hInner f (kernelSection hK x) = f x := by
  rw [hInner_eq_inner, inner_kernelSection_left]

/-- Gram identity `(K_x, K_y)_{\mathfrak{H}} = K(x, y)` in `MooreAronszajnSpace hK`. -/
theorem hInner_kernelSection_self {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) (x y : 𝔄) :
    hInner (kernelSection hK x) (kernelSection hK y) = K x y := by
  rw [hInner_kernelSection_right, kernelSection_apply]

/-- Sesquilinear expansion of `hInner` on finite linear combinations of kernel sections. -/
theorem hInner_sum_kernelSection {𝔄 ι₁ ι₂ : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef)
    (s : Finset ι₁) (t : Finset ι₂) (α : ι₁ → ℂ) (x : ι₁ → 𝔄) (β : ι₂ → ℂ) (y : ι₂ → 𝔄) :
    hInner (∑ j ∈ s, α j • kernelSection hK (x j)) (∑ k ∈ t, β k • kernelSection hK (y k)) =
      ∑ j ∈ s, ∑ k ∈ t, α j * starRingEnd ℂ (β k) * K (x j) (y k) := by
  rw [hInner_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hInner_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hInner_smul_left, hInner_smul_right, hInner_kernelSection_self]; ring

/-- The linear span of the reproducing kernel sections `kernelSection hK x` is dense in
`MooreAronszajnSpace hK`. -/
theorem topologicalClosure_span_kernelSection {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef) :
    (Submodule.span ℂ (Set.range (kernelSection hK))).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span ℂ {f | ∃ (x : 𝔄) (z : ℂ), RKHS.kerFun (MooreAronszajnSpace hK) x z = f} =
        Submodule.span ℂ (Set.range (kernelSection hK)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_; rintro f ⟨x, z, rfl⟩
      have hsec : RKHS.kerFun (MooreAronszajnSpace hK) x z = z • kernelSection hK x := by
        rw [kernelSection_def, ← map_smul, smul_eq_mul, mul_one]
      rw [hsec]
      exact (Submodule.span ℂ (Set.range (kernelSection hK))).smul_mem z
        (Submodule.subset_span ⟨x, rfl⟩)
    · refine Submodule.span_le.mpr ?_; rintro f ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, 1, (kernelSection_def hK x).symm⟩
  rw [← hspan]; exact RKHS.kerFun_dense (MooreAronszajnSpace hK)

private lemma list_map_mul_smul_sum {𝔄 E : Type*} [AddCommMonoid E] [Module ℂ E] (v : 𝔄 → E)
    (c : ℂ) (L : List (ℂ × 𝔄)) :
    ((L.map fun p ↦ (c * p.1, p.2)).map fun p ↦ p.1 • v p.2).sum =
      c • (L.map fun p ↦ p.1 • v p.2).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, mul_smul, smul_add, ih]

private lemma list_map_mul_smul_norm_sum {𝔄 E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (v : 𝔄 → E) (c : ℂ) (L : List (ℂ × 𝔄)) :
    (((L.map fun p ↦ (c * p.1, p.2)).map fun p ↦ p.1 • v p.2).map norm).sum =
      ‖c‖ * (L.map fun p ↦ ‖p.1 • v p.2‖).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      mul_smul, norm_smul, ih, mul_add]

private lemma exists_nonempty_list_sum_eq {𝔄 E : Type*} [Nonempty 𝔄] [AddCommMonoid E]
    [Module ℂ E] (v : 𝔄 → E) {u : E} (hu : u ∈ Submodule.span ℂ (Set.range v)) :
    ∃ L : List (ℂ × 𝔄), 0 < L.length ∧ (L.map fun p ↦ p.1 • v p.2).sum = u := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, rfl⟩
    exact ⟨[(1, a)], Nat.zero_lt_one, by simp⟩
  · exact ⟨[(0, Classical.arbitrary 𝔄)], Nat.zero_lt_one, by simp⟩
  · rintro x y _ _ ⟨L₁, hlen₁, hsum₁⟩ ⟨L₂, _, hsum₂⟩
    refine ⟨L₁ ++ L₂, by simp [Nat.add_pos_left hlen₁], ?_⟩
    rw [List.map_append, List.sum_append, hsum₁, hsum₂]
  · rintro c x _ ⟨L, hlen, hsum⟩
    refine ⟨L.map fun p ↦ (c * p.1, p.2), by simp [hlen], ?_⟩
    rw [list_map_mul_smul_sum, hsum]

private lemma norm_list_take_sum_le {E : Type*} [SeminormedAddCommGroup E] (xs : List E)
    (r : ℕ) : ‖(xs.take r).sum‖ ≤ (xs.map norm).sum := by
  induction xs generalizing r with
  | nil => simp
  | cons hd tl ih =>
    have hnonneg : 0 ≤ (tl.map norm).sum :=
      List.sum_nonneg fun _ hmem ↦ by
        rcases List.mem_map.mp hmem with ⟨y, _, rfl⟩
        exact norm_nonneg y
    cases r with
    | zero =>
      simp only [List.take, List.sum_nil, norm_zero, List.map_cons, List.sum_cons]
      exact add_nonneg (norm_nonneg hd) hnonneg
    | succ r' =>
      simp only [List.take, List.sum_cons, List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (ih r'))

private lemma replicate_flatten_take_sum {E : Type*} [AddCommGroup E] (m : ℕ) (xs : List E)
    (r : ℕ) : ∃ q ≤ m, ∃ rem : ℕ,
      (((List.replicate m xs).flatten).take r).sum = q • xs.sum + (xs.take rem).sum := by
  induction m generalizing r with
  | zero => exact ⟨0, le_rfl, 0, by simp⟩
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hr : r ≤ xs.length
    · rw [List.take_append_of_le_length hr]
      exact ⟨0, Nat.zero_le _, r, by simp⟩
    · have hle : xs.length ≤ r := Nat.le_of_not_le hr
      obtain ⟨q, hqm, rem, hsum⟩ := ih (r - xs.length)
      rw [List.take_append, List.take_of_length_le hle, List.sum_append, hsum]
      exact ⟨q + 1, Nat.succ_le_succ hqm, rem, by rw [add_nsmul, one_nsmul]; abel⟩

private lemma exists_subdivided_block {𝔄 E : Type*} [Nonempty 𝔄] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (v : 𝔄 → E) {d : E} (hd : d ∈ Submodule.span ℂ (Set.range v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : List (ℂ × 𝔄), 0 < B.length ∧ (B.map fun p ↦ p.1 • v p.2).sum = d ∧
      ∀ r : ℕ, ‖((B.take r).map fun p ↦ p.1 • v p.2).sum‖ ≤ ‖d‖ + ε := by
  obtain ⟨L, hL_pos, hL_sum⟩ := exists_nonempty_list_sum_eq v hd
  let S : ℝ := (L.map fun p ↦ ‖p.1 • v p.2‖).sum
  obtain ⟨m, hm⟩ := exists_nat_gt (S / ε)
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hS_div : (M : ℝ)⁻¹ * S ≤ ε := by
    have h1 : S < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    have h2 : (m : ℝ) * ε ≤ (M : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hε.le
    rw [inv_mul_eq_div, div_le_iff₀ hM_pos, mul_comm]
    exact (h1.trans_le h2).le
  let L' : List (ℂ × 𝔄) := L.map fun p ↦ ((M : ℂ)⁻¹ * p.1, p.2)
  let B : List (ℂ × 𝔄) := (List.replicate M L').flatten
  let xs : List E := L'.map fun p ↦ p.1 • v p.2
  have hxs_sum : xs.sum = (M : ℂ)⁻¹ • d := by
    dsimp only [xs, L']
    rw [list_map_mul_smul_sum, hL_sum]
  have hxs_norm : (xs.map norm).sum = (M : ℝ)⁻¹ * S := by
    dsimp only [xs, L', S]
    rw [list_map_mul_smul_norm_sum, norm_inv, Complex.norm_natCast]
  have hB_map : B.map (fun p ↦ p.1 • v p.2) = (List.replicate M xs).flatten := by
    dsimp only [B, xs]
    rw [List.map_flatten, List.map_replicate]
  have hrep_sum (k : ℕ) : ((List.replicate k xs).flatten).sum = k • xs.sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.sum_append, ih, add_nsmul, one_nsmul,
        add_comm]
  refine ⟨B, ?_, ?_, fun r ↦ ?_⟩
  · dsimp only [B, M, L']
    rw [List.replicate_succ, List.flatten_cons, List.length_append, List.length_map]
    exact Nat.add_pos_left hL_pos _
  · rw [hB_map, hrep_sum M, hxs_sum, ← Nat.cast_smul_eq_nsmul ℂ M, smul_smul, mul_inv_cancel₀ hM_ne,
      one_smul]
  · rw [List.map_take, hB_map]
    obtain ⟨q, hqM, rem, htake⟩ := replicate_flatten_take_sum M xs r
    rw [htake]
    have hq_norm : ‖q • xs.sum‖ ≤ ‖d‖ := by
      rw [hxs_sum, ← Nat.cast_smul_eq_nsmul ℂ q, smul_smul, norm_smul, norm_mul, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast]
      have hq_le : (q : ℝ) * (M : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hM_pos]
        exact Nat.cast_le.mpr hqM
      exact (mul_le_mul_of_nonneg_right hq_le (norm_nonneg d)).trans_eq (one_mul ‖d‖)
    have hrem_norm : ‖(xs.take rem).sum‖ ≤ ε :=
      (norm_list_take_sum_le xs rem).trans (hxs_norm.trans_le hS_div)
    exact (norm_add_le _ _).trans (add_le_add hq_norm hrem_norm)

private def cumList {β : Type*} (B : ℕ → List β) : ℕ → List β
  | 0 => []
  | K + 1 => cumList B K ++ B K

private lemma le_length_cumList {β : Type*} {B : ℕ → List β} (hB : ∀ k, 0 < (B k).length)
    (K : ℕ) : K ≤ (cumList B K).length := by
  induction K with
  | zero => exact Nat.zero_le _
  | succ K ih =>
    simp only [cumList, List.length_append]
    exact Nat.add_le_add ih (hB K)

private lemma length_cumList_mono {β : Type*} (B : ℕ → List β) {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    (cumList B K₁).length ≤ (cumList B K₂).length := by
  induction K₂ with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ K₂ ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · simp only [cumList, List.length_append]
      exact (ih hle).trans (Nat.le_add_right _ _)
    · exact le_rfl

private lemma cumList_getElem_eq_of_le {β : Type*} {B : ℕ → List β} {K₁ K₂ j : ℕ}
    (hK : K₁ ≤ K₂) (hj₁ : j < (cumList B K₁).length) (hj₂ : j < (cumList B K₂).length) :
    (cumList B K₂)[j]'hj₂ = (cumList B K₁)[j]'hj₁ := by
  induction K₂ with
  | zero =>
    cases Nat.eq_zero_of_le_zero hK
    rfl
  | succ K₂ ih =>
    rcases Nat.of_le_succ hK with hle | rfl
    · have hj₂' : j < (cumList B K₂).length := hj₁.trans_le (length_cumList_mono B hle)
      have happ : (cumList B (K₂ + 1))[j]'hj₂ = (cumList B K₂)[j]'hj₂' := by
        simp only [cumList]
        exact List.getElem_append_left hj₂'
      exact happ.trans (ih hle hj₂')
    · rfl

private lemma sum_range_getElem_eq_take {β E : Type*} [AddCommMonoid E] (f : β → E)
    (xs : List β) {N : ℕ} (hN : N ≤ xs.length) :
    (∑ j ∈ Finset.range N,
      if hj : j < xs.length then f (xs[j]'hj) else 0) = ((xs.take N).map f).sum := by
  induction N generalizing xs with
  | zero => simp
  | succ N ih =>
    cases xs with
    | nil => cases Nat.not_succ_le_zero N hN
    | cons hd tl =>
      have hN' : N ≤ tl.length := Nat.le_of_succ_le_succ hN
      rw [Finset.sum_range_succ']
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
        List.take, List.map_cons, List.sum_cons, add_comm _ (f hd)]
      congr 1
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (ih tl hN')
      by_cases hj : j < tl.length
      · have hj' : j + 1 < tl.length + 1 := Nat.succ_lt_succ hj
        simp [hj, hj']
      · have hj' : ¬ j + 1 < tl.length + 1 := fun h ↦ hj (Nat.lt_of_succ_lt_succ h)
        simp [hj, hj']

private lemma exists_cumList_interval {β : Type*} {B : ℕ → List β} (hB : ∀ k, 0 < (B k).length)
    (N : ℕ) : ∃ K : ℕ, (cumList B K).length ≤ N ∧ N < (cumList B (K + 1)).length := by
  suffices ∀ M : ℕ, N < (cumList B M).length →
      ∃ K : ℕ, (cumList B K).length ≤ N ∧ N < (cumList B (K + 1)).length by
    exact this (N + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_length_cumList hB (N + 1)))
  intro M
  induction M with
  | zero => simp [cumList]
  | succ M ih =>
    intro hlt
    by_cases hM : N < (cumList B M).length
    · exact ih hM
    · exact ⟨M, Nat.le_of_not_lt hM, hlt⟩

/-- Norm-convergent series expansion in `MooreAronszajnSpace hK`: every `f` in the reproducing
kernel Hilbert space of a positive semidefinite kernel `K` on a nonempty domain `𝔄` is the limit
in norm of partial sums `∑_{j < N} α_j • K_{x_j}` of reproducing kernel sections. -/
theorem exists_tendsto_sum_kernelSection {𝔄 : Type*} [Nonempty 𝔄] {K : Matrix 𝔄 𝔄 ℂ}
    (hK : K.PosSemidef) (f : MooreAronszajnSpace hK) :
    ∃ (α : ℕ → ℂ) (x : ℕ → 𝔄),
      Filter.Tendsto (fun N ↦ ∑ j ∈ Finset.range N, α j • kernelSection hK (x j))
        Filter.atTop (nhds f) := by
  let S := Submodule.span ℂ (Set.range (kernelSection hK))
  have hf_cl : f ∈ closure (S : Set (MooreAronszajnSpace hK)) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_kernelSection hK]
    trivial
  have hg_ex : ∀ k : ℕ, ∃ g : MooreAronszajnSpace hK, g ∈ S ∧ ‖g - f‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
    rcases Metric.mem_closure_iff.mp hf_cl ((1 / 2 : ℝ) ^ (k + 1)) hpos with ⟨g, hgS, hdist⟩
    rw [dist_comm, dist_eq_norm] at hdist
    exact ⟨g, hgS, hdist⟩
  choose g hg_mem hg_norm using hg_ex
  let d : ℕ → MooreAronszajnSpace hK := fun k ↦
    match k with
    | 0 => g 0
    | k + 1 => g (k + 1) - g k
  have hd_mem (k : ℕ) : d k ∈ S := by
    cases k with
    | zero => exact hg_mem 0
    | succ k => exact S.sub_mem (hg_mem (k + 1)) (hg_mem k)
  have hd_sum (k : ℕ) : (∑ i ∈ Finset.range (k + 1), d i) = g k := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [d]
  have hB_ex (k : ℕ) :
      ∃ B : List (ℂ × 𝔄), 0 < B.length ∧
        (B.map fun p ↦ p.1 • kernelSection hK p.2).sum = d k ∧
        ∀ r : ℕ, ‖((B.take r).map fun p ↦ p.1 • kernelSection hK p.2).sum‖ ≤
          ‖d k‖ + (1 / 2 : ℝ) ^ k :=
    exists_subdivided_block (kernelSection hK) (hd_mem k) (pow_pos (by norm_num) k)
  choose B hB_pos hB_sum hB_take using hB_ex
  let term : ℂ × 𝔄 → MooreAronszajnSpace hK := fun p ↦ p.1 • kernelSection hK p.2
  have hcum_sum (K : ℕ) : ((cumList B K).map term).sum = ∑ i ∈ Finset.range K, d i := by
    induction K with
    | zero => simp [cumList]
    | succ K ih =>
      rw [cumList, List.map_append, List.sum_append, ih, hB_sum K, Finset.sum_range_succ]
  let seq : ℕ → ℂ × 𝔄 := fun j ↦
    (cumList B (j + 1))[j]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (le_length_cumList hB_pos (j + 1)))
  refine ⟨fun j ↦ (seq j).1, fun j ↦ (seq j).2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hp.comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
  rcases (Metric.tendsto_atTop.mp htend0) ε hε with ⟨K₀, hK₀⟩
  refine ⟨(cumList B (K₀ + 1)).length, fun N hN ↦ ?_⟩
  obtain ⟨K, hK_le, hN_lt⟩ := exists_cumList_interval hB_pos N
  have hK₀_lt : K₀ + 1 < K + 1 := by
    by_contra hnot
    have hlen_le := length_cumList_mono B (Nat.le_of_not_lt hnot)
    exact Nat.not_lt.mpr (hlen_le.trans hN) hN_lt
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 1 := ⟨K - 1, (Nat.succ_pred_eq_of_pos
    (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le K₀)) hK₀_lt))).symm⟩
  have hk_ge : K₀ ≤ k := Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hK₀_lt)
  have hpart :
      (∑ j ∈ Finset.range N, (seq j).1 • kernelSection hK (seq j).2) =
        (((cumList B (k + 2)).take N).map term).sum := by
    rw [← sum_range_getElem_eq_take term (cumList B (k + 2)) hN_lt.le]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have hj2 : j < (cumList B (k + 2)).length := hjN.trans hN_lt
    simp only [hj2, ↓reduceDIte]
    have hj1 : j < (cumList B (j + 1)).length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (le_length_cumList hB_pos (j + 1))
    have hjm : j < (cumList B (max (j + 1) (k + 2))).length :=
      hj1.trans_le (length_cumList_mono B (le_max_left (j + 1) (k + 2)))
    have heq1 := cumList_getElem_eq_of_le (le_max_left (j + 1) (k + 2)) hj1 hjm
    have heq2 := cumList_getElem_eq_of_le (le_max_right (j + 1) (k + 2)) hj2 hjm
    change term (seq j) = term ((cumList B (k + 2))[j]'hj2)
    dsimp only [seq]
    rw [← heq1, heq2]
  let rem : ℕ := N - (cumList B (k + 1)).length
  have hsplit :
      (((cumList B (k + 2)).take N).map term).sum =
        g k + (((B (k + 1)).take rem).map term).sum := by
    have hstep : cumList B (k + 2) = cumList B (k + 1) ++ B (k + 1) := rfl
    rw [hstep, List.take_append, List.take_of_length_le hK_le, List.map_append, List.sum_append,
      hcum_sum (k + 1), hd_sum k]
  rw [dist_eq_norm, hpart, hsplit]
  have hsub_eq :
      g k + (((B (k + 1)).take rem).map term).sum - f =
        (g k - f) + (((B (k + 1)).take rem).map term).sum := by abel
  rw [hsub_eq]
  have hd_norm : ‖d (k + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1) := by
    have hd_eq : d (k + 1) = (g (k + 1) - f) - (g k - f) := by dsimp [d]; abel
    rw [hd_eq]
    exact (norm_sub_le _ _).trans (add_le_add (hg_norm (k + 1)).le (hg_norm k).le)
  have hrem_bd : ‖(((B (k + 1)).take rem).map term).sum‖ ≤
      (1 / 2 : ℝ) ^ (k + 2) + 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    have hb := hB_take (k + 1) rem
    linarith
  have hpow2 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (k + 1))
  have hk_eps : 4 * (1 / 2 : ℝ) ^ (k + 1) < ε := by
    have hk0 := hK₀ k hk_ge
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hk0
    exact hk0
  have htri := norm_add_le (g k - f) (((B (k + 1)).take rem).map term).sum
  have hgk := hg_norm k
  linarith

/-- `MooreAronszajnSpace hK` has `K` as its reproducing kernel under the canonical evaluation
inclusion `RKHS.coeCLM ℂ`. -/
theorem isReproducingKernelFor_mooreAronszajnSpace {𝔄 : Type*} {K : Matrix 𝔄 𝔄 ℂ}
    (hK : K.PosSemidef) :
    IsReproducingKernelFor (RKHS.coeCLM ℂ (H := MooreAronszajnSpace hK)).toLinearMap K := by
  intro x; refine ⟨kernelSection hK x, fun y ↦ ?_, fun f ↦ ?_⟩
  · change RKHS.coeCLM ℂ (kernelSection hK x) y = K x y
    rw [RKHS.coeCLM_apply, kernelSection_apply]
  · change RKHS.coeCLM ℂ f x = hInner f (kernelSection hK x)
    rw [RKHS.coeCLM_apply, hInner_kernelSection_right]

/-- Uniqueness of the Moore-Aronszajn Hilbert space: any complete complex Hilbert space `H'`
realized injectively as functions on `𝔄` with reproducing kernel `K` admits a unique function-
preserving linear isometric equivalence `U : MooreAronszajnSpace hK ≃ₗᵢ[ℂ] H'`. -/
theorem mooreAronszajn_unique_isometry {𝔄 H' : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef)
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (ι' : H' →ₗ[ℂ] (𝔄 → ℂ)) (hι' : Function.Injective ι')
    (hRK' : IsReproducingKernelFor ι' K) :
    ∃! U : MooreAronszajnSpace hK ≃ₗᵢ[ℂ] H', ∀ f x, ι' (U f) x = f x := by
  have hbd := (hasReproducingKernel_iff_forall_exists_bound ι').mp ⟨K, hRK'⟩
  have hcont : Continuous ι' := by
    rw [continuous_pi_iff]; intro y; obtain ⟨Cy, hCy⟩ := hbd y
    let evaly : H' →ₗ[ℂ] ℂ := (LinearMap.proj y).comp ι'
    have hCy' : ∀ f' : H', ‖evaly f'‖ ≤ max Cy 0 * ‖f'‖ := fun f' ↦
      (hCy f').trans (mul_le_mul_of_nonneg_right (le_max_left Cy 0) (norm_nonneg f'))
    exact (evaly.mkContinuous (max Cy 0) hCy').continuous
  let inst' : RKHS ℂ H' 𝔄 ℂ := ⟨⟨ι', hcont⟩, hι'⟩; let : RKHS ℂ H' 𝔄 ℂ := inst'
  have hcoe (f' : H') : ⇑f' = ι' f' := (RKHS.coeCLM_apply f').symm
  have : Fact (TauCeti.positiveDefiniteKernelOperator (fun a b ↦ K b a)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_transpose_of_posSemidef hK)⟩
  have hker_eq : RKHS.kernel (MooreAronszajnSpace hK) = RKHS.kernel H' := by
    apply Matrix.ext; intro x y; apply ContinuousLinearMap.ext; intro v
    obtain ⟨ky, hky_val, hky_rep⟩ := hRK' y
    have hkerFun_eq : RKHS.kerFun H' y 1 = ky := by
      refine ext_inner_right ℂ fun f' ↦ ?_; rw [RKHS.kerFun_inner]
      simp only [RCLike.inner_apply, map_one, mul_one, hcoe f', hky_rep f', hInner_eq_inner]
    have hval1 : RKHS.kernel H' x y v = v * RKHS.kernel H' x y 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (RKHS.kernel H' x y) v 1
    have hval2 : RKHS.kernel H' x y 1 = K y x := by
      rw [← RKHS.kerFun_apply, hkerFun_eq, hcoe ky, hky_val x]
    rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, hval1, hval2,
      mul_comm]
  obtain ⟨U, hU⟩ :=
    (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℂ) (X := 𝔄) (V := ℂ)
      (H₁ := MooreAronszajnSpace hK) (H₂ := H')).mpr hker_eq
  refine ⟨U, fun f x ↦ ?_, fun U' hU' ↦ ?_⟩
  · rw [← hcoe (U f)]; exact hU f x
  · refine LinearIsometryEquiv.ext fun f ↦ hι' (funext fun x ↦ ?_)
    rw [hU' f x, ← hcoe (U f)]; exact (hU f x).symm

/-- Function-set uniqueness of the Moore-Aronszajn space: the underlying set of complex functions on
`𝔄` represented by `MooreAronszajnSpace hK` agrees with that of any other complete Hilbert space
`H'` having reproducing kernel `K`. -/
theorem mooreAronszajn_set_ext {𝔄 H' : Type*} {K : Matrix 𝔄 𝔄 ℂ} (hK : K.PosSemidef)
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (ι' : H' →ₗ[ℂ] (𝔄 → ℂ)) (hι' : Function.Injective ι')
    (hRK' : IsReproducingKernelFor ι' K) :
    {g : 𝔄 → ℂ | ∃ f : MooreAronszajnSpace hK, ⇑f = g} = {g : 𝔄 → ℂ | ∃ f' : H', ι' f' = g} := by
  obtain ⟨U, hU, _⟩ := mooreAronszajn_unique_isometry hK ι' hι' hRK'
  ext g; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨f, rfl⟩; exact ⟨U f, funext (hU f)⟩
  · rintro ⟨f', rfl⟩; refine ⟨U.symm f', funext fun x ↦ ?_⟩
    simpa using (hU (U.symm f') x).symm

private lemma posDef_nonDiagonalWitnessKernel :
    Matrix.PosDef (![![2, 1 + Complex.I], ![1 - Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1 + Complex.I], ![1 - Complex.I, 2]]
  have hHerm : Matrix.IsHermitian K := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [K, sub_eq_add_neg]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (K *ᵥ x) =
      ((‖x 0‖ ^ 2 + ‖x 0 + (1 + Complex.I) * x 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, K]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    apply Complex.ext <;> simp <;> ring
  rw [hsum, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h])
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      norm_num at this
    have hpos : 0 < ‖x 0 + (1 + Complex.I) * x 1‖ ^ 2 := by
      rw [hx0, zero_add, norm_mul]
      exact sq_pos_of_pos (mul_pos (norm_pos_iff.mpr h1I) (norm_pos_iff.mpr hx1))
    linarith [sq_nonneg ‖x 0‖]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx0)) (sq_nonneg _)

/-- Unconditional non-degenerate joint-hypothesis witness for the RKHS bounded evaluation criterion
and the Moore-Aronszajn theorem on `𝔄 = Fin 2` with the non-diagonal, non-real Hermitian positive
definite kernel `K = ![![2, 1 + i], ![1 - i, 2]]`. -/
theorem mooreAronszajn_nonDiagonal_witness :
    let K : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1 + Complex.I], ![1 - Complex.I, 2]]
    ∃ hK : Matrix.PosSemidef K,
      Matrix.PosDef K ∧
      ¬ Matrix.IsDiag K ∧
      IsReproducingKernelFor (RKHS.coeCLM ℂ (H := MooreAronszajnSpace hK)).toLinearMap K ∧
      HasReproducingKernel (RKHS.coeCLM ℂ (H := MooreAronszajnSpace hK)).toLinearMap ∧
      Nontrivial (MooreAronszajnSpace hK) := by
  intro K
  have hK_posDef : Matrix.PosDef K := posDef_nonDiagonalWitnessKernel
  have hK : Matrix.PosSemidef K := Matrix.PosDef.posSemidef hK_posDef
  refine ⟨hK, hK_posDef, ?_, isReproducingKernelFor_mooreAronszajnSpace hK,
    ⟨K, isReproducingKernelFor_mooreAronszajnSpace hK⟩, ?_⟩
  · intro hdiag
    have h01 : K 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    have hre := congrArg Complex.re h01
    norm_num [K] at hre
  · refine ⟨⟨kernelSection hK 0, 0, fun h0 ↦ ?_⟩⟩
    have hev : (kernelSection hK 0) 0 = (0 : MooreAronszajnSpace hK) 0 :=
      congrArg (fun f : MooreAronszajnSpace hK ↦ f 0) h0
    rw [kernelSection_apply, RKHS.coe_zero, Pi.zero_apply] at hev
    have hre := congrArg Complex.re hev
    norm_num [K] at hre

end Papers.arxiv_2510_26631
