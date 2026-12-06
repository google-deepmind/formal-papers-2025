module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.Sl2Grading
public import PaperLib.NumberTheory.ModularForms.KacTheta.Transform
public import Papers.arxiv_2512_10556.C2SymplecticSl2

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General $W(\mathfrak{g}, f)$ QHR Denominators and Specialization to Minimal $C_2^{(1)}$

This module formalizes Section 4 (equations for the general $W$-algebra quantum Hamiltonian
reduction denominators $\overset{w}{R}{}^{(+)}$, $\overset{w}{R}{}^{(-)}$,
$\overset{w}{R}{}^{(\ast)}$ and their modular transformations under $S$, $T$, $S T^2 S$, and $-I$)
together with the specialization to the minimal nilpotent element $f = e_{-\theta}$ of
$\mathfrak{sp}_4(\mathbb{C})$ (type $C_2^{(1)}$), recovering both the printed normalization and
the $C_2$-covariant normalization (with quadratic form $Q(z) = 2 z^2 = |z \alpha_2|^2$) together
with explicit non-vanishing witnesses.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex hiding eta
open Real ModularForm
open UpperHalfPlane hiding I
open scoped UpperHalfPlane MatrixGroups ModularForm ComplexConjugate

/-! ### Part 1: General `W(𝔤, f)` QHR Denominators and Modular Transformations -/

section GeneralQHR

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]

/-! #### Canonical balanced half-root subset, integer eta exponent, and quadratic form -/

/-- The finset of zero-grade positive roots `Δ_0^+` relative to a base `b` and `x ∈ H`. -/
def qhrZeroPosRootsFinset (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) :
    Finset H.root :=
  (Set.toFinite (LieAlgebra.sl2ZeroPosRoots b x)).toFinset

theorem qhrZeroPosRootsFinset_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) :
    qhrZeroPosRootsFinset b x = (Set.toFinite (LieAlgebra.sl2ZeroPosRoots b x)).toFinset := by rfl

@[simp]
theorem mem_qhrZeroPosRootsFinset_iff (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H)
    {α : H.root} :
    α ∈ qhrZeroPosRootsFinset b x ↔ α ∈ LieAlgebra.sl2ZeroPosRoots b x :=
  (Set.toFinite (LieAlgebra.sl2ZeroPosRoots b x)).mem_toFinset

theorem card_qhrZeroPosRootsFinset (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) :
    (qhrZeroPosRootsFinset b x).card = (LieAlgebra.sl2ZeroPosRoots b x).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite (LieAlgebra.sl2ZeroPosRoots b x))).symm

/-- Canonical balanced half-root subset `S ⊆ Δ_{1/2}` chosen from
`sl2Grading_exists_balanced_halfRoots`. -/
def qhrBalancedHalfSubset {x : H} {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    Finset H.root :=
  (LieAlgebra.sl2Grading_exists_balanced_halfRoots t).choose

theorem qhrBalancedHalfSubset_def {x : H} {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    qhrBalancedHalfSubset t = (LieAlgebra.sl2Grading_exists_balanced_halfRoots t).choose := by rfl

private theorem qhrBalancedHalfSubset_spec {x : H} {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    ∃ σ : H.root → H.root,
      (qhrBalancedHalfSubset t : Set H.root) ⊆ LieAlgebra.sl2HalfRoots H x ∧
        2 * (qhrBalancedHalfSubset t).card = (LieAlgebra.sl2HalfRoots H x).ncard ∧
        (∀ α ∈ qhrBalancedHalfSubset t,
          σ α ∈ LieAlgebra.sl2HalfRoots H x ∧ σ α ∉ qhrBalancedHalfSubset t) ∧
        Set.InjOn σ (qhrBalancedHalfSubset t : Set H.root) ∧
        (∀ α ∈ qhrBalancedHalfSubset t, ∀ h' : H, ⁅f, (h' : L)⁆ = 0 →
          (σ α).1 h' = -(α.1 h')) :=
  (LieAlgebra.sl2Grading_exists_balanced_halfRoots t).choose_spec

theorem two_mul_card_qhrBalancedHalfSubset {x : H} {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    2 * (qhrBalancedHalfSubset t).card = (LieAlgebra.sl2HalfRoots H x).ncard :=
  (qhrBalancedHalfSubset_spec t).choose_spec.2.1

/-- Choice independence: for any even function `φ : ℂ → ℂ`, any `h' ∈ 𝔥^f`, and any balanced
half-root subset `(S', σ')` for `t`, the product over `qhrBalancedHalfSubset t` equals the product
over `S'`. -/
theorem qhrHalfProd_eq_of_balanced {x : H} {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    {φ : ℂ → ℂ} (hφ : ∀ c : ℂ, φ (-c) = φ c) (h' : LieAlgebra.cartanCentralizer H f)
    {S' : Finset H.root} {σ' : H.root → H.root}
    (hsub : (S' : Set H.root) ⊆ LieAlgebra.sl2HalfRoots H x)
    (hcard : 2 * S'.card = (LieAlgebra.sl2HalfRoots H x).ncard)
    (hmem : ∀ α ∈ S', σ' α ∈ LieAlgebra.sl2HalfRoots H x ∧ σ' α ∉ S')
    (hinj : Set.InjOn σ' (S' : Set H.root))
    (hneg : ∀ α ∈ S', (σ' α).1 h'.1 = -(α.1 h'.1)) :
    ∏ α ∈ qhrBalancedHalfSubset t, φ (α.1 h'.1) = ∏ α ∈ S', φ (α.1 h'.1) := by
  obtain ⟨σ, hsub₁, hcard₁, hmem₁, hinj₁, hneg₁⟩ := qhrBalancedHalfSubset_spec t
  have hh' : ⁅f, (h'.1 : L)⁆ = 0 := LieAlgebra.mem_cartanCentralizer_iff.mp h'.2
  exact LieAlgebra.sl2Grading_prod_balanced_halfRoots_eq hφ h'.1 hsub₁ hcard₁ hmem₁ hinj₁
    (fun α hα ↦ hneg₁ α hα h'.1 hh') hsub hcard hmem hinj hneg

/-- Square identity: for any even function `φ : ℂ → ℂ` and `h' ∈ 𝔥^f`, the square of the product
over `qhrBalancedHalfSubset t` equals the full product over `Δ_{1/2}`. -/
theorem qhrHalfProd_sq {x : H} {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    {φ : ℂ → ℂ} (hφ : ∀ c : ℂ, φ (-c) = φ c) (h' : LieAlgebra.cartanCentralizer H f) :
    (∏ α ∈ qhrBalancedHalfSubset t, φ (α.1 h'.1)) ^ 2 =
      ∏ α ∈ LieAlgebra.sl2HalfRootsFinset H x, φ (α.1 h'.1) := by
  obtain ⟨σ, hsub, hcard, hmem, hinj, hneg⟩ := qhrBalancedHalfSubset_spec t
  have hh' : ⁅f, (h'.1 : L)⁆ = 0 := LieAlgebra.mem_cartanCentralizer_iff.mp h'.2
  exact LieAlgebra.sl2Grading_prod_balanced_halfRoots_sq hφ h'.1 hsub hcard hmem hinj
    (fun α hα ↦ hneg α hα h'.1 hh')

/-- Integer Dedekind eta exponent `(3/2) ℓ - (1/2) dim 𝔤^f = ℓ - #Δ_0^+ - (1/2)#Δ_{1/2}`. -/
def qhrEtaExp (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) : ℤ :=
  (Module.finrank ℂ H : ℤ) - ((LieAlgebra.sl2ZeroPosRoots b x).ncard : ℤ) -
    ((qhrBalancedHalfSubset t).card : ℤ)

theorem qhrEtaExp_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    qhrEtaExp b x t =
      (Module.finrank ℂ H : ℤ) - ((LieAlgebra.sl2ZeroPosRoots b x).ncard : ℤ) -
        ((qhrBalancedHalfSubset t).card : ℤ) := by rfl

/-- Twice `qhrEtaExp` equals `3 dim H - dim 𝔤^f`. -/
theorem two_mul_qhrEtaExp (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    2 * qhrEtaExp b x t =
      3 * (Module.finrank ℂ H : ℤ) -
        (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℤ) := by
  have hcent := LieAlgebra.sl2Grading_finrank_centralizer t
  have hzero := LieAlgebra.sl2Grading_finrank_zero_eq b x
  have hhalf := LieAlgebra.sl2Grading_finrank_half_eq H x
  have hcard := two_mul_card_qhrBalancedHalfSubset t
  rw [qhrEtaExp_def]
  have h1 : (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℤ) =
      (Module.finrank ℂ H : ℤ) + 2 * ((LieAlgebra.sl2ZeroPosRoots b x).ncard : ℤ) +
        2 * ((qhrBalancedHalfSubset t).card : ℤ) := by
    omega
  omega

/-- The total modular weight (in `kacSlash` units) equals `dim H`. -/
theorem qhrWeight_eq (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    (qhrEtaExp b x t : ℂ) + ((qhrZeroPosRootsFinset b x).card : ℂ) +
        ((qhrBalancedHalfSubset t).card : ℂ) =
      (Module.finrank ℂ H : ℂ) := by
  rw [qhrEtaExp_def, card_qhrZeroPosRootsFinset]
  push_cast
  ring

/-- The general `W`-algebra quadratic form `Q_w(h') = ∑_{Δ_0^+} α(h')² + (1/2) ∑_{Δ_{1/2}} α(h')²`
on the Cartan centralizer `𝔥^f`. -/
def qhrQuadForm (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {f : L}
    (h' : LieAlgebra.cartanCentralizer H f) : ℂ :=
  (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) +
    (1 / 2 : ℂ) * ∑ α ∈ LieAlgebra.sl2HalfRootsFinset H x, (α.1 h'.1) ^ 2

theorem qhrQuadForm_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {f : L} :
    qhrQuadForm b x (f := f) = fun h' : LieAlgebra.cartanCentralizer H f ↦
      (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) +
        (1 / 2 : ℂ) * ∑ α ∈ LieAlgebra.sl2HalfRootsFinset H x, (α.1 h'.1) ^ 2 := by rfl

@[simp]
theorem qhrQuadForm_apply (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {f : L}
    (h' : LieAlgebra.cartanCentralizer H f) :
    qhrQuadForm b x h' =
      (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) +
        (1 / 2 : ℂ) * ∑ α ∈ LieAlgebra.sl2HalfRootsFinset H x, (α.1 h'.1) ^ 2 := by rfl

/-- On `𝔥^f`, the half-root sum in `qhrQuadForm` simplifies to the sum over the balanced half-root
subset `qhrBalancedHalfSubset t`. -/
theorem qhrQuadForm_eq_balanced (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) (h' : LieAlgebra.cartanCentralizer H f) :
    qhrQuadForm b x h' =
      (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) +
        ∑ α ∈ qhrBalancedHalfSubset t, (α.1 h'.1) ^ 2 := by
  obtain ⟨σ, hsub, hcard, hmem, hinj, hneg⟩ := qhrBalancedHalfSubset_spec t
  have hh' : ⁅f, (h'.1 : L)⁆ = 0 := LieAlgebra.mem_cartanCentralizer_iff.mp h'.2
  have hmul := LieAlgebra.sl2Grading_prod_balanced_halfRoots_sq
    (M := Multiplicative ℂ) (φ := fun c : ℂ ↦ Multiplicative.ofAdd (c ^ 2))
    (fun c ↦ by simp) h'.1 hsub hcard hmem hinj (fun α hα ↦ hneg α hα h'.1 hh')
  have hsum : 2 * (∑ α ∈ qhrBalancedHalfSubset t, (α.1 h'.1) ^ 2) =
      ∑ α ∈ LieAlgebra.sl2HalfRootsFinset H x, (α.1 h'.1) ^ 2 := by
    have hadd := congrArg Multiplicative.toAdd hmul
    simp only [toAdd_pow, toAdd_prod, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat] at hadd
    exact hadd
  rw [qhrQuadForm_apply, ← hsum]
  ring

/-- `qhrQuadForm` is homogeneous of degree `2` in `h' ∈ 𝔥^f`. -/
theorem qhrQuadForm_smul (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {f : L}
    (c : ℂ) (h' : LieAlgebra.cartanCentralizer H f) :
    qhrQuadForm b x (c • h') = c ^ 2 * qhrQuadForm b x h' := by
  have hroot : ∀ α : H.root, α.1 (c • h').1 = c * α.1 h'.1 := fun α ↦ by
    change α.1 (c • h'.1) = c * α.1 h'.1
    rw [← LieModule.Weight.toLinear_apply, map_smul, LieModule.Weight.toLinear_apply, smul_eq_mul]
  simp only [qhrQuadForm_apply, hroot, mul_pow, ← Finset.mul_sum]
  ring

omit [LieAlgebra.IsKilling ℂ L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] in
/-- `dim H + dim 𝔤^f > 0` whenever `(2 • x, e, f)` is an `sl₂`-triple with `x ∈ H`. -/
theorem finrank_cartan_add_centralizer_pos {x : H} {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    0 < Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) := by
  have hx : x ≠ 0 := by
    intro h0
    apply t.h_ne_zero
    simp [h0]
  have hpos : 0 < Module.finrank ℂ H :=
    Module.finrank_pos_iff.mpr ⟨⟨x, 0, hx⟩⟩
  omega

/-! #### Parameterized and Wakimoto-normalized QHR denominators -/

/-- General parameterized QHR denominator with `t`-factor `exp(c_t π i t)` and half-root
characteristic `(a, b')`. -/
def qhrDenomParam (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) (a b' : ℤ) (c_t : ℂ)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) : ℂ :=
  cexp (c_t * π * I * tParam) * ModularForm.eta (τ : ℂ) ^ qhrEtaExp b x t *
    (∏ α ∈ qhrZeroPosRootsFinset b x, ModularForm.mumfordTheta 1 1 τ (α.1 h'.1)) *
    (∏ α ∈ qhrBalancedHalfSubset t, ModularForm.mumfordTheta a b' τ (α.1 h'.1))

theorem qhrDenomParam_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) (a b' : ℤ) (c_t : ℂ) :
    qhrDenomParam b x t a b' c_t = fun (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f)
      (tParam : ℂ) ↦
      cexp (c_t * π * I * tParam) * ModularForm.eta (τ : ℂ) ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, ModularForm.mumfordTheta 1 1 τ (α.1 h'.1)) *
        (∏ α ∈ qhrBalancedHalfSubset t, ModularForm.mumfordTheta a b' τ (α.1 h'.1)) := by rfl

@[simp]
theorem qhrDenomParam_apply (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) (a b' : ℤ) (c_t : ℂ)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomParam b x t a b' c_t τ h' tParam =
      cexp (c_t * π * I * tParam) * ModularForm.eta (τ : ℂ) ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, ModularForm.mumfordTheta 1 1 τ (α.1 h'.1)) *
        (∏ α ∈ qhrBalancedHalfSubset t, ModularForm.mumfordTheta a b' τ (α.1 h'.1)) := by rfl

/-- Wakimoto-normalized QHR denominator `\overset{w}{R}^{(+)}`. -/
def qhrDenomPlus (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    ℍ → LieAlgebra.cartanCentralizer H f → ℂ → ℂ :=
  qhrDenomParam b x t 0 1
    (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) / 2)

/-- Wakimoto-normalized QHR denominator `\overset{w}{R}^{(-)}`. -/
def qhrDenomMinus (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    ℍ → LieAlgebra.cartanCentralizer H f → ℂ → ℂ :=
  qhrDenomParam b x t 0 0
    (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) / 2)

/-- Wakimoto-normalized QHR denominator `\overset{w}{R}^{(*)}`. -/
def qhrDenomStar (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    ℍ → LieAlgebra.cartanCentralizer H f → ℂ → ℂ :=
  qhrDenomParam b x t 1 0
    (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) / 2)

theorem qhrDenomPlus_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    qhrDenomPlus b x t = qhrDenomParam b x t 0 1
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
        2) := by rfl

theorem qhrDenomMinus_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    qhrDenomMinus b x t = qhrDenomParam b x t 0 0
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
        2) := by rfl

theorem qhrDenomStar_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    qhrDenomStar b x t = qhrDenomParam b x t 1 0
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
        2) := by rfl

@[simp]
theorem qhrDenomPlus_apply (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomPlus b x t τ h' tParam = qhrDenomParam b x t 0 1
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
        2) τ h' tParam := by rfl

@[simp]
theorem qhrDenomMinus_apply (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomMinus b x t τ h' tParam = qhrDenomParam b x t 0 0
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
        2) τ h' tParam := by rfl

@[simp]
theorem qhrDenomStar_apply (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomStar b x t τ h' tParam = qhrDenomParam b x t 1 0
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
        2) τ h' tParam := by rfl

private theorem qhrDenomParam_eq_extended (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H)
    {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) (a b' : ℤ)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomParam b x t a b'
        (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
          2) τ h' tParam =
      extendedEta τ tParam ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, extendedMumfordTheta 1 1 τ (α.1 h'.1) tParam) *
        (∏ α ∈ qhrBalancedHalfSubset t, extendedMumfordTheta a b' τ (α.1 h'.1) tParam) := by
  rw [qhrDenomParam_apply, extendedEta_apply, mul_zpow, ← Complex.exp_int_mul]
  simp only [extendedMumfordTheta_apply, Finset.prod_mul_distrib, Finset.prod_const,
    ← Complex.exp_nat_mul]
  have hcent := LieAlgebra.sl2Grading_finrank_centralizer t
  have hzero := LieAlgebra.sl2Grading_finrank_zero_eq b x
  have hhalf := LieAlgebra.sl2Grading_finrank_half_eq H x
  have hcard := two_mul_card_qhrBalancedHalfSubset t
  have hcard0 := card_qhrZeroPosRootsFinset b x
  have hexp_eq :
      (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) /
          2) * π * I * tParam =
        (qhrEtaExp b x t : ℂ) * (π * I * tParam) +
          ((qhrZeroPosRootsFinset b x).card : ℂ) * (2 * π * I * tParam) +
          ((qhrBalancedHalfSubset t).card : ℂ) * (2 * π * I * tParam) := by
    have hnat : Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) =
        2 * Module.finrank ℂ H + 2 * (qhrZeroPosRootsFinset b x).card +
          2 * (qhrBalancedHalfSubset t).card := by
      omega
    rw [hnat, qhrEtaExp_def, ← hcard0]
    push_cast
    ring
  calc
    cexp ((((Module.finrank ℂ H +
          Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) / 2) * π * I * tParam) *
        eta (τ : ℂ) ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
        (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta a b' τ (α.1 h'.1))
      = (cexp ((qhrEtaExp b x t : ℂ) * (π * I * tParam)) *
          cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (2 * π * I * tParam)) *
          cexp (((qhrBalancedHalfSubset t).card : ℂ) * (2 * π * I * tParam))) *
        eta (τ : ℂ) ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
        (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta a b' τ (α.1 h'.1)) := by
          rw [hexp_eq, Complex.exp_add, Complex.exp_add]
    _ = _ := by ring

/-- Extended-theta factorization of `qhrDenomPlus`. -/
theorem qhrDenomPlus_eq_extended (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomPlus b x t τ h' tParam =
      extendedEta τ tParam ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, extendedMumfordTheta 1 1 τ (α.1 h'.1) tParam) *
        (∏ α ∈ qhrBalancedHalfSubset t, extendedMumfordTheta 0 1 τ (α.1 h'.1) tParam) :=
  qhrDenomParam_eq_extended b x t 0 1 τ h' tParam

/-- Extended-theta factorization of `qhrDenomMinus`. -/
theorem qhrDenomMinus_eq_extended (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomMinus b x t τ h' tParam =
      extendedEta τ tParam ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, extendedMumfordTheta 1 1 τ (α.1 h'.1) tParam) *
        (∏ α ∈ qhrBalancedHalfSubset t, extendedMumfordTheta 0 0 τ (α.1 h'.1) tParam) :=
  qhrDenomParam_eq_extended b x t 0 0 τ h' tParam

/-- Extended-theta factorization of `qhrDenomStar`. -/
theorem qhrDenomStar_eq_extended (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    qhrDenomStar b x t τ h' tParam =
      extendedEta τ tParam ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, extendedMumfordTheta 1 1 τ (α.1 h'.1) tParam) *
        (∏ α ∈ qhrBalancedHalfSubset t, extendedMumfordTheta 1 0 τ (α.1 h'.1) tParam) :=
  qhrDenomParam_eq_extended b x t 1 0 τ h' tParam

/-- The exact quadratic form making the Wakimoto-normalized denominators covariant under
`kacSlash`: `Q_printed(h') = (4 / (dim H + dim 𝔤^f)) Q_w(h')`. -/
def qhrPrintedQuadForm (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) (f : L)
    (h' : LieAlgebra.cartanCentralizer H f) : ℂ :=
  (4 / ((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ)) *
    qhrQuadForm b x h'

theorem qhrPrintedQuadForm_def (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) (f : L) :
    qhrPrintedQuadForm b x f = fun h' : LieAlgebra.cartanCentralizer H f ↦
      (4 / ((Module.finrank ℂ H +
        Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ)) *
        qhrQuadForm b x h' := by rfl

@[simp]
theorem qhrPrintedQuadForm_apply (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) (f : L)
    (h' : LieAlgebra.cartanCentralizer H f) :
    qhrPrintedQuadForm b x f h' =
      (4 / ((Module.finrank ℂ H +
        Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ)) *
        qhrQuadForm b x h' := by rfl

theorem qhrPrintedQuadForm_smul (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) (f : L)
    (c : ℂ) (h' : LieAlgebra.cartanCentralizer H f) :
    qhrPrintedQuadForm b x f (c • h') = c ^ 2 * qhrPrintedQuadForm b x f h' := by
  rw [qhrPrintedQuadForm_apply, qhrPrintedQuadForm_apply, qhrQuadForm_smul]
  ring

/-! #### General `kacSlash` transformations for `qhrDenomParam` and Lemma 4.1 -/

omit [LieAlgebra.IsKilling ℂ L] [LieModule.IsTriangularizable ℂ H L] in
private theorem root_apply_smul_cartanCentralizer {f : L} (α : H.root) (c : ℂ)
    (h' : LieAlgebra.cartanCentralizer H f) :
    α.1 (c • h').1 = c * α.1 h'.1 := by
  change α.1 (c • h'.1) = c * α.1 h'.1
  rw [← LieModule.Weight.toLinear_apply, map_smul, LieModule.Weight.toLinear_apply, smul_eq_mul]

/-- Modular `S`-transformation of `qhrDenomParam` for any `c_t ≠ 0` and `a, b' ∈ {0, 1}` at
quadratic form `Q(h') = (2 / c_t) Q_w(h')` and weight `dim H`. -/
theorem qhrDenomParam_kacSlash_S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) {a b' : ℤ} (ha : a = 0 ∨ a = 1) (hb : b' = 0 ∨ b' = 1)
    {c_t : ℂ} (hc : c_t ≠ 0) (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (fun v ↦ (2 / c_t) * qhrQuadForm b x v) ModularGroup.S
        (qhrDenomParam b x t a b' c_t) τ h' tParam =
      cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
        ((-I : ℂ) ^ (a * b')) ^ (qhrBalancedHalfSubset t).card *
        qhrDenomParam b x t b' a c_t τ h' tParam := by
  rw [kacSlash_S, qhrDenomParam_apply, qhrDenomParam_apply]
  have hwt : -((Module.finrank ℂ H : ℂ) / 2) * Complex.log (τ : ℂ) =
      (qhrEtaExp b x t : ℂ) * (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) +
        ((qhrZeroPosRootsFinset b x).card : ℂ) * (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) +
        ((qhrBalancedHalfSubset t).card : ℂ) * (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) := by
    rw [← qhrWeight_eq b x t]; ring
  have hlog : cexp (-((Module.finrank ℂ H : ℂ) / 2) * Complex.log (τ : ℂ)) =
      cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) ^ qhrEtaExp b x t *
        (∏ _α ∈ qhrZeroPosRootsFinset b x, cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))) *
        (∏ _α ∈ qhrBalancedHalfSubset t, cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))) := by
    rw [hwt, Complex.exp_add, Complex.exp_add, ← Complex.exp_int_mul, Finset.prod_const,
      Finset.prod_const, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have heta :
      cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) ^ qhrEtaExp b x t *
          eta (ModularGroup.S • τ : ℍ) ^ qhrEtaExp b x t =
        cexp ((qhrEtaExp b x t : ℂ) * (-π * I / 4)) * eta (τ : ℂ) ^ qhrEtaExp b x t := by
    rw [← mul_zpow, eta_S, mul_zpow, ← Complex.exp_int_mul]
  have hprod0 :
      (∏ _α ∈ qhrZeroPosRootsFinset b x, cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))) *
          (∏ α ∈ qhrZeroPosRootsFinset b x,
            mumfordTheta 1 1 (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1)) =
        cexp (π * I * (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) / (τ : ℂ)) *
          cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (-3 * π * I / 4)) *
          (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ α ∈ qhrZeroPosRootsFinset b x,
        cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
            mumfordTheta 1 1 (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1) =
          cexp (π * I * (α.1 h'.1) ^ 2 / (τ : ℂ)) * cexp (-3 * π * I / 4) *
            mumfordTheta 1 1 τ (α.1 h'.1) := fun α _ ↦ by
      rw [root_apply_smul_cartanCentralizer, mumfordTheta_S (Or.inr rfl) (Or.inr rfl)]
      have hnegI : cexp (-π * I / 4) * (-I : ℂ) ^ ((1 : ℤ) * 1) = cexp (-3 * π * I / 4) := by
        simp only [mul_one, zpow_one]
        have hI : (-I : ℂ) = cexp (-π * I / 2) := by
          rw [show -π * I / 2 = -((π / 2 : ℂ) * I) by ring, Complex.exp_neg,
            Complex.exp_pi_div_two_mul_I, inv_I]
        rw [hI, ← Complex.exp_add]; congr 1; ring
      calc
        cexp (π * I * (α.1 h'.1) ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I : ℂ) ^ ((1 : ℤ) * 1) *
            mumfordTheta 1 1 τ (α.1 h'.1)
          = cexp (π * I * (α.1 h'.1) ^ 2 / (τ : ℂ)) *
              (cexp (-π * I / 4) * (-I : ℂ) ^ ((1 : ℤ) * 1)) * mumfordTheta 1 1 τ (α.1 h'.1) := by
            ring
        _ = _ := by rw [hnegI]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Complex.exp_sum, Finset.prod_const, ← Complex.exp_nat_mul]
    congr 2; congr 1
    rw [Finset.mul_sum, Finset.sum_div]
  have hprodHalf :
      (∏ _α ∈ qhrBalancedHalfSubset t, cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))) *
          (∏ α ∈ qhrBalancedHalfSubset t,
            mumfordTheta a b' (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1)) =
        cexp (π * I * (∑ α ∈ qhrBalancedHalfSubset t, (α.1 h'.1) ^ 2) / (τ : ℂ)) *
          cexp (((qhrBalancedHalfSubset t).card : ℂ) * (-π * I / 4)) *
          ((-I : ℂ) ^ (a * b')) ^ (qhrBalancedHalfSubset t).card *
          (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta b' a τ (α.1 h'.1)) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ α ∈ qhrBalancedHalfSubset t,
        cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
            mumfordTheta a b' (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1) =
          cexp (π * I * (α.1 h'.1) ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I : ℂ) ^ (a * b') *
            mumfordTheta b' a τ (α.1 h'.1) := fun α _ ↦ by
      rw [root_apply_smul_cartanCentralizer, mumfordTheta_S ha hb]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.prod_const, Finset.prod_const,
      ← Complex.exp_nat_mul]
    congr 3; congr 1
    rw [Finset.mul_sum, Finset.sum_div]
  have hquad_cancel :
      cexp (c_t * π * I * (tParam - (2 / c_t) * qhrQuadForm b x h' / (2 * (τ : ℂ)))) *
          cexp (π * I * (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) / (τ : ℂ)) *
          cexp (π * I * (∑ α ∈ qhrBalancedHalfSubset t, (α.1 h'.1) ^ 2) / (τ : ℂ)) =
        cexp (c_t * π * I * tParam) := by
    rw [← Complex.exp_add, ← Complex.exp_add, qhrQuadForm_eq_balanced b x t h']
    congr 1
    field_simp [hc, τ.ne_zero]
    ring
  have hphase :
      cexp ((qhrEtaExp b x t : ℂ) * (-π * I / 4)) *
          cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (-3 * π * I / 4)) *
          cexp (((qhrBalancedHalfSubset t).card : ℂ) * (-π * I / 4)) =
        cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [LieAlgebra.sl2Grading_finrank_zero_eq b x, qhrEtaExp_def, card_qhrZeroPosRootsFinset]
    push_cast
    ring
  calc
    cexp (-((Module.finrank ℂ H : ℂ) / 2) * Complex.log (τ : ℂ)) *
        (cexp (c_t * π * I * (tParam - (2 / c_t) * qhrQuadForm b x h' / (2 * (τ : ℂ)))) *
          eta (ModularGroup.S • τ : ℍ) ^ qhrEtaExp b x t *
          (∏ α ∈ qhrZeroPosRootsFinset b x,
            mumfordTheta 1 1 (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1)) *
          (∏ α ∈ qhrBalancedHalfSubset t,
            mumfordTheta a b' (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1)))
      = cexp (c_t * π * I * (tParam - (2 / c_t) * qhrQuadForm b x h' / (2 * (τ : ℂ)))) *
          (cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) ^ qhrEtaExp b x t *
            eta (ModularGroup.S • τ : ℍ) ^ qhrEtaExp b x t) *
          ((∏ _α ∈ qhrZeroPosRootsFinset b x, cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))) *
            (∏ α ∈ qhrZeroPosRootsFinset b x,
              mumfordTheta 1 1 (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1))) *
          ((∏ _α ∈ qhrBalancedHalfSubset t, cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))) *
            (∏ α ∈ qhrBalancedHalfSubset t,
              mumfordTheta a b' (ModularGroup.S • τ) (α.1 ((τ : ℂ)⁻¹ • h').1))) := by
        rw [hlog]; ring
    _ = (cexp (c_t * π * I * (tParam - (2 / c_t) * qhrQuadForm b x h' / (2 * (τ : ℂ)))) *
          cexp (π * I * (∑ α ∈ qhrZeroPosRootsFinset b x, (α.1 h'.1) ^ 2) / (τ : ℂ)) *
          cexp (π * I * (∑ α ∈ qhrBalancedHalfSubset t, (α.1 h'.1) ^ 2) / (τ : ℂ))) *
        (cexp ((qhrEtaExp b x t : ℂ) * (-π * I / 4)) *
          cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (-3 * π * I / 4)) *
          cexp (((qhrBalancedHalfSubset t).card : ℂ) * (-π * I / 4))) *
        ((-I : ℂ) ^ (a * b')) ^ (qhrBalancedHalfSubset t).card *
        eta (τ : ℂ) ^ qhrEtaExp b x t *
        (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
        (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta b' a τ (α.1 h'.1)) := by
        rw [heta, hprod0, hprodHalf]; ring
    _ = _ := by rw [hquad_cancel, hphase]; ring

/-- Modular `T`-transformation of `qhrDenomParam` for any `a ∈ {0, 1}`, `b' : ℤ`, `c_t : ℂ`, and
quadratic form `Q`. -/
theorem qhrDenomParam_kacSlash_T (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) {a : ℤ} (ha : a = 0 ∨ a = 1) (b' : ℤ) (c_t : ℂ)
    (Q : LieAlgebra.cartanCentralizer H f → ℂ)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) Q ModularGroup.T (qhrDenomParam b x t a b' c_t) τ h' tParam =
      if a = 0 then
        cexp (π * I / 24 *
            (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
              (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) *
          qhrDenomParam b x t 0 (1 - b') c_t τ h' tParam
      else
        cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) *
          qhrDenomParam b x t a b' c_t τ h' tParam := by
  rw [kacSlash_T, qhrDenomParam_apply, eta_T, mul_zpow, ← Complex.exp_int_mul]
  have hprod0 :
      (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 ((1 : ℝ) +ᵥ τ) (α.1 h'.1)) =
        cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4)) *
          ∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1) := by
    have hterm : ∀ α ∈ qhrZeroPosRootsFinset b x,
        mumfordTheta 1 1 ((1 : ℝ) +ᵥ τ) (α.1 h'.1) =
          cexp (π * I / 4) * mumfordTheta 1 1 τ (α.1 h'.1) := fun α _ ↦ by
      simpa using mumfordTheta_T (Or.inr rfl) 1 τ (α.1 h'.1)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      ← Complex.exp_nat_mul]
  rw [hprod0]
  have hcent := LieAlgebra.sl2Grading_finrank_centralizer t
  have hzero := LieAlgebra.sl2Grading_finrank_zero_eq b x
  have hhalf := LieAlgebra.sl2Grading_finrank_half_eq H x
  have hcard := two_mul_card_qhrBalancedHalfSubset t
  have hcard0 := card_qhrZeroPosRootsFinset b x
  rcases ha with rfl | rfl
  · simp only [↓reduceIte, qhrDenomParam_apply]
    have hprodHalf :
        (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 0 b' ((1 : ℝ) +ᵥ τ) (α.1 h'.1)) =
          ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 0 (1 - b') τ (α.1 h'.1) :=
      Finset.prod_congr rfl fun α _ ↦ by simpa using mumfordTheta_T (Or.inl rfl) b' τ (α.1 h'.1)
    rw [hprodHalf]
    have hphase :
        cexp ((qhrEtaExp b x t : ℂ) * (π * I / 12)) *
            cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4)) =
          cexp (π * I / 24 *
            (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
              (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      have h1 : (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) =
          (Module.finrank ℂ H : ℂ) + 2 * ((qhrZeroPosRootsFinset b x).card : ℂ) := by
        rw [hzero, ← hcard0]; push_cast; ring
      have h2 : (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) =
          (Module.finrank ℂ H : ℂ) + 2 * ((qhrZeroPosRootsFinset b x).card : ℂ) +
            2 * ((qhrBalancedHalfSubset t).card : ℂ) := by
        have hnat : Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) =
            Module.finrank ℂ H + 2 * (qhrZeroPosRootsFinset b x).card +
              2 * (qhrBalancedHalfSubset t).card := by
          omega
        rw [hnat]; push_cast; ring
      rw [h1, h2, qhrEtaExp_def, ← hcard0]
      push_cast
      ring
    calc
      cexp (c_t * π * I * tParam) *
          (cexp ((qhrEtaExp b x t : ℂ) * (π * I / 12)) * eta (τ : ℂ) ^ qhrEtaExp b x t) *
          (cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4)) *
            ∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
          ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 0 (1 - b') τ (α.1 h'.1)
        = (cexp ((qhrEtaExp b x t : ℂ) * (π * I / 12)) *
            cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4))) *
          (cexp (c_t * π * I * tParam) * eta (τ : ℂ) ^ qhrEtaExp b x t *
            (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
            ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 0 (1 - b') τ (α.1 h'.1)) := by ring
      _ = _ := by rw [hphase]
  · simp only [one_ne_zero, ↓reduceIte, qhrDenomParam_apply]
    have hprodHalf :
        (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 1 b' ((1 : ℝ) +ᵥ τ) (α.1 h'.1)) =
          cexp (((qhrBalancedHalfSubset t).card : ℂ) * (π * I / 4)) *
            ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 1 b' τ (α.1 h'.1) := by
      have hterm : ∀ α ∈ qhrBalancedHalfSubset t,
          mumfordTheta 1 b' ((1 : ℝ) +ᵥ τ) (α.1 h'.1) =
            cexp (π * I / 4) * mumfordTheta 1 b' τ (α.1 h'.1) := fun α _ ↦ by
        simpa using mumfordTheta_T (Or.inr rfl) b' τ (α.1 h'.1)
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        ← Complex.exp_nat_mul]
    rw [hprodHalf]
    have hphase :
        cexp ((qhrEtaExp b x t : ℂ) * (π * I / 12)) *
            cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4)) *
            cexp (((qhrBalancedHalfSubset t).card : ℂ) * (π * I / 4)) =
          cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hnat : Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) =
          Module.finrank ℂ H + 2 * (qhrZeroPosRootsFinset b x).card +
            2 * (qhrBalancedHalfSubset t).card := by
        omega
      rw [hnat, qhrEtaExp_def, ← hcard0]
      push_cast
      ring
    calc
      cexp (c_t * π * I * tParam) *
          (cexp ((qhrEtaExp b x t : ℂ) * (π * I / 12)) * eta (τ : ℂ) ^ qhrEtaExp b x t) *
          (cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4)) *
            ∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
          (cexp (((qhrBalancedHalfSubset t).card : ℂ) * (π * I / 4)) *
            ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 1 b' τ (α.1 h'.1))
        = (cexp ((qhrEtaExp b x t : ℂ) * (π * I / 12)) *
            cexp (((qhrZeroPosRootsFinset b x).card : ℂ) * (π * I / 4)) *
            cexp (((qhrBalancedHalfSubset t).card : ℂ) * (π * I / 4))) *
          (cexp (c_t * π * I * tParam) * eta (τ : ℂ) ^ qhrEtaExp b x t *
            (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1)) *
            ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta 1 b' τ (α.1 h'.1)) := by ring
      _ = _ := by rw [hphase]

/-- Modular `ST2S`-transformation of `qhrDenomParam` for any `c_t ≠ 0` and `a, b' ∈ {0, 1}` at
quadratic form `Q(h') = (2 / c_t) Q_w(h')` and weight `dim H`. -/
theorem qhrDenomParam_kacSlash_ST2S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H)
    {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) {a b' : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b' = 0 ∨ b' = 1) {c_t : ℂ} (hc : c_t ≠ 0)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (fun v ↦ (2 / c_t) * qhrQuadForm b x v) ModularGroup.ST2S
        (qhrDenomParam b x t a b' c_t) τ h' tParam =
      if b' = 0 then
        cexp (-π * I / 12 *
            ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) +
              3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
          qhrDenomParam b x t a 0 c_t τ h' tParam
      else
        cexp (π * I / 6 *
            ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) -
              3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
          ((-1 : ℂ) ^ a) ^ (qhrBalancedHalfSubset t).card *
          qhrDenomParam b x t a 1 c_t τ h' tParam := by
  let Q : LieAlgebra.cartanCentralizer H f → ℂ := fun v ↦ (2 / c_t) * qhrQuadForm b x v
  have hQ : ∀ (c : ℂ) (v : LieAlgebra.cartanCentralizer H f), Q (c • v) = c ^ 2 * Q v :=
    fun c v ↦ by simp only [Q, qhrQuadForm_smul]; ring
  have hS1 : kacSlash (Module.finrank ℂ H) Q ModularGroup.S (qhrDenomParam b x t a b' c_t) =
      (cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
          ((-I : ℂ) ^ (a * b')) ^ (qhrBalancedHalfSubset t).card) •
        qhrDenomParam b x t b' a c_t := by
    ext τ' v' t'
    simpa [Q, smul_eq_mul, mul_assoc] using qhrDenomParam_kacSlash_S b x t ha hb hc τ' v' t'
  have hS2 : kacSlash (Module.finrank ℂ H) Q ModularGroup.S (qhrDenomParam b x t b' a c_t) =
      (cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
          ((-I : ℂ) ^ (b' * a)) ^ (qhrBalancedHalfSubset t).card) •
        qhrDenomParam b x t a b' c_t := by
    ext τ' v' t'
    simpa [Q, smul_eq_mul, mul_assoc] using qhrDenomParam_kacSlash_S b x t hb ha hc τ' v' t'
  have hT2_eq : ModularGroup.T ^ (2 : ℕ) = ModularGroup.T ^ (1 : ℤ) * ModularGroup.T := by
    rw [zpow_one, sq]
  rcases hb with rfl | rfl
  · simp only [↓reduceIte]
    have hT1 : kacSlash (Module.finrank ℂ H) Q ModularGroup.T (qhrDenomParam b x t 0 a c_t) =
        cexp (π * I / 24 *
            (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
              (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) •
          qhrDenomParam b x t 0 (1 - a) c_t := by
      ext τ' v' t'
      simpa using qhrDenomParam_kacSlash_T b x t (Or.inl rfl) a c_t Q τ' v' t'
    have hT2 : kacSlash (Module.finrank ℂ H) Q ModularGroup.T
          (qhrDenomParam b x t 0 (1 - a) c_t) =
        cexp (π * I / 24 *
            (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
              (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) •
          qhrDenomParam b x t 0 a c_t := by
      ext τ' v' t'
      simpa [sub_sub_cancel] using
        qhrDenomParam_kacSlash_T b x t (Or.inl rfl) (1 - a) c_t Q τ' v' t'
    have hTsq : kacSlash (Module.finrank ℂ H) Q (ModularGroup.T ^ 2)
          (qhrDenomParam b x t 0 a c_t) =
        (cexp (π * I / 24 *
            (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
              (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) *
          cexp (π * I / 24 *
            (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
              (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)))) •
          qhrDenomParam b x t 0 a c_t := by
      rw [hT2_eq, kacSlash_T_zpow_mul _ hQ, zpow_one, hT1, kacSlash_smul, hT2, smul_smul]
    have hfn : kacSlash (Module.finrank ℂ H) Q ModularGroup.ST2S (qhrDenomParam b x t a 0 c_t) =
        cexp (-π * I / 12 *
            ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) +
              3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) •
          qhrDenomParam b x t a 0 c_t := by
      rw [ModularGroup.ST2S_def, kacSlash_S_mul_T_sq_mul_S _ hQ, hS1, kacSlash_smul, hTsq,
        smul_smul, kacSlash_smul, hS2, smul_smul]
      congr 1
      simp only [mul_zero, zero_mul, zpow_zero, one_pow, mul_one]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    exact congrFun (congrFun (congrFun hfn τ) h') tParam
  · simp only [one_ne_zero, ↓reduceIte]
    have hT1 : kacSlash (Module.finrank ℂ H) Q ModularGroup.T (qhrDenomParam b x t 1 a c_t) =
        cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) •
          qhrDenomParam b x t 1 a c_t := by
      ext τ' v' t'
      simpa using qhrDenomParam_kacSlash_T b x t (Or.inr rfl) a c_t Q τ' v' t'
    have hTsq : kacSlash (Module.finrank ℂ H) Q (ModularGroup.T ^ 2)
          (qhrDenomParam b x t 1 a c_t) =
        (cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) *
          cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) •
          qhrDenomParam b x t 1 a c_t := by
      rw [hT2_eq, kacSlash_T_zpow_mul _ hQ, zpow_one, hT1, kacSlash_smul, hT1, smul_smul]
    have hfn : kacSlash (Module.finrank ℂ H) Q ModularGroup.ST2S (qhrDenomParam b x t a 1 c_t) =
        (cexp (π * I / 6 *
            ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) -
              3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
          ((-1 : ℂ) ^ a) ^ (qhrBalancedHalfSubset t).card) •
          qhrDenomParam b x t a 1 c_t := by
      rw [ModularGroup.ST2S_def, kacSlash_S_mul_T_sq_mul_S _ hQ, hS1, kacSlash_smul, hTsq,
        smul_smul, kacSlash_smul, hS2, smul_smul]
      congr 1
      have hnegI : ((-I : ℂ) ^ (a * 1)) ^ (qhrBalancedHalfSubset t).card *
          ((-I : ℂ) ^ (1 * a)) ^ (qhrBalancedHalfSubset t).card =
          ((-1 : ℂ) ^ a) ^ (qhrBalancedHalfSubset t).card := by
        rw [← mul_pow, mul_one, one_mul, ← zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
          show a + a = 2 * a by ring, zpow_mul]
        norm_num [Complex.I_sq]
      calc
        cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
            ((-I : ℂ) ^ (a * 1)) ^ (qhrBalancedHalfSubset t).card *
          (cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) *
            cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) *
          (cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
            ((-I : ℂ) ^ (1 * a)) ^ (qhrBalancedHalfSubset t).card)
          = (cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
              cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) *
              cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) *
              cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
            (((-I : ℂ) ^ (a * 1)) ^ (qhrBalancedHalfSubset t).card *
              ((-I : ℂ) ^ (1 * a)) ^ (qhrBalancedHalfSubset t).card) := by ring
        _ = _ := by
          rw [hnegI, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; ring
    have hres := congrFun (congrFun (congrFun hfn τ) h') tParam
    simpa only [Q, Pi.smul_apply, smul_eq_mul, mul_assoc] using hres

/-- Action of `-1 ∈ SL(2, ℤ)` on `qhrDenomParam` for any `a, b' : ℤ`, `c_t : ℂ`, and quadratic
form `Q`. -/
theorem qhrDenomParam_kacSlash_neg_one (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H)
    {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) (a b' : ℤ) (c_t : ℂ)
    (Q : LieAlgebra.cartanCentralizer H f → ℂ)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) Q (-1 : SL(2, ℤ)) (qhrDenomParam b x t a b' c_t) τ h' tParam =
      cexp (-π * I * (Module.finrank ℂ H : ℂ) / 2) *
        (-1 : ℂ) ^ (qhrZeroPosRootsFinset b x).card *
        ((-1 : ℂ) ^ (a * b')) ^ (qhrBalancedHalfSubset t).card *
        qhrDenomParam b x t a b' c_t τ h' tParam := by
  rw [kacSlash_apply]
  have h10 : (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℂ) = 0 := by simp
  have hdenom : denom (-1 : SL(2, ℤ)) τ = -1 := by
    simp [UpperHalfPlane.denom]
  have hsmul : (-1 : SL(2, ℤ)) • τ = τ := by
    ext
    rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  rw [h10, hdenom, hsmul, zero_mul, zero_div, sub_zero, inv_neg, inv_one, neg_one_smul,
    Complex.log_neg_one, qhrDenomParam_apply, qhrDenomParam_apply]
  have hprod0 :
      (∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 (-h').1)) =
        (-1 : ℂ) ^ (qhrZeroPosRootsFinset b x).card *
          ∏ α ∈ qhrZeroPosRootsFinset b x, mumfordTheta 1 1 τ (α.1 h'.1) := by
    have hterm : ∀ α ∈ qhrZeroPosRootsFinset b x,
        mumfordTheta 1 1 τ (α.1 (-h').1) = (-1 : ℂ) * mumfordTheta 1 1 τ (α.1 h'.1) :=
      fun α _ ↦ by
        rw [← neg_one_smul ℂ h', root_apply_smul_cartanCentralizer, neg_one_mul,
          mumfordTheta_neg_z]
        simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  have hprodHalf :
      (∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta a b' τ (α.1 (-h').1)) =
        ((-1 : ℂ) ^ (a * b')) ^ (qhrBalancedHalfSubset t).card *
          ∏ α ∈ qhrBalancedHalfSubset t, mumfordTheta a b' τ (α.1 h'.1) := by
    have hterm : ∀ α ∈ qhrBalancedHalfSubset t,
        mumfordTheta a b' τ (α.1 (-h').1) =
          (-1 : ℂ) ^ (a * b') * mumfordTheta a b' τ (α.1 h'.1) := fun α _ ↦ by
      rw [← neg_one_smul ℂ h', root_apply_smul_cartanCentralizer, neg_one_mul, mumfordTheta_neg_z]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod0, hprodHalf]
  have hexp : -((Module.finrank ℂ H : ℂ) / 2) * (π * I) =
      -π * I * (Module.finrank ℂ H : ℂ) / 2 := by ring
  rw [hexp]
  ring

private theorem qhrPrintedQuadForm_eq_two_div (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (x : H) (f : L) :
    qhrPrintedQuadForm b x f =
      fun v ↦ (2 / (((Module.finrank ℂ H +
          Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) / 2)) *
        qhrQuadForm b x v := by
  funext v
  rw [qhrPrintedQuadForm_apply]
  congr 1
  ring

omit [LieAlgebra.IsKilling ℂ L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] in
private theorem half_rank_add_centralizer_ne_zero {x : H} {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f) :
    (((Module.finrank ℂ H + Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) / 2) ≠
      0 := by
  have hne : ((Module.finrank ℂ H +
      Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (finrank_cartan_add_centralizer_pos t))
  exact div_ne_zero hne two_ne_zero

/-- **Lemma 4.1, 1(i)**: `S`-transformation of `\overset{w}{R}^{(+)}`. -/
theorem qhrDenomPlus_kacSlash_S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.S
        (qhrDenomPlus b x t) τ h' tParam =
      cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
        qhrDenomStar b x t τ h' tParam := by
  rw [qhrPrintedQuadForm_eq_two_div, qhrDenomPlus_def, qhrDenomStar_def]
  simpa using qhrDenomParam_kacSlash_S b x t (Or.inl rfl) (Or.inr rfl)
    (half_rank_add_centralizer_ne_zero t) τ h' tParam

/-- **Lemma 4.1, 1(ii)**: `S`-transformation of `\overset{w}{R}^{(-)}`. -/
theorem qhrDenomMinus_kacSlash_S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.S
        (qhrDenomMinus b x t) τ h' tParam =
      cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
        qhrDenomMinus b x t τ h' tParam := by
  rw [qhrPrintedQuadForm_eq_two_div, qhrDenomMinus_def]
  simpa using qhrDenomParam_kacSlash_S b x t (Or.inl rfl) (Or.inl rfl)
    (half_rank_add_centralizer_ne_zero t) τ h' tParam

/-- **Lemma 4.1, 1(iii)**: `S`-transformation of `\overset{w}{R}^{(*)}`. -/
theorem qhrDenomStar_kacSlash_S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.S
        (qhrDenomStar b x t) τ h' tParam =
      cexp (-π * I / 4 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ)) *
        qhrDenomPlus b x t τ h' tParam := by
  rw [qhrPrintedQuadForm_eq_two_div, qhrDenomStar_def, qhrDenomPlus_def]
  simpa using qhrDenomParam_kacSlash_S b x t (Or.inr rfl) (Or.inl rfl)
    (half_rank_add_centralizer_ne_zero t) τ h' tParam

/-- **Lemma 4.1, 2(i)** (centralizer form): `T`-transformation of `\overset{w}{R}^{(+)}`. -/
theorem qhrDenomPlus_kacSlash_T' (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.T
        (qhrDenomPlus b x t) τ h' tParam =
      cexp (π * I / 24 *
          (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
            (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) *
        qhrDenomMinus b x t τ h' tParam := by
  rw [qhrDenomPlus_def, qhrDenomMinus_def]
  simpa using qhrDenomParam_kacSlash_T b x t (Or.inl rfl) 1 _ (qhrPrintedQuadForm b x f) τ h' tParam

/-- **Lemma 4.1, 2(i)** (graded form): `T`-transformation of `\overset{w}{R}^{(+)}`. -/
theorem qhrDenomPlus_kacSlash_T (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.T
        (qhrDenomPlus b x t) τ h' tParam =
      cexp (π * I / 24 *
          (2 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
            (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (2⁻¹ : ℂ)) : ℂ))) *
        qhrDenomMinus b x t τ h' tParam := by
  rw [qhrDenomPlus_kacSlash_T' b x t, LieAlgebra.sl2Grading_finrank_centralizer t]
  congr 2; push_cast; ring

/-- **Lemma 4.1, 2(ii)** (centralizer form): `T`-transformation of `\overset{w}{R}^{(-)}`. -/
theorem qhrDenomMinus_kacSlash_T' (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.T
        (qhrDenomMinus b x t) τ h' tParam =
      cexp (π * I / 24 *
          (3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
            (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ))) *
        qhrDenomPlus b x t τ h' tParam := by
  rw [qhrDenomMinus_def, qhrDenomPlus_def]
  simpa using qhrDenomParam_kacSlash_T b x t (Or.inl rfl) 0 _ (qhrPrintedQuadForm b x f) τ h' tParam

/-- **Lemma 4.1, 2(ii)** (graded form): `T`-transformation of `\overset{w}{R}^{(-)}`. -/
theorem qhrDenomMinus_kacSlash_T (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.T
        (qhrDenomMinus b x t) τ h' tParam =
      cexp (π * I / 24 *
          (2 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ) -
            (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (2⁻¹ : ℂ)) : ℂ))) *
        qhrDenomPlus b x t τ h' tParam := by
  rw [qhrDenomMinus_kacSlash_T' b x t, LieAlgebra.sl2Grading_finrank_centralizer t]
  congr 2; push_cast; ring

/-- **Lemma 4.1, 2(iii)**: `T`-transformation of `\overset{w}{R}^{(*)}`. -/
theorem qhrDenomStar_kacSlash_T (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.T
        (qhrDenomStar b x t) τ h' tParam =
      cexp (π * I / 12 * (Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ)) *
        qhrDenomStar b x t τ h' tParam := by
  rw [qhrDenomStar_def]
  simpa using qhrDenomParam_kacSlash_T b x t (Or.inr rfl) 0 _ (qhrPrintedQuadForm b x f) τ h' tParam

/-- **Lemma 4.1, 3(i)**: `ST2S`-transformation of `\overset{w}{R}^{(+)}`. -/
theorem qhrDenomPlus_kacSlash_ST2S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H) {e f : L}
    (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.ST2S
        (qhrDenomPlus b x t) τ h' tParam =
      cexp (π * I / 6 *
          ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) -
            3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
        qhrDenomPlus b x t τ h' tParam := by
  rw [qhrPrintedQuadForm_eq_two_div, qhrDenomPlus_def]
  simpa using qhrDenomParam_kacSlash_ST2S b x t (Or.inl rfl) (Or.inr rfl)
    (half_rank_add_centralizer_ne_zero t) τ h' tParam

/-- **Lemma 4.1, 3(ii)**: `ST2S`-transformation of `\overset{w}{R}^{(-)}`. -/
theorem qhrDenomMinus_kacSlash_ST2S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H)
    {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.ST2S
        (qhrDenomMinus b x t) τ h' tParam =
      cexp (-π * I / 12 *
          ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) +
            3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
        qhrDenomMinus b x t τ h' tParam := by
  rw [qhrPrintedQuadForm_eq_two_div, qhrDenomMinus_def]
  simpa using qhrDenomParam_kacSlash_ST2S b x t (Or.inl rfl) (Or.inl rfl)
    (half_rank_add_centralizer_ne_zero t) τ h' tParam

/-- `ST2S`-transformation of `\overset{w}{R}^{(*)}`. -/
theorem qhrDenomStar_kacSlash_ST2S (b : (LieAlgebra.IsKilling.rootSystem H).Base) (x : H)
    {e f : L} (t : IsSl2Triple ((2 : ℂ) • (x : L)) e f)
    (τ : ℍ) (h' : LieAlgebra.cartanCentralizer H f) (tParam : ℂ) :
    kacSlash (Module.finrank ℂ H) (qhrPrintedQuadForm b x f) ModularGroup.ST2S
        (qhrDenomStar b x t) τ h' tParam =
      cexp (-π * I / 12 *
          ((Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ f) : ℂ) +
            3 * (Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule x (0 : ℂ)) : ℂ))) *
        qhrDenomStar b x t τ h' tParam := by
  rw [qhrPrintedQuadForm_eq_two_div, qhrDenomStar_def]
  simpa using qhrDenomParam_kacSlash_ST2S b x t (Or.inr rfl) (Or.inl rfl)
    (half_rank_add_centralizer_ne_zero t) τ h' tParam

end GeneralQHR

/-! ### Part 2: Instantiation to Minimal Nilpotent `C₂⁽¹⁾` (Proposition 5.4) -/

section C2Minimal

attribute [local instance] isKilling_sp4 isLieAbelian_sp4Cartan isCartanSubalgebra_sp4Cartan
  isTriangularizable_sp4Cartan

/-- For the minimal `sl₂`-triple of `sp₄(ℂ)`, the Dedekind eta exponent vanishes. -/
theorem sp4Min_qhrEtaExp_eq_zero : qhrEtaExp sp4Base sp4MinX sp4MinTriple = 0 := by
  have h2 := two_mul_qhrEtaExp sp4Base sp4MinX sp4MinTriple
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer] at h2
  omega

/-- The general `W`-algebra quadratic form evaluates to `5 z²` at `sp4MinCartan z`. -/
theorem sp4Min_qhrQuadForm_eq (z : ℂ) :
    qhrQuadForm sp4Base sp4MinX (sp4MinCartan z) = 5 * z ^ 2 := by
  rw [qhrQuadForm_apply, qhrZeroPosRootsFinset_def]
  exact sp4Min_quadraticForm z

/-- The printed-normalization quadratic form evaluates to `(5/2) z²` at `sp4MinCartan z`. -/
theorem sp4Min_qhrPrintedQuadForm_eq (z : ℂ) :
    qhrPrintedQuadForm sp4Base sp4MinX sp4MinF (sp4MinCartan z) = (5 / 2 : ℂ) * z ^ 2 := by
  rw [qhrPrintedQuadForm_apply, finrank_sp4Cartan, sp4Min_finrank_centralizer,
    sp4Min_qhrQuadForm_eq]
  push_cast
  ring

private theorem sp4Min_qhrZeroPosRootsFinset_eq :
    qhrZeroPosRootsFinset sp4Base sp4MinX = {sp4Root_α₂} := by
  ext α
  simp [sp4Min_zeroPosRoots_eq]

private theorem sp4Min_balanced_halfProd {φ : ℂ → ℂ} (hφ : ∀ c : ℂ, φ (-c) = φ c) (z : ℂ) :
    ∏ α ∈ qhrBalancedHalfSubset sp4MinTriple, φ (α.1 (sp4MinCartan z).1) = φ z := by
  obtain ⟨S', σ', rfl, _, hsub, hcard, hmem, hinj, hneg⟩ := sp4Min_balanced_halfRoots
  rw [qhrHalfProd_eq_of_balanced sp4MinTriple hφ (sp4MinCartan z) hsub hcard hmem hinj
    (fun α hα ↦ hneg α hα (sp4MinCartan z).1
      (LieAlgebra.mem_cartanCentralizer_iff.mp (sp4MinCartan z).2)),
    Finset.prod_singleton, sp4Root_α₁₂_sp4MinCartan]

private theorem sp4Min_qhrDenomParam_eq {a b' : ℤ} (hab : a * b' = 0) (c_t : ℂ)
    (τ : ℍ) (z t : ℂ) :
    qhrDenomParam sp4Base sp4MinX sp4MinTriple a b' c_t τ (sp4MinCartan z) t =
      cexp (c_t * π * I * t) * mumfordTheta 1 1 τ (2 * z) * mumfordTheta a b' τ z := by
  rw [qhrDenomParam_apply, sp4Min_qhrEtaExp_eq_zero, zpow_zero, mul_one,
    sp4Min_qhrZeroPosRootsFinset_eq, Finset.prod_singleton, sp4Root_α₂_sp4MinCartan,
    sp4Min_balanced_halfProd (fun c ↦ by rw [mumfordTheta_neg_z, hab, zpow_zero, one_mul])]

private theorem sp4MinCartan_smul (c z : ℂ) :
    c • sp4MinCartan z = sp4MinCartan (c * z) := by
  apply Subtype.ext
  simp [sp4MinCartan_val, mul_smul]

private theorem kacSlash_comp_sp4MinCartan (ℓ : ℂ)
    {Q_h : LieAlgebra.cartanCentralizer sp4Cartan sp4MinF → ℂ} {Q_z : ℂ → ℂ}
    (hQ : ∀ z : ℂ, Q_h (sp4MinCartan z) = Q_z z) (A : SL(2, ℤ))
    (F : ℍ → LieAlgebra.cartanCentralizer sp4Cartan sp4MinF → ℂ → ℂ) (τ : ℍ) (z t : ℂ) :
    kacSlash ℓ Q_z A (fun τ' z' t' ↦ F τ' (sp4MinCartan z') t') τ z t =
      kacSlash ℓ Q_h A F τ (sp4MinCartan z) t := by
  rw [kacSlash_apply, kacSlash_apply, smul_eq_mul, sp4MinCartan_smul, hQ]

private theorem cexp_neg_pi_I : cexp (-π * I) = -1 := by
  rw [show -π * I = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private theorem cexp_neg_three_pi_I_div_two : cexp (-3 * π * I / 2) = I := by
  rw [show -3 * π * I / 2 = -(π * I) - (π / 2 : ℂ) * I by ring, Complex.exp_sub,
    show -(π * I) = -π * I by ring, cexp_neg_pi_I, Complex.exp_pi_div_two_mul_I, neg_div,
    one_div, inv_I, neg_neg]

/-! #### Printed-normalization `C₂` minimal QHR denominators (Proposition 5.4) -/

/-- Printed-normalization minimal `C₂` QHR denominator `\overset{w}{R}^{(+)}(τ, z, t)` with
`t`-factor `exp(4 π i t)`. -/
def c2MinPrintedQHRDenomPlus (τ : ℍ) (z t : ℂ) : ℂ :=
  qhrDenomPlus sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t

/-- Printed-normalization minimal `C₂` QHR denominator `\overset{w}{R}^{(-)}(τ, z, t)` with
`t`-factor `exp(4 π i t)`. -/
def c2MinPrintedQHRDenomMinus (τ : ℍ) (z t : ℂ) : ℂ :=
  qhrDenomMinus sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t

theorem c2MinPrintedQHRDenomPlus_def :
    c2MinPrintedQHRDenomPlus = fun (τ : ℍ) (z t : ℂ) ↦
      qhrDenomPlus sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t := by rfl

theorem c2MinPrintedQHRDenomMinus_def :
    c2MinPrintedQHRDenomMinus = fun (τ : ℍ) (z t : ℂ) ↦
      qhrDenomMinus sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t := by rfl

@[simp]
theorem c2MinPrintedQHRDenomPlus_apply (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomPlus τ z t =
      qhrDenomPlus sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t := by rfl

@[simp]
theorem c2MinPrintedQHRDenomMinus_apply (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomMinus τ z t =
      qhrDenomMinus sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t := by rfl

/-- **Proposition 5.4, 1(i)** (unextended form). -/
theorem c2MinPrintedQHRDenomPlus_eq (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomPlus τ z t =
      cexp (4 * π * I * t) * mumfordTheta 1 1 τ (2 * z) * mumfordTheta 0 1 τ z := by
  rw [c2MinPrintedQHRDenomPlus_apply, qhrDenomPlus_apply, sp4Min_qhrDenomParam_eq (by decide),
    finrank_sp4Cartan, sp4Min_finrank_centralizer]
  norm_num

/-- **Proposition 5.4, 1(i)** (extended-theta form). -/
theorem c2MinPrintedQHRDenomPlus_eq_extended (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomPlus τ z t =
      extendedMumfordTheta 1 1 τ (2 * z) t * extendedMumfordTheta 0 1 τ z t := by
  rw [c2MinPrintedQHRDenomPlus_eq, extendedMumfordTheta_apply, extendedMumfordTheta_apply]
  have hexp : cexp (4 * π * I * t) = cexp (2 * π * I * t) * cexp (2 * π * I * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- **Proposition 5.4, 1(ii)** (unextended form). -/
theorem c2MinPrintedQHRDenomMinus_eq (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomMinus τ z t =
      cexp (4 * π * I * t) * mumfordTheta 1 1 τ (2 * z) * mumfordTheta 0 0 τ z := by
  rw [c2MinPrintedQHRDenomMinus_apply, qhrDenomMinus_apply, sp4Min_qhrDenomParam_eq (by decide),
    finrank_sp4Cartan, sp4Min_finrank_centralizer]
  norm_num

/-- **Proposition 5.4, 1(ii)** (extended-theta form). -/
theorem c2MinPrintedQHRDenomMinus_eq_extended (τ : ℍ) (z t : ℂ) :
    c2MinPrintedQHRDenomMinus τ z t =
      extendedMumfordTheta 1 1 τ (2 * z) t * extendedMumfordTheta 0 0 τ z t := by
  rw [c2MinPrintedQHRDenomMinus_eq, extendedMumfordTheta_apply, extendedMumfordTheta_apply]
  have hexp : cexp (4 * π * I * t) = cexp (2 * π * I * t) * cexp (2 * π * I * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- **Proposition 5.4, 2(i)**: `ST2S`-transformation of `c2MinPrintedQHRDenomPlus`. -/
theorem c2MinPrintedQHRDenomPlus_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ (5 / 2 : ℂ) * w ^ 2) ModularGroup.ST2S c2MinPrintedQHRDenomPlus τ z t =
      -c2MinPrintedQHRDenomPlus τ z t := by
  rw [c2MinPrintedQHRDenomPlus_def,
    kacSlash_comp_sp4MinCartan 2 sp4Min_qhrPrintedQuadForm_eq]
  have h := qhrDenomPlus_kacSlash_ST2S sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  push_cast at h
  rw [h, show π * I / 6 * ((6 : ℂ) - 3 * 4) = -π * I by ring, cexp_neg_pi_I]
  ring

/-- **Proposition 5.4, 2(ii)**: `ST2S`-transformation of `c2MinPrintedQHRDenomMinus`. -/
theorem c2MinPrintedQHRDenomMinus_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ (5 / 2 : ℂ) * w ^ 2) ModularGroup.ST2S c2MinPrintedQHRDenomMinus τ z t =
      I * c2MinPrintedQHRDenomMinus τ z t := by
  rw [c2MinPrintedQHRDenomMinus_def,
    kacSlash_comp_sp4MinCartan 2 sp4Min_qhrPrintedQuadForm_eq]
  have h := qhrDenomMinus_kacSlash_ST2S sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  push_cast at h
  rw [h, show -π * I / 12 * ((6 : ℂ) + 3 * 4) = -3 * π * I / 2 by ring,
    cexp_neg_three_pi_I_div_two]

/-- **Proposition 5.4, 2(iii)** (`(+)` case): `T`-transformation of `c2MinPrintedQHRDenomPlus`. -/
theorem c2MinPrintedQHRDenomPlus_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ (5 / 2 : ℂ) * w ^ 2) ModularGroup.T c2MinPrintedQHRDenomPlus τ z t =
      cexp (π * I / 4) * c2MinPrintedQHRDenomMinus τ z t := by
  rw [c2MinPrintedQHRDenomPlus_def,
    kacSlash_comp_sp4MinCartan 2 sp4Min_qhrPrintedQuadForm_eq]
  have h := qhrDenomPlus_kacSlash_T' sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  push_cast at h
  rw [h, show π * I / 24 * (3 * (4 : ℂ) - 6) = π * I / 4 by ring]
  rfl

/-- **Proposition 5.4, 2(iii)** (`(-)` case): `T`-transformation of `c2MinPrintedQHRDenomMinus`. -/
theorem c2MinPrintedQHRDenomMinus_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ (5 / 2 : ℂ) * w ^ 2) ModularGroup.T c2MinPrintedQHRDenomMinus τ z t =
      cexp (π * I / 4) * c2MinPrintedQHRDenomPlus τ z t := by
  rw [c2MinPrintedQHRDenomMinus_def,
    kacSlash_comp_sp4MinCartan 2 sp4Min_qhrPrintedQuadForm_eq]
  have h := qhrDenomMinus_kacSlash_T' sp4Base sp4MinX sp4MinTriple τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  push_cast at h
  rw [h, show π * I / 24 * (3 * (4 : ℂ) - 6) = π * I / 4 by ring]
  rfl

/-! #### `C₂`-covariant minimal QHR denominators (`c_t = 5`, `Q(z) = 2 z² = |z α₂|²`) -/

/-- `C₂`-covariant minimal QHR denominator (`+` sector) with `t`-factor `exp(5 π i t)`,
transforming covariantly under the exact `C₂` inner product `Q(z) = 2 z²`. -/
def c2MinQHRDenomPlus (τ : ℍ) (z t : ℂ) : ℂ :=
  qhrDenomParam sp4Base sp4MinX sp4MinTriple 0 1 5 τ (sp4MinCartan z) t

/-- `C₂`-covariant minimal QHR denominator (`-` sector) with `t`-factor `exp(5 π i t)`,
transforming covariantly under the exact `C₂` inner product `Q(z) = 2 z²`. -/
def c2MinQHRDenomMinus (τ : ℍ) (z t : ℂ) : ℂ :=
  qhrDenomParam sp4Base sp4MinX sp4MinTriple 0 0 5 τ (sp4MinCartan z) t

theorem c2MinQHRDenomPlus_def :
    c2MinQHRDenomPlus = fun (τ : ℍ) (z t : ℂ) ↦
      qhrDenomParam sp4Base sp4MinX sp4MinTriple 0 1 5 τ (sp4MinCartan z) t := by rfl

theorem c2MinQHRDenomMinus_def :
    c2MinQHRDenomMinus = fun (τ : ℍ) (z t : ℂ) ↦
      qhrDenomParam sp4Base sp4MinX sp4MinTriple 0 0 5 τ (sp4MinCartan z) t := by rfl

@[simp]
theorem c2MinQHRDenomPlus_apply (τ : ℍ) (z t : ℂ) :
    c2MinQHRDenomPlus τ z t =
      qhrDenomParam sp4Base sp4MinX sp4MinTriple 0 1 5 τ (sp4MinCartan z) t := by rfl

@[simp]
theorem c2MinQHRDenomMinus_apply (τ : ℍ) (z t : ℂ) :
    c2MinQHRDenomMinus τ z t =
      qhrDenomParam sp4Base sp4MinX sp4MinTriple 0 0 5 τ (sp4MinCartan z) t := by rfl

/-- Explicit theta-product formula for `c2MinQHRDenomPlus`. -/
theorem c2MinQHRDenomPlus_eq (τ : ℍ) (z t : ℂ) :
    c2MinQHRDenomPlus τ z t =
      cexp (5 * π * I * t) * mumfordTheta 1 1 τ (2 * z) * mumfordTheta 0 1 τ z :=
  sp4Min_qhrDenomParam_eq (by decide) 5 τ z t

/-- Explicit theta-product formula for `c2MinQHRDenomMinus`. -/
theorem c2MinQHRDenomMinus_eq (τ : ℍ) (z t : ℂ) :
    c2MinQHRDenomMinus τ z t =
      cexp (5 * π * I * t) * mumfordTheta 1 1 τ (2 * z) * mumfordTheta 0 0 τ z :=
  sp4Min_qhrDenomParam_eq (by decide) 5 τ z t

private theorem sp4Min_covariantQuadForm_eq (z : ℂ) :
    (fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) (sp4MinCartan z) = 2 * z ^ 2 := by
  dsimp only
  rw [sp4Min_qhrQuadForm_eq]
  ring

/-- `ST2S`-transformation of `c2MinQHRDenomPlus` at `Q(z) = 2 z²`. -/
theorem c2MinQHRDenomPlus_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinQHRDenomPlus τ z t =
      -c2MinQHRDenomPlus τ z t := by
  rw [c2MinQHRDenomPlus_def,
    kacSlash_comp_sp4MinCartan 2
      (Q_h := fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) sp4Min_covariantQuadForm_eq]
  have h := qhrDenomParam_kacSlash_ST2S sp4Base sp4MinX sp4MinTriple (Or.inl rfl) (Or.inr rfl)
    (by norm_num : (5 : ℂ) ≠ 0) τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  simp only [one_ne_zero, ↓reduceIte, zpow_zero, one_pow, mul_one] at h
  push_cast at h
  rw [h, show π * I / 6 * ((6 : ℂ) - 3 * 4) = -π * I by ring, cexp_neg_pi_I]
  ring

/-- `ST2S`-transformation of `c2MinQHRDenomMinus` at `Q(z) = 2 z²`. -/
theorem c2MinQHRDenomMinus_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinQHRDenomMinus τ z t =
      I * c2MinQHRDenomMinus τ z t := by
  rw [c2MinQHRDenomMinus_def,
    kacSlash_comp_sp4MinCartan 2
      (Q_h := fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) sp4Min_covariantQuadForm_eq]
  have h := qhrDenomParam_kacSlash_ST2S sp4Base sp4MinX sp4MinTriple (Or.inl rfl) (Or.inl rfl)
    (by norm_num : (5 : ℂ) ≠ 0) τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  simp only [↓reduceIte] at h
  push_cast at h
  rw [h, show -π * I / 12 * ((6 : ℂ) + 3 * 4) = -3 * π * I / 2 by ring,
    cexp_neg_three_pi_I_div_two]

/-- `T`-transformation of `c2MinQHRDenomPlus` at `Q(z) = 2 z²`. -/
theorem c2MinQHRDenomPlus_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ 2 * w ^ 2) ModularGroup.T c2MinQHRDenomPlus τ z t =
      cexp (π * I / 4) * c2MinQHRDenomMinus τ z t := by
  rw [c2MinQHRDenomPlus_def,
    kacSlash_comp_sp4MinCartan 2
      (Q_h := fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) sp4Min_covariantQuadForm_eq]
  have h := qhrDenomParam_kacSlash_T sp4Base sp4MinX sp4MinTriple (Or.inl rfl) 1 5
    (fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  simp only [↓reduceIte, sub_self] at h
  push_cast at h
  rw [h, show π * I / 24 * (3 * (4 : ℂ) - 6) = π * I / 4 by ring]
  rfl

/-- `T`-transformation of `c2MinQHRDenomMinus` at `Q(z) = 2 z²`. -/
theorem c2MinQHRDenomMinus_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ 2 * w ^ 2) ModularGroup.T c2MinQHRDenomMinus τ z t =
      cexp (π * I / 4) * c2MinQHRDenomPlus τ z t := by
  rw [c2MinQHRDenomMinus_def,
    kacSlash_comp_sp4MinCartan 2
      (Q_h := fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) sp4Min_covariantQuadForm_eq]
  have h := qhrDenomParam_kacSlash_T sp4Base sp4MinX sp4MinTriple (Or.inl rfl) 0 5
    (fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_finrank_centralizer, sp4Min_finrank_zero] at h
  simp only [↓reduceIte, sub_zero] at h
  push_cast at h
  rw [h, show π * I / 24 * (3 * (4 : ℂ) - 6) = π * I / 4 by ring]
  rfl

/-- Action of `-1 ∈ SL(2, ℤ)` on `c2MinQHRDenomPlus` at `Q(z) = 2 z²`. -/
theorem c2MinQHRDenomPlus_kacSlash_neg_one (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ 2 * w ^ 2) (-1 : SL(2, ℤ)) c2MinQHRDenomPlus τ z t =
      c2MinQHRDenomPlus τ z t := by
  rw [c2MinQHRDenomPlus_def,
    kacSlash_comp_sp4MinCartan 2
      (Q_h := fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) sp4Min_covariantQuadForm_eq]
  have h := qhrDenomParam_kacSlash_neg_one sp4Base sp4MinX sp4MinTriple 0 1 5
    (fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_qhrZeroPosRootsFinset_eq, Finset.card_singleton] at h
  push_cast at h
  rw [h, show -π * I * 2 / 2 = -π * I by ring, cexp_neg_pi_I]
  norm_num

/-- Action of `-1 ∈ SL(2, ℤ)` on `c2MinQHRDenomMinus` at `Q(z) = 2 z²`. -/
theorem c2MinQHRDenomMinus_kacSlash_neg_one (τ : ℍ) (z t : ℂ) :
    kacSlash 2 (fun w ↦ 2 * w ^ 2) (-1 : SL(2, ℤ)) c2MinQHRDenomMinus τ z t =
      c2MinQHRDenomMinus τ z t := by
  rw [c2MinQHRDenomMinus_def,
    kacSlash_comp_sp4MinCartan 2
      (Q_h := fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) sp4Min_covariantQuadForm_eq]
  have h := qhrDenomParam_kacSlash_neg_one sp4Base sp4MinX sp4MinTriple 0 0 5
    (fun v ↦ (2 / (5 : ℂ)) * qhrQuadForm sp4Base sp4MinX v) τ (sp4MinCartan z) t
  rw [finrank_sp4Cartan, sp4Min_qhrZeroPosRootsFinset_eq, Finset.card_singleton] at h
  push_cast at h
  rw [h, show -π * I * 2 / 2 = -π * I by ring, cexp_neg_pi_I]
  norm_num

/-! #### Non-vanishing witnesses -/

private theorem quarter_ne_half_add_int_mul_I (m : ℤ) (r : ℝ) :
    ((1 / 4 : ℂ) : ℂ) ≠ ((m : ℂ) + 1 / 2) * (UpperHalfPlane.I : ℂ) + (r : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  simp only [UpperHalfPlane.coe_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, add_zero] at him
  have him' : (0 : ℝ) = (m : ℝ) + 1 / 2 := by
    have h14 : ((1 / 4 : ℂ)).im = 0 := by norm_num
    have hm : ((m : ℂ) + 1 / 2).re = (m : ℝ) + 1 / 2 := by norm_num
    linarith
  have h2m : 2 * m + 1 = 0 := by
    have : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Explicit non-vanishing witness for `c2MinQHRDenomPlus` at `(τ, z, t) = (i, 1/4, 0)`. -/
theorem c2MinQHRDenomPlus_ne_zero_witness :
    c2MinQHRDenomPlus UpperHalfPlane.I (1 / 4) 0 ≠ 0 := by
  rw [c2MinQHRDenomPlus_eq, mul_zero, Complex.exp_zero, one_mul,
    show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num]
  refine mul_ne_zero mumfordTheta_one_one_I_half_ne_zero ?_
  exact mumfordTheta_zero_one_ne_zero UpperHalfPlane.I (1 / 4) fun m n ↦ by
    simpa using quarter_ne_half_add_int_mul_I m (n : ℝ)

/-- Explicit non-vanishing witness for `c2MinQHRDenomMinus` at `(τ, z, t) = (i, 1/4, 0)`. -/
theorem c2MinQHRDenomMinus_ne_zero_witness :
    c2MinQHRDenomMinus UpperHalfPlane.I (1 / 4) 0 ≠ 0 := by
  rw [c2MinQHRDenomMinus_eq, mul_zero, Complex.exp_zero, one_mul,
    show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num]
  refine mul_ne_zero mumfordTheta_one_one_I_half_ne_zero ?_
  exact mumfordTheta_zero_zero_ne_zero UpperHalfPlane.I (1 / 4) fun m n ↦ by
    simpa [Complex.ofReal_add] using quarter_ne_half_add_int_mul_I m ((n : ℝ) + 1 / 2)

end C2Minimal

end Papers.arxiv_2512_10556
