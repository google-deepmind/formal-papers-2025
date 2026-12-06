module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bich Van Nguyen, Nguyen Cao Manh Thang,
   "Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant
   Decomposition in Neural Architectures", arXiv:2507.08397, https://arxiv.org/abs/2507.08397.
   Original paper copyright (c) 2025 Bich Van Nguyen and Nguyen Cao Manh Thang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2507_08397.RepresentationsAndCharacters
public import Papers.arxiv_2507_08397.UnitriangularStructure
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Irreducible Representations of $\mathrm{UT}_3(\mathbb{F}_3)$

This module formalizes Section 3.3.3 (`Paper-AMC2025-nbvan-v6.tex`, lines 765–869) of
Bich Van Nguyen and Nguyen Cao Manh Thang, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its
Applications to Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

Working directly on `TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)`, we construct the primitive
third root of unity $\omega = e^{2\pi i / 3}$, classify all nine one-dimensional complex
representations $\rho_{r, s}$ ($r, s \in \mathbb{F}_3$) via the abelianization isomorphism, build
the two three-dimensional coinduced representations $\rho_k = \mathrm{Ind}_H^G(\tau_k)$ on
`Representation.coindV` (modeling complex-valued $H$-equivariant maps $G \to \mathbb{C}$) together
with their right-coset action formulas, explicit coordinate models on `ZMod 3 → ℂ`, $3 \times 3$
matrices, and character formulas.

## Main declarations

* **Primitive cube root of unity $\omega = e^{2\pi i / 3}$**:
  `cubeRootOmega`, `cubeRootOmega_def`, `isPrimitiveRoot_cubeRootOmega`, `cubeRootOmega_pow_three`,
  `cubeRootOmega_ne_one`, `cubeRootOmega_sq_ne_one`, `one_add_cubeRootOmega_add_sq`,
  `norm_cubeRootOmega`, `conj_cubeRootOmega`, `conj_cubeRootOmega_sq`, `cubeRootOmega_pow_val_add`,
  `cubeRootOmegaUnit`, `cubeRootOmegaUnit_def`, `coe_cubeRootOmegaUnit`,
  `cubeRootOmegaUnit_pow_three`.
* **Nine one-dimensional irreducible representations $\rho_{r, s}$ (§3.3.3(a))**:
  `ut3LinearChar`, `ut3LinearChar_def`, `coe_ut3LinearChar_apply`, `coe_ut3LinearChar_ut3`,
  `ut3LinearChar_bijective`, `ut3LinearCharEquiv`, `ut3LinearCharEquiv_def`,
  `ut3LinearCharEquiv_apply`, `ut3OneDimRep`, `ut3OneDimRep_def`, `ut3OneDimRep_apply`,
  `instIsIrreducibleUt3OneDimRep`, `character_ut3OneDimRep`, `character_ut3OneDimRep_ut3`,
  `isEmpty_equiv_ut3OneDimRep_of_ne`.
* **Three-dimensional induced and coordinate matrix representations $\rho_1, \rho_2$ (§3.3.3(b))**:
  `instDecidablePredMemUt3SubgroupH`, `ut3CenterChar`, `ut3CenterChar_def`,
  `coe_ut3CenterChar_apply`, `coe_ut3CenterChar_mk`, `ut3SubgroupHChar`, `ut3SubgroupHChar_def`,
  `coe_ut3SubgroupHChar_apply`, `coe_ut3SubgroupHChar_mk`,
  `ut3SubgroupHChar_extends_ut3CenterChar`, `ut3InducedRep`, `ut3InducedRep_def`,
  `finrank_ut3InducedRep`, `ut3InducedRep_apply_ut3`, `ut3InducedRep_apply_ut3_zero`,
  `ut3InducedRep_apply_ut3_one`, `ut3InducedRep_apply_ut3_two`, `ut3ThreeDimRep`,
  `ut3ThreeDimRep_def`, `ut3ThreeDimRep_apply`, `ut3InducedEquivThreeDim`,
  `ut3InducedEquivThreeDim_apply`, `ut3InducedEquivThreeDim_symm_apply`, `ut3ThreeDimMatrix`,
  `ut3ThreeDimMatrix_def`, `ut3ThreeDimMatrix_ut3_apply`, `character_ut3ThreeDimRep_ut3`,
  `character_ut3InducedRep_ut3`, `character_ut3InducedRep_one_ne_unnormalized_sum`.

## Source correspondence

* **§3.3.3(a), cube root $\omega$ and one-dimensional representations (`lines 765–789`, eqs.
  `(3.17)`–`(3.20)`)**: `cubeRootOmega`,
  `isPrimitiveRoot_cubeRootOmega`, `ut3LinearChar`, `coe_ut3LinearChar_ut3`, `ut3LinearCharEquiv`,
  `ut3OneDimRep`, `instIsIrreducibleUt3OneDimRep`, `character_ut3OneDimRep_ut3`,
  `isEmpty_equiv_ut3OneDimRep_of_ne`.
* **§3.3.3(b), three-dimensional induced representations (`lines 790–868`,
  eqs. `(3.21)`–`(3.27)`)**: `ut3CenterChar`, `ut3SubgroupHChar`,
  `ut3InducedRep`, `finrank_ut3InducedRep`, `ut3InducedRep_apply_ut3_zero`,
  `ut3InducedRep_apply_ut3_one`, `ut3InducedRep_apply_ut3_two`, `ut3InducedRep_apply_ut3`,
  `ut3ThreeDimRep`, `ut3InducedEquivThreeDim`, `ut3ThreeDimMatrix`, `ut3ThreeDimMatrix_ut3_apply`,
  `character_ut3ThreeDimRep_ut3`, `character_ut3InducedRep_ut3`.

## Formalization Notes

* **Intended-domain witness for Theorem 2.20 (`Paper-AMC2025-nbvan-v6.tex`, line 312,
  eq. `(2.8)`)**:
  `character_ut3InducedRep_one_ne_unnormalized_sum` instantiates the missing $|H|^{-1} = 1/9$
  normalization factor from Theorem 2.20 directly on $\rho_1 = \mathrm{Ind}_H^G(\tau_1)$ of
  $\mathrm{UT}_3(\mathbb{F}_3)$, showing $\chi_{\rho_1}(I_3) = 3$ whereas the unnormalized sum over
  $s \in \mathrm{UT}_3(\mathbb{F}_3)$ evaluates to $27$.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Subgroup Representation

/-! ### 1. Primitive Third Root of Unity $\omega = e^{2\pi i / 3}$ -/

/-- The primitive third root of unity $\omega = \exp(2 \pi i / 3) \in \mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def cubeRootOmega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Defining formula for `cubeRootOmega`. -/
theorem cubeRootOmega_def : cubeRootOmega = Complex.exp (2 * Real.pi * Complex.I / 3) := (rfl)

/-- `cubeRootOmega` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_cubeRootOmega : IsPrimitiveRoot cubeRootOmega 3 := by
  simpa [cubeRootOmega_def] using Complex.isPrimitiveRoot_exp 3 (by decide)

@[simp, grind =]
theorem cubeRootOmega_pow_three : cubeRootOmega ^ 3 = 1 :=
  isPrimitiveRoot_cubeRootOmega.pow_eq_one

/-- `cubeRootOmega` is distinct from `1`. -/
theorem cubeRootOmega_ne_one : cubeRootOmega ≠ 1 := isPrimitiveRoot_cubeRootOmega.ne_one (by decide)

/-- The square `cubeRootOmega ^ 2` is distinct from `1`. -/
theorem cubeRootOmega_sq_ne_one : cubeRootOmega ^ 2 ≠ 1 := fun hsq ↦
  cubeRootOmega_ne_one (by linear_combination cubeRootOmega_pow_three - cubeRootOmega * hsq)

/-- Cyclotomic relation `1 + ω + ω^2 = 0` for `cubeRootOmega`. -/
theorem one_add_cubeRootOmega_add_sq : 1 + cubeRootOmega + cubeRootOmega ^ 2 = 0 := by
  have hfac : (cubeRootOmega - 1) * (1 + cubeRootOmega + cubeRootOmega ^ 2) = 0 := by
    linear_combination cubeRootOmega_pow_three
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr cubeRootOmega_ne_one)

/-- `cubeRootOmega` has complex norm `1`. -/
theorem norm_cubeRootOmega : ‖cubeRootOmega‖ = 1 :=
  isPrimitiveRoot_cubeRootOmega.norm'_eq_one (by decide)

/-- Complex conjugation maps `cubeRootOmega` to `cubeRootOmega ^ 2`. -/
theorem conj_cubeRootOmega : starRingEnd ℂ cubeRootOmega = cubeRootOmega ^ 2 := by
  apply mul_right_cancel₀ (isPrimitiveRoot_cubeRootOmega.ne_zero (by decide))
  rw [Complex.conj_mul', norm_cubeRootOmega, Complex.ofReal_one, one_pow]
  linear_combination -cubeRootOmega_pow_three

/-- Complex conjugation maps `cubeRootOmega ^ 2` to `cubeRootOmega`. -/
theorem conj_cubeRootOmega_sq : starRingEnd ℂ (cubeRootOmega ^ 2) = cubeRootOmega := by
  rw [map_pow, conj_cubeRootOmega]
  calc (cubeRootOmega ^ 2) ^ 2 = cubeRootOmega ^ 3 * cubeRootOmega := by ring
    _ = cubeRootOmega := by rw [cubeRootOmega_pow_three, one_mul]

private lemma cubeRootOmega_pow_mod_three (n : ℕ) :
    cubeRootOmega ^ (n % 3) = cubeRootOmega ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, cubeRootOmega_pow_three, one_pow, one_mul]

/-- Exponentiating `cubeRootOmega` by `ZMod.val` converts addition in `ZMod 3` into multiplication
in `ℂ`. -/
theorem cubeRootOmega_pow_val_add (x y : ZMod 3) :
    cubeRootOmega ^ (x + y).val = cubeRootOmega ^ x.val * cubeRootOmega ^ y.val := by
  rw [ZMod.val_add, cubeRootOmega_pow_mod_three, pow_add]

private lemma cubeRootOmega_pow_val_mul (x : ZMod 3) (n : ℕ) :
    cubeRootOmega ^ (x * (n : ZMod 3)).val = (cubeRootOmega ^ x.val) ^ n := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, cubeRootOmega_pow_mod_three, pow_mul]

private lemma zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private lemma cubeRootOmega_pow_val_injective :
    Function.Injective (fun r : ZMod 3 ↦ cubeRootOmega ^ r.val) := by
  have hval2 : (2 : ZMod 3).val = 2 := rfl
  have h0 : cubeRootOmega ≠ 0 := isPrimitiveRoot_cubeRootOmega.ne_zero (by decide)
  intro r s hrs
  dsimp only at hrs
  rcases zmod3_cases r with rfl | rfl | rfl <;> rcases zmod3_cases s with rfl | rfl | rfl
  · rfl
  · rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] at hrs
    exact (cubeRootOmega_ne_one hrs.symm).elim
  · rw [ZMod.val_zero, hval2, pow_zero] at hrs
    exact (cubeRootOmega_sq_ne_one hrs.symm).elim
  · rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero] at hrs
    exact (cubeRootOmega_ne_one hrs).elim
  · rfl
  · rw [ZMod.val_one, hval2, pow_one] at hrs
    exact (cubeRootOmega_ne_one (mul_left_cancel₀ h0 (by linear_combination hrs.symm))).elim
  · rw [hval2, ZMod.val_zero, pow_zero] at hrs
    exact (cubeRootOmega_sq_ne_one hrs).elim
  · rw [hval2, ZMod.val_one, pow_one] at hrs
    exact (cubeRootOmega_ne_one (mul_left_cancel₀ h0 (by linear_combination hrs))).elim
  · rfl

/-- `cubeRootOmega` bundled as a unit in `ℂˣ`, with inverse `cubeRootOmega ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def cubeRootOmegaUnit : ℂˣ where
  val := cubeRootOmega
  inv := cubeRootOmega ^ 2
  val_inv := by linear_combination cubeRootOmega_pow_three
  inv_val := by linear_combination cubeRootOmega_pow_three

/-- Defining formula for `cubeRootOmegaUnit`. -/
theorem cubeRootOmegaUnit_def :
    cubeRootOmegaUnit = ⟨cubeRootOmega, cubeRootOmega ^ 2,
      by linear_combination cubeRootOmega_pow_three,
      by linear_combination cubeRootOmega_pow_three⟩ := (rfl)

@[simp] theorem coe_cubeRootOmegaUnit : (cubeRootOmegaUnit : ℂ) = cubeRootOmega := (rfl)

@[simp, grind =]
theorem cubeRootOmegaUnit_pow_three : cubeRootOmegaUnit ^ 3 = 1 := Units.ext (by simp)

/-- Exponentiating `cubeRootOmegaUnit` by `ZMod.val` converts addition in `ZMod 3` into
multiplication in `ℂˣ`. -/
theorem cubeRootOmegaUnit_pow_val_add (x y : ZMod 3) :
    cubeRootOmegaUnit ^ (x + y).val = cubeRootOmegaUnit ^ x.val * cubeRootOmegaUnit ^ y.val :=
  Units.ext (by simp [cubeRootOmega_pow_val_add])

/-! ### 2. Nine One-Dimensional Irreducible Representations $\rho_{r, s}$ -/

/-- Additivity of the $(0, 1)$-coordinate `ut3CoordA` under multiplication in
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3CoordA_mul (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3CoordA (g₁ * g₂) = ut3CoordA g₁ + ut3CoordA g₂ := by
  conv_lhs => rw [← ut3_coords g₁, ← ut3_coords g₂]
  rw [ut3_mul, ut3CoordA_ut3]

/-- Multiplication rule for the $(0, 2)$-coordinate `ut3CoordB` in
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3CoordB_mul (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3CoordB (g₁ * g₂) = ut3CoordB g₁ + ut3CoordA g₁ * ut3CoordC g₂ + ut3CoordB g₂ := by
  conv_lhs => rw [← ut3_coords g₁, ← ut3_coords g₂]
  rw [ut3_mul, ut3CoordB_ut3]

/-- Additivity of the $(1, 2)$-coordinate `ut3CoordC` under multiplication in
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3CoordC_mul (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3CoordC (g₁ * g₂) = ut3CoordC g₁ + ut3CoordC g₂ := by
  conv_lhs => rw [← ut3_coords g₁, ← ut3_coords g₂]
  rw [ut3_mul, ut3CoordC_ut3]

/-- Multiplicative complex character $\chi_{r, s} : \mathrm{UT}_3(\mathbb{F}_3) \to
\mathbb{C}^\times$ sending $g(a, b, c) \mapsto \omega^{r a + s c}$ for $r, s \in \mathbb{F}_3$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3LinearChar (r s : ZMod 3) :
    TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →* ℂˣ where
  toFun g := cubeRootOmegaUnit ^ (r * ut3CoordA g + s * ut3CoordC g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hlin : r * ut3CoordA (g₁ * g₂) + s * ut3CoordC (g₁ * g₂) =
        (r * ut3CoordA g₁ + s * ut3CoordC g₁) + (r * ut3CoordA g₂ + s * ut3CoordC g₂) := by
      rw [ut3CoordA_mul, ut3CoordC_mul]
      ring
    rw [hlin, cubeRootOmegaUnit_pow_val_add]

/-- Defining formula for `ut3LinearChar`. -/
theorem ut3LinearChar_def (r s : ZMod 3) (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3LinearChar r s g = cubeRootOmegaUnit ^ (r * ut3CoordA g + s * ut3CoordC g).val := (rfl)

@[simp, grind =] theorem coe_ut3LinearChar_apply (r s : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    (ut3LinearChar r s g : ℂ) = cubeRootOmega ^ (r * ut3CoordA g + s * ut3CoordC g).val := by
  rw [ut3LinearChar_def, Units.val_pow_eq_pow_val, coe_cubeRootOmegaUnit]

/-- Explicit evaluation of `ut3LinearChar r s` on a parameterized matrix `ut3 a b c`. -/
@[grind =] theorem coe_ut3LinearChar_ut3 (r s a b c : ZMod 3) :
    (ut3LinearChar r s (ut3 a b c) : ℂ) = cubeRootOmega ^ (r * a + s * c).val := by simp

private lemma exists_zmod3_eq_cubeRootOmegaUnit_pow {u : ℂˣ} (hu : u ^ 3 = 1) :
    ∃ r : ZMod 3, u = cubeRootOmegaUnit ^ r.val := by
  have hu' : (u : ℂ) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  obtain ⟨i, hi, hpow⟩ := isPrimitiveRoot_cubeRootOmega.eq_pow_of_pow_eq_one hu'
  exact ⟨(i : ZMod 3), Units.ext (by
    rw [Units.val_pow_eq_pow_val, coe_cubeRootOmegaUnit, ZMod.val_natCast_of_lt hi, hpow])⟩

private lemma ut3_pow_val_left (a : ZMod 3) : (ut3 (1 : ZMod 3) 0 0) ^ a.val = ut3 a 0 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · rw [ZMod.val_zero, pow_zero, ut3_zero]
  · rw [ZMod.val_one, pow_one]
  · change (ut3 (1 : ZMod 3) 0 0) ^ 2 = _
    rw [sq, ut3_mul, ut3_inj]
    decide

private lemma ut3_pow_val_right (c : ZMod 3) : (ut3 (0 : ZMod 3) 0 1) ^ c.val = ut3 0 0 c := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [ZMod.val_zero, pow_zero, ut3_zero]
  · rw [ZMod.val_one, pow_one]
  · change (ut3 (0 : ZMod 3) 0 1) ^ 2 = _
    rw [sq, ut3_mul, ut3_inj]
    decide

private lemma linearChar_ut3_decompose
    (χ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →* ℂˣ) (a b c : ZMod 3) :
    χ (ut3 a b c) = χ (ut3 1 0 0) ^ a.val * χ (ut3 0 0 1) ^ c.val := by
  have hab : Group.Abelianization.of (ut3 a b c) =
      Group.Abelianization.of (ut3 a 0 0) * Group.Abelianization.of (ut3 0 0 c) := by
    apply abelianizationUt3MulEquiv.injective
    rw [map_mul, abelianizationUt3MulEquiv_of, abelianizationUt3MulEquiv_of,
      abelianizationUt3MulEquiv_of, ← ofAdd_add]
    simp
  let ψ := abelianizationHomComplexUnitsMulEquiv
    (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) χ
  have hψ : ∀ g, ψ (Group.Abelianization.of g) = χ g := fun g ↦ by simp [ψ]
  calc χ (ut3 a b c) = ψ (Group.Abelianization.of (ut3 a b c)) := (hψ _).symm
    _ = χ (ut3 a 0 0) * χ (ut3 0 0 c) := by rw [hab, map_mul, hψ, hψ]
    _ = χ (ut3 1 0 0) ^ a.val * χ (ut3 0 0 1) ^ c.val := by
      rw [← ut3_pow_val_left, ← ut3_pow_val_right, map_pow, map_pow]

/-- Every complex linear character of $\mathrm{UT}_3(\mathbb{F}_3)$ is uniquely of the form
`ut3LinearChar r s` for `(r, s) : ZMod 3 × ZMod 3`. -/
theorem ut3LinearChar_bijective :
    Function.Bijective (fun p : ZMod 3 × ZMod 3 ↦ ut3LinearChar p.1 p.2) := by
  refine ⟨fun p q hpq ↦ ?_, fun χ ↦ ?_⟩
  · have h100 := congrArg (fun f : _ →* ℂˣ ↦ (f (ut3 1 0 0) : ℂ)) hpq
    have h001 := congrArg (fun f : _ →* ℂˣ ↦ (f (ut3 0 0 1) : ℂ)) hpq
    simp only [coe_ut3LinearChar_apply, ut3CoordA_ut3, ut3CoordC_ut3, mul_one, mul_zero,
      add_zero, zero_add] at h100 h001
    exact Prod.ext (cubeRootOmega_pow_val_injective h100) (cubeRootOmega_pow_val_injective h001)
  · have h100_pow : (ut3 (1 : ZMod 3) 0 0) ^ 3 = 1 := by
      rw [pow_three, ut3_mul, ut3_mul, ← ut3_zero, ut3_inj]
      decide
    have h001_pow : (ut3 (0 : ZMod 3) 0 1) ^ 3 = 1 := by
      rw [pow_three, ut3_mul, ut3_mul, ← ut3_zero, ut3_inj]
      decide
    obtain ⟨r, hr⟩ := exists_zmod3_eq_cubeRootOmegaUnit_pow
      (by rw [← map_pow, h100_pow, map_one] : χ (ut3 1 0 0) ^ 3 = 1)
    obtain ⟨s, hs⟩ := exists_zmod3_eq_cubeRootOmegaUnit_pow
      (by rw [← map_pow, h001_pow, map_one] : χ (ut3 0 0 1) ^ 3 = 1)
    refine ⟨(r, s), MonoidHom.ext fun g ↦ Units.ext ?_⟩
    dsimp only
    conv_rhs => rw [← ut3_coords g, linearChar_ut3_decompose, hr, hs]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_cubeRootOmegaUnit,
      coe_ut3LinearChar_apply]
    rw [cubeRootOmega_pow_val_add, ← ZMod.natCast_zmod_val (ut3CoordA g),
      ← ZMod.natCast_zmod_val (ut3CoordC g), cubeRootOmega_pow_val_mul, cubeRootOmega_pow_val_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Bijection between `ZMod 3 × ZMod 3` and the group of complex linear characters
`UT_3(𝔽_3) →* ℂˣ`, sending `(r, s) ↦ ut3LinearChar r s`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3LinearCharEquiv :
    ZMod 3 × ZMod 3 ≃ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →* ℂˣ) :=
  Equiv.ofBijective (fun p ↦ ut3LinearChar p.1 p.2) ut3LinearChar_bijective

/-- Defining formula for `ut3LinearCharEquiv`. -/
theorem ut3LinearCharEquiv_def :
    ut3LinearCharEquiv =
      Equiv.ofBijective (fun p ↦ ut3LinearChar p.1 p.2) ut3LinearChar_bijective := (rfl)

@[simp]
theorem ut3LinearCharEquiv_apply (p : ZMod 3 × ZMod 3) :
    ut3LinearCharEquiv p = ut3LinearChar p.1 p.2 := (rfl)

/-- The one-dimensional complex representation $\rho_{r, s}$ of $\mathrm{UT}_3(\mathbb{F}_3)$ on `ℂ`
associated to `ut3LinearChar r s`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3OneDimRep (r s : ZMod 3) :
    Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ℂ :=
  Representation.ofLinearCharacter (ut3LinearChar r s)

/-- Defining formula for `ut3OneDimRep`. -/
theorem ut3OneDimRep_def (r s : ZMod 3) :
    ut3OneDimRep r s = Representation.ofLinearCharacter (ut3LinearChar r s) := (rfl)

@[simp, grind =]
theorem ut3OneDimRep_apply (r s : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) (z : ℂ) :
    ut3OneDimRep r s g z = cubeRootOmega ^ (r * ut3CoordA g + s * ut3CoordC g).val * z := by
  rw [ut3OneDimRep_def, Representation.ofLinearCharacter_apply, coe_ut3LinearChar_apply]

/-- Every one-dimensional representation `ut3OneDimRep r s` is irreducible. -/
scoped instance instIsIrreducibleUt3OneDimRep (r s : ZMod 3) :
    (ut3OneDimRep r s).IsIrreducible := by
  rw [ut3OneDimRep_def]
  infer_instance

/-- Trace character of `ut3OneDimRep r s` at an arbitrary element `g`. -/
theorem character_ut3OneDimRep (r s : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    (ut3OneDimRep r s).character g =
      cubeRootOmega ^ (r * ut3CoordA g + s * ut3CoordC g).val := by
  rw [ut3OneDimRep_def, Representation.char_ofLinearCharacter, coe_ut3LinearChar_apply]

@[simp, grind =]
theorem character_ut3OneDimRep_ut3 (r s a b c : ZMod 3) :
    (ut3OneDimRep r s).character (ut3 a b c) = cubeRootOmega ^ (r * a + s * c).val := by
  rw [character_ut3OneDimRep, ut3CoordA_ut3, ut3CoordC_ut3]

/-- Distinct parameter pairs `(r, s) ≠ (r', s')` give non-equivalent one-dimensional
representations of $\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem isEmpty_equiv_ut3OneDimRep_of_ne {r s r' s' : ZMod 3} (h : (r, s) ≠ (r', s')) :
    IsEmpty ((ut3OneDimRep r s).Equiv (ut3OneDimRep r' s')) := by
  refine ⟨fun e ↦ h ?_⟩
  have hchar := Representation.char_iso e
  have h100 := congrFun hchar (ut3 1 0 0)
  have h001 := congrFun hchar (ut3 0 0 1)
  simp only [character_ut3OneDimRep_ut3, mul_one, mul_zero, add_zero, zero_add] at h100 h001
  exact Prod.ext (cubeRootOmega_pow_val_injective h100) (cubeRootOmega_pow_val_injective h001)

/-! ### 3. Three-Dimensional Induced and Matrix Representations $\rho_1, \rho_2$ -/

/-- Membership in `ut3SubgroupH` is decidable via `ut3CoordA g = 0`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidablePredMemUt3SubgroupH :
    DecidablePred (· ∈ ut3SubgroupH) :=
  fun g ↦ decidable_of_iff (ut3CoordA g = 0) mem_ut3SubgroupH_iff.symm

/-- Multiplicative character $\psi_k : Z(\mathrm{UT}_3(\mathbb{F}_3)) \to \mathbb{C}^\times$ sending
a central matrix $g(0, b, 0) \mapsto \omega^{k b}$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3CenterChar (k : ZMod 3) :
    Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) →* ℂˣ where
  toFun z := cubeRootOmegaUnit ^ (k * ut3CoordB z.1).val
  map_one' := by simp
  map_mul' z₁ z₂ := by
    have hb : ut3CoordB (z₁ * z₂).1 = ut3CoordB z₁.1 + ut3CoordB z₂.1 := by
      simpa using congrArg Multiplicative.toAdd (ut3CenterMulEquiv.map_mul z₁ z₂)
    rw [hb, mul_add, cubeRootOmegaUnit_pow_val_add]

/-- Defining formula for `ut3CenterChar`. -/
theorem ut3CenterChar_def (k : ZMod 3)
    (z : Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) :
    ut3CenterChar k z = cubeRootOmegaUnit ^ (k * ut3CoordB z.1).val := (rfl)

@[simp, grind =]
theorem coe_ut3CenterChar_apply (k : ZMod 3)
    (z : Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) :
    (ut3CenterChar k z : ℂ) = cubeRootOmega ^ (k * ut3CoordB z.1).val := by
  rw [ut3CenterChar_def, Units.val_pow_eq_pow_val, coe_cubeRootOmegaUnit]

/-- Evaluation of `ut3CenterChar k` on a central element `ut3 0 b 0`. -/
@[grind =]
theorem coe_ut3CenterChar_mk (k b : ZMod 3) :
    (ut3CenterChar k ⟨ut3 0 b 0, (ut3_mem_center_zmod3_iff 0 b 0).mpr ⟨rfl, rfl⟩⟩ : ℂ) =
      cubeRootOmega ^ (k * b).val := by simp

/-- Extension $\tau_k : H \to \mathbb{C}^\times$ of `ut3CenterChar k` to the abelian normal subgroup
$H = \{g(0, b, c)\}$, sending $g(0, b, c) \mapsto \omega^{k b}$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3SubgroupHChar (k : ZMod 3) : ut3SubgroupH →* ℂˣ where
  toFun h := cubeRootOmegaUnit ^ (k * ut3CoordB h.1).val
  map_one' := by simp
  map_mul' h₁ h₂ := by
    have hb : ut3CoordB (h₁ * h₂).1 = ut3CoordB h₁.1 + ut3CoordB h₂.1 := by
      simpa using congrArg (Prod.fst ∘ Multiplicative.toAdd) (ut3SubgroupHMulEquiv.map_mul h₁ h₂)
    rw [hb, mul_add, cubeRootOmegaUnit_pow_val_add]

/-- Defining formula for `ut3SubgroupHChar`. -/
theorem ut3SubgroupHChar_def (k : ZMod 3) (h : ut3SubgroupH) :
    ut3SubgroupHChar k h = cubeRootOmegaUnit ^ (k * ut3CoordB h.1).val := (rfl)

/-- Coerced evaluation of `ut3SubgroupHChar` at `h : ut3SubgroupH`. -/
theorem coe_ut3SubgroupHChar_apply (k : ZMod 3) (h : ut3SubgroupH) :
    (ut3SubgroupHChar k h : ℂ) = cubeRootOmega ^ (k * ut3CoordB h.1).val := by
  rw [ut3SubgroupHChar_def, Units.val_pow_eq_pow_val, coe_cubeRootOmegaUnit]

@[simp, grind =]
theorem coe_ut3SubgroupHChar_mk (k b c : ZMod 3) :
    (ut3SubgroupHChar k ⟨ut3 0 b c, (ut3_mem_ut3SubgroupH_iff 0 b c).mpr rfl⟩ : ℂ) =
      cubeRootOmega ^ (k * b).val := by
  rw [coe_ut3SubgroupHChar_apply, ut3CoordB_ut3]

/-- Restricting `ut3SubgroupHChar k` to the center $Z(G) \le H$ recovers `ut3CenterChar k`. -/
theorem ut3SubgroupHChar_extends_ut3CenterChar (k : ZMod 3)
    (z : Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) :
    ut3SubgroupHChar k ⟨z.1, mem_ut3SubgroupH_iff.mpr ((mem_center_ut3_zmod3_iff z.1).mp z.2).1⟩ =
      ut3CenterChar k z := (rfl)

/-- The coinduced complex representation $\rho_k = \mathrm{Ind}_H^G(\tau_k)$ of
$\mathrm{UT}_3(\mathbb{F}_3)$ from `ut3SubgroupHChar k`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3InducedRep (k : ZMod 3) :
    Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
      (Representation.coindV ut3SubgroupH.subtype
        (Representation.ofLinearCharacter (ut3SubgroupHChar k))) :=
  Representation.coind ut3SubgroupH.subtype (Representation.ofLinearCharacter (ut3SubgroupHChar k))

/-- Defining formula for `ut3InducedRep`. -/
theorem ut3InducedRep_def (k : ZMod 3) :
    ut3InducedRep k =
      Representation.coind ut3SubgroupH.subtype
        (Representation.ofLinearCharacter (ut3SubgroupHChar k)) := (rfl)

/-- Each induced representation space of `ut3InducedRep k` has complex dimension $3$. -/
theorem finrank_ut3InducedRep (k : ZMod 3) :
    Module.finrank ℂ
      (Representation.coindV ut3SubgroupH.subtype
        (Representation.ofLinearCharacter (ut3SubgroupHChar k))) = 3 := by
  rw [finrank_coindV, index_ut3SubgroupH, Module.finrank_self, mul_one]

/-- Action of `ut3InducedRep k (ut3 a b c)` evaluated on the right-coset representative
`ut3 n 0 0`: `(ρ_k(g(a, b, c)) φ)(g(n, 0, 0)) = ω^{k(b + n c)} φ(g(a + n, 0, 0))`. -/
theorem ut3InducedRep_apply_ut3 (k a b c n : ZMod 3)
    (φ : Representation.coindV ut3SubgroupH.subtype
      (Representation.ofLinearCharacter (ut3SubgroupHChar k))) :
    ((ut3InducedRep k (ut3 a b c)) φ).1 (ut3 n 0 0) =
      cubeRootOmega ^ (k * (b + n * c)).val * φ.1 (ut3 (a + n) 0 0) := by
  rw [ut3InducedRep_def]
  change φ.1 (ut3 n 0 0 * ut3 a b c) = _
  let h : ut3SubgroupH := ⟨ut3 0 (b + n * c) c, (ut3_mem_ut3SubgroupH_iff 0 _ c).mpr rfl⟩
  have hfac : ut3 n 0 0 * ut3 a b c = ut3SubgroupH.subtype h * ut3 (a + n) 0 0 := by
    change ut3 n 0 0 * ut3 a b c = ut3 0 (b + n * c) c * ut3 (a + n) 0 0
    rw [ut3_mul, ut3_mul, ut3_inj]
    exact ⟨by abel, by ring, by abel⟩
  rw [hfac, φ.2 h (ut3 (a + n) 0 0), Representation.ofLinearCharacter_apply]
  exact congrArg (· * φ.1 (ut3 (a + n) 0 0)) (coe_ut3SubgroupHChar_mk k (b + n * c) c)

/-- Action of `ut3InducedRep k (ut3 a b c)` at the coset representative `ut3 0 0 0`. -/
theorem ut3InducedRep_apply_ut3_zero (k a b c : ZMod 3)
    (φ : Representation.coindV ut3SubgroupH.subtype
      (Representation.ofLinearCharacter (ut3SubgroupHChar k))) :
    ((ut3InducedRep k (ut3 a b c)) φ).1 (ut3 0 0 0) =
      cubeRootOmega ^ (k * b).val * φ.1 (ut3 a 0 0) := by
  simpa using ut3InducedRep_apply_ut3 k a b c 0 φ

/-- Action of `ut3InducedRep k (ut3 a b c)` at the coset representative `ut3 1 0 0`. -/
theorem ut3InducedRep_apply_ut3_one (k a b c : ZMod 3)
    (φ : Representation.coindV ut3SubgroupH.subtype
      (Representation.ofLinearCharacter (ut3SubgroupHChar k))) :
    ((ut3InducedRep k (ut3 a b c)) φ).1 (ut3 1 0 0) =
      cubeRootOmega ^ (k * (b + c)).val * φ.1 (ut3 (a + 1) 0 0) := by
  simpa using ut3InducedRep_apply_ut3 k a b c 1 φ

/-- Action of `ut3InducedRep k (ut3 a b c)` at the coset representative `ut3 2 0 0`. -/
theorem ut3InducedRep_apply_ut3_two (k a b c : ZMod 3)
    (φ : Representation.coindV ut3SubgroupH.subtype
      (Representation.ofLinearCharacter (ut3SubgroupHChar k))) :
    ((ut3InducedRep k (ut3 a b c)) φ).1 (ut3 2 0 0) =
      cubeRootOmega ^ (k * (b + 2 * c)).val * φ.1 (ut3 (a + 2) 0 0) := by
  simpa using ut3InducedRep_apply_ut3 k a b c 2 φ

/-- Explicit monomial three-dimensional representation of $\mathrm{UT}_3(\mathbb{F}_3)$ on
`ZMod 3 → ℂ` given by `(ρ_k(g) v)(n) = ω^{k(b + n c)} v(a + n)`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ThreeDimRep (k : ZMod 3) :
    Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) (ZMod 3 → ℂ) where
  toFun g :=
    { toFun v n := cubeRootOmega ^ (k * (ut3CoordB g + n * ut3CoordC g)).val * v (ut3CoordA g + n)
      map_add' v₁ v₂ := funext fun n ↦ by simp [mul_add]
      map_smul' c v := funext fun n ↦ by simp [mul_left_comm] }
  map_one' := LinearMap.ext fun v ↦ funext fun n ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ funext fun n ↦ by
    change cubeRootOmega ^ (k * (ut3CoordB (g₁ * g₂) + n * ut3CoordC (g₁ * g₂))).val *
        v (ut3CoordA (g₁ * g₂) + n) =
      cubeRootOmega ^ (k * (ut3CoordB g₁ + n * ut3CoordC g₁)).val *
        (cubeRootOmega ^ (k * (ut3CoordB g₂ + (ut3CoordA g₁ + n) * ut3CoordC g₂)).val *
          v (ut3CoordA g₂ + (ut3CoordA g₁ + n)))
    have hexp : k * (ut3CoordB (g₁ * g₂) + n * ut3CoordC (g₁ * g₂)) =
        k * (ut3CoordB g₁ + n * ut3CoordC g₁) +
          k * (ut3CoordB g₂ + (ut3CoordA g₁ + n) * ut3CoordC g₂) := by
      rw [ut3CoordB_mul, ut3CoordC_mul]
      ring
    have hidx : ut3CoordA (g₁ * g₂) + n = ut3CoordA g₂ + (ut3CoordA g₁ + n) := by
      rw [ut3CoordA_mul]
      abel
    rw [hexp, cubeRootOmega_pow_val_add, hidx, mul_assoc]

/-- Defining formula for `ut3ThreeDimRep`. -/
theorem ut3ThreeDimRep_def (k : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) (v : ZMod 3 → ℂ) (n : ZMod 3) :
    ut3ThreeDimRep k g v n =
      cubeRootOmega ^ (k * (ut3CoordB g + n * ut3CoordC g)).val * v (ut3CoordA g + n) := (rfl)

@[simp, grind =]
theorem ut3ThreeDimRep_apply (k : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) (v : ZMod 3 → ℂ) (n : ZMod 3) :
    ut3ThreeDimRep k g v n =
      cubeRootOmega ^ (k * (ut3CoordB g + n * ut3CoordC g)).val * v (ut3CoordA g + n) := (rfl)

/-- An element of `coindV` is uniquely determined by its evaluation on the three right-coset
representatives `ut3 n 0 0` parameterized by `ut3RightCosetEquiv`. -/
theorem coindV_ext_ut3_coset {k : ZMod 3}
    {φ₁ φ₂ : Representation.coindV ut3SubgroupH.subtype
      (Representation.ofLinearCharacter (ut3SubgroupHChar k))}
    (h : ∀ n : ZMod 3, φ₁.1 (ut3 n 0 0) = φ₂.1 (ut3 n 0 0)) : φ₁ = φ₂ := by
  apply (coindVEquivRightCosetFun
    (Representation.ofLinearCharacter (ut3SubgroupHChar k))).injective
  funext q
  rw [coindVEquivRightCosetFun_apply, coindVEquivRightCosetFun_apply]
  have hrel : QuotientGroup.rightRel ut3SubgroupH (ut3 (ut3RightCosetEquiv q) 0 0) q.out := by
    rw [← Quotient.eq'']
    apply ut3RightCosetEquiv.injective
    rw [Quotient.out_eq', ut3RightCosetEquiv_mk, ut3CoordA_ut3]
  let u : ut3SubgroupH :=
    ⟨q.out * (ut3 (ut3RightCosetEquiv q) 0 0)⁻¹, QuotientGroup.rightRel_apply.mp hrel⟩
  have hout : q.out = ut3SubgroupH.subtype u * ut3 (ut3RightCosetEquiv q) 0 0 := by
    change q.out = q.out * (ut3 (ut3RightCosetEquiv q) 0 0)⁻¹ * ut3 (ut3RightCosetEquiv q) 0 0
    group
  rw [hout, φ₁.2 u, φ₂.2 u, h]

/-- Explicit $\mathrm{UT}_3(\mathbb{F}_3)$-equivariant isomorphism between the coinduced
representation `ut3InducedRep k` and the coordinate representation `ut3ThreeDimRep k`, evaluating
`φ` at the right-coset representatives `ut3 n 0 0`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3InducedEquivThreeDim (k : ZMod 3) :
    (ut3InducedRep k).Equiv (ut3ThreeDimRep k) :=
  Representation.Equiv.mk
    { toFun φ n := φ.1 (ut3 n 0 0)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun v :=
        ⟨fun g ↦ cubeRootOmega ^ (k * ut3CoordB g).val * v (ut3CoordA g), fun h g ↦ by
          change cubeRootOmega ^ (k * ut3CoordB (h.1 * g)).val * v (ut3CoordA (h.1 * g)) =
            (Representation.ofLinearCharacter (ut3SubgroupHChar k) h)
              (cubeRootOmega ^ (k * ut3CoordB g).val * v (ut3CoordA g))
          have ha : ut3CoordA h.1 = 0 := mem_ut3SubgroupH_iff.mp h.2
          have hmulA : ut3CoordA (h.1 * g) = ut3CoordA g := by rw [ut3CoordA_mul, ha, zero_add]
          have hmulB : ut3CoordB (h.1 * g) = ut3CoordB h.1 + ut3CoordB g := by
            rw [ut3CoordB_mul, ha, zero_mul, add_zero]
          rw [hmulA, hmulB, mul_add, cubeRootOmega_pow_val_add,
            Representation.ofLinearCharacter_apply, coe_ut3SubgroupHChar_apply, mul_assoc]⟩
      left_inv φ := coindV_ext_ut3_coset fun n ↦ by simp
      right_inv v := funext fun n ↦ by simp }
    fun g ↦ LinearMap.ext fun φ ↦ funext fun n ↦ by
      conv_lhs => rw [← ut3_coords g]
      conv_rhs => rw [← ut3_coords g]
      change ((ut3InducedRep k (ut3 (ut3CoordA g) (ut3CoordB g) (ut3CoordC g))) φ).1 (ut3 n 0 0) =
        ut3ThreeDimRep k (ut3 (ut3CoordA g) (ut3CoordB g) (ut3CoordC g)) (fun m ↦ φ.1 (ut3 m 0 0)) n
      rw [ut3InducedRep_apply_ut3, ut3ThreeDimRep_apply, ut3CoordA_ut3, ut3CoordB_ut3,
        ut3CoordC_ut3]

@[simp]
theorem ut3InducedEquivThreeDim_apply (k : ZMod 3)
    (φ : Representation.coindV ut3SubgroupH.subtype
      (Representation.ofLinearCharacter (ut3SubgroupHChar k))) (n : ZMod 3) :
    ut3InducedEquivThreeDim k φ n = φ.1 (ut3 n 0 0) := (rfl)

@[simp]
theorem ut3InducedEquivThreeDim_symm_apply (k : ZMod 3) (v : ZMod 3 → ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ((ut3InducedEquivThreeDim k).symm v).1 g =
      cubeRootOmega ^ (k * ut3CoordB g).val * v (ut3CoordA g) := (rfl)

/-- The $3 \times 3$ matrix of `ut3ThreeDimRep k g` in the standard coordinate basis
`Pi.basisFun ℂ (ZMod 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ThreeDimMatrix (k : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ (ZMod 3)) (Pi.basisFun ℂ (ZMod 3)) (ut3ThreeDimRep k g)

/-- Defining formula for `ut3ThreeDimMatrix`. -/
theorem ut3ThreeDimMatrix_def (k : ZMod 3)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3ThreeDimMatrix k g =
      LinearMap.toMatrix (Pi.basisFun ℂ (ZMod 3)) (Pi.basisFun ℂ (ZMod 3))
        (ut3ThreeDimRep k g) := (rfl)

@[simp, grind =]
theorem ut3ThreeDimMatrix_ut3_apply (k a b c n m : ZMod 3) :
    ut3ThreeDimMatrix k (ut3 a b c) n m =
      if m = a + n then cubeRootOmega ^ (k * (b + n * c)).val else 0 := by
  rw [ut3ThreeDimMatrix_def, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    ut3ThreeDimRep_apply, ut3CoordA_ut3, ut3CoordB_ut3, ut3CoordC_ut3, Pi.single_apply]
  split_ifs with h₁ h₂ h₂
  · exact mul_one _
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · exact mul_zero _

private lemma sum_zmod3_cubeRootOmega_pow_mul {u : ZMod 3} (hu : u ≠ 0) :
    (∑ n : ZMod 3, cubeRootOmega ^ (u * n).val) = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]
  have hval2 : (2 : ZMod 3).val = 2 := rfl
  rcases zmod3_cases u with rfl | rfl | rfl
  · exact absurd rfl hu
  · simp only [one_mul, ZMod.val_zero, ZMod.val_one, hval2, pow_zero, pow_one]
    exact one_add_cubeRootOmega_add_sq
  · have h21 : ((2 : ZMod 3) * 1).val = 2 := rfl
    have h22 : ((2 : ZMod 3) * 2).val = 1 := rfl
    rw [mul_zero, ZMod.val_zero, pow_zero, h21, h22, pow_one]
    linear_combination one_add_cubeRootOmega_add_sq

private lemma zmod3_mul_ne_zero : ∀ {k c : ZMod 3}, k ≠ 0 → c ≠ 0 → k * c ≠ 0 := by decide

/-- Character formula for `ut3ThreeDimRep k` when `k ≠ 0`: it evaluates to `3 * ω^{k b}` on central
elements `ut3 0 b 0` and vanishes on all non-central elements. -/
theorem character_ut3ThreeDimRep_ut3 {k : ZMod 3} (hk : k ≠ 0) (a b c : ZMod 3) :
    (ut3ThreeDimRep k).character (ut3 a b c) =
      if a = 0 ∧ c = 0 then 3 * cubeRootOmega ^ (k * b).val else 0 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ZMod 3)),
    ← ut3ThreeDimMatrix_def, Matrix.trace]
  simp only [Matrix.diag_apply, ut3ThreeDimMatrix_ut3_apply]
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, ↓reduceIte, true_and]
    by_cases hc : c = 0
    · subst hc
      simp only [mul_zero, add_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    · rw [ite_eq_right hc]
      have hterm : ∀ n : ZMod 3, cubeRootOmega ^ (k * (b + n * c)).val =
          cubeRootOmega ^ (k * b).val * cubeRootOmega ^ ((k * c) * n).val := fun n ↦ by
        rw [← cubeRootOmega_pow_val_add]
        congr 2
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_zmod3_cubeRootOmega_pow_mul (zmod3_mul_ne_zero hk hc), mul_zero]
  · have hne : ∀ n : ZMod 3, n ≠ a + n := fun n h ↦ ha (by linear_combination -h)
    simp [ha, hne]

/-- Character formula for the coinduced representation `ut3InducedRep k` when `k ≠ 0`: it evaluates
to `3 * ω^{k b}` on central elements `ut3 0 b 0` and vanishes outside the center. -/
theorem character_ut3InducedRep_ut3 {k : ZMod 3} (hk : k ≠ 0) (a b c : ZMod 3) :
    (ut3InducedRep k).character (ut3 a b c) =
      if a = 0 ∧ c = 0 then 3 * cubeRootOmega ^ (k * b).val else 0 := by
  rw [Representation.char_iso (ut3InducedEquivThreeDim k)]
  exact character_ut3ThreeDimRep_ut3 hk a b c

/-- Intended-domain comparison at `1 : UT_3(𝔽_3)` for `ut3InducedRep 1`: the character at the
identity equals `3`, whereas the unnormalized whole-group induced sum evaluates to `27`. -/
theorem character_ut3InducedRep_one_ne_unnormalized_sum :
    (ut3InducedRep 1).character 1 = 3 ∧
      (∑ s : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          if hs : s⁻¹ * 1 * s ∈ ut3SubgroupH then
            (Representation.ofLinearCharacter (ut3SubgroupHChar 1)).character ⟨s⁻¹ * 1 * s, hs⟩
          else 0) = 27 ∧
      (ut3InducedRep 1).character 1 ≠
        ∑ s : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          if hs : s⁻¹ * 1 * s ∈ ut3SubgroupH then
            (Representation.ofLinearCharacter (ut3SubgroupHChar 1)).character ⟨s⁻¹ * 1 * s, hs⟩
          else 0 := by
  have hchar1 : (ut3InducedRep 1).character 1 = 3 := by
    rw [← ut3_zero, character_ut3InducedRep_ut3 (by decide)]
    simp
  have hsum : (∑ s : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      if hs : s⁻¹ * 1 * s ∈ ut3SubgroupH then
        (Representation.ofLinearCharacter (ut3SubgroupHChar 1)).character ⟨s⁻¹ * 1 * s, hs⟩
      else 0) = 27 := by
    have hterm : ∀ s : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        (if hs : s⁻¹ * 1 * s ∈ ut3SubgroupH then
          (Representation.ofLinearCharacter (ut3SubgroupHChar 1)).character ⟨s⁻¹ * 1 * s, hs⟩
        else 0) = 1 := fun s ↦ by
      have hs1 : s⁻¹ * 1 * s = 1 := by group
      have hmem : s⁻¹ * 1 * s ∈ ut3SubgroupH := by
        rw [hs1]
        exact ut3SubgroupH.one_mem
      rw [dite_eq_left hmem, (Subtype.ext hs1 : (⟨s⁻¹ * 1 * s, hmem⟩ : ut3SubgroupH) = 1),
        Representation.char_ofLinearCharacter, map_one, Units.val_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, fintypeCard_ut3_zmod3]
    norm_num
  refine ⟨hchar1, hsum, ?_⟩
  rw [hchar1, hsum]
  norm_num

end Papers.arxiv_2507_08397
