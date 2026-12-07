module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23298.KummerRatio
public import Mathlib.FieldTheory.Galois.Abelian

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.FieldTheory.Kummer.Degree

/-!
# Prolongations, Involution Criterion, and Abelian Galois Tower `Ft ≤ Fx ≤ M`

This module formalizes under standard Lean axioms the two-step Galois tower `Ft ≤ Fx ≤ M` of
`arXiv:2510.23298`, where `Fx / Ft` is a quadratic extension with nontrivial automorphism `σ₀` and
`M = Fx⟮w⟯` is a Kummer extension of degree `(p - 1) / 2` with `w ^ ((p - 1) / 2) = H⁻¹` and
symmetry `H = a₀ * σ₀(H) * c ^ (p - 1)` (`a₀ = ±1`):

1. **Prolongations (`liftInvolution`)**:
   Constructs `Ft`-automorphisms of `M` prolonging `σ₀` via `w ↦ u * c ^ 2 * w` for roots `u` of
   `u ^ ((p - 1) / 2) = a₀`, and classifies all elements of `Gal(M / Ft)`.
2. **Abelian Galois structure & involution criterion (`lem:extsigma`)**:
   Proves `M / Ft` is abelian Galois of order `p - 1` and characterizes involutions outside
   `Gal(M / Fx)` via `(k⁻¹) ^ ((p - 1) / 2) = a₀ ∨ (-k⁻¹) ^ ((p - 1) / 2) = a₀` where
   `c * σ₀(c) = k`.
3. **Galois group classification (`prop:Galh`) & subfield `Ft⟮f⟯` link**:
   Classifies `Gal(M / Ft)` into `ℤ/(p - 1)ℤ` vs `ℤ/((p - 1)/2)ℤ × ℤ/2ℤ` and connects the degree
   of `Ft⟮f⟯` to fixing involutions and `ι(f) = -f`.

## Source correspondence

`apery.tex`:
* Section 2, Lemma 9 (L422–430): involution criterion for `σ` on `𝔽_p(x, h^2)`.
* Section 2, Proposition 10 (L431–454): structure of `Gal(𝔽_p(x, h^2) / 𝔽_p(t))` and its
  involutions.
* Section 2 (Theorem 1, L456–475) and Sections 3.1–3.2 (L497–547): reusable two-step
  tower arguments specialized in `Apery.lean`, `Domb.lean`, and `AlmkvistZudilin.lean`.

## Formalization notes

None (abstract tower statements explicitly include `[Algebra.IsQuadraticExtension Ft Fx]` and
`σ₀ ≠ 1`, avoiding the `p = 3` degeneration of `𝔽_p(x) / 𝔽_p(t)` documented in `Apery.lean`).
-/

public section

namespace Papers.arxiv_2510_23298

open IntermediateField Polynomial

section AbstractKummerTower

private theorem odd_prime_two_mul_div_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 := by
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2; omega

private theorem odd_prime_div_two_pos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    0 < (p - 1) / 2 := by
  have := (Fact.out : p.Prime).two_le
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2; omega

private theorem neZero_two_of_algebra_zmod {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) [Algebra (ZMod p) F] : NeZero (2 : F) :=
  ⟨fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp
      ((algebraMap (ZMod p) F).injective (by rw [map_natCast, Nat.cast_ofNat, map_zero, h2]))))⟩

private theorem exists_pow_div_two_eq_of_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a₀ : (ZMod p)ˣ} (ha₀ : a₀ = 1 ∨ a₀ = -1) : ∃ u : (ZMod p)ˣ, u ^ ((p - 1) / 2) = a₀ := by
  rcases ha₀ with rfl | rfl
  · exact ⟨1, one_pow _⟩
  · have hne : squaresSubgroup p ≠ ⊤ := fun htop ↦ by
      have hidx := squaresSubgroup_index_eq_two hp2; rw [htop, Subgroup.index_top] at hidx; omega
    obtain ⟨u, _, hu_not⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
    have hsq1 : (u ^ ((p - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, odd_prime_two_mul_div_two hp2, ← ZMod.card_units p, pow_card_eq_one]
    have hval1 : ((u ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq1, Units.val_one]
    rcases sq_eq_one_iff.mp hval1 with h | h
    · exact absurd ((mem_squaresSubgroup_iff_pow_div_two_eq_one hp2 u).mpr (Units.ext h)) hu_not
    · exact ⟨u, Units.ext h⟩

private def zmodCongrMulEquiv {a b : ℕ} (h : a = b) :
    Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) := by
  subst h; exact MulEquiv.refl _

private def mulEquivProdSplit (m n : ℕ) :
    Multiplicative (ZMod m × ZMod n) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) where
  toFun y := (Multiplicative.ofAdd y.toAdd.1, Multiplicative.ofAdd y.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.1.toAdd, x.2.toAdd)
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl

private theorem subgroup_prod_mulEquiv {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ a b : G, a * b = b * a) {H K : Subgroup G} (hinf : H ⊓ K = ⊥)
    (hcard : Nat.card H * Nat.card K = Nat.card G) : Nonempty (H × K ≃* G) := by
  let f : H × K →* G :=
    { toFun := fun x ↦ (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        rw [mul_assoc (x.1 : G), ← mul_assoc (y.1 : G), hcomm (y.1 : G) x.2]; simp [mul_assoc] }
  have hinj : Function.Injective f := by
    rintro ⟨⟨h₁, hh₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨h₂, hh₂⟩, ⟨k₂, hk₂⟩⟩ heq
    have hmem : h₂⁻¹ * h₁ ∈ H ⊓ K := ⟨H.mul_mem (H.inv_mem hh₂) hh₁, by
      have h' : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
        calc h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by group
          _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by rw [show h₁ * k₁ = h₂ * k₂ from heq]
          _ = k₂ * k₁⁻¹ := by group
      exact h' ▸ K.mul_mem hk₂ (K.inv_mem hk₁)⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hh : h₁ = h₂ := by
      calc h₁ = h₂ * (h₂⁻¹ * h₁) := by group
        _ = h₂ := by rw [hmem, mul_one]
    subst hh; have hk' : k₁ = k₂ := mul_left_cancel heq; subst hk'; rfl
  exact ⟨MulEquiv.ofBijective f
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Nat.card_prod, hcard]⟩)⟩

private theorem neg_one_ne_one_units_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (-1 : (ZMod p)ˣ) ≠ 1 := fun h ↦ by
  have h2 : (2 : ZMod p) = 0 := by
    linear_combination -(by simpa using congrArg Units.val h : (-1 : ZMod p) = 1)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h2))

private theorem pow_div_two_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u : (ZMod p)ˣ) : u ^ ((p - 1) / 2) = 1 ∨ u ^ ((p - 1) / 2) = -1 := by
  have hsq : (u ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, odd_prime_two_mul_div_two hp2, ← ZMod.card_units p, pow_card_eq_one]
  have hv : ((u ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  exact (sq_eq_one_iff.mp hv).imp Units.ext Units.ext

private theorem existsUnique_involution_of_isCyclic_even {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) (heven : Even (Nat.card G)) : ∃! ι : G, ι ≠ 1 ∧ ι * ι = 1 := by
  have : IsCyclic G := hcyc
  have hpos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨m, hm⟩ := heven; obtain ⟨g, hg⟩ := hcyc
  have hord : orderOf g = 2 * m := by rw [orderOf_eq_card_of_forall_mem_zpowers hg]; omega
  let ι := g ^ m
  have hι1 : ι ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1); omega
  have hι2 : ι * ι = 1 := by dsimp [ι]; rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]
  have hord_two : ∀ z : G, z ≠ 1 → z * z = 1 → orderOf z = 2 := fun z hz1 hz2 ↦
    (orderOf_eq_iff (by decide)).mpr ⟨by rw [sq, hz2], fun k hk hk0 ↦ by
      have : k = 1 := by omega
      subst this; simpa using hz1⟩
  refine ⟨ι, ⟨hι1, hι2⟩, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  have hle : Subgroup.zpowers x = Subgroup.zpowers ι := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
      hord_two x hx1 hx2, hord_two ι hι1 hι2]
  have hx_mem := hle ▸ Subgroup.mem_zpowers x
  rw [Subgroup.mem_zpowers_iff_of_sq_eq_one (by rw [sq, hι2])] at hx_mem
  exact hx_mem.resolve_left hx1

private theorem eq_of_eq_on_Fx_and_w {Ft Fx M : Type*} [Field Ft] [Field Fx] [Field M]
    [Algebra Ft M] [Algebra Fx M] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤) {τ₁ τ₂ : M ≃ₐ[Ft] M}
    (hFx : ∀ x : Fx, τ₁ (algebraMap Fx M x) = τ₂ (algebraMap Fx M x)) (hw_eq : τ₁ w = τ₂ w) :
    τ₁ = τ₂ := by
  have hw_int : IsIntegral Fx w :=
    IsIntegral.of_pow (odd_prime_div_two_pos hp2) (by rw [hw]; exact isIntegral_algebraMap)
  have htopFx : Algebra.adjoin Fx {w} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hw_int.isAlgebraic,
      hgenM, IntermediateField.top_toSubalgebra]
  let φ : M →ₐ[Fx] M :=
    { toRingHom := (τ₂⁻¹ * τ₁).toRingHom
      commutes' := fun x ↦ by
        change τ₂.symm (τ₁ (algebraMap Fx M x)) = algebraMap Fx M x
        rw [hFx x, τ₂.symm_apply_apply] }
  have hφ : φ = AlgHom.id Fx M := AlgHom.ext_of_adjoin_eq_top htopFx
    (Set.eqOn_singleton.2 (show τ₂.symm (τ₁ w) = w by rw [hw_eq, τ₂.symm_apply_apply]))
  ext m
  exact τ₂.injective (by simpa [φ] using congrArg (fun f : M →ₐ[Fx] M ↦ τ₂ (f m)) hφ)

section QuadraticTower

variable {Ft Fx M : Type*} [Field Ft] [Field Fx] [Field M]
  [Algebra Ft Fx] [Algebra Fx M] [Algebra Ft M] [IsScalarTower Ft Fx M]
  {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [Algebra.IsQuadraticExtension Ft Fx]

section ProlongationCore

variable [Algebra (ZMod p) Fx] [Algebra (ZMod p) M] [IsScalarTower (ZMod p) Fx M]
  {σ₀ : Fx ≃ₐ[Ft] Fx} {w : M} {H : Fx} (hH0 : H ≠ 0)
  (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
  (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H)
  {c : Fxˣ} {a₀ : (ZMod p)ˣ}
  (hH_sym : H = algebraMap (ZMod p) Fx (a₀ : ZMod p) * σ₀ H * (c : Fx) ^ (p - 1))

include hp2 hH0 hw hgenM hH_not_pow in
private noncomputable def topMiddleEquiv :
    AdjoinRoot (X ^ ((p - 1) / 2) - C H⁻¹) ≃ₐ[Fx] M :=
  have := isSplittingField_top_middle hp2 hw hgenM
  adjoinRootXPowSubCEquiv (top_middle_primitiveRoots_nonempty hp2)
    (top_middle_irreducible hp2 hH0 hH_not_pow) hw

include hp2 hH0 hw hH_sym in
omit [Algebra.IsQuadraticExtension Ft Fx] in
private theorem liftInvolution_eval (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) :
    (X ^ ((p - 1) / 2) - C H⁻¹).eval₂ ((IsScalarTower.toAlgHom Ft Fx M).comp σ₀.toAlgHom)
      (algebraMap (ZMod p) M (u : ZMod p) * algebraMap Fx M ((c : Fx) ^ 2) * w) = 0 := by
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
  have hpow : (algebraMap (ZMod p) M (u : ZMod p) * algebraMap Fx M ((c : Fx) ^ 2) * w) ^
      ((p - 1) / 2) = algebraMap Fx M
      (algebraMap (ZMod p) Fx (a₀ : ZMod p) * (c : Fx) ^ (p - 1) * H⁻¹) := by
    rw [mul_pow, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hu, ← map_pow, ← pow_mul,
      odd_prime_two_mul_div_two hp2, hw, map_mul, map_mul,
      IsScalarTower.algebraMap_apply (ZMod p) Fx M]
  have hinv : algebraMap (ZMod p) Fx (a₀ : ZMod p) * (c : Fx) ^ (p - 1) * H⁻¹ = σ₀ H⁻¹ := by
    rw [map_inv₀]; apply eq_inv_of_mul_eq_one_right
    calc σ₀ H * (algebraMap (ZMod p) Fx (a₀ : ZMod p) * (c : Fx) ^ (p - 1) * H⁻¹)
        = (algebraMap (ZMod p) Fx (a₀ : ZMod p) * σ₀ H * (c : Fx) ^ (p - 1)) * H⁻¹ := by ring
      _ = H * H⁻¹ := by rw [← hH_sym]
      _ = 1 := mul_inv_cancel₀ hH0
  rw [hpow, hinv]; rfl

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Given `u : (ZMod p)ˣ` with `u ^ ((p - 1) / 2) = a₀`, constructs the unique `Ft`-automorphism
`liftInvolution` of `M` prolonging `σ₀` and sending `w ↦ u * c ^ 2 * w`. -/
noncomputable def liftInvolution (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) : M ≃ₐ[Ft] M :=
  have := finiteDimensional_top_middle hp2 hw hgenM
  have : FiniteDimensional Ft M := Module.Finite.trans Fx M
  let ψ : M →ₐ[Ft] M :=
    (AdjoinRoot.liftAlgHom (X ^ ((p - 1) / 2) - C H⁻¹)
      ((IsScalarTower.toAlgHom Ft Fx M).comp σ₀.toAlgHom)
      (algebraMap (ZMod p) M (u : ZMod p) * algebraMap Fx M ((c : Fx) ^ 2) * w)
      (liftInvolution_eval hp2 hH0 hw hH_sym u hu)).comp
      ((topMiddleEquiv hp2 hH0 hw hgenM hH_not_pow).symm.restrictScalars Ft).toAlgHom
  AlgEquiv.ofBijective ψ
    ⟨ψ.toRingHom.injective, ψ.toLinearMap.surjective_of_injective ψ.toRingHom.injective⟩

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `liftInvolution u hu` extends `σ₀` along `algebraMap Fx M`. -/
theorem liftInvolution_algebraMap (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) (x : Fx) :
    liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu (algebraMap Fx M x) =
      algebraMap Fx M (σ₀ x) := by
  have hcomm : (topMiddleEquiv hp2 hH0 hw hgenM hH_not_pow).symm (algebraMap Fx M x) =
      AdjoinRoot.of (X ^ ((p - 1) / 2) - C H⁻¹) x := by
    rw [← AdjoinRoot.algebraMap_eq]
    exact (topMiddleEquiv hp2 hH0 hw hgenM hH_not_pow).symm.commutes x
  change AdjoinRoot.liftAlgHom (X ^ ((p - 1) / 2) - C H⁻¹)
      ((IsScalarTower.toAlgHom Ft Fx M).comp σ₀.toAlgHom)
      (algebraMap (ZMod p) M (u : ZMod p) * algebraMap Fx M ((c : Fx) ^ 2) * w)
      (liftInvolution_eval hp2 hH0 hw hH_sym u hu)
      ((topMiddleEquiv hp2 hH0 hw hgenM hH_not_pow).symm (algebraMap Fx M x)) = _
  rw [hcomm, AdjoinRoot.liftAlgHom_of]; rfl

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `liftInvolution u hu` sends `w` to `u * c ^ 2 * w`. -/
theorem liftInvolution_w (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) :
    liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu w =
      algebraMap (ZMod p) M (u : ZMod p) * algebraMap Fx M ((c : Fx) ^ 2) * w := by
  have hroot : (topMiddleEquiv hp2 hH0 hw hgenM hH_not_pow).symm w =
      AdjoinRoot.root (X ^ ((p - 1) / 2) - C H⁻¹) := by
    have := isSplittingField_top_middle hp2 hw hgenM
    exact adjoinRootXPowSubCEquiv_symm_eq_root (top_middle_primitiveRoots_nonempty hp2)
      (top_middle_irreducible hp2 hH0 hH_not_pow) hw
  change AdjoinRoot.liftAlgHom (X ^ ((p - 1) / 2) - C H⁻¹)
      ((IsScalarTower.toAlgHom Ft Fx M).comp σ₀.toAlgHom)
      (algebraMap (ZMod p) M (u : ZMod p) * algebraMap Fx M ((c : Fx) ^ 2) * w)
      (liftInvolution_eval hp2 hH0 hw hH_sym u hu)
      ((topMiddleEquiv hp2 hH0 hw hgenM hH_not_pow).symm w) = _
  rw [hroot, AdjoinRoot.liftAlgHom_root]

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Distinct roots `u` of `u ^ ((p - 1) / 2) = a₀` produce distinct prolongations of `σ₀`. -/
theorem liftInvolution_injective {u₁ u₂ : (ZMod p)ˣ} (hu₁ : u₁ ^ ((p - 1) / 2) = a₀)
    (hu₂ : u₂ ^ ((p - 1) / 2) = a₀)
    (heq : liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₁ hu₁ =
      liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₂ hu₂) : u₁ = u₂ := by
  have hw_eq := congrArg (fun τ : M ≃ₐ[Ft] M ↦ τ w) heq
  rw [liftInvolution_w, liftInvolution_w] at hw_eq
  have hc0 : algebraMap Fx M ((c : Fx) ^ 2) ≠ 0 := by
    rw [map_pow, Ne, pow_eq_zero_iff two_ne_zero, map_eq_zero]; exact c.ne_zero
  exact Units.ext ((algebraMap (ZMod p) M).injective
    ((mul_left_inj' hc0).mp ((mul_left_inj' (w_ne_zero hp2 hH0 hw)).mp hw_eq)))

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- No prolongation `liftInvolution u hu` fixes `Fx`. -/
theorem liftInvolution_notMem_range_restrictScalarsHom (hσ₀ : σ₀ ≠ 1) (u : (ZMod p)ˣ)
    (hu : u ^ ((p - 1) / 2) = a₀) :
    liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu ∉
      (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range := by
  rintro ⟨τ, hτ⟩; apply hσ₀; ext x
  have hx := congrArg (fun φ : M ≃ₐ[Ft] M ↦ φ (algebraMap Fx M x)) hτ
  simp only [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, τ.commutes] at hx
  rw [liftInvolution_algebraMap] at hx
  exact (algebraMap Fx M).injective hx.symm

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Formula for `liftInvolution u hu` acting on `f := algebraMap Fx M (ρ : Fx) * w`. -/
theorem liftInvolution_apply_f (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) (ρ : Fxˣ) {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) :
    liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu f =
      algebraMap (ZMod p) M (u : ZMod p) *
        algebraMap Fx M ((ρ : Fx)⁻¹ * σ₀ (ρ : Fx) * (c : Fx) ^ 2) * f := by
  rw [hf, map_mul, liftInvolution_algebraMap, liftInvolution_w]
  simp only [map_mul, map_inv₀]
  have hρ0 : algebraMap Fx M (ρ : Fx) ≠ 0 := by simp
  field_simp [hρ0]

end ProlongationCore

section FullTower

variable [Algebra (ZMod p) Ft] [Algebra (ZMod p) Fx] [Algebra (ZMod p) M]
  [IsScalarTower (ZMod p) Ft Fx] [IsScalarTower (ZMod p) Fx M]
  {σ₀ : Fx ≃ₐ[Ft] Fx} {w : M} {H : Fx} (hH0 : H ≠ 0)
  (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
  (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H)
  {c : Fxˣ} {a₀ : (ZMod p)ˣ}
  (hH_sym : H = algebraMap (ZMod p) Fx (a₀ : ZMod p) * σ₀ H * (c : Fx) ^ (p - 1))

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
private theorem liftInvolution_algebraMap_zmod (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀)
    (z : ZMod p) :
    liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu (algebraMap (ZMod p) M z) =
      algebraMap (ZMod p) M z := by
  rw [IsScalarTower.algebraMap_apply (ZMod p) Fx M, liftInvolution_algebraMap,
    IsScalarTower.algebraMap_apply (ZMod p) Ft Fx, σ₀.commutes,
    ← IsScalarTower.algebraMap_apply (ZMod p) Ft Fx,
    ← IsScalarTower.algebraMap_apply (ZMod p) Fx M]

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Classification of `Gal(M / Ft)`: every `τ : M ≃ₐ[Ft] M` either restricts from `Gal(M / Fx)`
or equals `liftInvolution u hu` for some `u : (ZMod p)ˣ` with `u ^ ((p - 1) / 2) = a₀`. -/
theorem eq_restrictScalars_or_eq_liftInvolution (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    (τ : M ≃ₐ[Ft] M) :
    (∃ τ' : M ≃ₐ[Fx] M, τ = AlgEquiv.restrictScalarsHom Ft τ') ∨
      ∃ (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀),
        τ = liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu := by
  have := neZero_two_of_algebra_zmod (F := Ft) hp2
  obtain ⟨s, d, hs_not, hs2, _, hmem⟩ := exists_quadratic_basis Ft Fx
  have hs_ne : σ₀ s = -s :=
    (σ₀.apply_eq_or_eq_neg_of_sq_eq hs2).resolve_left fun h ↦ hs_not
      ((Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self Ft Fx hσ₀).mpr h)
  have hsM2 : (algebraMap Fx M s) ^ 2 = algebraMap Ft M (d : Ft) := by
    rw [← map_pow, hs2, IsScalarTower.algebraMap_apply Ft Fx M]
  rcases τ.apply_eq_or_eq_neg_of_sq_eq hsM2 with hfix_s | hneg_s
  · left
    have hfix_Fx : ∀ x : Fx, τ (algebraMap Fx M x) = algebraMap Fx M x := fun x ↦ by
      obtain ⟨a, b, rfl⟩ := hmem x
      rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply Ft Fx M,
        ← IsScalarTower.algebraMap_apply Ft Fx M, map_add, map_mul, τ.commutes, τ.commutes,
        hfix_s]
    exact ⟨{ toRingEquiv := τ.toRingEquiv, commutes' := hfix_Fx }, AlgEquiv.ext fun _ ↦ rfl⟩
  · right
    have hact_Fx : ∀ x : Fx, τ (algebraMap Fx M x) = algebraMap Fx M (σ₀ x) := fun x ↦ by
      obtain ⟨a, b, rfl⟩ := hmem x
      simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply Ft Fx M, τ.commutes,
        hneg_s, σ₀.commutes, hs_ne, map_neg]
    obtain ⟨u₀, hu₀⟩ := exists_pow_div_two_eq_of_eq_one_or_neg_one hp2 ha₀
    let L₀ := liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₀ hu₀
    let ψ := L₀⁻¹ * τ
    have hψ_Fx : ∀ x : Fx, ψ (algebraMap Fx M x) = algebraMap Fx M x := fun x ↦ by
      change L₀.symm (τ (algebraMap Fx M x)) = algebraMap Fx M x
      rw [hact_Fx x]; apply L₀.injective
      rw [L₀.apply_symm_apply, liftInvolution_algebraMap]
    let ψ' : M ≃ₐ[Fx] M := { toRingEquiv := ψ.toRingEquiv, commutes' := hψ_Fx }
    let v := kummerRatioHom Fx M p w (w_ne_zero hp2 hH0 hw) (w_pow_sub_one_mem hp2 hw) ψ'
    have hv_pow : v ^ ((p - 1) / 2) = 1 :=
      (mem_squaresSubgroup_iff_pow_div_two_eq_one hp2 v).mp
        ((kummerRatioHom_top_middle_range hp2 hH0 hw hgenM hH_not_pow) ▸ ⟨ψ', rfl⟩)
    refine ⟨u₀ * v, by rw [mul_pow, hu₀, hv_pow, mul_one],
      eq_of_eq_on_Fx_and_w hp2 hw hgenM (fun x ↦ ?_) ?_⟩
    · rw [hact_Fx x, liftInvolution_algebraMap]
    · have hψw : ψ w = algebraMap (ZMod p) M (v : ZMod p) * w :=
        apply_eq_algebraMap_kummerRatioHom_mul Fx M p w (w_ne_zero hp2 hH0 hw)
          (w_pow_sub_one_mem hp2 hw) ψ'
      have hL₀_zmod := liftInvolution_algebraMap_zmod hp2 hH0 hw hgenM hH_not_pow hH_sym u₀ hu₀
        (v : ZMod p)
      rw [show τ = L₀ * ψ by dsimp [ψ]; group, AlgEquiv.mul_apply, hψw, map_mul, hL₀_zmod,
        liftInvolution_w, liftInvolution_w, Units.val_mul, map_mul]; ring

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `|Gal(M / Ft)| = p - 1`. -/
theorem card_gal_top_bottom (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1) :
    Nat.card (M ≃ₐ[Ft] M) = p - 1 := by
  classical
  have : IsGalois Fx M := isGalois_top_middle hp2 hw hgenM
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  let H₀ := (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range
  have hH₀_card : Nat.card H₀ = (p - 1) / 2 := by
    rw [Nat.card_congr (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective Ft (S := Fx)
      (A := M))).toEquiv.symm, IsGalois.card_aut_eq_finrank Fx M,
      finrank_top_middle hp2 hH0 hw hgenM hH_not_pow]
  have : Finite H₀ := Nat.finite_of_card_ne_zero (hH₀_card ▸ (odd_prime_div_two_pos hp2).ne')
  obtain ⟨u₀, hu₀⟩ := exists_pow_div_two_eq_of_eq_one_or_neg_one hp2 ha₀
  let L₀ := liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₀ hu₀
  have hL₀_not : L₀ ∉ H₀ := liftInvolution_notMem_range_restrictScalarsHom
    hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ u₀ hu₀
  have hcoset : ∀ τ : M ≃ₐ[Ft] M, τ ∈ H₀ ∨ L₀⁻¹ * τ ∈ H₀ := fun τ ↦ by
    rcases eq_restrictScalars_or_eq_liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ τ
      with ⟨τ', rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨τ', rfl⟩
    · right
      have hfx : ∀ x : Fx, (L₀⁻¹ * liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu)
          (algebraMap Fx M x) = algebraMap Fx M x := fun x ↦ by
        change L₀.symm (liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu
          (algebraMap Fx M x)) = _
        rw [liftInvolution_algebraMap]; apply L₀.injective
        rw [L₀.apply_symm_apply, liftInvolution_algebraMap]
      exact ⟨{ toRingEquiv := (L₀⁻¹ * liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym
        u hu).toRingEquiv, commutes' := hfx }, rfl⟩
  let hequiv : (M ≃ₐ[Ft] M) ≃ H₀ ⊕ H₀ :=
    { toFun := fun τ ↦ if h : τ ∈ H₀ then Sum.inl ⟨τ, h⟩
        else Sum.inr ⟨L₀⁻¹ * τ, (hcoset τ).resolve_left h⟩
      invFun := Sum.elim Subtype.val (fun x ↦ L₀ * x.1)
      left_inv := fun τ ↦ by dsimp; split_ifs <;> simp
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hnot : L₀ * x ∉ H₀ := fun hmem ↦
            hL₀_not (by simpa using H₀.mul_mem hmem (H₀.inv_mem hx))
          simp [hnot] }
  rw [Nat.card_congr hequiv, Nat.card_sum, hH₀_card, ← two_mul, odd_prime_two_mul_div_two hp2]

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `M / Ft` is a Galois extension. -/
theorem isGalois_top_bottom (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1) : IsGalois Ft M := by
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  exact IsGalois.of_card_aut_eq_finrank Ft M
    ((card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀).trans
      (finrank_top_bottom hp2 hH0 hw hgenM hH_not_pow).symm)

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `Gal(M / Ft)` is commutative (`IsMulCommutative`). -/
theorem isMulCommutative_gal_top_bottom (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1) :
    IsMulCommutative (M ≃ₐ[Ft] M) := by
  have : IsGalois Fx M := isGalois_top_middle hp2 hw hgenM
  have : IsCyclic (M ≃ₐ[Fx] M) := isCyclic_top_middle hp2 hw hgenM
  have hcomm_fx : ∀ a b : M ≃ₐ[Fx] M, a * b = b * a := fun a b ↦ by
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (M ≃ₐ[Fx] M))
    obtain ⟨i, rfl⟩ := hg a; obtain ⟨j, rfl⟩ := hg b; rw [← zpow_add, ← zpow_add, add_comm]
  have hL_comm_R : ∀ (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) (τ' : M ≃ₐ[Fx] M),
      liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu *
        AlgEquiv.restrictScalarsHom Ft τ' =
      AlgEquiv.restrictScalarsHom Ft τ' *
        liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu := by
    intro u hu τ'
    refine eq_of_eq_on_Fx_and_w hp2 hw hgenM
      (fun x ↦ by simp [AlgEquiv.mul_apply, τ'.commutes, liftInvolution_algebraMap]) ?_
    let v := kummerRatioHom Fx M p w (w_ne_zero hp2 hH0 hw) (w_pow_sub_one_mem hp2 hw) τ'
    have hτ'w : τ' w = algebraMap (ZMod p) M (v : ZMod p) * w :=
      apply_eq_algebraMap_kummerRatioHom_mul Fx M p w (w_ne_zero hp2 hH0 hw)
        (w_pow_sub_one_mem hp2 hw) τ'
    have hL_zmod := liftInvolution_algebraMap_zmod hp2 hH0 hw hgenM hH_not_pow hH_sym u hu
      (v : ZMod p)
    have hτ'_zmod : τ' (algebraMap (ZMod p) M (u : ZMod p)) =
        algebraMap (ZMod p) M (u : ZMod p) := by
      rw [IsScalarTower.algebraMap_apply (ZMod p) Fx M, τ'.commutes,
        ← IsScalarTower.algebraMap_apply (ZMod p) Fx M]
    simp only [AlgEquiv.mul_apply, AlgEquiv.restrictScalarsHom_apply,
      AlgEquiv.restrictScalars_apply]
    rw [hτ'w, map_mul, hL_zmod, liftInvolution_w, map_mul, map_mul, hτ'_zmod, τ'.commutes,
      hτ'w]; ring
  have hL_comm_L : ∀ (u₁ u₂ : (ZMod p)ˣ) (hu₁ : u₁ ^ ((p - 1) / 2) = a₀)
      (hu₂ : u₂ ^ ((p - 1) / 2) = a₀),
      liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₁ hu₁ *
        liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₂ hu₂ =
      liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₂ hu₂ *
        liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₁ hu₁ := by
    intro u₁ u₂ hu₁ hu₂
    have hL_apply_w : ∀ (u u' : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀)
        (hu' : u' ^ ((p - 1) / 2) = a₀),
        liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu
          (liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u' hu' w) =
        algebraMap (ZMod p) M ((u * u' : (ZMod p)ˣ) : ZMod p) *
          algebraMap Fx M ((c : Fx) ^ 2 * (σ₀ (c : Fx)) ^ 2) * w := fun u u' hu hu' ↦ by
      rw [liftInvolution_w, map_mul, map_mul,
        liftInvolution_algebraMap_zmod hp2 hH0 hw hgenM hH_not_pow hH_sym u hu,
        liftInvolution_algebraMap, map_pow, liftInvolution_w, Units.val_mul, map_mul, map_mul]
      ring
    refine eq_of_eq_on_Fx_and_w hp2 hw hgenM
      (fun x ↦ by simp only [AlgEquiv.mul_apply, liftInvolution_algebraMap]) ?_
    simp only [AlgEquiv.mul_apply]
    rw [hL_apply_w u₁ u₂ hu₁ hu₂, hL_apply_w u₂ u₁ hu₂ hu₁, mul_comm u₁ u₂]
  refine ⟨⟨fun τ₁ τ₂ ↦ ?_⟩⟩
  rcases eq_restrictScalars_or_eq_liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ τ₁
    with ⟨τ₁', rfl⟩ | ⟨u₁, hu₁, rfl⟩ <;>
    rcases eq_restrictScalars_or_eq_liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ τ₂
      with ⟨τ₂', rfl⟩ | ⟨u₂, hu₂, rfl⟩
  · rw [← map_mul, ← map_mul, hcomm_fx τ₁' τ₂']
  · exact (hL_comm_R u₂ hu₂ τ₁').symm
  · exact hL_comm_R u₁ hu₁ τ₂'
  · exact hL_comm_L u₁ u₂ hu₁ hu₂

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `M / Ft` is an abelian Galois extension. -/
theorem isAbelianGalois_top_bottom (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1) :
    IsAbelianGalois Ft M :=
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : IsMulCommutative (M ≃ₐ[Ft] M) :=
    isMulCommutative_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  {}

section InvolutionCriterion

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Action of `(liftInvolution u hu) ^ 2` on `w`: it multiplies `w` by `(u * k) ^ 2`. -/
theorem liftInvolution_sq_apply_w {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) :
    ((liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu) ^ 2) w =
      algebraMap (ZMod p) M (((u * k) ^ 2 : (ZMod p)ˣ) : ZMod p) * w := by
  let uM := algebraMap Fx M (algebraMap (ZMod p) Fx (u : ZMod p))
  rw [sq, AlgEquiv.mul_apply, liftInvolution_w, map_mul, map_mul,
    liftInvolution_algebraMap_zmod hp2 hH0 hw hgenM hH_not_pow hH_sym u hu,
    liftInvolution_algebraMap, map_pow, liftInvolution_w,
    IsScalarTower.algebraMap_apply (ZMod p) Fx M]
  calc uM * algebraMap Fx M ((σ₀ (c : Fx)) ^ 2) * (uM * algebraMap Fx M ((c : Fx) ^ 2) * w)
      = algebraMap Fx M ((algebraMap (ZMod p) Fx (u : ZMod p)) ^ 2 *
          ((c : Fx) * σ₀ (c : Fx)) ^ 2) * w := by
        dsimp [uM]; simp only [map_pow, map_mul]; ring
    _ = algebraMap (ZMod p) M (((u * k) ^ 2 : (ZMod p)ˣ) : ZMod p) * w := by
        rw [hk, ← map_pow, ← map_pow, ← map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) Fx M]
        push_cast; ring_nf

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `liftInvolution u hu` is an involution if and only if `u = k⁻¹` or `u = -k⁻¹`. -/
theorem liftInvolution_sq_eq_one_iff {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀) :
    (liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu) ^ 2 = 1 ↔
      u = k⁻¹ ∨ u = -k⁻¹ := by
  constructor
  · intro hsq
    have hw_eq := congrArg (fun τ : M ≃ₐ[Ft] M ↦ τ w) hsq
    rw [liftInvolution_sq_apply_w hp2 hH0 hw hgenM hH_not_pow hH_sym hk u hu,
      AlgEquiv.one_apply] at hw_eq
    have heq1 : algebraMap (ZMod p) M (((u * k) ^ 2 : (ZMod p)ˣ) : ZMod p) = 1 :=
      (mul_left_inj' (w_ne_zero hp2 hH0 hw)).mp (by simpa using hw_eq)
    have huk2 : ((u * k : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 :=
      (algebraMap (ZMod p) M).injective (by simpa using heq1)
    rcases sq_eq_one_iff.mp huk2 with h | h
    · exact Or.inl (eq_inv_of_mul_eq_one_left (Units.ext h))
    · have hmul : u * k = -1 := Units.ext h
      exact Or.inr (by
        calc u = (u * k) * k⁻¹ := (mul_inv_cancel_right u k).symm
          _ = -1 * k⁻¹ := by rw [hmul]
          _ = -k⁻¹ := neg_one_mul k⁻¹)
  · intro h
    have huk2 : (u * k) ^ 2 = 1 := by
      rcases h with rfl | rfl
      · simp
      · rw [neg_mul, inv_mul_cancel, neg_sq, one_pow]
    refine eq_of_eq_on_Fx_and_w hp2 hw hgenM (fun x ↦ ?_) ?_
    · rw [sq, AlgEquiv.mul_apply, liftInvolution_algebraMap, liftInvolution_algebraMap,
        ← AlgEquiv.mul_apply, Algebra.IsQuadraticExtension.algEquiv_mul_self Ft Fx σ₀]; rfl
    · rw [liftInvolution_sq_apply_w hp2 hH0 hw hgenM hH_not_pow hH_sym hk u hu, huk2,
        Units.val_one, map_one, one_mul, AlgEquiv.one_apply]

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- There exists an involution `τ : M ≃ₐ[Ft] M` outside `Gal(M / Fx)` if and only if
`(k⁻¹) ^ ((p - 1) / 2) = a₀` or `(-k⁻¹) ^ ((p - 1) / 2) = a₀`. -/
theorem exists_involution_notMem_range_restrictScalarsHom_iff (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p)) :
    (∃ τ : M ≃ₐ[Ft] M, τ * τ = 1 ∧
        τ ∉ (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range) ↔
      (k⁻¹) ^ ((p - 1) / 2) = a₀ ∨ (-k⁻¹) ^ ((p - 1) / 2) = a₀ := by
  constructor
  · rintro ⟨τ, hτsq, hτ_not⟩
    rcases eq_restrictScalars_or_eq_liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ τ
      with ⟨τ', rfl⟩ | ⟨u, hu, rfl⟩
    · exact absurd ⟨τ', rfl⟩ hτ_not
    · rcases (liftInvolution_sq_eq_one_iff hp2 hH0 hw hgenM hH_not_pow hH_sym hk u hu).mp
          (by rw [sq]; exact hτsq) with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hu
  · rintro (h | h)
    · exact ⟨liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym k⁻¹ h,
        by rw [← sq]; exact (liftInvolution_sq_eq_one_iff hp2 hH0 hw hgenM hH_not_pow hH_sym hk
          k⁻¹ h).mpr (Or.inl rfl),
        liftInvolution_notMem_range_restrictScalarsHom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀
          k⁻¹ h⟩
    · exact ⟨liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym (-k⁻¹) h,
        by rw [← sq]; exact (liftInvolution_sq_eq_one_iff hp2 hH0 hw hgenM hH_not_pow hH_sym hk
          (-k⁻¹) h).mpr (Or.inr rfl),
        liftInvolution_notMem_range_restrictScalarsHom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀
          (-k⁻¹) h⟩

end InvolutionCriterion

section GaloisGroupClassification

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
private theorem mulEquiv_gal_top_bottom_prod_of_involution (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {ι : M ≃ₐ[Ft] M} (hι2 : ι * ι = 1)
    (hι_not : ι ∉ (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range) :
    Nonempty ((M ≃ₐ[Ft] M) ≃* Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have : IsGalois Fx M := isGalois_top_middle hp2 hw hgenM
  have : IsCyclic (M ≃ₐ[Fx] M) := isCyclic_top_middle hp2 hw hgenM
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  let H₀ := (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range
  let K₀ := Subgroup.zpowers ι
  have hinf : H₀ ⊓ K₀ = ⊥ := by
    rw [eq_bot_iff]; rintro τ ⟨hτH, hτK⟩
    change τ ∈ K₀ at hτK
    rw [Subgroup.mem_zpowers_iff_of_sq_eq_one (by rw [sq]; exact hι2)] at hτK
    exact hτK.elim (fun h ↦ h ▸ Subgroup.mem_bot.mpr rfl) (fun h ↦ absurd (h ▸ hτH) hι_not)
  have hH₀_card : Nat.card H₀ = (p - 1) / 2 := by
    rw [Nat.card_congr (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective Ft (S := Fx)
      (A := M))).toEquiv.symm, IsGalois.card_aut_eq_finrank Fx M,
      finrank_top_middle hp2 hH0 hw hgenM hH_not_pow]
  have hK₀_card : Nat.card K₀ = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_iff (by decide)]
    exact ⟨by rw [sq, hι2], fun n hn hn0 hn1 ↦ by
      have : n = 1 := by omega
      subst this; rw [pow_one] at hn1; exact hι_not (hn1 ▸ Subgroup.one_mem _)⟩
  have hcomm :=
    (isMulCommutative_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀).is_comm.comm
  obtain ⟨eProd⟩ := subgroup_prod_mulEquiv hcomm hinf (by
    rw [hH₀_card, hK₀_card, mul_comm, odd_prime_two_mul_div_two hp2,
      card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀])
  have : IsCyclic H₀ := isCyclic_of_surjective _ (MonoidHom.ofInjective
    (AlgEquiv.restrictScalarsHom_injective Ft (S := Fx) (A := M))).surjective
  have : IsCyclic K₀ := Subgroup.isCyclic_zpowers ι
  let eH : H₀ ≃* Multiplicative (ZMod ((p - 1) / 2)) := by
    rw [← hH₀_card]; exact (zmodCyclicMulEquiv (inferInstance : IsCyclic H₀)).symm
  let eK : K₀ ≃* Multiplicative (ZMod 2) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic K₀)).symm.trans (zmodCongrMulEquiv hK₀_card)
  exact ⟨eProd.symm.trans ((eH.prodCongr eK).trans (mulEquivProdSplit ((p - 1) / 2) 2).symm)⟩

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Case `p % 4 = 3` of `prop:Galh`: there is a unique involution `ι` outside `Gal(M / Fx)`. -/
theorem existsUnique_involution_notMem_range_of_mod_four_eq_three (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p)) (hp4 : p % 4 = 3) :
    ∃! ι : M ≃ₐ[Ft] M, ι * ι = 1 ∧
      ι ∉ (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range := by
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  have hneg_pow : (-k⁻¹) ^ ((p - 1) / 2) = -((k⁻¹) ^ ((p - 1) / 2)) := by
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, neg_one_mul]
  have hdisj : ((k⁻¹) ^ ((p - 1) / 2) = a₀ ∧ (-k⁻¹) ^ ((p - 1) / 2) ≠ a₀) ∨
      ((k⁻¹) ^ ((p - 1) / 2) ≠ a₀ ∧ (-k⁻¹) ^ ((p - 1) / 2) = a₀) := by
    rcases pow_div_two_eq_one_or_neg_one hp2 k⁻¹ with h | h <;> rcases ha₀ with rfl | rfl <;>
      simp [h, hneg_pow, neg_one_ne_one_units_zmod hp2, (neg_one_ne_one_units_zmod hp2).symm]
  obtain ⟨u, hu_eq, hu_pow⟩ : ∃ u : (ZMod p)ˣ, (u = k⁻¹ ∨ u = -k⁻¹) ∧ u ^ ((p - 1) / 2) = a₀ :=
    hdisj.elim (fun ⟨h1, _⟩ ↦ ⟨k⁻¹, Or.inl rfl, h1⟩) (fun ⟨_, h2⟩ ↦ ⟨-k⁻¹, Or.inr rfl, h2⟩)
  refine ⟨liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu_pow,
    ⟨by rw [← sq]; exact (liftInvolution_sq_eq_one_iff hp2 hH0 hw hgenM hH_not_pow hH_sym hk
        u hu_pow).mpr hu_eq,
      liftInvolution_notMem_range_restrictScalarsHom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀
        u hu_pow⟩, fun τ ⟨hτ2, hτ_not⟩ ↦ ?_⟩
  rcases eq_restrictScalars_or_eq_liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ τ
    with ⟨τ', rfl⟩ | ⟨v, hv_pow, rfl⟩
  · exact absurd ⟨τ', rfl⟩ hτ_not
  · have hv_eq := (liftInvolution_sq_eq_one_iff hp2 hH0 hw hgenM hH_not_pow hH_sym hk
      v hv_pow).mp (by rw [sq]; exact hτ2)
    have huv : v = u := by
      rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hv_eq.resolve_right fun hn ↦ h2 (hn ▸ hv_pow)).trans
          (hu_eq.resolve_right fun hn ↦ h2 (hn ▸ hu_pow)).symm
      · exact (hv_eq.resolve_left fun hp' ↦ h1 (hp' ▸ hv_pow)).trans
          (hu_eq.resolve_left fun hp' ↦ h1 (hp' ▸ hu_pow)).symm
    subst huv; rfl

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- In case `p % 4 = 3`, `Gal(M / Ft)` is isomorphic to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem mulEquiv_gal_top_bottom_prod_of_mod_four_eq_three (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {k : (ZMod p)ˣ} (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (hp4 : p % 4 = 3) :
    Nonempty ((M ≃ₐ[Ft] M) ≃* Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  obtain ⟨ι, ⟨hι2, hι_not⟩, _⟩ := existsUnique_involution_notMem_range_of_mod_four_eq_three
    hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ hk hp4
  exact mulEquiv_gal_top_bottom_prod_of_involution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
    hι2 hι_not

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- In case `p % 4 = 3`, `Gal(M / Ft)` is cyclic. -/
theorem isCyclic_gal_top_bottom_of_mod_four_eq_three (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {k : (ZMod p)ˣ} (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (hp4 : p % 4 = 3) : IsCyclic (M ≃ₐ[Ft] M) := by
  obtain ⟨e⟩ := mulEquiv_gal_top_bottom_prod_of_mod_four_eq_three hp2 hH0 hw hgenM hH_not_pow hH_sym
    hσ₀ ha₀ hk hp4
  rw [(e.trans (mulEquivProdSplit ((p - 1) / 2) 2)).isCyclic, Group.isCyclic_prod_iff]
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod]
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  exact hodd.coprime_two_right

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- In case `p % 4 = 3`, `Gal(M / Ft)` is isomorphic to `Multiplicative (ZMod (p - 1))`. -/
theorem mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_three (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {k : (ZMod p)ˣ} (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (hp4 : p % 4 = 3) : Nonempty ((M ≃ₐ[Ft] M) ≃* Multiplicative (ZMod (p - 1))) :=
  have : IsCyclic (M ≃ₐ[Ft] M) := isCyclic_gal_top_bottom_of_mod_four_eq_three hp2 hH0 hw hgenM
    hH_not_pow hH_sym hσ₀ ha₀ hk hp4
  ⟨(card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀) ▸
    (zmodCyclicMulEquiv (inferInstance : IsCyclic (M ≃ₐ[Ft] M))).symm⟩

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- Case `p % 4 = 1` and `(k⁻¹) ^ ((p - 1) / 2) ≠ a₀` of `prop:Galh`:
`Gal(M / Ft)` is cyclic of order `p - 1`. -/
theorem isCyclic_gal_top_bottom_of_mod_four_eq_one_of_ne (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {k : (ZMod p)ˣ} (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (hp4 : p % 4 = 1) (hne : (k⁻¹) ^ ((p - 1) / 2) ≠ a₀) : IsCyclic (M ≃ₐ[Ft] M) := by
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have : IsGalois Fx M := isGalois_top_middle hp2 hw hgenM
  have : IsCyclic (M ≃ₐ[Fx] M) := isCyclic_top_middle hp2 hw hgenM
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  let e := (p - 1) / 2
  have he_pos : 0 < e := odd_prime_div_two_pos hp2
  have he_even : Even e := ⟨(p - 1) / 4, by omega⟩
  obtain ⟨u₀, hu₀⟩ := exists_pow_div_two_eq_of_eq_one_or_neg_one hp2 ha₀
  let L₀ := liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u₀ hu₀
  have hL₀_sq_Fx : ∀ x : Fx, (L₀ ^ 2) (algebraMap Fx M x) = algebraMap Fx M x := fun x ↦ by
    rw [sq, AlgEquiv.mul_apply]; dsimp [L₀]
    rw [liftInvolution_algebraMap, liftInvolution_algebraMap, ← AlgEquiv.mul_apply,
      Algebra.IsQuadraticExtension.algEquiv_mul_self Ft Fx σ₀, AlgEquiv.one_apply]
  let sqL₀ : M ≃ₐ[Fx] M := { toRingEquiv := (L₀ ^ 2).toRingEquiv, commutes' := hL₀_sq_Fx }
  let κ := kummerRatioHom Fx M p w (w_ne_zero hp2 hH0 hw) (w_pow_sub_one_mem hp2 hw)
  have hκ_sqL₀ : κ sqL₀ = (u₀ * k) ^ 2 := by
    apply Units.ext; apply (algebraMap (ZMod p) M).injective
    rw [algebraMap_kummerRatioHom,
      show sqL₀ w = _ from liftInvolution_sq_apply_w hp2 hH0 hw hgenM hH_not_pow hH_sym hk u₀ hu₀,
      mul_div_cancel_right₀ _ (w_ne_zero hp2 hH0 hw)]
  have hnot_sq : ∀ y ∈ squaresSubgroup p, y ^ 2 ≠ (u₀ * k) ^ 2 := fun y hy hy_eq ↦ by
    have hy_val : (y : ZMod p) ^ 2 = ((u₀ * k : (ZMod p)ˣ) : ZMod p) ^ 2 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hy_eq
    have hy_pow : y ^ e = 1 := (mem_squaresSubgroup_iff_pow_div_two_eq_one hp2 y).mp hy
    have huk_pow : (u₀ * k) ^ e = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_val with h | h
      · exact (Units.ext h) ▸ hy_pow
      · exact Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one,
            ← neg_neg ((u₀ * k : (ZMod p)ˣ) : ZMod p), ← h, he_even.neg_pow,
            ← Units.val_pow_eq_pow_val, hy_pow, Units.val_one])
    rw [mul_pow, hu₀] at huk_pow
    exact hne (by rw [inv_pow, eq_inv_of_mul_eq_one_right huk_pow, inv_inv])
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (M ≃ₐ[Fx] M))
  have hord_g : orderOf g = e := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, IsGalois.card_aut_eq_finrank Fx M,
      finrank_top_middle hp2 hH0 hw hgenM hH_not_pow]
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg sqL₀)
  have hj_odd : Odd j.natAbs := by
    by_contra hnot
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot; rw [← two_mul] at ht
    obtain ⟨r, hr⟩ : ∃ r : M ≃ₐ[Fx] M, r ^ 2 = sqL₀ := by
      rcases Int.natAbs_eq j with hpos | hneg
      · exact ⟨g ^ t, by rw [← pow_mul, mul_comm t 2, ← ht, ← zpow_natCast, ← hpos, hj]⟩
      · exact ⟨(g ^ t)⁻¹, by
          rw [inv_pow, ← pow_mul, mul_comm t 2, ← ht, ← zpow_natCast, ← zpow_neg, ← hneg, hj]⟩
    exact hnot_sq (κ r) ((kummerRatioHom_top_middle_range hp2 hH0 hw hgenM hH_not_pow) ▸ ⟨r, rfl⟩)
      (by rw [← map_pow, hr, hκ_sqL₀])
  let pow2 := ordProj[2] e; let m := ordCompl[2] e
  have h2m : pow2 * m = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hm_odd : Odd m := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun hmod ↦
    Nat.not_dvd_ordCompl Nat.prime_two he_pos.ne' (Nat.dvd_of_mod_eq_zero hmod))
  have hpow2_dvd : 2 ∣ pow2 := Nat.dvd_ordProj_of_dvd he_pos.ne' Nat.prime_two
    (even_iff_two_dvd.mp he_even)
  have hpow2_pos : 0 < pow2 := Nat.pos_of_ne_zero (by rintro h0; rw [h0, zero_mul] at h2m; omega)
  let x := L₀ ^ m; let y := (AlgEquiv.restrictScalarsHom Ft g) ^ pow2
  have hx_sq : x ^ 2 = AlgEquiv.restrictScalarsHom Ft ((g ^ m) ^ j) := by
    have hgm : (g ^ j) ^ m = (g ^ m) ^ j := by
      rw [← zpow_natCast (g ^ j) m, ← zpow_mul, mul_comm j m, zpow_mul, zpow_natCast]
    calc x ^ 2 = (L₀ ^ 2) ^ m := by dsimp [x]; rw [← pow_mul, mul_comm m 2, pow_mul]
      _ = (AlgEquiv.restrictScalarsHom Ft sqL₀) ^ m := rfl
      _ = AlgEquiv.restrictScalarsHom Ft ((g ^ j) ^ m) := by rw [← hj, map_pow]
      _ = AlgEquiv.restrictScalarsHom Ft ((g ^ m) ^ j) := by rw [hgm]
  have hord_gm : orderOf (g ^ m) = pow2 := by
    rw [orderOf_pow' g hm_odd.pos.ne', hord_g, ← h2m, Nat.gcd_eq_right (dvd_mul_left m pow2),
      Nat.mul_div_cancel _ hm_odd.pos]
  have hord_x2 : orderOf (x ^ 2) = pow2 := by
    rw [hx_sq, orderOf_injective (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M))
      (AlgEquiv.restrictScalarsHom_injective Ft) _, orderOf_zpow, hord_gm,
      (hj_odd.coprime_two_left.pow_left _).gcd_eq_one, Nat.div_one]
  have hord_x : orderOf x = 2 * pow2 := by
    have hdvd1 : orderOf x ∣ 2 * pow2 := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← hord_x2, pow_orderOf_eq_one]
    have hnot_dvd : ¬ orderOf x ∣ pow2 := fun hd ↦ by
      obtain ⟨q, hq⟩ := hpow2_dvd
      have hdvd_q := orderOf_dvd_of_pow_eq_one (by
        rw [← pow_mul, ← hq, orderOf_dvd_iff_pow_eq_one.mp hd] : (x ^ 2) ^ q = 1)
      rw [hord_x2] at hdvd_q; have := Nat.le_of_dvd (by omega) hdvd_q; omega
    have hdiv2 : orderOf (x ^ 2) = orderOf x / (orderOf x).gcd 2 := orderOf_pow x
    rw [hord_x2] at hdiv2
    rcases Nat.even_or_odd (orderOf x) with hx_even | hx_odd
    · obtain ⟨q, hq⟩ := hx_even; rw [← two_mul] at hq
      rw [hq, Nat.gcd_eq_right (dvd_mul_right 2 q), Nat.mul_div_cancel_left _ (by decide)] at hdiv2
      omega
    · rw [hx_odd.coprime_two_right.gcd_eq_one, Nat.div_one] at hdiv2
      exact absurd (hdiv2 ▸ dvd_rfl) hnot_dvd
  have hord_y : orderOf y = m := by
    rw [show y = AlgEquiv.restrictScalarsHom Ft (g ^ pow2) from (map_pow _ _ _).symm,
      orderOf_injective (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M))
        (AlgEquiv.restrictScalarsHom_injective Ft) _, orderOf_pow' g hpow2_pos.ne',
      hord_g, ← h2m, Nat.gcd_eq_right (dvd_mul_right pow2 m), Nat.mul_div_cancel_left _ hpow2_pos]
  have hcomm :=
    (isMulCommutative_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀).is_comm.comm
  have hcop_xy : Nat.Coprime (orderOf x) (orderOf y) := by
    rw [hord_x, hord_y]
    exact hm_odd.coprime_two_left.mul_left (hm_odd.coprime_two_left.pow_left _)
  have hord_xy : orderOf (x * y) = p - 1 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hcomm x y) hcop_xy, hord_x, hord_y,
      mul_assoc, h2m, odd_prime_two_mul_div_two hp2]
  refine ⟨x * y, fun τ ↦ ?_⟩
  rw [← Subgroup.mem_zpowers_iff, Subgroup.eq_top_of_card_eq (Subgroup.zpowers (x * y)) (by
    rw [Nat.card_zpowers, hord_xy,
      card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀])]
  exact Subgroup.mem_top τ

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- In case `p % 4 = 1` and `(k⁻¹) ^ ((p - 1) / 2) ≠ a₀`, `Gal(M / Ft)` is isomorphic to
`Multiplicative (ZMod (p - 1))`. -/
theorem mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_one_of_ne (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p)) (hp4 : p % 4 = 1)
    (hne : (k⁻¹) ^ ((p - 1) / 2) ≠ a₀) :
    Nonempty ((M ≃ₐ[Ft] M) ≃* Multiplicative (ZMod (p - 1))) :=
  have : IsCyclic (M ≃ₐ[Ft] M) := isCyclic_gal_top_bottom_of_mod_four_eq_one_of_ne hp2 hH0 hw
    hgenM hH_not_pow hH_sym hσ₀ ha₀ hk hp4 hne
  ⟨(card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀) ▸
    (zmodCyclicMulEquiv (inferInstance : IsCyclic (M ≃ₐ[Ft] M))).symm⟩

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- In case `p % 4 = 1` and `(k⁻¹) ^ ((p - 1) / 2) ≠ a₀`, the unique element of order `2` in
`Gal(M / Ft)` lies in `Gal(M / Fx)` and sends `w ↦ -w`. -/
theorem existsUnique_involution_mem_range_neg_w_of_mod_four_eq_one_of_ne (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p)) (hp4 : p % 4 = 1)
    (hne : (k⁻¹) ^ ((p - 1) / 2) ≠ a₀) :
    ∃! ι : M ≃ₐ[Ft] M, ι ≠ 1 ∧ ι * ι = 1 ∧
      ι ∈ (AlgEquiv.restrictScalarsHom Ft : (M ≃ₐ[Fx] M) →* (M ≃ₐ[Ft] M)).range ∧ ι w = -w := by
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have hcyc := isCyclic_gal_top_bottom_of_mod_four_eq_one_of_ne hp2 hH0 hw hgenM hH_not_pow hH_sym
    hσ₀ ha₀ hk hp4 hne
  have heven : Even (Nat.card (M ≃ₐ[Ft] M)) := by
    rw [card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀]
    exact ⟨(p - 1) / 2, by have := odd_prime_two_mul_div_two hp2; omega⟩
  obtain ⟨ι, ⟨_, _⟩, hι_uniq⟩ := existsUnique_involution_of_isCyclic_even hcyc heven
  have hneg1_mem : (-1 : (ZMod p)ˣ) ∈ squaresSubgroup p :=
    (neg_one_mem_squaresSubgroup_iff hp2).mpr hp4
  rw [← kummerRatioHom_top_middle_range hp2 hH0 hw hgenM hH_not_pow] at hneg1_mem
  obtain ⟨σ₂, hσ₂⟩ := hneg1_mem
  let ι' := AlgEquiv.restrictScalarsHom Ft σ₂
  have hι'_w : ι' w = -w := by
    change σ₂ w = -w
    rw [apply_eq_algebraMap_kummerRatioHom_mul Fx M p w (w_ne_zero hp2 hH0 hw)
      (w_pow_sub_one_mem hp2 hw) σ₂, hσ₂, Units.val_neg, Units.val_one, map_neg, map_one,
      neg_one_mul]
  have hι'_ne1 : ι' ≠ 1 := fun h1 ↦ by
    have hw_eq := congrArg (fun τ : M ≃ₐ[Ft] M ↦ τ w) h1
    rw [hι'_w, AlgEquiv.one_apply] at hw_eq
    have h20 : (2 : M) = 0 :=
      (mul_eq_zero.mp (by linear_combination -hw_eq)).resolve_right (w_ne_zero hp2 hH0 hw)
    exact (neZero_two_of_algebra_zmod (F := M) hp2).out h20
  have hσ₂_sq : σ₂ * σ₂ = 1 :=
    kummerRatioHom_injective Fx M p w (w_ne_zero hp2 hH0 hw) (w_pow_sub_one_mem hp2 hw) hgenM
      (by rw [map_mul, map_one, hσ₂]; simp)
  have hι'_sq : ι' * ι' = 1 := by rw [← map_mul, hσ₂_sq, map_one]
  exact ⟨ι', ⟨hι'_ne1, hι'_sq, ⟨σ₂, rfl⟩, hι'_w⟩, fun τ ⟨hτ1, hτ2, _, _⟩ ↦
    (hι_uniq τ ⟨hτ1, hτ2⟩).trans (hι_uniq ι' ⟨hι'_ne1, hι'_sq⟩).symm⟩

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- When `(k⁻¹) ^ ((p - 1) / 2) = a₀` (in particular in case `p % 4 = 1` of `prop:Galh`),
`Gal(M / Ft)` is isomorphic to `Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem mulEquiv_gal_top_bottom_prod_of_pow_eq (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {k : (ZMod p)ˣ} (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p))
    (heq : (k⁻¹) ^ ((p - 1) / 2) = a₀) :
    Nonempty ((M ≃ₐ[Ft] M) ≃* Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) :=
  mulEquiv_gal_top_bottom_prod_of_involution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
    (by rw [← sq]; exact (liftInvolution_sq_eq_one_iff hp2 hH0 hw hgenM hH_not_pow hH_sym hk
      k⁻¹ heq).mpr (Or.inl rfl))
    (liftInvolution_notMem_range_restrictScalarsHom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀
      k⁻¹ heq)

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- In case `p % 4 = 1` and `(k⁻¹) ^ ((p - 1) / 2) = a₀`, `Gal(M / Ft)` is not cyclic. -/
theorem not_isCyclic_gal_top_bottom_of_mod_four_eq_one_of_eq (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) {k : (ZMod p)ˣ}
    (hk : (c : Fx) * σ₀ (c : Fx) = algebraMap (ZMod p) Fx (k : ZMod p)) (hp4 : p % 4 = 1)
    (heq : (k⁻¹) ^ ((p - 1) / 2) = a₀) : ¬ IsCyclic (M ≃ₐ[Ft] M) := fun hcyc ↦ by
  obtain ⟨e⟩ := mulEquiv_gal_top_bottom_prod_of_pow_eq hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
    hk heq
  have hcyc' : IsCyclic (Multiplicative (ZMod ((p - 1) / 2)) × Multiplicative (ZMod 2)) :=
    (e.trans (mulEquivProdSplit ((p - 1) / 2) 2)).isCyclic.mp hcyc
  rw [Group.isCyclic_prod_iff] at hcyc'
  have hcop := hcyc'.2.2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod] at hcop
  have h2 : 2 ∣ Nat.gcd ((p - 1) / 2) 2 := Nat.dvd_gcd (by omega) dvd_rfl
  rw [hcop.gcd_eq_one] at h2; omega

end GaloisGroupClassification

section SubfieldInvolutionLink

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
private theorem exists_fixing_involution_of_finrank_eq_div_two (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) {f : M} (hdeg : Module.finrank Ft (Ft⟮f⟯) = (p - 1) / 2) :
    ∃ τ ∈ (Ft⟮f⟯).fixingSubgroup, τ ≠ 1 ∧ τ * τ = 1 := by
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have hcard_fix : Nat.card (Ft⟮f⟯.fixingSubgroup) = 2 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have hmul := Module.finrank_mul_finrank Ft (Ft⟮f⟯) M
    have htop := finrank_top_bottom (Ft := Ft) hp2 hH0 hw hgenM hH_not_pow
    have h2 := odd_prime_two_mul_div_two hp2
    have hpos := odd_prime_div_two_pos hp2
    rw [hdeg, htop] at hmul
    exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
  have : Nontrivial (Ft⟮f⟯.fixingSubgroup) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard_fix]; decide)
  obtain ⟨⟨τ, hτ_mem⟩, hτ1⟩ := exists_ne (1 : Ft⟮f⟯.fixingSubgroup)
  refine ⟨τ, hτ_mem, fun h ↦ hτ1 (Subtype.ext h), ?_⟩
  let := Fintype.ofFinite (Ft⟮f⟯.fixingSubgroup)
  have hpow := pow_card_eq_one (x := (⟨τ, hτ_mem⟩ : Ft⟮f⟯.fixingSubgroup))
  rw [← Nat.card_eq_fintype_card, hcard_fix, sq] at hpow
  exact congrArg Subtype.val hpow

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- `[Ft⟮f⟯ : Ft] = (p - 1) / 2` if and only if some prolongation `liftInvolution u hu` fixes
`f`. -/
theorem finrank_adjoin_f_eq_div_two_iff_exists_liftInvolution_fix (hσ₀ : σ₀ ≠ 1)
    (ha₀ : a₀ = 1 ∨ a₀ = -1) (ρ : Fxˣ) {f : M} (hf : f = algebraMap Fx M (ρ : Fx) * w) :
    Module.finrank Ft (Ft⟮f⟯) = (p - 1) / 2 ↔
      ∃ (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = a₀),
        liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu f = f := by
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  constructor
  · intro hdeg
    obtain ⟨τ, hτ_mem, hτ_ne1, _⟩ := exists_fixing_involution_of_finrank_eq_div_two hp2 hH0 hw
      hgenM hH_not_pow hH_sym hσ₀ ha₀ hdeg
    have hτf : τ f = f := hτ_mem ⟨f, IntermediateField.mem_adjoin_simple_self Ft f⟩
    rcases eq_restrictScalars_or_eq_liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀ τ
      with ⟨τ', rfl⟩ | ⟨u, hu, rfl⟩
    · exfalso; apply hτ_ne1
      have hw_eq : w = algebraMap Fx M (ρ⁻¹ : Fxˣ) * f := by rw [hf, ← mul_assoc, ← map_mul]; simp
      change τ' f = f at hτf
      exact eq_of_eq_on_Fx_and_w hp2 hw hgenM (fun x ↦ by simp [τ'.commutes])
        (by change τ' w = w; rw [hw_eq, map_mul, τ'.commutes, hτf])
    · exact ⟨u, hu, hτf⟩
  · rintro ⟨u, hu, hfix⟩
    let τ := liftInvolution hp2 hH0 hw hgenM hH_not_pow hH_sym u hu
    have hτ_ne1 : τ ≠ 1 := fun h1 ↦
      liftInvolution_notMem_range_restrictScalarsHom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ u hu
        (show τ ∈ _ by rw [h1]; exact Subgroup.one_mem _)
    have hτ_mem : τ ∈ (Ft⟮f⟯).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
      have hle : Ft⟮f⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers τ) := by
        rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_zpowers_iff]
        exact hfix
      exact (IntermediateField.mem_fixedField_zpowers_iff τ x).mp (hle hx)
    have hgt1 : 1 < Nat.card ((Ft⟮f⟯).fixingSubgroup) :=
      Finite.one_lt_card_iff_nontrivial.mpr
        ⟨⟨⟨τ, hτ_mem⟩, 1, fun h ↦ hτ_ne1 (congrArg Subtype.val h)⟩⟩
    rw [IsGalois.card_fixingSubgroup_eq_finrank] at hgt1
    refine (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf).resolve_right fun h ↦ ?_
    have hmul := Module.finrank_mul_finrank Ft (Ft⟮f⟯) M
    have htop := finrank_top_bottom (Ft := Ft) hp2 hH0 hw hgenM hH_not_pow
    rw [h, htop] at hmul
    have h1 : Module.finrank (Ft⟮f⟯) M = 1 := Nat.eq_of_mul_eq_mul_left
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (by rw [hmul, mul_one])
    omega

include hp2 hH0 hw hgenM hH_not_pow hH_sym in
/-- If `Gal(M / Ft)` is cyclic and an involution `ι` sends `f ↦ -f`, then
`[Ft⟮f⟯ : Ft] = p - 1`. -/
theorem finrank_adjoin_f_eq_sub_one_of_cyclic_neg (hσ₀ : σ₀ ≠ 1) (ha₀ : a₀ = 1 ∨ a₀ = -1)
    {ρ : Fxˣ} {f : M} (hf : f = algebraMap Fx M (ρ : Fx) * w)
    (hcyc : IsCyclic (M ≃ₐ[Ft] M)) {ι : M ≃ₐ[Ft] M} (hι1 : ι ≠ 1) (hι2 : ι * ι = 1)
    (hιf : ι f = -f) : Module.finrank Ft (Ft⟮f⟯) = p - 1 := by
  have : IsGalois Ft M := isGalois_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have heven : Even (Nat.card (M ≃ₐ[Ft] M)) := by
    rw [card_gal_top_bottom hp2 hH0 hw hgenM hH_not_pow hH_sym hσ₀ ha₀]
    exact ⟨(p - 1) / 2, by have := odd_prime_two_mul_div_two hp2; omega⟩
  obtain ⟨_, _, hι₀_uniq⟩ := existsUnique_involution_of_isCyclic_even hcyc heven
  refine (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf).resolve_left fun hdeg ↦ ?_
  obtain ⟨τ, hτ_mem, hτ_ne1, hτ_sq⟩ := exists_fixing_involution_of_finrank_eq_div_two hp2 hH0 hw
    hgenM hH_not_pow hH_sym hσ₀ ha₀ hdeg
  have hτ_eq_ι : τ = ι := (hι₀_uniq τ ⟨hτ_ne1, hτ_sq⟩).trans (hι₀_uniq ι ⟨hι1, hι2⟩).symm
  have hτf : τ f = f := hτ_mem ⟨f, IntermediateField.mem_adjoin_simple_self Ft f⟩
  rw [hτ_eq_ι, hιf] at hτf
  have h20 : (2 : M) = 0 :=
    (mul_eq_zero.mp (by linear_combination -hτf)).resolve_right (f_ne_zero hp2 hH0 hw hf)
  exact (neZero_two_of_algebra_zmod (F := M) hp2).out h20

end SubfieldInvolutionLink

end FullTower

end QuadraticTower

end AbstractKummerTower

end Papers.arxiv_2510_23298
