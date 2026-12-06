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

public import Papers.arxiv_2507_08397.CharacterTable
public import Papers.arxiv_2507_08397.FeatureSpaceDecomposition

/-!
# Concrete Convolution Example and Isotypic Projections on $\mathrm{UT}_3(\mathbb{F}_3)$

This module formalizes Section 4.5 (`Paper-AMC2025-nbvan-v6.tex`, lines 1001–1063) of
Bich Van Nguyen and Nguyen Cao Manh Thang, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its
Applications to Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

Section 4.5 evaluates the scalar group convolution of the constant feature map $f \equiv 1$ on
$\mathrm{UT}_3(\mathbb{F}_3)$ against the non-trivial character $\chi_{\rho_{(1,0)}}$ (giving
$0$) and the trivial character $\chi_{\mathrm{triv}}$ (giving $27 = |\mathrm{UT}_3(\mathbb{F}_3)|$),
and interprets character convolution as orthogonal isotypic projection on the regular
representation `leftTranslationRep`.

## Main declarations

* `ut3ConstFeature`, `ut3ConstFeature_def`, `ut3ConstFeature_apply`, `ut3ScalarConv`,
  `ut3ScalarConv_def`, `ut3ScalarConv_apply`, `ut3ScalarConv_leftTranslationRep`: constant
  feature map $f \equiv 1$ and left-equivariant scalar group convolution on
  $\mathrm{UT}_3(\mathbb{F}_3)$.
* `character_ut3OneDimRep_one_zero_ut3_coord_invariant`,
  `ut3ScalarConv_const_oneDimChar_eq_zero`, `ut3ScalarConv_const_oneDimChar_one_zero_at_one`,
  `ut3ScalarConv_const_trivialChar`, `ut3ScalarConv_const_trivialChar_at_one`,
  `ut3ScalarConv_const_threeDimChar`, `ut3ScalarConv_const_eq_card_mul_hermitianCharPairing`:
  invariance under $(b, c)$ coordinate transposition, vanishing for $\chi_{\rho_{(1,0)}}$ (and
  all non-trivial irreducible characters), evaluation to $27$ for the trivial character, and
  identification with the Hermitian character inner product.
* `ut3IsotypicProj`, `ut3IsotypicProj_def`, `ut3IsotypicProj_apply`, `ut3IsotypicProj_zero_const`,
  `ut3IsotypicProj_of_ne_zero_const`, `ut3IsotypicProj_comp_eq_ite`, `sum_ut3IsotypicProj_eq_id`:
  mutually orthogonal idempotent isotypic projection operators decomposing the regular
  representation `leftTranslationRep` of $\mathrm{UT}_3(\mathbb{F}_3)$.

## Source correspondence

* **§4.5 (`Paper-AMC2025-nbvan-v6.tex`, lines 1001–1063)**: `ut3ConstFeature`, `ut3ScalarConv`,
  `character_ut3OneDimRep_one_zero_ut3_coord_invariant`,
  `ut3ScalarConv_const_oneDimChar_one_zero_at_one`, `ut3ScalarConv_const_oneDimChar_eq_zero`,
  `ut3ScalarConv_const_trivialChar_at_one`, `ut3ScalarConv_const_eq_card_mul_hermitianCharPairing`,
  `ut3IsotypicProj`, `ut3IsotypicProj_zero_const`, `ut3IsotypicProj_of_ne_zero_const`,
  `ut3IsotypicProj_comp_eq_ite`, `sum_ut3IsotypicProj_eq_id`.

## Formalization Notes

* **Upper-unitriangular coordinate convention in §4.5 (`Paper-AMC2025-nbvan-v6.tex`, line 1007)**:
  Section 3.3.1 (line 596) defines $g(a, b, c)$ with $(0, 1)$-entry $a$, $(0, 2)$-entry $b$, and
  $(1, 2)$-entry $c$, whereas Section 4.5 (line 1007) displays $b$ and $c$ transposed. This
  module uniformly uses `ut3 a b c` from Section 3.3.1; because $(0, 1)$-entry $a$ is unchanged
  under swapping $b$ and $c$, $\chi_{\rho_{(1, 0)}}(g(a, b, c)) = \omega^a$ and all Section 4.5
  convolutions are invariant (`character_ut3OneDimRep_one_zero_ut3_coord_invariant`).
-/

public section

namespace Papers.arxiv_2507_08397

open Subgroup Representation

/-! ### 1. Constant Feature Map and Scalar Group Convolution -/

section ConcreteConvolutionExample

/-- The constant complex feature map `f(g) = 1` on $\mathrm{UT}_3(\mathbb{F}_3)$. -/
@[nolint defsWithUnderscore]
def ut3ConstFeature : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ := fun _ ↦ 1

/-- Defining formula for `ut3ConstFeature`. -/
theorem ut3ConstFeature_def :
    ut3ConstFeature = fun (_ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ↦ (1 : ℂ) := (rfl)

@[simp, grind =]
theorem ut3ConstFeature_apply (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3ConstFeature g = 1 := (rfl)

/-- Scalar group convolution `(f ★ ψ)(g) = ∑_{h ∈ G} f(h) ψ(g⁻¹ h)` on
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3ScalarConv
    (f ψ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) : ℂ :=
  ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3), f h * ψ (g⁻¹ * h)

/-- Defining formula for `ut3ScalarConv`. -/
theorem ut3ScalarConv_def (f ψ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ) :
    ut3ScalarConv f ψ =
      fun g ↦ ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3), f h * ψ (g⁻¹ * h) := (rfl)

@[simp, grind =]
theorem ut3ScalarConv_apply (f ψ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3ScalarConv f ψ g =
      ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3), f h * ψ (g⁻¹ * h) := (rfl)

/-- `ut3ScalarConv` is left-translation equivariant under `leftTranslationRep`. -/
theorem ut3ScalarConv_leftTranslationRep
    (u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (f ψ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ) :
    ut3ScalarConv (leftTranslationRep ℂ _ ℂ u f) ψ =
      leftTranslationRep ℂ _ ℂ u (ut3ScalarConv f ψ) := by
  funext g
  simp only [ut3ScalarConv_apply, leftTranslationRep_apply]
  exact Fintype.sum_equiv (_root_.Equiv.mulLeft u⁻¹) _ _ fun h ↦ by simp [mul_assoc]

private lemma zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private lemma sum_zmod3_omega_pow_mul {u : ZMod 3} (hu : u ≠ 0) :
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

/-- Convolving the constant feature map `f ≡ 1` with any non-trivial one-dimensional character
`χ_{ρ_{r, s}}` (`(r, s) ≠ (0, 0)`) vanishes everywhere on $\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3ScalarConv_const_oneDimChar_eq_zero {r s : ZMod 3} (hrs : (r, s) ≠ (0, 0))
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3ScalarConv ut3ConstFeature (ut3OneDimRep r s).character g = 0 := by
  rw [ut3ScalarConv_apply]
  have hshift :
      (∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        ut3ConstFeature h * (ut3OneDimRep r s).character (g⁻¹ * h)) =
      ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3), (ut3OneDimRep r s).character h := by
    refine Fintype.sum_equiv (_root_.Equiv.mulLeft g⁻¹) _ _ fun h ↦ by simp
  rw [hshift, ← _root_.Equiv.sum_comp ut3EquivProd.symm]
  simp only [ut3EquivProd_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [character_ut3OneDimRep_ut3]
  have hfactor : ∀ a c : ZMod 3,
      cubeRootOmega ^ (r * a + s * c).val =
        cubeRootOmega ^ (r * a).val * cubeRootOmega ^ (s * c).val :=
    fun a c ↦ cubeRootOmega_pow_val_add (r * a) (s * c)
  simp_rw [hfactor]
  by_cases hr : r ≠ 0
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← Finset.sum_mul, sum_zmod3_omega_pow_mul hr, zero_mul]
  · push Not at hr
    have hs : s ≠ 0 := fun hs0 ↦ hrs (Prod.ext hr hs0)
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← Finset.mul_sum, sum_zmod3_omega_pow_mul hs, mul_zero]

/-- Invariance of $\chi_{\rho_{(1, 0)}}$ under transposing the $(0, 2)$- and $(1, 2)$-entries `b`
and `c`: both `ut3 a b c` (§3.3.1) and `ut3 a c b` (§4.5) yield `cubeRootOmega ^ a.val`. -/
theorem character_ut3OneDimRep_one_zero_ut3_coord_invariant (a b c : ZMod 3) :
    (ut3OneDimRep 1 0).character (ut3 a b c) = cubeRootOmega ^ a.val ∧
      (ut3OneDimRep 1 0).character (ut3 a c b) = cubeRootOmega ^ a.val := by
  simp [character_ut3OneDimRep_ut3]

/-- **Concrete vanishing example (§4.5)**: convolving `f ≡ 1` with the non-trivial character
$\chi_{\rho_{(1, 0)}}(g(a, b, c)) = \exp(2 \pi i a / 3)$ evaluates to `0` at the identity. -/
theorem ut3ScalarConv_const_oneDimChar_one_zero_at_one :
    ut3ScalarConv ut3ConstFeature (ut3OneDimRep 1 0).character 1 = 0 :=
  ut3ScalarConv_const_oneDimChar_eq_zero (by decide) 1

/-- Convolving `f ≡ 1` with the trivial character $\chi_{\mathrm{triv}} = \chi_{\rho_{(0, 0)}}$
evaluates to `27 = |UT_3(𝔽_3)|` everywhere on $\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3ScalarConv_const_trivialChar
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3ScalarConv ut3ConstFeature (ut3OneDimRep 0 0).character g = 27 := by
  rw [ut3ScalarConv_apply]
  have hterm : ∀ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      ut3ConstFeature h * (ut3OneDimRep 0 0).character (g⁻¹ * h) = 1 := fun h ↦ by
    rw [ut3ConstFeature_apply, one_mul, character_ut3OneDimRep]
    simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, fintypeCard_ut3_zmod3]
  norm_num

/-- **Concrete projection example (§4.5)**: convolving `f ≡ 1` with the trivial character
evaluates to `27` at the identity. -/
theorem ut3ScalarConv_const_trivialChar_at_one :
    ut3ScalarConv ut3ConstFeature (ut3OneDimRep 0 0).character 1 = 27 :=
  ut3ScalarConv_const_trivialChar 1

/-- Convolving `f ≡ 1` with either three-dimensional irreducible character $\chi_{\rho_k}$
(`k ≠ 0`) vanishes everywhere on $\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem ut3ScalarConv_const_threeDimChar {k : ZMod 3} (hk : k ≠ 0)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3ScalarConv ut3ConstFeature (ut3ThreeDimRep k).character g = 0 := by
  rw [ut3ScalarConv_apply]
  have hshift :
      (∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        ut3ConstFeature h * (ut3ThreeDimRep k).character (g⁻¹ * h)) =
      ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3), (ut3ThreeDimRep k).character h := by
    refine Fintype.sum_equiv (_root_.Equiv.mulLeft g⁻¹) _ _ fun h ↦ by simp
  rw [hshift, ← _root_.Equiv.sum_comp ut3EquivProd.symm]
  simp only [ut3EquivProd_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : ZMod 3)]
  · have hb : ∀ b : ZMod 3,
        (∑ c : ZMod 3, (ut3ThreeDimRep k).character (ut3 0 b c)) =
          3 * cubeRootOmega ^ (k * b).val := fun b ↦ by
      rw [Finset.sum_eq_single (0 : ZMod 3)]
      · rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_left ⟨rfl, rfl⟩]
      · intro c _ hc
        rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_right (fun h ↦ hc h.2)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hb, ← Finset.mul_sum, sum_zmod3_omega_pow_mul hk, mul_zero]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_right (fun h ↦ ha h.1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Character-orthogonality interpretation (§4.5): the convolution of `ut3ConstFeature` against any
representation character `ρ.character` at `1` equals `|UT_3(𝔽_3)|` times the Hermitian pairing
`⟨χ_ρ, χ_{triv}⟩`. -/
theorem ut3ScalarConv_const_eq_card_mul_hermitianCharPairing {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) V) :
    ut3ScalarConv ut3ConstFeature ρ.character 1 =
      (Nat.card (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) : ℂ) *
        hermitianCharPairing ρ.character (ut3OneDimRep 0 0).character := by
  have htriv : ∀ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      (ut3OneDimRep 0 0).character h = 1 := fun h ↦ by
    rw [character_ut3OneDimRep]
    simp
  rw [ut3ScalarConv_apply, hermitianCharPairing_def]
  have hcard_ne : (Nat.card (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) : ℂ) ≠ 0 := by
    rw [card_ut3_zmod3]
    norm_num
  rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [htriv, map_one, mul_one, ut3ConstFeature_apply, one_mul, inv_one, one_mul]

end ConcreteConvolutionExample

/-! ### 2. Orthogonal Isotypic Projections on the Regular Representation -/

section IsotypicProjections

private lemma div_mod_ne_zero_of_ne_zero :
    ∀ {j : Fin 11}, j ≠ 0 → j.val < 9 →
      (((j.val / 3 : ℕ) : ZMod 3), ((j.val % 3 : ℕ) : ZMod 3)) ≠ (0, 0) := by decide

private lemma sub_eight_ne_zero_of_nine_le :
    ∀ {j : Fin 11}, 9 ≤ j.val → ((j.val - 8 : ℕ) : ZMod 3) ≠ 0 := by decide

private lemma sub_eight_sub_ne_zero :
    ∀ {i j : Fin 11}, 9 ≤ i.val → 9 ≤ j.val → i ≠ j →
      ((i.val - 8 : ℕ) : ZMod 3) - ((j.val - 8 : ℕ) : ZMod 3) ≠ 0 := by decide

/-- The `j`-th isotypic projection operator on the regular representation `leftTranslationRep` of
$\mathrm{UT}_3(\mathbb{F}_3)$, defined by character convolution
`(P_j f)(g) = (d_j / 27) * ∑_{h ∈ G} f(h) χ_j(h⁻¹ g)`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3IsotypicProj (j : Fin 11) :
    IntertwiningMap
      (leftTranslationRep ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ℂ)
      (leftTranslationRep ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ℂ) where
  toFun f g :=
    ((ut3IrrepDim j : ℂ) / 27) *
      ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        f h * (ut3Irrep j).character (h⁻¹ * g)
  map_add' f₁ f₂ := funext fun g ↦ by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := funext fun g ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring
  isIntertwining' u := LinearMap.ext fun f ↦ funext fun g ↦ by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, leftTranslationRep_apply]
    apply congrArg (((ut3IrrepDim j : ℂ) / 27) * ·)
    refine Fintype.sum_equiv (_root_.Equiv.mulLeft u⁻¹) _ _ fun h ↦ ?_
    simp [mul_assoc]

/-- Defining linear-map formula for `ut3IsotypicProj`. -/
theorem ut3IsotypicProj_def (j : Fin 11)
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    (ut3IsotypicProj j).toLinearMap f g =
      ((ut3IrrepDim j : ℂ) / 27) *
        ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          f h * (ut3Irrep j).character (h⁻¹ * g) := (rfl)

@[simp, grind =]
theorem ut3IsotypicProj_apply (j : Fin 11)
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3IsotypicProj j f g =
      ((ut3IrrepDim j : ℂ) / 27) *
        ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          f h * (ut3Irrep j).character (h⁻¹ * g) := (rfl)

/-- The trivial-irrep projection `ut3IsotypicProj 0` fixes the constant feature map `f ≡ 1`. -/
theorem ut3IsotypicProj_zero_const : ut3IsotypicProj 0 ut3ConstFeature = ut3ConstFeature := by
  funext g
  have hdim0 : (ut3IrrepDim 0 : ℂ) = 1 := by
    exact_mod_cast ut3IrrepDim_of_lt_nine (j := 0) (by decide)
  rw [ut3IsotypicProj_apply, hdim0, ut3ConstFeature_apply]
  have hchar : ∀ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      (ut3Irrep 0).character h = 1 := fun h ↦ by
    rw [← Representation.char_iso (ut3OneDimEquivIrrep (j := 0) (by decide)),
      character_ut3OneDimRep]
    simp
  simp_rw [ut3ConstFeature_apply, one_mul, hchar]
  rw [Finset.sum_const, Finset.card_univ, fintypeCard_ut3_zmod3]
  norm_num

/-- Every non-trivial irrep projection `ut3IsotypicProj j` (`j ≠ 0`) annihilates `f ≡ 1`. -/
theorem ut3IsotypicProj_of_ne_zero_const {j : Fin 11} (hj : j ≠ 0) :
    ut3IsotypicProj j ut3ConstFeature = 0 := by
  funext g
  rw [ut3IsotypicProj_apply, Pi.zero_apply]
  have hsum : (∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      ut3ConstFeature h * (ut3Irrep j).character (h⁻¹ * g)) =
      ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3), (ut3Irrep j).character h := by
    refine Fintype.sum_equiv ((_root_.Equiv.inv _).trans (_root_.Equiv.mulRight g)) _ _ fun h ↦ ?_
    simp
  rw [hsum]
  have hzero : (∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      (ut3Irrep j).character h) = 0 := by
    by_cases hj9 : j.val < 9
    · rw [← Representation.char_iso (ut3OneDimEquivIrrep hj9)]
      have hconv := ut3ScalarConv_const_oneDimChar_eq_zero (div_mod_ne_zero_of_ne_zero hj hj9) 1
      simpa [ut3ScalarConv_apply] using hconv
    · have hjge : 9 ≤ j.val := Nat.le_of_not_lt hj9
      rw [← Representation.char_iso (ut3ThreeDimEquivIrrep hjge)]
      have hconv := ut3ScalarConv_const_threeDimChar (sub_eight_ne_zero_of_nine_le hjge) 1
      simpa [ut3ScalarConv_apply] using hconv
  rw [hzero, mul_zero]

private lemma sum_ut3Irrep_char_conv (i j : Fin 11)
    (x : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    (∑ u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
      (ut3Irrep i).character u * (ut3Irrep j).character (u⁻¹ * x)) =
    if i = j then (27 / (ut3IrrepDim j : ℂ)) * (ut3Irrep j).character x else 0 := by
  by_cases hi : i.val < 9
  · by_cases hj : j.val < 9
    · rw [← Representation.char_iso (ut3OneDimEquivIrrep hi),
        ← Representation.char_iso (ut3OneDimEquivIrrep hj)]
      have hmul : ∀ u, (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3)
            ((j.val % 3 : ℕ) : ZMod 3)).character (u⁻¹ * x) =
          starRingEnd ℂ ((ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3)
            ((j.val % 3 : ℕ) : ZMod 3)).character u) *
          (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3)
            ((j.val % 3 : ℕ) : ZMod 3)).character x := fun u ↦ by
        rw [← character_inv_complex, character_ut3OneDimRep, character_ut3OneDimRep,
          character_ut3OneDimRep, ← cubeRootOmega_pow_val_add]
        congr 2
        rw [← ut3_coords u, ← ut3_coords x, ut3_inv, ut3_mul]
        simp only [ut3CoordA_ut3, ut3CoordC_ut3]
        ring
      simp_rw [hmul, ← mul_assoc, ← Finset.sum_mul]
      have hpair :
          (∑ u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
            (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character u *
            starRingEnd ℂ ((ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3)
              ((j.val % 3 : ℕ) : ZMod 3)).character u)) =
          27 * hermitianCharPairing (ut3Irrep i).character (ut3Irrep j).character := by
        rw [hermitianCharPairing_def, card_ut3_zmod3, ← mul_assoc,
          ← Representation.char_iso (ut3OneDimEquivIrrep hi),
          ← Representation.char_iso (ut3OneDimEquivIrrep hj)]
        norm_num
      rw [hpair]
      by_cases hij : i = j
      · subst hij
        have hdimi : (ut3IrrepDim i : ℂ) = 1 := by
          exact_mod_cast ut3IrrepDim_of_lt_nine hi
        rw [ite_eq_left rfl, (isIrreducible_iff_hermitianCharPairing_self_eq_one (ut3Irrep i)).mp
          inferInstance, hdimi]
        norm_num
      · rw [ite_eq_right hij, hermitianCharPairing_character_eq_zero_of_isEmpty_equiv
          (pairwise_isEmpty_equiv_ut3Irrep hij), mul_zero, zero_mul]
    · have hj9 : 9 ≤ j.val := Nat.le_of_not_lt hj
      have hij : i ≠ j := fun h ↦ by
        subst h
        omega
      rw [ite_eq_right hij, ← Representation.char_iso (ut3OneDimEquivIrrep hi),
        ← Representation.char_iso (ut3ThreeDimEquivIrrep hj9)]
      have hk := sub_eight_ne_zero_of_nine_le hj9
      have hshift :
          (∑ u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
            (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character u *
              (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)).character (u⁻¹ * x)) =
          ∑ z : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
            (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character
              (x * z⁻¹) * (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)).character z := by
        refine Fintype.sum_equiv ((_root_.Equiv.inv _).trans (_root_.Equiv.mulRight x)) _ _
          fun u ↦ ?_
        simp
      rw [hshift, ← _root_.Equiv.sum_comp ut3EquivProd.symm]
      simp only [ut3EquivProd_symm_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : ZMod 3)]
      · have hconst : ∀ b : ZMod 3,
            (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character
              (x * (ut3 0 b 0)⁻¹) =
            (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character x :=
          fun b ↦ by
            rw [character_ut3OneDimRep, character_ut3OneDimRep]
            apply congrArg (cubeRootOmega ^ ZMod.val ·)
            rw [ut3CoordA_mul, ut3CoordC_mul, ut3_inv, ut3CoordA_ut3, ut3CoordC_ut3]
            ring
        have hb : ∀ b : ZMod 3,
            (∑ c : ZMod 3,
              (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character
                (x * (ut3 0 b c)⁻¹) *
              (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)).character (ut3 0 b c)) =
            ((ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character x *
              3) * cubeRootOmega ^ (((j.val - 8 : ℕ) : ZMod 3) * b).val := fun b ↦ by
          rw [Finset.sum_eq_single (0 : ZMod 3)]
          · rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_left ⟨rfl, rfl⟩, hconst b]
            ring
          · intro c _ hc
            rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_right (fun h ↦ hc h.2), mul_zero]
          · intro h
            exact absurd (Finset.mem_univ _) h
        simp_rw [hb, ← Finset.mul_sum, sum_zmod3_omega_pow_mul hk, mul_zero]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        rw [character_ut3ThreeDimRep_ut3 hk, ite_eq_right (fun h ↦ ha h.1), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · have hi9 : 9 ≤ i.val := Nat.le_of_not_lt hi
    have hki := sub_eight_ne_zero_of_nine_le hi9
    by_cases hj : j.val < 9
    · have hij : i ≠ j := fun h ↦ by
        subst h
        omega
      rw [ite_eq_right hij, ← Representation.char_iso (ut3ThreeDimEquivIrrep hi9),
        ← Representation.char_iso (ut3OneDimEquivIrrep hj)]
      rw [← _root_.Equiv.sum_comp ut3EquivProd.symm]
      simp only [ut3EquivProd_symm_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : ZMod 3)]
      · have hconst : ∀ b : ZMod 3,
            (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3) ((j.val % 3 : ℕ) : ZMod 3)).character
              ((ut3 0 b 0)⁻¹ * x) =
            (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3) ((j.val % 3 : ℕ) : ZMod 3)).character x :=
          fun b ↦ by
            rw [character_ut3OneDimRep, character_ut3OneDimRep]
            apply congrArg (cubeRootOmega ^ ZMod.val ·)
            rw [ut3CoordA_mul, ut3CoordC_mul, ut3_inv, ut3CoordA_ut3, ut3CoordC_ut3]
            ring
        have hb : ∀ b : ZMod 3,
            (∑ c : ZMod 3,
              (ut3ThreeDimRep ((i.val - 8 : ℕ) : ZMod 3)).character (ut3 0 b c) *
              (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3) ((j.val % 3 : ℕ) : ZMod 3)).character
                ((ut3 0 b c)⁻¹ * x)) =
            (3 * (ut3OneDimRep ((j.val / 3 : ℕ) : ZMod 3)
              ((j.val % 3 : ℕ) : ZMod 3)).character x) *
              cubeRootOmega ^ (((i.val - 8 : ℕ) : ZMod 3) * b).val := fun b ↦ by
          rw [Finset.sum_eq_single (0 : ZMod 3)]
          · rw [character_ut3ThreeDimRep_ut3 hki, ite_eq_left ⟨rfl, rfl⟩, hconst b]
            ring
          · intro c _ hc
            rw [character_ut3ThreeDimRep_ut3 hki, ite_eq_right (fun h ↦ hc h.2), zero_mul]
          · intro h
            exact absurd (Finset.mem_univ _) h
        simp_rw [hb, ← Finset.mul_sum, sum_zmod3_omega_pow_mul hki, mul_zero]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        rw [character_ut3ThreeDimRep_ut3 hki, ite_eq_right (fun h ↦ ha h.1), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hj9 : 9 ≤ j.val := Nat.le_of_not_lt hj
      have hkj := sub_eight_ne_zero_of_nine_le hj9
      rw [← Representation.char_iso (ut3ThreeDimEquivIrrep hi9),
        ← Representation.char_iso (ut3ThreeDimEquivIrrep hj9), ← ut3_coords x]
      generalize ut3CoordA x = ax, ut3CoordB x = bx, ut3CoordC x = cx
      rw [← _root_.Equiv.sum_comp ut3EquivProd.symm]
      simp only [ut3EquivProd_symm_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : ZMod 3)]
      · have hb : ∀ b : ZMod 3,
            (∑ c : ZMod 3,
              (ut3ThreeDimRep ((i.val - 8 : ℕ) : ZMod 3)).character (ut3 0 b c) *
                (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)).character
                  ((ut3 0 b c)⁻¹ * ut3 ax bx cx)) =
            (3 * cubeRootOmega ^ (((i.val - 8 : ℕ) : ZMod 3) * b).val) *
              (ut3ThreeDimRep ((j.val - 8 : ℕ) : ZMod 3)).character (ut3 ax (-b + bx) cx) :=
          fun b ↦ by
            rw [Finset.sum_eq_single (0 : ZMod 3)]
            · rw [character_ut3ThreeDimRep_ut3 hki, ite_eq_left ⟨rfl, rfl⟩]
              simp [ut3_inv, ut3_mul]
            · intro c _ hc
              rw [character_ut3ThreeDimRep_ut3 hki, ite_eq_right (fun h ↦ hc h.2), zero_mul]
            · intro h
              exact absurd (Finset.mem_univ _) h
        simp_rw [hb, character_ut3ThreeDimRep_ut3 hkj]
        by_cases hcent : ax = 0 ∧ cx = 0
        · simp only [ite_eq_left hcent]
          have hterm : ∀ b : ZMod 3,
              3 * cubeRootOmega ^ (((i.val - 8 : ℕ) : ZMod 3) * b).val *
                (3 * cubeRootOmega ^ (((j.val - 8 : ℕ) : ZMod 3) * (-b + bx)).val) =
              9 * cubeRootOmega ^ (((j.val - 8 : ℕ) : ZMod 3) * bx).val *
                cubeRootOmega ^
                  ((((i.val - 8 : ℕ) : ZMod 3) - ((j.val - 8 : ℕ) : ZMod 3)) * b).val :=
            fun b ↦ by
              have hmul_pow :
                  cubeRootOmega ^ (((i.val - 8 : ℕ) : ZMod 3) * b).val *
                    cubeRootOmega ^ (((j.val - 8 : ℕ) : ZMod 3) * (-b + bx)).val =
                  cubeRootOmega ^ (((j.val - 8 : ℕ) : ZMod 3) * bx).val *
                    cubeRootOmega ^
                      ((((i.val - 8 : ℕ) : ZMod 3) - ((j.val - 8 : ℕ) : ZMod 3)) * b).val := by
                rw [← cubeRootOmega_pow_val_add, ← cubeRootOmega_pow_val_add]
                congr 2
                ring
              linear_combination 9 * hmul_pow
          simp_rw [hterm, ← Finset.mul_sum]
          by_cases hij : i = j
          · subst hij
            have hdimi : (ut3IrrepDim i : ℂ) = 3 := by
              exact_mod_cast ut3IrrepDim_of_nine_le hi9
            rw [ite_eq_left rfl, hdimi, sub_self]
            simp only [zero_mul, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
              ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
            ring
          · rw [ite_eq_right hij, sum_zmod3_omega_pow_mul (sub_eight_sub_ne_zero hi9 hj9 hij),
              mul_zero]
        · simp [hcent]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        rw [character_ut3ThreeDimRep_ut3 hki, ite_eq_right (fun h ↦ ha h.1), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- **Orthogonality and idempotence of the isotypic projections on $\mathrm{UT}_3(\mathbb{F}_3)$**:
`P_i ∘ P_j = P_j` if `i = j` and `0` if `i ≠ j`. -/
theorem ut3IsotypicProj_comp_eq_ite (i j : Fin 11) :
    (ut3IsotypicProj i).comp (ut3IsotypicProj j) = if i = j then ut3IsotypicProj j else 0 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext g
  have hlhs :
      ut3IsotypicProj i (ut3IsotypicProj j f) g =
      ((ut3IrrepDim i : ℂ) / 27) *
        (((ut3IrrepDim j : ℂ) / 27) *
          ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
            f h * (if j = i then
              (27 / (ut3IrrepDim i : ℂ)) * (ut3Irrep i).character (h⁻¹ * g) else 0)) := by
    rw [ut3IsotypicProj_apply]
    apply congrArg (((ut3IrrepDim i : ℂ) / 27) * ·)
    simp_rw [ut3IsotypicProj_apply, mul_assoc, ← Finset.mul_sum]
    apply congrArg (((ut3IrrepDim j : ℂ) / 27) * ·)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    apply congrArg (f h * ·)
    rw [← sum_ut3Irrep_char_conv j i (h⁻¹ * g)]
    refine Fintype.sum_equiv (_root_.Equiv.mulLeft h⁻¹) _ _ fun k ↦ ?_
    simp [mul_assoc]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    change ut3IsotypicProj i (ut3IsotypicProj i f) g = ut3IsotypicProj i f g
    rw [hlhs, ut3IsotypicProj_apply]
    have hsum_eq :
        (∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          f h * (if i = i then
            (27 / (ut3IrrepDim i : ℂ)) * (ut3Irrep i).character (h⁻¹ * g) else 0)) =
        ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          f h * ((27 / (ut3IrrepDim i : ℂ)) * (ut3Irrep i).character (h⁻¹ * g)) :=
      Finset.sum_congr rfl fun h _ ↦ by rw [ite_eq_left rfl]
    rw [hsum_eq]
    have hdim_ne : (ut3IrrepDim i : ℂ) ≠ 0 := by
      by_cases hi : i.val < 9
      · have hdimi : (ut3IrrepDim i : ℂ) = 1 := by exact_mod_cast ut3IrrepDim_of_lt_nine hi
        rw [hdimi]
        norm_num
      · have hdimi : (ut3IrrepDim i : ℂ) = 3 := by
          exact_mod_cast ut3IrrepDim_of_nine_le (Nat.le_of_not_lt hi)
        rw [hdimi]
        norm_num
    have hcoeff :
        (ut3IrrepDim i : ℂ) / 27 * ((ut3IrrepDim i : ℂ) / 27) *
          (27 / (ut3IrrepDim i : ℂ)) = (ut3IrrepDim i : ℂ) / 27 := by
      field_simp [hdim_ne]
    calc (ut3IrrepDim i : ℂ) / 27 *
          ((ut3IrrepDim i : ℂ) / 27 *
            ∑ h, f h * (27 / (ut3IrrepDim i : ℂ) * (ut3Irrep i).character (h⁻¹ * g)))
        = ((ut3IrrepDim i : ℂ) / 27 * ((ut3IrrepDim i : ℂ) / 27) *
            (27 / (ut3IrrepDim i : ℂ))) *
            ∑ h, f h * (ut3Irrep i).character (h⁻¹ * g) := by
          have hpull : ∀ h,
              f h * (27 / (ut3IrrepDim i : ℂ) * (ut3Irrep i).character (h⁻¹ * g)) =
                (27 / (ut3IrrepDim i : ℂ)) * (f h * (ut3Irrep i).character (h⁻¹ * g)) :=
            fun _ ↦ by ring
          simp_rw [hpull, ← Finset.mul_sum]
          ring
      _ = (ut3IrrepDim i : ℂ) / 27 * ∑ h, f h * (ut3Irrep i).character (h⁻¹ * g) := by
          rw [hcoeff]
  · rw [ite_eq_right hij]
    change ut3IsotypicProj i (ut3IsotypicProj j f) g = 0
    rw [hlhs]
    have hsum_zero :
        (∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          f h * (if j = i then
            (27 / (ut3IrrepDim i : ℂ)) * (ut3Irrep i).character (h⁻¹ * g) else 0)) = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by rw [ite_eq_right (Ne.symm hij), mul_zero]
    rw [hsum_zero, mul_zero, mul_zero]

private lemma sum_ut3IrrepDim_mul_char (x : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    (∑ j : Fin 11, (ut3IrrepDim j : ℂ) * (ut3Irrep j).character x) = if x = 1 then 27 else 0 := by
  rw [← ut3_coords x]
  generalize ut3CoordA x = a, ut3CoordB x = b, ut3CoordC x = c
  have h10 : (ut3IrrepDim 10 : ℂ) * (ut3Irrep 10).character (ut3 a b c) =
      if a = 0 ∧ c = 0 then 9 * cubeRootOmega ^ (2 * b).val else 0 := by
    have hdim10 : (ut3IrrepDim 10 : ℂ) = 3 := by
      exact_mod_cast ut3IrrepDim_of_nine_le (j := 10) (by decide)
    rw [hdim10, ← Representation.char_iso ut3ThreeDimTwoEquivIrrepTen,
      character_ut3ThreeDimRep_ut3 (by decide)]
    split_ifs
    · ring
    · ring
  have h9 : (ut3IrrepDim 9 : ℂ) * (ut3Irrep 9).character (ut3 a b c) =
      if a = 0 ∧ c = 0 then 9 * cubeRootOmega ^ b.val else 0 := by
    have hdim9 : (ut3IrrepDim 9 : ℂ) = 3 := by
      exact_mod_cast ut3IrrepDim_of_nine_le (j := 9) (by decide)
    rw [hdim9, ← Representation.char_iso ut3ThreeDimOneEquivIrrepNine,
      character_ut3ThreeDimRep_ut3 (by decide)]
    split_ifs
    · rw [one_mul]
      ring
    · ring
  have hsplit : (∑ j : Fin 11, (ut3IrrepDim j : ℂ) * (ut3Irrep j).character (ut3 a b c)) =
      (∑ i : Fin 9, (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3)
          ((i.val % 3 : ℕ) : ZMod 3)).character (ut3 a b c)) +
        (ut3IrrepDim 9 : ℂ) * (ut3Irrep 9).character (ut3 a b c) +
        (ut3IrrepDim 10 : ℂ) * (ut3Irrep 10).character (ut3 a b c) := by
    let F : Fin 11 → ℂ := fun j ↦ (ut3IrrepDim j : ℂ) * (ut3Irrep j).character (ut3 a b c)
    change (∑ j : Fin 11, F j) =
      (∑ i : Fin 9, (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3)
          ((i.val % 3 : ℕ) : ZMod 3)).character (ut3 a b c)) + F 9 + F 10
    have hcast : ∀ i : Fin 10, Fin.succAbove (10 : Fin 11) i = ⟨i.1, by omega⟩ := fun i ↦ by
      apply Fin.ext
      change (Fin.succAbove (10 : Fin 11) i).val = i.val
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
      exact Fin.val_castSucc i
    have hcast9 : ∀ i : Fin 9,
        (⟨(Fin.succAbove (9 : Fin 10) i).1, by omega⟩ : Fin 11) = ⟨i.1, by omega⟩ := fun i ↦ by
      apply Fin.ext
      change (Fin.succAbove (9 : Fin 10) i).val = i.val
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
      exact Fin.val_castSucc i
    have h1d : ∀ i : Fin 9,
        F ⟨i.1, by omega⟩ =
          (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3) ((i.val % 3 : ℕ) : ZMod 3)).character
            (ut3 a b c) := fun i ↦ by
      dsimp only [F]
      have hdimi : (ut3IrrepDim ⟨i.1, by omega⟩ : ℂ) = 1 := by
        exact_mod_cast ut3IrrepDim_of_lt_nine (j := ⟨i.1, by omega⟩) i.isLt
      rw [hdimi, one_mul,
        ← Representation.char_iso (ut3OneDimEquivIrrep (j := ⟨i.1, by omega⟩) i.isLt)]
    have hstep1 : (∑ j : Fin 11, F j) = F 10 + ∑ i : Fin 10, F ⟨i.1, by omega⟩ := by
      rw [Fin.sum_univ_succAbove F (10 : Fin 11)]
      exact congrArg (F 10 + ·) (Finset.sum_congr rfl fun i _ ↦ congrArg F (hcast i))
    have hstep2 : (∑ i : Fin 10, F ⟨i.1, by omega⟩) =
        F 9 + ∑ i : Fin 9, (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3)
          ((i.val % 3 : ℕ) : ZMod 3)).character (ut3 a b c) := by
      rw [Fin.sum_univ_succAbove (fun i : Fin 10 ↦ F ⟨i.1, by omega⟩) (9 : Fin 10)]
      have hfin9 : (⟨(9 : Fin 10).1, by omega⟩ : Fin 11) = 9 := rfl
      rw [hfin9]
      exact congrArg (F 9 + ·)
        (Finset.sum_congr rfl fun i _ ↦ (congrArg F (hcast9 i)).trans (h1d i))
    rw [hstep1, hstep2]
    ring
  have hsum9 : (∑ i : Fin 9, (ut3OneDimRep ((i.val / 3 : ℕ) : ZMod 3)
        ((i.val % 3 : ℕ) : ZMod 3)).character (ut3 a b c)) =
      ∑ p : ZMod 3 × ZMod 3, cubeRootOmega ^ (p.1 * a + p.2 * c).val := by
    let e9 : Fin 9 ≃ ZMod 3 × ZMod 3 :=
      { toFun i := (((i.val / 3 : ℕ) : ZMod 3), ((i.val % 3 : ℕ) : ZMod 3))
        invFun p := ⟨3 * p.1.val + p.2.val, by
          have := p.1.val_lt
          have := p.2.val_lt
          omega⟩
        left_inv i := by fin_cases i <;> decide
        right_inv p := by
          rcases p with ⟨r, s⟩
          fin_cases r <;> fin_cases s <;> decide }
    refine Fintype.sum_equiv e9 _ _ fun i ↦ ?_
    simp [e9, character_ut3OneDimRep_ut3]
  rw [hsplit, hsum9, h9, h10]
  by_cases hcent : a = 0 ∧ c = 0
  · rcases hcent with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_zero, add_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one,
      ← ut3_zero, ut3_inj, true_and, and_true]
    rcases zmod3_cases b with rfl | rfl | rfl
    · simp
      norm_num
    · rw [ite_eq_right (by decide : (1 : ZMod 3) ≠ 0)]
      have h1 : (1 : ZMod 3).val = 1 := rfl
      have h2 : (2 * (1 : ZMod 3)).val = 2 := rfl
      rw [h1, h2, pow_one]
      linear_combination 9 * one_add_cubeRootOmega_add_sq
    · rw [ite_eq_right (by decide : (2 : ZMod 3) ≠ 0)]
      have h1 : (2 : ZMod 3).val = 2 := rfl
      have h2 : (2 * (2 : ZMod 3)).val = 1 := rfl
      rw [h1, h2, pow_one]
      linear_combination 9 * one_add_cubeRootOmega_add_sq
  · have hne1 : ut3 a b c ≠ 1 := fun h1 ↦ hcent <| by
      rw [← ut3_zero, ut3_inj] at h1
      exact ⟨h1.1, h1.2.2⟩
    rw [ite_eq_right hcent, ite_eq_right hcent, ite_eq_right hne1, add_zero, add_zero,
      Fintype.sum_prod_type]
    have hfac : ∀ r s : ZMod 3,
        cubeRootOmega ^ (r * a + s * c).val =
          cubeRootOmega ^ (a * r).val * cubeRootOmega ^ (c * s).val := fun r s ↦ by
      rw [← cubeRootOmega_pow_val_add]
      congr 2
      ring
    simp_rw [hfac]
    by_cases ha : a ≠ 0
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.sum_mul, sum_zmod3_omega_pow_mul ha, zero_mul]
    · push Not at ha
      have hc : c ≠ 0 := fun hc0 ↦ hcent ⟨ha, hc0⟩
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.mul_sum, sum_zmod3_omega_pow_mul hc, mul_zero]

/-- **Completeness of the isotypic projection decomposition on $\mathrm{UT}_3(\mathbb{F}_3)$**:
the $11$ isotypic projections `ut3IsotypicProj j` sum to the identity on `G → ℂ`. -/
theorem sum_ut3IsotypicProj_eq_id (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → ℂ) :
    (∑ j : Fin 11, ut3IsotypicProj j f) = f := by
  funext g
  simp only [Finset.sum_apply, ut3IsotypicProj_apply]
  have hswap :
      (∑ j : Fin 11, ((ut3IrrepDim j : ℂ) / 27) *
        ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          f h * (ut3Irrep j).character (h⁻¹ * g)) =
      (1 / 27 : ℂ) * ∑ h : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        f h * ∑ j : Fin 11, (ut3IrrepDim j : ℂ) * (ut3Irrep j).character (h⁻¹ * g) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  simp_rw [sum_ut3IrrepDim_mul_char]
  rw [Finset.sum_eq_single g]
  · simp
    ring
  · intro h _ hne
    have hinv : h⁻¹ * g ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
    simp [hinv]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

end IsotypicProjections

end Papers.arxiv_2507_08397
