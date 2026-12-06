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

public import Papers.arxiv_2507_08397.RepresentationsAndCharacters

/-!
# Equivariant Convolutions and Isotypic Feature-Space Decomposition

This module formalizes Section 2.4 (`Paper-AMC2025-nbvan-v6.tex`, lines 317–436) and the isotypic
feature-space decomposition part of Section 3.1 (lines 442–472) of Bich Van Nguyen and
Nguyen Cao Manh Thang, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to
Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

## Main declarations

* **2D CNN, G-CNN, and Steerable S-CNN convolutions (§2.4)**:
  * `planarShift`, `planarShift_def`, `planarShift_apply`, `planarChannelConv`,
    `planarChannelConv_def`, `planarChannelConv_apply`, `planarChannelConv_planarShift`: planar
    translation and multi-channel 2D cross-correlation equivariance on `ℤ × ℤ`.
  * `leftTranslationRep`, `leftTranslationRep_def`, `leftTranslationRep_apply`,
    `groupChannelConv`, `groupChannelConv_def`, `groupChannelConv_apply`,
    `groupChannelConv_leftTranslationRep`: left-translation (regular) representation on `G → V`
    and equivariance of multi-channel group convolution.
  * `steerableFeatureRep`, `steerableFeatureRep_def`, `steerableFeatureRep_apply`,
    `steerableFeatureRep_trivial`, `IsEquivariantFilter`, `isEquivariantFilter_def`,
    `isEquivariantFilter_iff`, `isEquivariantFilter_iff_conj_inv`, `steerableConv`,
    `steerableConv_def`, `steerableConv_apply`, `steerableConv_steerableFeatureRep`,
    `steerableConvIntertwiner`, `steerableConvIntertwiner_def`, `steerableConvIntertwiner_apply`:
    steerable feature representations, equivariant operator-valued filters, and equivariance of
    steerable group convolution.
* **Maschke isotypic grouping (§3.1, eq. `(3.1)`)**:
  * `exists_equiv_directSumPow_irreducibleRepresentation`,
    `multiplicity_eq_finrank_intertwiningMap`,
    `existsUnique_equiv_directSumPow_irreducibleRepresentation`, and
    `exists_pairwise_inequiv_directSumPow_pos`: existence and uniqueness of isotypic decompositions
    into `directSumPow` over characteristic-zero and algebraically closed characteristic-zero
    fields.
* **Steerable feature-space decomposition (§3.1)**:
  * `steerableFeatureRepDirectSumPowEquiv`, `steerableFeatureRepDirectSumPowEquiv_def`,
    `steerableFeatureRepDirectSumPowEquiv_apply`,
    `steerableFeatureRepDirectSumPowEquiv_symm_apply`: $G$-equivariant isomorphism
    $\mathcal{F}_V \simeq \bigoplus_i \mathcal{F}_{V_i}^{\oplus m_i}$ induced by
    $V \simeq \bigoplus_i V_i^{\oplus m_i}$.
  * `exists_steerableFeatureRep_directSumPow_pos` and
    `exists_steerableFeatureRep_directSumPow_irreducibleRepresentation`: existence of isotypic
    feature-space decompositions over characteristic-zero and algebraically closed
    characteristic-zero fields.

## Source correspondence

* **§2.4 (`Paper-AMC2025-nbvan-v6.tex`, lines 317–436)**:
  * §2.4.1–§2.4.2 (Propositions 2.21–2.22, eqs. `(2.9)`–`(2.14)`):
    `planarShift`, `planarChannelConv`, `planarChannelConv_planarShift`, `leftTranslationRep`,
    `groupChannelConv`, `groupChannelConv_leftTranslationRep`.
  * §2.4.3 (Definition 2.23, Remark 2.24, Proposition 2.25, eqs. `(2.15)`–`(2.20)`):
    `steerableFeatureRep`, `steerableFeatureRep_trivial`, `IsEquivariantFilter`,
    `isEquivariantFilter_iff_conj_inv`, `steerableConv`, `steerableConv_steerableFeatureRep`,
    `steerableConvIntertwiner`.
* **§3.1 (`Paper-AMC2025-nbvan-v6.tex`, lines 442–472)**:
  * Isotypic decomposition eq. `(3.1)` (lines 446–452):
    `exists_equiv_directSumPow_irreducibleRepresentation`,
    `multiplicity_eq_finrank_intertwiningMap`,
    `existsUnique_equiv_directSumPow_irreducibleRepresentation`,
    `exists_pairwise_inequiv_directSumPow_pos`.
  * Feature-space decomposition (Theorem 3.1, lines 453–472):
    `steerableFeatureRepDirectSumPowEquiv`, `exists_steerableFeatureRep_directSumPow_pos`,
    `exists_steerableFeatureRep_directSumPow_irreducibleRepresentation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Representation

/-! ### 1. Classical 2D CNN, G-CNN, and Steerable S-CNN Convolutions -/

section PlanarShift

variable {R : Type*} [Zero R] {K : ℕ}

/-- Planar shift `(L_t f)(x) = f(x - t)` of a finitely supported `K`-channel 2D feature map on
`ℤ × ℤ`. -/
@[nolint defsWithUnderscore]
def planarShift (t : ℤ × ℤ) (f : (ℤ × ℤ) →₀ (Fin K → R)) : (ℤ × ℤ) →₀ (Fin K → R) :=
  Finsupp.equivMapDomain (Equiv.addRight t) f

/-- Defining formula for `planarShift`. -/
theorem planarShift_def (t : ℤ × ℤ) (f : (ℤ × ℤ) →₀ (Fin K → R)) :
    planarShift t f = Finsupp.equivMapDomain (Equiv.addRight t) f := (rfl)

@[simp, grind =]
theorem planarShift_apply (t x : ℤ × ℤ) (f : (ℤ × ℤ) →₀ (Fin K → R)) :
    planarShift t f x = f (x - t) := by simp [planarShift_def, sub_eq_add_neg]

end PlanarShift

section PlanarCNN

variable {R : Type*} [CommSemiring R] {K : ℕ}

/-- Multi-channel 2D planar convolution / cross-correlation
`(f ★ ψ)(x) = ∑_{y ∈ ℤ²} ∑_{k : Fin K} f_k(y) ψ_k(y - x)` for a finitely supported input feature
map `f`. -/
@[nolint defsWithUnderscore]
def planarChannelConv (f : (ℤ × ℤ) →₀ (Fin K → R)) (ψ : (ℤ × ℤ) → (Fin K → R)) (x : ℤ × ℤ) : R :=
  f.sum fun y v ↦ ∑ k : Fin K, v k * ψ (y - x) k

/-- Defining formula for `planarChannelConv`. -/
theorem planarChannelConv_def (f : (ℤ × ℤ) →₀ (Fin K → R)) (ψ : (ℤ × ℤ) → (Fin K → R)) :
    planarChannelConv f ψ = fun x ↦ f.sum fun y v ↦ ∑ k : Fin K, v k * ψ (y - x) k := (rfl)

@[simp, grind =]
theorem planarChannelConv_apply (f : (ℤ × ℤ) →₀ (Fin K → R)) (ψ : (ℤ × ℤ) → (Fin K → R))
    (x : ℤ × ℤ) :
    planarChannelConv f ψ x = f.sum fun y v ↦ ∑ k : Fin K, v k * ψ (y - x) k := (rfl)

/-- **Translation equivariance of 2D multi-channel convolution**: shifting the input feature map by
`t` shifts the convolved output by `t`, i.e., `(L_t f ★ ψ)(x) = (f ★ ψ)(x - t)`. -/
theorem planarChannelConv_planarShift (t x : ℤ × ℤ)
    (f : (ℤ × ℤ) →₀ (Fin K → R)) (ψ : (ℤ × ℤ) → (Fin K → R)) :
    planarChannelConv (planarShift t f) ψ x = planarChannelConv f ψ (x - t) := by
  rw [planarChannelConv_apply, planarChannelConv_apply, planarShift_def]
  change (∑ y ∈ f.support.map (Equiv.addRight t).toEmbedding,
      ∑ k : Fin K, f ((Equiv.addRight t).symm y) k * ψ (y - x) k) =
    ∑ y ∈ f.support, ∑ k : Fin K, f y k * ψ (y - (x - t)) k
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (Equiv.addRight t).symm ((Equiv.addRight t).toEmbedding y) = y :=
    (Equiv.addRight t).symm_apply_apply y
  have h2 : (Equiv.addRight t).toEmbedding y - x = y - (x - t) := by
    change y + t - x = y - (x - t)
    abel
  rw [h1, h2]

end PlanarCNN

section LeftTranslation

/-- **Left-translation representation** `L : G →* (G → V) →ₗ[k] (G → V)` of a group `G` on the
feature space `G → V`, given by `(L_g f)(h) = f(g⁻¹ * h)`. -/
@[nolint defsWithUnderscore]
def leftTranslationRep (k G V : Type*) [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] : Representation k G (G → V) where
  toFun g := LinearMap.funLeft k V (g⁻¹ * ·)
  map_one' := by
    ext f h
    simp
  map_mul' g u := by
    ext f h
    simp [mul_assoc]

/-- Defining formula for `leftTranslationRep`. -/
theorem leftTranslationRep_def (k G V : Type*) [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] (g : G) :
    leftTranslationRep k G V g = LinearMap.funLeft k V (g⁻¹ * ·) := (rfl)

@[simp, grind =]
theorem leftTranslationRep_apply {k G V : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] (g : G) (f : G → V) (h : G) :
    leftTranslationRep k G V g f h = f (g⁻¹ * h) := (rfl)

end LeftTranslation

section GroupCNN

variable {k G : Type*} [CommSemiring k] [Group G] [Fintype G] {K : ℕ}

/-- Multi-channel group convolution `(f ★ ψ)(g) = ∑_{h ∈ G} ∑_{c : Fin K} f_c(h) ψ_c(g⁻¹ h)` on a
finite group `G`. -/
@[nolint defsWithUnderscore]
def groupChannelConv (f ψ : G → Fin K → k) (g : G) : k :=
  ∑ h : G, ∑ c : Fin K, f h c * ψ (g⁻¹ * h) c

/-- Defining formula for `groupChannelConv`. -/
theorem groupChannelConv_def (f ψ : G → Fin K → k) :
    groupChannelConv f ψ = fun g ↦ ∑ h : G, ∑ c : Fin K, f h c * ψ (g⁻¹ * h) c := (rfl)

@[simp, grind =]
theorem groupChannelConv_apply (f ψ : G → Fin K → k) (g : G) :
    groupChannelConv f ψ g = ∑ h : G, ∑ c : Fin K, f h c * ψ (g⁻¹ * h) c := (rfl)

/-- **Left-translation equivariance of group convolution**:
`groupChannelConv (L_u f) ψ = L_u (groupChannelConv f ψ)` for all `u : G`. -/
theorem groupChannelConv_leftTranslationRep (u : G) (f ψ : G → Fin K → k) :
    groupChannelConv (leftTranslationRep k G (Fin K → k) u f) ψ =
      leftTranslationRep k G k u (groupChannelConv f ψ) := by
  ext g
  simp only [groupChannelConv_apply, leftTranslationRep_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun h ↦ by simp [mul_assoc]

end GroupCNN

section SteerableFeature

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- **Steerable feature representation** `ρ̃_V` on the space `G → V` of vector-valued feature maps,
defined by `(steerableFeatureRep ρ_V g f) h = ρ_V g (f (g⁻¹ * h))`. -/
@[nolint defsWithUnderscore]
def steerableFeatureRep (ρ_V : Representation k G V) : Representation k G (G → V) where
  toFun g :=
    { toFun f h := ρ_V g (f (g⁻¹ * h))
      map_add' f₁ f₂ := by
        ext h
        simp
      map_smul' c f := by
        ext h
        simp }
  map_one' := by
    ext f h
    simp
  map_mul' g u := by
    ext f h
    simp [mul_assoc]

/-- Defining formula for `steerableFeatureRep`. -/
theorem steerableFeatureRep_def (ρ_V : Representation k G V) (g : G) (f : G → V) :
    steerableFeatureRep ρ_V g f = fun h ↦ ρ_V g (f (g⁻¹ * h)) := (rfl)

@[simp, grind =]
theorem steerableFeatureRep_apply (ρ_V : Representation k G V) (g : G) (f : G → V) (h : G) :
    steerableFeatureRep ρ_V g f h = ρ_V g (f (g⁻¹ * h)) := (rfl)

end SteerableFeature

/-- When the fiber representation is trivial, `steerableFeatureRep` reduces to
`leftTranslationRep`. -/
@[simp]
theorem steerableFeatureRep_trivial (k G V : Type*) [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] :
    steerableFeatureRep (Representation.trivial k G V) = leftTranslationRep k G V := by
  ext g f h
  simp

section SteerableFilter

variable {k G V W : Type*} [Semiring k] [Group G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Equivariance constraint on an operator-valued steerable filter `ψ : G → (V →ₗ[k] W)`: for all
locations `x : G` and group elements `u : G`, `ψ x ∘ₗ ρ_V u = ρ_W u ∘ₗ ψ x`. -/
@[nolint defsWithUnderscore]
def IsEquivariantFilter (ρ_V : Representation k G V) (ρ_W : Representation k G W)
    (ψ : G → (V →ₗ[k] W)) : Prop :=
  ∀ (x u : G), ψ x ∘ₗ ρ_V u = ρ_W u ∘ₗ ψ x

/-- Defining formula for `IsEquivariantFilter`. -/
theorem isEquivariantFilter_def (ρ_V : Representation k G V) (ρ_W : Representation k G W)
    (ψ : G → (V →ₗ[k] W)) :
    IsEquivariantFilter ρ_V ρ_W ψ = ∀ (x u : G), ψ x ∘ₗ ρ_V u = ρ_W u ∘ₗ ψ x := (rfl)

@[simp, grind =]
theorem isEquivariantFilter_iff {ρ_V : Representation k G V} {ρ_W : Representation k G W}
    {ψ : G → (V →ₗ[k] W)} :
    IsEquivariantFilter ρ_V ρ_W ψ ↔ ∀ (x u : G), ψ x ∘ₗ ρ_V u = ρ_W u ∘ₗ ψ x := Iff.rfl

/-- Conjugation reformulation of the steerable filter constraint: `IsEquivariantFilter ρ_V ρ_W ψ`
holds if and only if `ψ x = ρ_W u ∘ₗ ψ x ∘ₗ ρ_V u⁻¹` for all `x, u : G`. -/
theorem isEquivariantFilter_iff_conj_inv {ρ_V : Representation k G V}
    {ρ_W : Representation k G W} {ψ : G → (V →ₗ[k] W)} :
    IsEquivariantFilter ρ_V ρ_W ψ ↔ ∀ x u : G, ψ x = ρ_W u ∘ₗ ψ x ∘ₗ ρ_V u⁻¹ := by
  rw [isEquivariantFilter_iff]
  refine ⟨fun h x u ↦ LinearMap.ext fun v ↦ ?_, fun h x u ↦ LinearMap.ext fun v ↦ ?_⟩
  · simpa [LinearMap.comp_apply] using LinearMap.congr_fun (h x u) (ρ_V u⁻¹ v)
  · simpa [LinearMap.comp_apply] using LinearMap.congr_fun (h x u) (ρ_V u v)

end SteerableFilter

section SteerableConv

variable {k G V W : Type*} [Semiring k] [Group G] [Fintype G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Steerable group convolution `(f ★ ψ)(g) = ∑_{h ∈ G} ψ(g⁻¹ h) (f h)` mapping an input feature
field `f : G → V` to an output feature field `G → W`. -/
@[nolint defsWithUnderscore]
def steerableConv (f : G → V) (ψ : G → (V →ₗ[k] W)) (g : G) : W :=
  ∑ h : G, ψ (g⁻¹ * h) (f h)

/-- Defining formula for `steerableConv`. -/
theorem steerableConv_def (f : G → V) (ψ : G → (V →ₗ[k] W)) :
    steerableConv f ψ = fun g ↦ ∑ h : G, ψ (g⁻¹ * h) (f h) := (rfl)

@[simp, grind =]
theorem steerableConv_apply (f : G → V) (ψ : G → (V →ₗ[k] W)) (g : G) :
    steerableConv f ψ g = ∑ h : G, ψ (g⁻¹ * h) (f h) := (rfl)

/-- **Equivariance of steerable group convolution**: when `ψ` satisfies
`IsEquivariantFilter ρ_V ρ_W ψ`, steerable convolution commutes with the steerable feature actions
`steerableFeatureRep ρ_V` and `steerableFeatureRep ρ_W`. -/
theorem steerableConv_steerableFeatureRep {ρ_V : Representation k G V}
    {ρ_W : Representation k G W} {ψ : G → (V →ₗ[k] W)}
    (hψ : IsEquivariantFilter ρ_V ρ_W ψ) (u : G) (f : G → V) (g : G) :
    steerableConv (steerableFeatureRep ρ_V u f) ψ g =
      steerableFeatureRep ρ_W u (steerableConv f ψ) g := by
  simp only [steerableConv_apply, steerableFeatureRep_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun h ↦ ?_
  have heq := LinearMap.congr_fun (hψ ((u⁻¹ * g)⁻¹ * (u⁻¹ * h)) u) (f (u⁻¹ * h))
  have hgrp : g⁻¹ * h = (u⁻¹ * g)⁻¹ * (u⁻¹ * h) := by group
  rw [hgrp]
  simpa only [Equiv.coe_mulLeft, LinearMap.comp_apply] using heq

/-- Steerable convolution with an equivariant filter `ψ`, bundled as an `IntertwiningMap` from
`steerableFeatureRep ρ_V` to `steerableFeatureRep ρ_W`. -/
@[nolint defsWithUnderscore]
def steerableConvIntertwiner {ρ_V : Representation k G V} {ρ_W : Representation k G W}
    {ψ : G → (V →ₗ[k] W)} (hψ : IsEquivariantFilter ρ_V ρ_W ψ) :
    IntertwiningMap (steerableFeatureRep ρ_V) (steerableFeatureRep ρ_W) where
  toFun f := steerableConv f ψ
  map_add' f₁ f₂ := by
    ext g
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext g
    simp [Finset.smul_sum]
  isIntertwining' u := LinearMap.ext fun f ↦ funext fun g ↦
    steerableConv_steerableFeatureRep hψ u f g

/-- Defining linear-map formula for `steerableConvIntertwiner`. -/
theorem steerableConvIntertwiner_def {ρ_V : Representation k G V} {ρ_W : Representation k G W}
    {ψ : G → (V →ₗ[k] W)} (hψ : IsEquivariantFilter ρ_V ρ_W ψ) (f : G → V) :
    (steerableConvIntertwiner hψ).toLinearMap f = steerableConv f ψ := (rfl)

@[simp, grind =]
theorem steerableConvIntertwiner_apply {ρ_V : Representation k G V} {ρ_W : Representation k G W}
    {ψ : G → (V →ₗ[k] W)} (hψ : IsEquivariantFilter ρ_V ρ_W ψ) (f : G → V) :
    steerableConvIntertwiner hψ f = steerableConv f ψ := (rfl)

end SteerableConv

/-! ### 2. Maschke Isotypic Grouping -/

section IsotypicGrouping

/-- Reindex and transport a product of representations `Representation.pi ν` along a fiberwise
bijection `σ : (Σ i : ι, Fin (m i)) ≃ α` and fiberwise equivariant equivalences to a
multiplicity-indexed direct sum `directSumPow μ m`. -/
private noncomputable def piEquivDirectSumPow {k G α ι : Type*} [Semiring k] [Monoid G]
    {X : α → Type*} [∀ a, AddCommMonoid (X a)] [∀ a, Module k (X a)]
    {Y : ι → Type*} [∀ i, AddCommMonoid (Y i)] [∀ i, Module k (Y i)]
    (ν : ∀ a, Representation k G (X a)) (μ : ∀ i, Representation k G (Y i))
    (m : ι → ℕ) (σ : (Σ i : ι, Fin (m i)) ≃ α)
    (ψ : ∀ (i : ι) (p : Fin (m i)), (ν (σ ⟨i, p⟩)).Equiv (μ i)) :
    (Representation.pi ν).Equiv (directSumPow μ m) := by
  let e₁ : (∀ a : α, X a) ≃ₗ[k] (∀ ip : Σ i : ι, Fin (m i), X (σ ip)) :=
    LinearEquiv.piCongrLeft' k X σ.symm
  let e₂ : (∀ ip : Σ i : ι, Fin (m i), X (σ ip)) ≃ₗ[k]
      (∀ ip : Σ i : ι, Fin (m i), Y ip.1) :=
    LinearEquiv.piCongrRight fun ip ↦ (ψ ip.1 ip.2).toLinearEquiv
  let e₃ : (∀ ip : Σ i : ι, Fin (m i), Y ip.1) ≃ₗ[k] (∀ i : ι, Fin (m i) → Y i) :=
    { toFun z i p := z ⟨i, p⟩
      invFun w ip := w ip.1 ip.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  refine Representation.Equiv.mk ((e₁.trans e₂).trans e₃) fun g ↦
    LinearMap.ext fun x ↦ funext fun i ↦ funext fun p ↦ ?_
  change ψ i p (Representation.pi ν g x (σ ⟨i, p⟩)) =
    directSumPow μ m g (fun i' p' ↦ ψ i' p' (x (σ ⟨i', p'⟩))) i p
  rw [pi_apply, directSumPow_apply]
  exact LinearMap.congr_fun ((ψ i p).isIntertwining' g) (x (σ ⟨i, p⟩))

/-- **Isotypic decomposition over an algebraically closed field of characteristic zero**: every
finite-dimensional representation `ρ_V` of a finite group `G` over an algebraically closed field
`k` of characteristic zero is `G`-equivariantly equivalent to `directSumPow` of the complete family
`TauCeti.irreducibleRepresentation k` of irreducible representations indexed by
`Fin (Nat.card (ConjClasses G))`. -/
theorem exists_equiv_directSumPow_irreducibleRepresentation
    {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ_V : Representation k G V) :
    ∃ m : Fin (Nat.card (ConjClasses G)) → ℕ,
      Nonempty (ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation k) m)) := by
  classical
  obtain ⟨r, W, hirr, ⟨e_pi⟩⟩ := exists_equiv_pi_irreducible ρ_V
  have := hirr
  have hex : ∀ l : Fin r, ∃ i : Fin (Nat.card (ConjClasses G)),
      Nonempty ((W l).toRepresentation.Equiv (TauCeti.irreducibleRepresentation k i)) := fun l ↦
    TauCeti.ClassFunction.exists_nonempty_equiv (TauCeti.irreducibleRepresentation k)
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp)
      (W l).toRepresentation
  choose idx hidx using hex
  let m : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦ Fintype.card {l : Fin r // idx l = i}
  let e_fib : ∀ i : Fin (Nat.card (ConjClasses G)), Fin (m i) ≃ {l : Fin r // idx l = i} :=
    fun i ↦ (Fintype.equivFin {l : Fin r // idx l = i}).symm
  let σ : (Σ i : Fin (Nat.card (ConjClasses G)), Fin (m i)) ≃ Fin r :=
    (Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv idx)
  have hψ : ∀ (i : Fin (Nat.card (ConjClasses G))) (p : Fin (m i)),
      Nonempty ((W (σ ⟨i, p⟩)).toRepresentation.Equiv
        (TauCeti.irreducibleRepresentation k i)) := by
    intro i p
    let l : Fin r := σ ⟨i, p⟩
    have hl : idx l = i := (e_fib i p).2
    change Nonempty ((W l).toRepresentation.Equiv (TauCeti.irreducibleRepresentation k i))
    exact hl ▸ hidx l
  let ψ := fun i p ↦ (hψ i p).some
  exact ⟨m, ⟨e_pi.trans
    (piEquivDirectSumPow (fun l ↦ (W l).toRepresentation) (TauCeti.irreducibleRepresentation k)
      m σ ψ)⟩⟩

/-- **Multiplicity formula via intertwiner dimension**: whenever `ρ_V` is equivalent to
`directSumPow (TauCeti.irreducibleRepresentation k) m` over an algebraically closed field `k` of
characteristic zero, each multiplicity `m i` equals the dimension of the space of intertwining maps
from `TauCeti.irreducibleRepresentation k i` to `ρ_V`. -/
theorem multiplicity_eq_finrank_intertwiningMap
    {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V]
    {ρ_V : Representation k G V} {m : Fin (Nat.card (ConjClasses G)) → ℕ}
    (e : ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation k) m))
    (i : Fin (Nat.card (ConjClasses G))) :
    m i = Module.finrank k
      (Representation.IntertwiningMap (TauCeti.irreducibleRepresentation k i) ρ_V) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional k V := e.toLinearEquiv.symm.finiteDimensional
  have hchar : TauCeti.ClassFunction.ofCharacter ρ_V =
      ∑ j : Fin (Nat.card (ConjClasses G)),
        (m j : k) • TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k j) := by
    ext g
    simp [TauCeti.ClassFunction.ofCharacter_apply, char_iso e, character_directSumPow]
  have hpair :=
    congrArg (fun f ↦ TauCeti.ClassFunction.characterPairing f
      (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i))) hchar
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at hpair
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    TauCeti.characterPairing_ofCharacter_irreducibleRepresentation_orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
  exact Nat.cast_injective hpair.symm

/-- **Uniqueness of the isotypic multiplicity tuple**: over an algebraically closed field `k` of
characteristic zero, every finite-dimensional representation `ρ_V` of a finite group `G` admits a
unique multiplicity function `m : Fin (Nat.card (ConjClasses G)) → ℕ` such that `ρ_V` is equivalent
to `directSumPow (TauCeti.irreducibleRepresentation k) m`. -/
theorem existsUnique_equiv_directSumPow_irreducibleRepresentation
    {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ_V : Representation k G V) :
    ∃! m : Fin (Nat.card (ConjClasses G)) → ℕ,
      Nonempty (ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation k) m)) := by
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_directSumPow_irreducibleRepresentation ρ_V
  refine ⟨m, ⟨e⟩, fun m' ⟨e'⟩ ↦ funext fun i ↦ ?_⟩
  rw [multiplicity_eq_finrank_intertwiningMap e' i, multiplicity_eq_finrank_intertwiningMap e i]

/-- **Positive-multiplicity isotypic grouping in characteristic zero**: over any field `k` of
characteristic zero (in particular over both `ℝ` and `ℂ`), every finite-dimensional representation
`ρ_V` of a finite group `G` decomposes into a `directSumPow` of pairwise non-equivalent irreducible
subrepresentations with strictly positive multiplicities. -/
theorem exists_pairwise_inequiv_directSumPow_pos
    {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ_V : Representation k G V) :
    ∃ (s : ℕ) (V_irr : Fin s → Subrepresentation ρ_V) (m : Fin s → ℕ),
      (∀ i, (V_irr i).toRepresentation.IsIrreducible ∧ 0 < m i) ∧
      Pairwise (fun i j ↦
        IsEmpty ((V_irr i).toRepresentation.Equiv (V_irr j).toRepresentation)) ∧
      Nonempty (ρ_V.Equiv (directSumPow (fun i ↦ (V_irr i).toRepresentation) m)) := by
  classical
  obtain ⟨r, W, hirr, ⟨e_pi⟩⟩ := exists_equiv_pi_irreducible ρ_V
  let rel : Setoid (Fin r) :=
    { r l₁ l₂ := Nonempty ((W l₁).toRepresentation.Equiv (W l₂).toRepresentation)
      iseqv :=
        { refl l := ⟨Representation.Equiv.refl _⟩
          symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } }
  let s : ℕ := Fintype.card (Quotient rel)
  let eqQ : Fin s ≃ Quotient rel := (Fintype.equivFin (Quotient rel)).symm
  let idx : Fin r → Fin s := fun l ↦ eqQ.symm (Quotient.mk rel l)
  let V_irr : Fin s → Subrepresentation ρ_V := fun i ↦ W (eqQ i).out
  let m : Fin s → ℕ := fun i ↦ Fintype.card {l : Fin r // idx l = i}
  have hm_pos : ∀ i : Fin s, 0 < m i := fun i ↦ by
    have hmem : idx (eqQ i).out = i := by simp [idx, Quotient.out_eq]
    have : Nonempty {l : Fin r // idx l = i} := ⟨⟨(eqQ i).out, hmem⟩⟩
    exact Fintype.card_pos
  have hpair : Pairwise fun i j : Fin s ↦
      IsEmpty ((V_irr i).toRepresentation.Equiv (V_irr j).toRepresentation) := by
    intro i j hij
    refine ⟨fun e ↦ hij (eqQ.injective ?_)⟩
    rw [← Quotient.out_eq (eqQ i), ← Quotient.out_eq (eqQ j)]
    exact Quotient.sound ⟨e⟩
  let e_fib : ∀ i : Fin s, Fin (m i) ≃ {l : Fin r // idx l = i} :=
    fun i ↦ (Fintype.equivFin {l : Fin r // idx l = i}).symm
  let σ : (Σ i : Fin s, Fin (m i)) ≃ Fin r :=
    (Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv idx)
  have hψ : ∀ (i : Fin s) (p : Fin (m i)),
      Nonempty ((W (σ ⟨i, p⟩)).toRepresentation.Equiv (V_irr i).toRepresentation) := by
    intro i p
    have h_idx : idx (σ ⟨i, p⟩) = i := (e_fib i p).2
    have hq : Quotient.mk rel (σ ⟨i, p⟩) = Quotient.mk rel (eqQ i).out := by
      calc Quotient.mk rel (σ ⟨i, p⟩)
          = eqQ (idx (σ ⟨i, p⟩)) := (eqQ.apply_symm_apply _).symm
        _ = eqQ i := congrArg eqQ h_idx
        _ = Quotient.mk rel (eqQ i).out := (Quotient.out_eq (eqQ i)).symm
    exact Quotient.exact hq
  let ψ := fun i p ↦ (hψ i p).some
  refine ⟨s, V_irr, m, fun i ↦ ⟨hirr (eqQ i).out, hm_pos i⟩, hpair, ?_⟩
  exact ⟨e_pi.trans
    (piEquivDirectSumPow (fun l ↦ (W l).toRepresentation)
      (fun i ↦ (V_irr i).toRepresentation) m σ ψ)⟩

end IsotypicGrouping

/-! ### 3. Steerable Feature-Space Decomposition -/

section FeatureSpaceDecomposition

section General

variable {k G ι : Type*} [Semiring k] [Group G]
  {V_fam : ι → Type*} [∀ i, AddCommMonoid (V_fam i)] [∀ i, Module k (V_fam i)]
  {V : Type*} [AddCommMonoid V] [Module k V]
  {ρ_V : Representation k G V} {μ : ∀ i, Representation k G (V_fam i)} {m : ι → ℕ}

/-- **Steerable feature-space decomposition equivalence**: an equivariant equivalence
`e : ρ_V.Equiv (directSumPow μ m)` induces a `G`-equivariant equivalence between the steerable
feature representation `steerableFeatureRep ρ_V` on `G → V` and the multiplicity-indexed direct sum
`directSumPow (fun i ↦ steerableFeatureRep (μ i)) m`, sending `f ↦ fun i l g ↦ e (f g) i l`. -/
@[nolint defsWithUnderscore]
noncomputable def steerableFeatureRepDirectSumPowEquiv
    (e : ρ_V.Equiv (directSumPow μ m)) :
    (steerableFeatureRep ρ_V).Equiv
      (directSumPow (fun i ↦ steerableFeatureRep (μ i)) m) :=
  Representation.Equiv.mk
    { toFun f i l g := e (f g) i l
      invFun F g := e.symm (fun i l ↦ F i l g)
      map_add' f₁ f₂ := by
        ext i l g
        simp
      map_smul' c f := by
        ext i l g
        simp
      left_inv f := funext fun g ↦ by simp
      right_inv F := funext fun i ↦ funext fun l ↦ funext fun g ↦ by
        exact congrFun (congrFun (e.apply_symm_apply (fun i' l' ↦ F i' l' g)) i) l }
    fun u ↦ LinearMap.ext fun f ↦ funext fun i ↦ funext fun l ↦ funext fun h ↦ by
      change e (steerableFeatureRep ρ_V u f h) i l =
        directSumPow (fun i' ↦ steerableFeatureRep (μ i')) m u
          (fun i' l' g ↦ e (f g) i' l') i l h
      rw [steerableFeatureRep_apply, directSumPow_apply, steerableFeatureRep_apply]
      have he := congrFun (congrFun (LinearMap.congr_fun (e.isIntertwining' u) (f (u⁻¹ * h))) i) l
      simpa only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap,
        directSumPow_apply] using he

/-- Defining formula for `steerableFeatureRepDirectSumPowEquiv`. -/
theorem steerableFeatureRepDirectSumPowEquiv_def
    (e : ρ_V.Equiv (directSumPow μ m)) (f : G → V) :
    steerableFeatureRepDirectSumPowEquiv e f = fun i l g ↦ e (f g) i l := (rfl)

@[simp, grind =]
theorem steerableFeatureRepDirectSumPowEquiv_apply
    (e : ρ_V.Equiv (directSumPow μ m))
    (f : G → V) (i : ι) (l : Fin (m i)) (g : G) :
    steerableFeatureRepDirectSumPowEquiv e f i l g = e (f g) i l := (rfl)

@[simp, grind =]
theorem steerableFeatureRepDirectSumPowEquiv_symm_apply
    (e : ρ_V.Equiv (directSumPow μ m))
    (F : ∀ i : ι, Fin (m i) → G → V_fam i) (g : G) :
    (steerableFeatureRepDirectSumPowEquiv e).symm F g = e.symm (fun i l ↦ F i l g) := (rfl)

end General

/-- **Steerable feature-space decomposition in characteristic zero**: for any finite-dimensional
representation `ρ_V` of a finite group `G` over a field `k` of characteristic zero (covering both
real and complex feature spaces), there exist pairwise non-equivalent irreducible subrepresentations
`V_irr i` with positive multiplicities `m i > 0` decomposing both `ρ_V` and its steerable feature
representation `steerableFeatureRep ρ_V`. -/
theorem exists_steerableFeatureRep_directSumPow_pos
    {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ_V : Representation k G V) :
    ∃ (s : ℕ) (V_irr : Fin s → Subrepresentation ρ_V) (m : Fin s → ℕ),
      (∀ i, (V_irr i).toRepresentation.IsIrreducible ∧ 0 < m i) ∧
      Pairwise (fun i j ↦
        IsEmpty ((V_irr i).toRepresentation.Equiv (V_irr j).toRepresentation)) ∧
      Nonempty (ρ_V.Equiv (directSumPow (fun i ↦ (V_irr i).toRepresentation) m)) ∧
      Nonempty ((steerableFeatureRep ρ_V).Equiv
        (directSumPow (fun i ↦ steerableFeatureRep (V_irr i).toRepresentation) m)) := by
  obtain ⟨s, V_irr, m, hpos, hpair, ⟨e⟩⟩ := exists_pairwise_inequiv_directSumPow_pos ρ_V
  exact ⟨s, V_irr, m, hpos, hpair, ⟨e⟩, ⟨steerableFeatureRepDirectSumPowEquiv e⟩⟩

/-- **Steerable feature-space decomposition over an algebraically closed field of characteristic
zero**: for any finite-dimensional representation `ρ_V` of a finite group `G` over an algebraically
closed characteristic-zero field `k` (in particular `k = ℂ`), both `ρ_V` and
`steerableFeatureRep ρ_V` decompose along `TauCeti.irreducibleRepresentation k` with the same
multiplicity tuple `m`. -/
theorem exists_steerableFeatureRep_directSumPow_irreducibleRepresentation
    {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ_V : Representation k G V) :
    ∃ m : Fin (Nat.card (ConjClasses G)) → ℕ,
      Nonempty (ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation k) m)) ∧
      Nonempty ((steerableFeatureRep ρ_V).Equiv
        (directSumPow
          (fun i ↦ steerableFeatureRep (TauCeti.irreducibleRepresentation k i)) m)) := by
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_directSumPow_irreducibleRepresentation ρ_V
  exact ⟨m, ⟨e⟩, ⟨steerableFeatureRepDirectSumPowEquiv e⟩⟩

end FeatureSpaceDecomposition

end Papers.arxiv_2507_08397
