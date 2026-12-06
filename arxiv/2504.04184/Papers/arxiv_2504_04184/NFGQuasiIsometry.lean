module

/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2504_04184.HomomorphismMetric

/-!
# Quasi-Isometries for Spaces of Finitely Normally Generating Subsets

This module formalizes Section 4.2 ("The case of `S_{nfg}(G)`") of Tatsuhiko Yagasaki,
*Note on the induced metric on power sets of groups* (`arXiv:2504.04184v1`).

## Main declarations

- `Group.IsSubsetLift`, `Group.subsetLifts`, `Group.liftElem`, `Group.liftKerMap`,
  `Group.sectionLift`, `Group.chiMap`, `Group.omegaMap`, `Group.chiEquiv`: subset lifts along a
  group homomorphism, fiberwise kernel projections `h_S^R`, and the reciprocal bijections
  `χ : Set G ≃ Set (H × f.ker)` and `ω = χ⁻¹`.
- `Group.exists_section_one`, `Group.exists_symm_section_iff`,
  `Group.not_exists_symm_section_zmod4_to_zmod2`: unconditional existence of identity-preserving
  sections, sharp involution-lifting characterization for inversion-preserving sections, and a
  counterexample on `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`.
- `Group.normalRank`, `Group.diamNFG`, `Group.deltaNFG`, `Group.IsFinitelyNormallyGenerated`,
  `Group.IsWeakUniformlyFNG`, `Group.IsUniformlyBoundedGroup`: normal rank, `nfg`-diameter,
  Kędra–Libman–Martin invariant `Δ(G)`, and finite/weak-uniform normal generation equivalences.
- `Group.nfgWithOneNonTriv`, `Group.nfgWithOneQm`,
  `Group.nfgPushforward`, `Group.nfgSection_surjective_oneLipschitz`,
  `Group.nfgQuasiIsometry_of_isWeakUniformlyFNG`, `Group.nfgQuasiIsometry_permFin3_sign`: the
  1-Lipschitz surjection and quasi-isometry theorems between `S''_{nfg, Q_m}(G)*` and
  `S''_{nfg}(H)*`, together with a concrete instantiation on the non-abelian extension
  `Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ`.

## Source correspondence

- Section 4.2 subset-lift notations (lines 979–1015): `Group.IsSubsetLift`, `Group.subsetLifts`,
  `Group.liftElem`, `Group.liftKerMap`, `Group.sectionLift`, `Group.chiMap`, `Group.omegaMap`.
- `\label{fact_theta}` (lines 1017–1065): `Group.image_conjSet_union_eq` through
  `Group.chiMap_mem_withOne_not_ker_iff`, plus `Group.exists_symm_section_iff` and
  `Group.not_exists_symm_section_zmod4_to_zmod2`.
- Section 4.2 normal-generation notations (lines 1067–1096): `Group.normalRank`, `Group.diamNFG`,
  `Group.deltaNFG`, `Group.IsFinitelyNormallyGenerated`, `Group.IsWeakUniformlyFNG`,
  `Group.IsUniformlyBoundedGroup`, and their TFAE characterizations.
- `\label{prop_nfg}` (lines 1098–1203): `Group.nfgSection_surjective_oneLipschitz` ([I]) and
  `Group.nfgQuasiIsometry_of_isWeakUniformlyFNG` ([II]).
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2504_04184

namespace Group

section SubsetLifts

variable {G H : Type*} [Group G] [Group H]

/-- `R ⊆ G` is a lift of `S ⊆ H` with respect to `f : G →* H` if `f '' R = S` and each fiber over
`y ∈ S` meets `R` in a unique element. -/
def IsSubsetLift (f : G →* H) (S : Set H) (R : Set G) : Prop :=
  f '' R = S ∧ ∀ y ∈ S, ∃! x : G, x ∈ R ∧ f x = y

theorem isSubsetLift_def (f : G →* H) (S : Set H) (R : Set G) :
    IsSubsetLift f S R ↔ f '' R = S ∧ ∀ y ∈ S, ∃! x : G, x ∈ R ∧ f x = y := Iff.rfl

@[simp, grind =]
theorem isSubsetLift_iff {f : G →* H} {S : Set H} {R : Set G} :
    IsSubsetLift f S R ↔ f '' R = S ∧ ∀ y ∈ S, ∃! x : G, x ∈ R ∧ f x = y := Iff.rfl

/-- The collection `S(G; S, f)` of all lifts of `S ⊆ H` in `G` with respect to `f`. -/
def subsetLifts (f : G →* H) (S : Set H) : Set (Set G) := {R : Set G | IsSubsetLift f S R}

theorem subsetLifts_def (f : G →* H) (S : Set H) :
    subsetLifts f S = {R : Set G | IsSubsetLift f S R} := rfl

@[simp, grind =]
theorem mem_subsetLifts {f : G →* H} {S : Set H} {R : Set G} :
    R ∈ subsetLifts f S ↔ IsSubsetLift f S R := Iff.rfl

/-- The unique element `R_y ∈ R` mapping to `y ∈ S` under a lift `hR : IsSubsetLift f S R`. -/
noncomputable def liftElem {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) {y : H} (hy : y ∈ S) : G :=
  (hR.2 y hy).choose

@[simp]
theorem liftElem_mem {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) {y : H} (hy : y ∈ S) : liftElem hR hy ∈ R :=
  ((hR.2 y hy).choose_spec).1.1

@[simp, grind =]
theorem map_liftElem {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) {y : H} (hy : y ∈ S) : f (liftElem hR hy) = y :=
  ((hR.2 y hy).choose_spec).1.2

/-- Uniqueness of `liftElem`: if `x ∈ R` and `f x = y`, then `x = liftElem hR hy`. -/
theorem eq_liftElem_of_mem {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) {y : H} (hy : y ∈ S) {x : G} (hxR : x ∈ R) (hfx : f x = y) :
    x = liftElem hR hy :=
  ((hR.2 y hy).choose_spec).2 x ⟨hxR, hfx⟩

/-- If `1 ∈ S` and `1 ∈ R` for a lift `R` of `S`, then `liftElem hR h1 = 1`. -/
theorem liftElem_one_eq_one {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (h1S : (1 : H) ∈ S) (h1R : (1 : G) ∈ R) :
    liftElem hR h1S = 1 :=
  (eq_liftElem_of_mem hR h1S h1R (map_one f)).symm

/-- A lift of a finite set `S ⊆ H` is finite. -/
theorem IsSubsetLift.finite {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (hS : S.Finite) : R.Finite := by
  refine Set.Finite.of_finite_image (hR.1.symm ▸ hS) fun x hx y hy hxy ↦ ?_
  have hfx : f x ∈ S := hR.1 ▸ ⟨x, hx, rfl⟩
  rw [eq_liftElem_of_mem hR hfx hx rfl, eq_liftElem_of_mem hR hfx hy hxy.symm]

/-- The fiberwise kernel map `h_S^R : f ⁻¹' S → f.ker` sending `x` to `(R_{f x})⁻¹ * x`. -/
noncomputable def liftKerMap {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (x : f ⁻¹' S) : f.ker :=
  ⟨(liftElem hR x.2)⁻¹ * x.1, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_liftElem, inv_mul_cancel]⟩

@[simp, grind =]
theorem liftKerMap_coe {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (x : f ⁻¹' S) :
    (liftKerMap hR x : G) = (liftElem hR x.2)⁻¹ * x.1 := rfl

/-- Decomposition `x = R_{f x} * h_S^R(x)` for every `x ∈ f ⁻¹' S`. -/
theorem eq_liftElem_mul_liftKerMap {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (x : f ⁻¹' S) :
    (x : G) = liftElem hR x.2 * (liftKerMap hR x : G) := by
  simp [mul_inv_cancel_left]

/-- Right `ker f`-equivariance `h_S^R(x * a) = h_S^R(x) * a`. -/
theorem liftKerMap_mul_ker {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (x : f ⁻¹' S) (a : f.ker) :
    liftKerMap hR ⟨x.1 * a.1, by
      change f (x.1 * a.1) ∈ S
      rw [map_mul, MonoidHom.mem_ker.mp a.2, mul_one]; exact x.2⟩ =
      liftKerMap hR x * a := by
  apply Subtype.ext
  have hfx : f (x.1 * a.1) = f x.1 := by rw [map_mul, MonoidHom.mem_ker.mp a.2, mul_one]
  have hmem : f (x.1 * a.1) ∈ S := hfx.symm ▸ x.2
  have hle : liftElem hR hmem = liftElem hR x.2 :=
    eq_liftElem_of_mem hR x.2 (liftElem_mem hR hmem) ((map_liftElem hR hmem).trans hfx)
  simp only [Subgroup.coe_mul, liftKerMap_coe, hle, mul_assoc]

/-- If `1 ∈ S` and `R_1 = 1`, then `h_S^R` restricts to the identity on `ker f`. -/
theorem liftKerMap_ker_eq_self {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (h1S : (1 : H) ∈ S) (hR1 : liftElem hR h1S = 1) (a : f.ker) :
    liftKerMap hR ⟨a.1, by rw [Set.mem_preimage, MonoidHom.mem_ker.mp a.2]; exact h1S⟩ = a := by
  apply Subtype.ext
  have hmem : f a.1 ∈ S := (MonoidHom.mem_ker.mp a.2).symm ▸ h1S
  have hle : liftElem hR hmem = 1 := by
    rw [← hR1]
    exact eq_liftElem_of_mem hR h1S (liftElem_mem hR hmem)
      ((map_liftElem hR hmem).trans (MonoidHom.mem_ker.mp a.2))
  simp [hle]

/-- Inside `f ⁻¹' S`, `h_S^R(x) = 1` if and only if `x ∈ R`. -/
theorem liftKerMap_eq_one_iff_mem {f : G →* H} {S : Set H} {R : Set G}
    (hR : IsSubsetLift f S R) (x : f ⁻¹' S) :
    liftKerMap hR x = 1 ↔ (x : G) ∈ R := by
  rw [Subtype.ext_iff, Subgroup.coe_one, liftKerMap_coe, inv_mul_eq_one]
  exact ⟨fun h ↦ h ▸ liftElem_mem hR x.2, fun hxR ↦ (eq_liftElem_of_mem hR x.2 hxR rfl).symm⟩

/-- Every set-theoretic section `g : H → G` induces a subset-lift operator `θ_g(S) = g '' S`. -/
def sectionLift (g : H → G) (S : Set H) : Set G := g '' S

omit [Group G] [Group H] in
theorem sectionLift_def (g : H → G) (S : Set H) : sectionLift g S = g '' S := rfl

/-- If `g` is a right inverse of `f`, then `g '' S` is a lift of `S` with respect to `f`. -/
theorem isSubsetLift_sectionLift {f : G →* H} {g : H → G} (hg : Function.RightInverse g f)
    (S : Set H) : IsSubsetLift f S (sectionLift g S) := by
  refine ⟨by rw [sectionLift_def, ← Set.image_comp, hg.id, Set.image_id], fun y hy ↦ ?_⟩
  refine ⟨g y, ⟨⟨y, hy, rfl⟩, hg y⟩, ?_⟩
  rintro x ⟨⟨z, -, rfl⟩, hfz⟩
  rw [hg z] at hfz
  rw [hfz]

/-- Every surjective homomorphism `f : G →* H` admits a right inverse `g : H → G` with `g 1 = 1`. -/
theorem exists_section_one {f : G →* H} (hf : Function.Surjective f) :
    ∃ g : H → G, Function.RightInverse g f ∧ g 1 = 1 := by
  classical
  refine ⟨fun y ↦ if y = 1 then 1 else (hf y).choose, fun y ↦ ?_, by simp⟩
  by_cases hy : y = 1
  · simp [hy]
  · simp [hy, (hf y).choose_spec]

/-- Every surjective homomorphism `f : G →* H` admits a lift operator `θ : Set H → Set G` sending
subsets containing `1` to subsets containing `1`. -/
theorem exists_subsetLift_map_withOne {f : G →* H} (hf : Function.Surjective f) :
    ∃ θ : Set H → Set G, (∀ S, IsSubsetLift f S (θ S)) ∧ ∀ S, (1 : H) ∈ S → (1 : G) ∈ θ S := by
  rcases exists_section_one hf with ⟨g, hg, hg1⟩
  exact ⟨sectionLift g, isSubsetLift_sectionLift hg, fun S h1 ↦ ⟨1, h1, hg1⟩⟩

/-- Given a family of lifts `hθ : ∀ S, IsSubsetLift f S (θ S)`, `χ : Set G → Set (H × f.ker)` sends
`T` to `{(f x, h_{f(T)}(x)) | x ∈ T}`. -/
noncomputable def chiMap {f : G →* H} {θ : Set H → Set G} (hθ : ∀ S, IsSubsetLift f S (θ S))
    (T : Set G) : Set (H × f.ker) :=
  {p | ∃ (x : G) (hx : x ∈ T),
    p = (f x, liftKerMap (hθ (f '' T)) ⟨x, ⟨x, hx, rfl⟩⟩)}

/-- Given a family of lifts `hθ : ∀ S, IsSubsetLift f S (θ S)`, `ω : Set (H × f.ker) → Set G` sends
`W` to `{θ(p_1(W))_u * v | (u, v) ∈ W}`. -/
noncomputable def omegaMap {f : G →* H} {θ : Set H → Set G} (hθ : ∀ S, IsSubsetLift f S (θ S))
    (W : Set (H × f.ker)) : Set G :=
  {x | ∃ (p : H × f.ker) (hp : p ∈ W),
    x = liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1}

/-- Direct image of `χ(T)` under first projection is `f '' T`, so `χ(T) ⊆ (f '' T) ×ˢ univ`. -/
theorem fst_image_chiMap {f : G →* H} {θ : Set H → Set G} (hθ : ∀ S, IsSubsetLift f S (θ S))
    (T : Set G) : Prod.fst '' chiMap hθ T = f '' T := by
  ext y
  simp only [Set.mem_image, chiMap, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(f x, liftKerMap (hθ (f '' T)) ⟨x, ⟨x, hx, rfl⟩⟩), ⟨x, hx, rfl⟩, rfl⟩

/-- Direct image of `ω(W)` under `f` is `Prod.fst '' W`. -/
theorem image_omegaMap {f : G →* H} {θ : Set H → Set G} (hθ : ∀ S, IsSubsetLift f S (θ S))
    (W : Set (H × f.ker)) : f '' omegaMap hθ W = Prod.fst '' W := by
  ext u
  simp only [Set.mem_image, omegaMap, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [map_mul, map_liftElem, MonoidHom.mem_ker.mp p.2.2, mul_one]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1,
      ⟨p, hp, rfl⟩, ?_⟩
    rw [map_mul, map_liftElem, MonoidHom.mem_ker.mp p.2.2, mul_one]

private lemma liftElem_congr_set {f : G →* H} {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S)) {S₁ S₂ : Set H} (hS : S₁ = S₂) {y : H}
    (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂) :
    liftElem (hθ S₁) hy₁ = liftElem (hθ S₂) hy₂ := by
  subst hS
  exact eq_liftElem_of_mem (hθ S₁) hy₂ (liftElem_mem (hθ S₁) hy₁) (map_liftElem (hθ S₁) hy₁)

/-- `ω(χ(T)) = T` for every `T : Set G`. -/
theorem omegaMap_chiMap {f : G →* H} {θ : Set H → Set G} (hθ : ∀ S, IsSubsetLift f S (θ S))
    (T : Set G) : omegaMap hθ (chiMap hθ T) = T := by
  ext x
  simp only [omegaMap, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨y, hy, rfl⟩, rfl⟩
    have hEq : liftElem (hθ (Prod.fst '' chiMap hθ T))
        (Set.mem_image_of_mem Prod.fst ⟨y, hy, rfl⟩) =
        liftElem (hθ (f '' T)) ⟨y, hy, rfl⟩ :=
      liftElem_congr_set hθ (fst_image_chiMap hθ T) _ _
    rw [hEq, ← eq_liftElem_mul_liftKerMap (hθ (f '' T)) ⟨y, ⟨y, hy, rfl⟩⟩]
    exact hy
  · intro hx
    let p : H × f.ker := (f x, liftKerMap (hθ (f '' T)) ⟨x, ⟨x, hx, rfl⟩⟩)
    have hp : p ∈ chiMap hθ T := ⟨x, hx, rfl⟩
    refine ⟨p, hp, ?_⟩
    have hEq : liftElem (hθ (Prod.fst '' chiMap hθ T)) (Set.mem_image_of_mem Prod.fst hp) =
        liftElem (hθ (f '' T)) ⟨x, hx, rfl⟩ :=
      liftElem_congr_set hθ (fst_image_chiMap hθ T) _ _
    rw [hEq]
    exact eq_liftElem_mul_liftKerMap (hθ (f '' T)) ⟨x, ⟨x, hx, rfl⟩⟩

/-- `χ(ω(W)) = W` for every `W : Set (H × f.ker)`. -/
theorem chiMap_omegaMap {f : G →* H} {θ : Set H → Set G} (hθ : ∀ S, IsSubsetLift f S (θ S))
    (W : Set (H × f.ker)) : chiMap hθ (omegaMap hθ W) = W := by
  ext q
  simp only [chiMap, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    have hfx : f (liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1) =
        p.1 := by
      rw [map_mul, map_liftElem, MonoidHom.mem_ker.mp p.2.2, mul_one]
    have hle : liftElem (hθ (f '' omegaMap hθ W))
        ⟨liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1,
          ⟨p, hp, rfl⟩, rfl⟩ =
        liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) := by
      have h1 := liftElem_congr_set hθ (image_omegaMap hθ W)
        (⟨_, ⟨p, hp, rfl⟩, rfl⟩ :
          f (liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1) ∈
            f '' omegaMap hθ W)
        (hfx.symm ▸ Set.mem_image_of_mem Prod.fst hp)
      rw [h1]
      exact eq_liftElem_of_mem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp)
        (liftElem_mem (hθ (Prod.fst '' W)) _) ((map_liftElem (hθ (Prod.fst '' W)) _).trans hfx)
    have hker : liftKerMap (hθ (f '' omegaMap hθ W))
        ⟨liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1,
          ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩ = p.2 := by
      apply Subtype.ext
      simp only [liftKerMap_coe, hle, inv_mul_cancel_left]
    have hpq : p = (f (liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1),
        liftKerMap (hθ (f '' omegaMap hθ W))
          ⟨liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hp) * p.2.1,
            ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩) :=
      Prod.ext hfx.symm hker.symm
    exact hpq ▸ hp
  · intro hq
    let x := liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hq) * q.2.1
    have hx : x ∈ omegaMap hθ W := ⟨q, hq, rfl⟩
    refine ⟨x, hx, ?_⟩
    have hfx : f x = q.1 := by
      simp only [x, map_mul, MonoidHom.mem_ker.mp q.2.2, mul_one]
      exact map_liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hq)
    have hle : liftElem (hθ (f '' omegaMap hθ W)) ⟨x, hx, rfl⟩ =
        liftElem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hq) := by
      have h1 := liftElem_congr_set hθ (image_omegaMap hθ W)
        (⟨x, hx, rfl⟩ : f x ∈ f '' omegaMap hθ W)
        (hfx.symm ▸ Set.mem_image_of_mem Prod.fst hq)
      rw [h1]
      exact eq_liftElem_of_mem (hθ (Prod.fst '' W)) (Set.mem_image_of_mem Prod.fst hq)
        (liftElem_mem (hθ (Prod.fst '' W)) _) ((map_liftElem (hθ (Prod.fst '' W)) _).trans hfx)
    ext
    · exact hfx.symm
    · simp only [liftKerMap_coe, hle, x, inv_mul_cancel_left]

/-- Bundled equivalence `χ : Set G ≃ Set (H × f.ker)` with inverse `ω`. -/
noncomputable def chiEquiv {f : G →* H} {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S)) : Set G ≃ Set (H × f.ker) where
  toFun := chiMap hθ
  invFun := omegaMap hθ
  left_inv := omegaMap_chiMap hθ
  right_inv := chiMap_omegaMap hθ

end SubsetLifts

section FactTheta

variable {G H : Type*} [Group G] [Group H]

/-- For `1 ∈ S`, a lift `R` of `S`, and `L, U ⊆ ker f` with `1 ∈ L, 1 ∈ U`, `f '' (R^L ∪ U) = S`. -/
theorem image_conjSet_union_eq {f : G →* H} {S : Set H} {R L U : Set G}
    (hS1 : (1 : H) ∈ S) (hR : IsSubsetLift f S R)
    (hLker : L ⊆ (f.ker : Set G)) (hL1 : (1 : G) ∈ L)
    (hUker : U ⊆ (f.ker : Set G)) (hU1 : (1 : G) ∈ U) :
    f '' (conjSet R L ∪ U) = S := by
  rw [Set.image_union, image_conjSet, hR.1]
  have hfL : f '' L = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨1, hL1, map_one f⟩)
    rintro _ ⟨x, hx, rfl⟩; exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp (hLker hx))
  have hfU : f '' U = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨1, hU1, map_one f⟩)
    rintro _ ⟨x, hx, rfl⟩; exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp (hUker hx))
  have hconj1 : conjSet S {1} = S := by ext y; simp [mem_conjSet]
  rw [hfL, hfU, hconj1, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hS1)]

/-- Under the same assumptions, `f '' (R^L * U) = S`. -/
theorem image_conjSet_mul_eq {f : G →* H} {S : Set H} {R L U : Set G}
    (hR : IsSubsetLift f S R)
    (hLker : L ⊆ (f.ker : Set G)) (hL1 : (1 : G) ∈ L)
    (hUker : U ⊆ (f.ker : Set G)) (hU1 : (1 : G) ∈ U) :
    f '' (conjSet R L * U) = S := by
  rw [Set.image_mul, image_conjSet, hR.1]
  have hfL : f '' L = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨1, hL1, map_one f⟩)
    rintro _ ⟨x, hx, rfl⟩; exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp (hLker hx))
  have hfU : f '' U = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨1, hU1, map_one f⟩)
    rintro _ ⟨x, hx, rfl⟩; exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp (hUker hx))
  have hconj1 : conjSet S {1} = S := by ext y; simp [mem_conjSet]
  rw [hfL, hfU, hconj1, Set.singleton_one, mul_one]

/-- Under the same assumptions with `1 ∈ R`, `(R^L ∪ U) ∩ ker f = U`. -/
theorem conjSet_union_inter_ker_eq {f : G →* H} {S : Set H} {R L U : Set G}
    (hS1 : (1 : H) ∈ S) (hR : IsSubsetLift f S R) (hR1 : (1 : G) ∈ R)
    (hLker : L ⊆ (f.ker : Set G)) (hUker : U ⊆ (f.ker : Set G)) (hU1 : (1 : G) ∈ U) :
    (conjSet R L ∪ U) ∩ (f.ker : Set G) = U := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter Set.subset_union_right hUker)
  rintro z ⟨hz | hz, hzker⟩
  · rcases mem_conjSet.mp hz with ⟨r, hr, l, hl, rfl⟩
    have hfr1 : f r = 1 := by
      have h1 : f (l⁻¹ * r * l) = 1 := MonoidHom.mem_ker.mp hzker
      have hfl : f l = 1 := MonoidHom.mem_ker.mp (hLker hl)
      simpa [map_mul, map_inv, hfl] using h1
    have hr1 : r = 1 :=
      (eq_liftElem_of_mem hR hS1 hr hfr1).trans (liftElem_one_eq_one hR hS1 hR1)
    simpa [hr1] using hU1
  · exact hz

/-- Under the same assumptions with `1 ∈ R` and `1 ∈ L`, `(R^L * U) ∩ ker f = U`. -/
theorem conjSet_mul_inter_ker_eq {f : G →* H} {S : Set H} {R L U : Set G}
    (hS1 : (1 : H) ∈ S) (hR : IsSubsetLift f S R) (hR1 : (1 : G) ∈ R)
    (hLker : L ⊆ (f.ker : Set G)) (hL1 : (1 : G) ∈ L) (hUker : U ⊆ (f.ker : Set G)) :
    (conjSet R L * U) ∩ (f.ker : Set G) = U := by
  have h1conj : (1 : G) ∈ conjSet R L := ⟨1, hR1, 1, hL1, by simp⟩
  refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.subset_mul_right U h1conj) hUker)
  rintro z ⟨⟨y, hy, u, hu, rfl⟩, hzker⟩
  rcases mem_conjSet.mp hy with ⟨r, hr, l, hl, rfl⟩
  have hfr1 : f r = 1 := by
    have h1 : f (l⁻¹ * r * l * u) = 1 := MonoidHom.mem_ker.mp hzker
    have hfl : f l = 1 := MonoidHom.mem_ker.mp (hLker hl)
    have hfu : f u = 1 := MonoidHom.mem_ker.mp (hUker hu)
    simpa [map_mul, map_inv, hfl, hfu] using h1
  have hr1 : r = 1 :=
    (eq_liftElem_of_mem hR hS1 hr hfr1).trans (liftElem_one_eq_one hR hS1 hR1)
  simpa [hr1] using hu

/-- If `θ` satisfies `IsSubsetLift f S (θ S)` and `1 ∈ S → 1 ∈ θ S`, then `θ` maps `S''(H)*` into
`S''(G)* \ S(ker f)`. -/
theorem subsetLift_mem_withOne_nonTriv_not_ker {f : G →* H} {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S)) (hθ1 : ∀ S, (1 : H) ∈ S → (1 : G) ∈ θ S)
    {S : Set H} (hS1 : (1 : H) ∈ S) (hSnt : IsNonTrivSubset S) :
    (1 : G) ∈ θ S ∧ IsNonTrivSubset (θ S) ∧ ¬ θ S ⊆ (f.ker : Set G) := by
  rcases isNonTrivSubset_iff_diff_nonempty.mp hSnt with ⟨y, hyS, hy1⟩
  have hyne : y ≠ 1 := Set.mem_singleton_iff.not.mp hy1
  let x := liftElem (hθ S) hyS
  have hxmem : x ∈ θ S := liftElem_mem (hθ S) hyS
  have hfx : f x = y := map_liftElem (hθ S) hyS
  have hxnotker : x ∉ (f.ker : Set G) := fun hker ↦ hyne (hfx ▸ MonoidHom.mem_ker.mp hker)
  have hxne1 : x ≠ 1 := fun hx1 ↦ hxnotker (hx1 ▸ f.ker.one_mem)
  exact ⟨hθ1 S hS1,
    isNonTrivSubset_iff_diff_nonempty.mpr ⟨x, hxmem, Set.mem_singleton_iff.not.mpr hxne1⟩,
    fun hsub ↦ hxnotker (hsub hxmem)⟩

/-- A surjective homomorphism `f : G →* H` admits a section `g : H → G` with `g 1 = 1` and
`∀ x, g x⁻¹ = (g x)⁻¹` if and only if every element `x ∈ H` with `x ^ 2 = 1` lifts to an element
`y ∈ G` with `f y = x` and `y ^ 2 = 1`. -/
theorem exists_symm_section_iff {f : G →* H} (hf : Function.Surjective f) :
    (∃ g : H → G, Function.RightInverse g f ∧ g 1 = 1 ∧ ∀ x : H, g x⁻¹ = (g x)⁻¹) ↔
      ∀ x : H, x ^ 2 = 1 → ∃ y : G, f y = x ∧ y ^ 2 = 1 := by
  constructor
  · rintro ⟨g, hg, -, hginv⟩ x hx2
    have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
    refine ⟨g x, hg x, ?_⟩
    have hgx : (g x)⁻¹ = g x := by rw [← hginv x, hxinv]
    rw [sq, inv_eq_iff_mul_eq_one.mp hgx]
  · intro hinv
    classical
    let r : H → H → Prop := WellOrderingRel
    let g : H → G := fun x ↦
      if hx1 : x = 1 then 1
      else if hx2 : x ^ 2 = 1 then (hinv x hx2).choose
      else if r x x⁻¹ then (hf x).choose
      else ((hf x⁻¹).choose)⁻¹
    refine ⟨g, fun x ↦ ?_, by simp [g], fun x ↦ ?_⟩
    · by_cases hx1 : x = 1
      · simp [g, hx1]
      by_cases hx2 : x ^ 2 = 1
      · simp [g, hx1, hx2, (hinv x hx2).choose_spec.1]
      by_cases hrx : r x x⁻¹
      · simp [g, hx1, hx2, hrx, (hf x).choose_spec]
      · simp [g, hx1, hx2, hrx, (hf x⁻¹).choose_spec]
    · by_cases hx1 : x = 1
      · simp [g, hx1]
      have hx1' : x⁻¹ ≠ 1 := inv_ne_one.mpr hx1
      by_cases hx2 : x ^ 2 = 1
      · have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
        have hy2 : ((hinv x hx2).choose) ^ 2 = 1 := (hinv x hx2).choose_spec.2
        have hyinv : ((hinv x hx2).choose)⁻¹ = (hinv x hx2).choose :=
          inv_eq_of_mul_eq_one_right (by simpa [sq] using hy2)
        simp [g, hx1, hx2, hxinv, hyinv]
      · have hx2' : (x⁻¹) ^ 2 = 1 ↔ x ^ 2 = 1 := by rw [inv_pow, inv_eq_one]
        have hne_inv : x ≠ x⁻¹ := fun hEq ↦ hx2 (by rw [sq, inv_eq_iff_mul_eq_one.mp hEq.symm])
        by_cases hrx : r x x⁻¹
        · have hnot : ¬ r x⁻¹ x := fun hrx' ↦ irrefl_of r x (trans_of r hrx hrx')
          simp [g, hx1, hx1', hx2, hrx, hnot]
        · have hrx' : r x⁻¹ x := by
            rcases trichotomous_of r x x⁻¹ with hlt | heq | hgt
            · exact (hrx hlt).elim
            · exact (hne_inv heq).elim
            · exact hgt
          simp [g, hx1, hx1', hx2, hrx, hrx']

/-- If `g : H → G` satisfies `∀ x, g x⁻¹ = (g x)⁻¹`, then `g '' S⁻¹ = (g '' S)⁻¹` and `g` preserves
symmetric subsets. -/
theorem sectionLift_inv_and_isSymmSet {g : H → G} (hginv : ∀ x : H, g x⁻¹ = (g x)⁻¹) (S : Set H) :
    sectionLift g S⁻¹ = (sectionLift g S)⁻¹ ∧
      (IsSymmSet S → IsSymmSet (sectionLift g S)) := by
  have himg : sectionLift g S⁻¹ = (sectionLift g S)⁻¹ := by
    rw [sectionLift_def, sectionLift_def, ← Set.image_inv_eq_inv, ← Set.image_inv_eq_inv,
      Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ ↦ hginv x
  refine ⟨himg, fun hS ↦ ?_⟩
  rw [isSymmSet_iff, ← himg, isSymmSet_iff.mp hS]

/-- The canonical surjective homomorphism `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`
admits no inversion-preserving section `g` with `g 1 = 1`. -/
theorem not_exists_symm_section_zmod4_to_zmod2 :
    ∃ (f : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)),
      Function.Surjective f ∧
      ¬ ∃ g : Multiplicative (ZMod 2) → Multiplicative (ZMod 4),
          Function.RightInverse g f ∧ g 1 = 1 ∧ ∀ x, g x⁻¹ = (g x)⁻¹ := by
  let φ : ZMod 4 →+ ZMod 2 := (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom
  let f : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicative φ
  have hf : Function.Surjective f := fun y ↦ by
    rcases ZMod.castHom_surjective (show 2 ∣ 4 by decide) (Multiplicative.toAdd y) with ⟨x, hx⟩
    exact ⟨Multiplicative.ofAdd x, hx⟩
  refine ⟨f, hf, ?_⟩
  rw [exists_symm_section_iff hf]
  push Not
  refine ⟨Multiplicative.ofAdd 1, by decide, ?_⟩
  intro y
  revert y
  decide

/-- The splitting map `φ(T) = (f '' T, T ∩ ker f)` and sections `ψ_L(S, U) = θ(S)^L ∪ U` and
`ψ'_L(S, U) = θ(S)^L * U` satisfy `φ ∘ ψ_L = id`, `φ ∘ ψ'_L = id`, and
`ν̂_H(ψ_L(S, U), ψ'_L(S, U)) ≤ 2`. -/
theorem split_sections_nuH_le_two {f : G →* H} {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S)) (hθ1 : ∀ S, (1 : H) ∈ S → (1 : G) ∈ θ S)
    {L U : Set G} {S : Set H}
    (hLker : L ⊆ (f.ker : Set G)) (hL1 : (1 : G) ∈ L)
    (hS1 : (1 : H) ∈ S) (hUker : U ⊆ (f.ker : Set G)) (hU1 : (1 : G) ∈ U) :
    (f '' (conjSet (θ S) L ∪ U) = S ∧ (conjSet (θ S) L ∪ U) ∩ (f.ker : Set G) = U) ∧
      (f '' (conjSet (θ S) L * U) = S ∧ (conjSet (θ S) L * U) ∩ (f.ker : Set G) = U) ∧
      symNuH (conjSet (θ S) L ∪ U) (conjSet (θ S) L * U) ≤ 2 := by
  have h1conj : (1 : G) ∈ conjSet (θ S) L := ⟨1, hθ1 S hS1, 1, hL1, by simp⟩
  refine ⟨⟨image_conjSet_union_eq hS1 (hθ S) hLker hL1 hUker hU1,
      conjSet_union_inter_ker_eq hS1 (hθ S) (hθ1 S hS1) hLker hUker hU1⟩,
    ⟨image_conjSet_mul_eq (hθ S) hLker hL1 hUker hU1,
      conjSet_mul_inter_ker_eq hS1 (hθ S) (hθ1 S hS1) hLker hL1 hUker⟩, ?_⟩
  rw [symNuH_def, Metric.symmetrize_apply, max_le_iff]
  exact ⟨nuH_union_mul_le h1conj, (nuH_mul_union_le h1conj hU1).trans (by norm_num)⟩

/-- Restriction of `χ` and `ω` to `S''(G) ≃ S''(H × f.ker)` when `θ` preserves `1`. -/
theorem chiMap_mem_subsetsWithOne_iff {f : G →* H} {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S)) (hθ1 : ∀ S, (1 : H) ∈ S → (1 : G) ∈ θ S) (T : Set G) :
    (1 : H × f.ker) ∈ chiMap hθ T ↔ (1 : G) ∈ T := by
  simp only [chiMap, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hEq⟩
    have hfx : f x = 1 := (Prod.ext_iff.mp hEq).1.symm
    have h1mem : (1 : H) ∈ f '' T := hfx ▸ ⟨x, hx, rfl⟩
    have hle1 : liftElem (hθ (f '' T)) ⟨x, hx, rfl⟩ = 1 :=
      (eq_liftElem_of_mem (hθ (f '' T)) ⟨x, hx, rfl⟩
        (hθ1 _ h1mem) ((map_one f).trans hfx.symm)).symm
    have hker1 : (liftKerMap (hθ (f '' T)) ⟨x, ⟨x, hx, rfl⟩⟩ : G) = 1 :=
      congrArg Subtype.val (Prod.ext_iff.mp hEq).2.symm
    have hx1 : x = 1 := by
      have heq := eq_liftElem_mul_liftKerMap (hθ (f '' T)) ⟨x, ⟨x, hx, rfl⟩⟩
      change x = liftElem (hθ (f '' T)) ⟨x, hx, rfl⟩ * (liftKerMap (hθ (f '' T)) ⟨x, _⟩ : G) at heq
      rw [hle1, hker1, mul_one] at heq
      exact heq
    exact hx1 ▸ hx
  · intro h1T
    refine ⟨1, h1T, ?_⟩
    have hle1 : liftElem (hθ (f '' T)) ⟨1, h1T, rfl⟩ = 1 :=
      (eq_liftElem_of_mem (hθ (f '' T)) ⟨1, h1T, rfl⟩ (hθ1 _ ⟨1, h1T, map_one f⟩) rfl).symm
    ext
    · exact (map_one f).symm
    · simp only [Prod.snd_one, Subgroup.coe_one, liftKerMap_coe, hle1, inv_one, mul_one]

/-- Restriction of `χ` and `ω` to `S''(G) \ S(ker f) ≃ S''(H × ker f) \ S({1} × ker f)`. -/
theorem chiMap_mem_withOne_not_ker_iff {f : G →* H} {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S)) (hθ1 : ∀ S, (1 : H) ∈ S → (1 : G) ∈ θ S) (T : Set G) :
    ((1 : H × f.ker) ∈ chiMap hθ T ∧ ¬ chiMap hθ T ⊆ ({1} : Set H) ×ˢ Set.univ) ↔
      ((1 : G) ∈ T ∧ ¬ T ⊆ (f.ker : Set G)) := by
  rw [chiMap_mem_subsetsWithOne_iff hθ hθ1]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · intro hsub x hx
    have hp := hsub ⟨x, hx, rfl⟩
    exact MonoidHom.mem_ker.mpr (Set.mem_singleton_iff.mp hp.1)
  · rintro hsub _ ⟨x, hx, rfl⟩
    exact ⟨Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp (hsub hx)), trivial⟩

end FactTheta

section NormalGenerationInvariants

/-- The normal rank `rank_n G` of `G`: minimum cardinality of a finite subset normally generating
`G` (`⊤` if none exists). -/
noncomputable def normalRank (G : Type*) [Group G] : ℝ≥0∞ :=
  ⨅ (A : Set G) (_ : A.Finite) (_ : Subgroup.normalClosure A = ⊤), (A.ncard : ℝ≥0∞)

theorem normalRank_def (G : Type*) [Group G] :
    normalRank G =
      ⨅ (A : Set G) (_ : A.Finite) (_ : Subgroup.normalClosure A = ⊤), (A.ncard : ℝ≥0∞) := rfl

/-- The `nfg`-diameter `diam_{nfg} G = inf { ν_H(S, univ) | IsNFGSet S }`. -/
noncomputable def diamNFG (G : Type*) [Group G] : ℝ≥0∞ :=
  ⨅ (S : Set G) (_ : IsNFGSet S), nuH S Set.univ

theorem diamNFG_def (G : Type*) [Group G] :
    diamNFG G = ⨅ (S : Set G) (_ : IsNFGSet S), nuH S Set.univ := rfl

/-- The Kędra–Libman–Martin invariant `Δ(G) = sup { ν_H(S, univ) | IsNFGSet S }`. -/
noncomputable def deltaNFG (G : Type*) [Group G] : ℝ≥0∞ :=
  ⨆ (S : Set G) (_ : IsNFGSet S), nuH S Set.univ

theorem deltaNFG_def (G : Type*) [Group G] :
    deltaNFG G = ⨆ (S : Set G) (_ : IsNFGSet S), nuH S Set.univ := rfl

/-- `G` is finitely normally generated if `S_{nfg}(G)` is nonempty. -/
def IsFinitelyNormallyGenerated (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, IsNFGSet S

theorem isFinitelyNormallyGenerated_def (G : Type*) [Group G] :
    IsFinitelyNormallyGenerated G ↔ ∃ S : Set G, IsNFGSet S := Iff.rfl

@[simp, grind =]
theorem isFinitelyNormallyGenerated_iff {G : Type*} [Group G] :
    IsFinitelyNormallyGenerated G ↔ ∃ S : Set G, IsNFGSet S := Iff.rfl

/-- `G` is weak-uniformly finitely normally generated if `ν_H(S, G) < ⊤` for some `S` with
`IsNFGSet S`. -/
def IsWeakUniformlyFNG (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, IsNFGSet S ∧ nuH S Set.univ < ⊤

theorem isWeakUniformlyFNG_def (G : Type*) [Group G] :
    IsWeakUniformlyFNG G ↔ ∃ S : Set G, IsNFGSet S ∧ nuH S Set.univ < ⊤ := Iff.rfl

@[simp, grind =]
theorem isWeakUniformlyFNG_iff {G : Type*} [Group G] :
    IsWeakUniformlyFNG G ↔ ∃ S : Set G, IsNFGSet S ∧ nuH S Set.univ < ⊤ := Iff.rfl

/-- `G` is uniformly bounded (in the sense of Kędra–Libman–Martin) if `Δ(G) < ⊤`. -/
def IsUniformlyBoundedGroup (G : Type*) [Group G] : Prop := deltaNFG G < ⊤

theorem isUniformlyBoundedGroup_def (G : Type*) [Group G] :
    IsUniformlyBoundedGroup G ↔ deltaNFG G < ⊤ := Iff.rfl

@[simp, grind =]
theorem isUniformlyBoundedGroup_iff {G : Type*} [Group G] :
    IsUniformlyBoundedGroup G ↔ deltaNFG G < ⊤ := Iff.rfl

/-- If `G` is nontrivial, every generating subset `S` (`IsGenSet S`) is non-trivial. -/
theorem IsGenSet.isNonTrivSubset {G : Type*} [Group G] [Nontrivial G] {S : Set G}
    (hS : IsGenSet S) : IsNonTrivSubset S := by
  rw [isNonTrivSubset_iff_not_subset_singleton_one]
  intro hsub
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  have hmem : g ∈ setPowInf S := by rw [isGenSet_iff.mp hS]; exact Set.mem_univ g
  rcases mem_setPowInf.mp hmem with ⟨n, hgn⟩
  have h1 : g ∈ ({1} : Set G) ^ n := Set.pow_subset_pow_left hsub hgn
  rw [Set.singleton_pow, one_pow, Set.mem_singleton_iff] at h1
  exact hg1 h1

/-- If `G` is nontrivial, `1 ≤ normalRank G` and `1 ≤ diamNFG G`. -/
theorem one_le_normalRank_and_diamNFG {G : Type*} [Group G] [Nontrivial G] :
    1 ≤ normalRank G ∧ 1 ≤ diamNFG G := by
  constructor
  · refine le_iInf fun A ↦ le_iInf fun hAfin ↦ le_iInf fun htop ↦ ?_
    have hne : A.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Subgroup.normalClosure_empty] at htop
      obtain ⟨g, hg1⟩ := exists_ne (1 : G)
      have hgbot : g ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top g
      exact hg1 (Subgroup.mem_bot.mp hgbot)
    exact_mod_cast (Set.ncard_pos hAfin).mpr hne
  · refine le_iInf fun S ↦ le_iInf fun _ ↦ ?_
    refine one_le_nuH ?_
    rw [isNonTrivSubset_iff_diff_nonempty]
    obtain ⟨g, hg1⟩ := exists_ne (1 : G)
    exact ⟨g, Set.mem_univ g, Set.mem_singleton_iff.not.mpr hg1⟩

/-- Equivalence of the characterizations of finite normal generation. -/
theorem isFinitelyNormallyGenerated_tfae (G : Type*) [Group G] :
    List.TFAE [
      IsFinitelyNormallyGenerated G,
      normalRank G < ⊤,
      ∃ A : Set G, A.Finite ∧ Subgroup.normalClosure A = ⊤,
      ∃ A : Set G, A.Finite ∧ setPowInf (symmConjClosure A) = Set.univ] := by
  tfae_have 1 → 4 := by
    rintro ⟨S, hS⟩
    rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hS with ⟨hg, A, hAfin, rfl⟩
    exact ⟨A, hAfin, isGenSet_iff.mp hg⟩
  tfae_have 4 → 3 := by
    rintro ⟨A, hAfin, hpow⟩
    refine ⟨A, hAfin, ?_⟩
    rw [← Subgroup.coe_eq_univ, normalClosure_eq_setPowInf_symmConjClosure]
    exact hpow
  tfae_have 3 → 2 := by
    rintro ⟨A, hAfin, hnc⟩
    rw [normalRank_def]
    exact lt_of_le_of_lt (le_trans (iInf_le _ A) (le_trans (iInf_le _ hAfin) (iInf_le _ hnc)))
      (ENNReal.natCast_lt_top A.ncard)
  tfae_have 2 → 1 := by
    intro hlt
    rw [normalRank_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨A, hlt⟩
    rw [iInf_lt_iff] at hlt; rcases hlt with ⟨hAfin, hlt⟩
    rw [iInf_lt_iff] at hlt; rcases hlt with ⟨hnc, -⟩
    refine ⟨symmConjClosure A, isNFGSet_iff_exists_finite_symmConjClosure.mpr ⟨?_, A, hAfin, rfl⟩⟩
    rw [isGenSet_iff, ← normalClosure_eq_setPowInf_symmConjClosure, hnc, Subgroup.coe_top]
  tfae_finish

/-- If `S, T` satisfy `IsNFGSet`, then `ν_H(S, univ) < ⊤ → ν_H(T, univ) < ⊤`. -/
theorem nuH_univ_lt_top_of_isNFGSet {G : Type*} [Group G] {S T : Set G}
    (hS : IsNFGSet S) (hT : IsNFGSet T) (hSfin : nuH S Set.univ < ⊤) : nuH T Set.univ < ⊤ := by
  by_cases hnt : Nontrivial G
  · have hSnt : IsNonTrivSubset S := hS.1.isNonTrivSubset
    exact lt_of_le_of_lt (nuH_triangle hSnt)
      (ENNReal.mul_lt_top (nuH_lt_top_of_isNFGSet hT hS) hSfin)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have huniv : (Set.univ : Set G) ⊆ {1} :=
      fun x _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x 1)
    rw [nuH_eq_zero_iff.mpr huniv]
    exact ENNReal.zero_lt_top

/-- Equivalence of the characterizations of weak-uniform finite normal generation. -/
theorem isWeakUniformlyFNG_tfae (G : Type*) [Group G] :
    List.TFAE [
      IsWeakUniformlyFNG G,
      IsFinitelyNormallyGenerated G ∧ ∀ S : Set G, IsNFGSet S → nuH S Set.univ < ⊤,
      diamNFG G < ⊤,
      ∃ A : Set G, A.Finite ∧ nuH (symmConjClosure A) Set.univ < ⊤] := by
  tfae_have 1 → 2 := by
    rintro ⟨S, hS, hfin⟩
    exact ⟨⟨S, hS⟩, fun T hT ↦ nuH_univ_lt_top_of_isNFGSet hS hT hfin⟩
  tfae_have 2 → 3 := by
    rintro ⟨⟨S, hS⟩, hall⟩
    exact lt_of_le_of_lt (iInf₂_le S hS) (hall S hS)
  tfae_have 3 → 4 := by
    intro hlt
    rw [diamNFG_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨S, hlt⟩
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨hS, hSlt⟩
    rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hS with ⟨-, A, hAfin, rfl⟩
    exact ⟨A, hAfin, hSlt⟩
  tfae_have 4 → 1 := by
    rintro ⟨A, hAfin, hlt⟩
    rcases nuH_values_nat (symmConjClosure A) Set.univ with htop | ⟨n, hn⟩
    · exact (hlt.ne htop).elim
    · have hsub : (Set.univ : Set G) ⊆ setPowLe (symmConjClosure A) n := nuH_le_natCast_iff.mp hn.le
      have hgen : IsGenSet (symmConjClosure A) := by
        rw [isGenSet_iff]
        refine Set.eq_univ_of_subset (hsub.trans ?_) rfl
        intro x hx; rcases mem_setPowLe.mp hx with ⟨k, -, hxk⟩
        exact mem_setPowInf.mpr ⟨k, hxk⟩
      exact ⟨symmConjClosure A,
        isNFGSet_iff_exists_finite_symmConjClosure.mpr ⟨hgen, A, hAfin, rfl⟩, hlt⟩
  tfae_finish

/-- If `G` is weak-uniformly finitely normally generated, `diamNFG G` is attained by a finite
symmetric subset `B` containing `1` with `setPowLe (symmConjClosure B) m₀ = univ`. -/
theorem exists_attaining_diamNFG {G : Type*} [Group G] (hG : IsWeakUniformlyFNG G) :
    ∃ (m₀ : ℕ) (B : Set G),
      diamNFG G = m₀ ∧ (1 : G) ∈ B ∧ B.Finite ∧ IsSymmSet B ∧
      setPowLe (symmConjClosure B) m₀ = Set.univ := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Set G, IsNFGSet S ∧ nuH S Set.univ = n := by
    rcases hG with ⟨S, hS, hlt⟩
    rcases nuH_values_nat S Set.univ with htop | ⟨n, hn⟩
    · exact (hlt.ne htop).elim
    · exact ⟨n, S, hS, hn⟩
  let m₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨S, hS, hSm₀⟩
  have hdiam : diamNFG G = m₀ := by
    refine le_antisymm (hSm₀ ▸ iInf₂_le S hS) (le_iInf fun T ↦ le_iInf fun hT ↦ ?_)
    rcases nuH_values_nat T Set.univ with htop | ⟨n, hn⟩
    · rw [htop]; exact le_top
    · rw [hn]; exact_mod_cast Nat.find_min' hex ⟨T, hT, hn⟩
  rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hS with ⟨-, A, hAfin, rfl⟩
  let B := insert (1 : G) (symmClosure A)
  have hB1 : (1 : G) ∈ B := Set.mem_insert 1 _
  have hBfin : B.Finite :=
    (hAfin.union (by rw [← Set.image_inv_eq_inv]; exact hAfin.image _)).insert 1
  have hBsymm : IsSymmSet B := by
    rw [isSymmSet_iff, Set.inv_insert, inv_one]
    exact congrArg (insert 1) (isSymmSet_symmClosure A)
  have hCB : symmConjClosure B = insert (1 : G) (symmConjClosure A) := by
    have hsymmId : symmConjClosure (symmClosure A) = symmConjClosure A := by
      rw [symmConjClosure_def, symmConjClosure_def]
      congr 1
      rw [symmClosure_def, isSymmSet_symmClosure A, Set.union_self]
    rw [symmConjClosure_insert_one, hsymmId]
  have hpow : setPowLe (symmConjClosure B) m₀ = Set.univ := by
    rw [hCB, setPowLe_insert_one]
    exact Set.eq_univ_of_subset (nuH_le_natCast_iff.mp hSm₀.le) rfl
  exact ⟨m₀, B, hdiam, hB1, hBfin, hBsymm, hpow⟩

/-- A finitely normally generated uniformly bounded group is weak-uniformly finitely normally
generated. -/
theorem IsUniformlyBoundedGroup.isWeakUniformlyFNG {G : Type*} [Group G]
    (hfg : IsFinitelyNormallyGenerated G) (hub : IsUniformlyBoundedGroup G) :
    IsWeakUniformlyFNG G := by
  rcases hfg with ⟨S, hS⟩
  exact ⟨S, hS, lt_of_le_of_lt (le_iSup₂ (f := fun S (_ : IsNFGSet S) ↦ nuH S Set.univ) S hS) hub⟩

end NormalGenerationInvariants

section TheoremNFG

/-- The space `S''_{nfg}(G)*` of non-trivial `nfg` subsets containing `1`. -/
def nfgWithOneNonTriv (G : Type*) [Group G] : Set (Set G) :=
  {S : Set G | (1 : G) ∈ S ∧ IsNFGSet S ∧ IsNonTrivSubset S}

theorem nfgWithOneNonTriv_def (G : Type*) [Group G] :
    nfgWithOneNonTriv G = {S : Set G | (1 : G) ∈ S ∧ IsNFGSet S ∧ IsNonTrivSubset S} := rfl

@[simp, grind =]
theorem mem_nfgWithOneNonTriv {G : Type*} [Group G] {S : Set G} :
    S ∈ nfgWithOneNonTriv G ↔ (1 : G) ∈ S ∧ IsNFGSet S ∧ IsNonTrivSubset S := Iff.rfl

/-- The subspace `S''_{nfg, Q_m}(G)* = { T ∈ S''_{nfg}(G)* | ker f ⊆ T^{\le m} }`. -/
def nfgWithOneQm {G H : Type*} [Group G] [Group H] (f : G →* H) (m : ℕ) : Set (Set G) :=
  {T : Set G | T ∈ nfgWithOneNonTriv G ∧ HasKerBound f m T}

theorem nfgWithOneQm_def {G H : Type*} [Group G] [Group H] (f : G →* H) (m : ℕ) :
    nfgWithOneQm f m = {T : Set G | T ∈ nfgWithOneNonTriv G ∧ HasKerBound f m T} := rfl

@[simp, grind =]
theorem mem_nfgWithOneQm {G H : Type*} [Group G] [Group H] {f : G →* H} {m : ℕ} {T : Set G} :
    T ∈ nfgWithOneQm f m ↔ T ∈ nfgWithOneNonTriv G ∧ HasKerBound f m T := Iff.rfl

private lemma nuH_preimage_eq_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {S S' : Set H} (hS1 : (1 : H) ∈ S)
    (hS'nt : IsNonTrivSubset S') : nuH (f ⁻¹' S) (f ⁻¹' S') = nuH S S' :=
  nuH_comapSet_eq_of_one_mem_or_notMem hf hS'nt (Or.inl hS1)

/-- Key multiplicative comparison on `S''_{Q_n}(G)* \ S(ker f)`: if `1 ∈ T`, `1 ∈ T'`,
`¬ T ⊆ ker f`, `¬ T' ⊆ ker f`, and `ker f ⊆ T^{\le n}`, then
`ν_H(T, T') ≤ (n + 1) * ν_H(f '' T, f '' T')`. -/
theorem nuH_le_mul_image_of_hasKerBound {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {T T' : Set G} {n : ℕ}
    (hT1 : (1 : G) ∈ T) (hTnotker : ¬ T ⊆ (f.ker : Set G))
    (hT'notker : ¬ T' ⊆ (f.ker : Set G)) (hker : HasKerBound f n T) :
    nuH T T' ≤ ((n + 1 : ℕ) : ℝ≥0∞) * nuH (f '' T) (f '' T') := by
  let S := f '' T
  let S' := f '' T'
  have hS1 : (1 : H) ∈ S := ⟨1, hT1, map_one f⟩
  have hSnt : IsNonTrivSubset S := by
    rw [isNonTrivSubset_iff_not_subset_singleton_one]
    intro hsub
    apply hTnotker
    intro x hx
    exact MonoidHom.mem_ker.mpr (Set.mem_singleton_iff.mp (hsub ⟨x, hx, rfl⟩))
  have hS'nt : IsNonTrivSubset S' := by
    rw [isNonTrivSubset_iff_not_subset_singleton_one]
    intro hsub
    apply hT'notker
    intro x hx
    exact MonoidHom.mem_ker.mpr (Set.mem_singleton_iff.mp (hsub ⟨x, hx, rfl⟩))
  have hfSnt : IsNonTrivSubset (f ⁻¹' S) := by
    rw [isNonTrivSubset_iff_not_subset_singleton_one]
    intro hsub
    exact isNonTrivSubset_iff_not_subset_singleton_one.mp hSnt fun y hy ↦ by
      rcases hf y with ⟨x, rfl⟩
      rw [Set.mem_singleton_iff.mp (hsub hy), map_one]
      exact Set.mem_singleton 1
  have hfS'nt : IsNonTrivSubset (f ⁻¹' S') := by
    rw [isNonTrivSubset_iff_not_subset_singleton_one]
    intro hsub
    exact isNonTrivSubset_iff_not_subset_singleton_one.mp hS'nt fun y hy ↦ by
      rcases hf y with ⟨x, rfl⟩
      rw [Set.mem_singleton_iff.mp (hsub hy), map_one]
      exact Set.mem_singleton 1
  have hTfS : nuH T (f ⁻¹' S) ≤ (n + 1 : ℕ) := by
    rw [nuH_le_natCast_iff, (preimage_image_eq_mul_ker f T).2]
    have hTsub : T ⊆ setPowLe T 1 := by simpa using pow_subset_setPowLe (S := T) (le_rfl : 1 ≤ 1)
    calc
      T * (f.ker : Set G) ⊆ setPowLe T 1 * setPowLe T n :=
        Set.mul_subset_mul hTsub (hasKerBound_iff.mp hker)
      _ = setPowLe T (n + 1) := by rw [setPowLe_mul, add_comm]
  have hfS'T' : nuH (f ⁻¹' S') T' ≤ (1 : ℕ) := by
    rw [nuH_le_natCast_iff]
    exact (Set.subset_preimage_image f T').trans
      (by simpa using pow_subset_setPowLe (S := f ⁻¹' S') (le_rfl : 1 ≤ 1))
  calc
    nuH T T' ≤ nuH T (f ⁻¹' S) * nuH (f ⁻¹' S) T' := nuH_triangle hfSnt
    _ ≤ nuH T (f ⁻¹' S) * (nuH (f ⁻¹' S) (f ⁻¹' S') * nuH (f ⁻¹' S') T') := by
      gcongr; exact nuH_triangle hfS'nt
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (nuH S S' * (1 : ℕ)) := by
      rw [nuH_preimage_eq_of_surjective hf hS1 hS'nt]
      gcongr
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * nuH S S' := by simp

/-- The pushforward map `f_* : S''_{nfg}(G)* → S''_{nfg}(H)*` induced by a surjective group
homomorphism `f : G →* H` into a nontrivial group `H`. -/
def nfgPushforward {G H : Type*} [Group G] [Group H] [Nontrivial H]
    {f : G →* H} (hf : Function.Surjective f)
    (T : nfgWithOneNonTriv G) : nfgWithOneNonTriv H :=
  ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, image_isNFGSet_of_surjective hf T.2.2.1,
    (image_isNFGSet_of_surjective hf T.2.2.1).1.isNonTrivSubset⟩

@[simp, grind =]
theorem nfgPushforward_coe {G H : Type*} [Group G] [Group H] [Nontrivial H]
    {f : G →* H} (hf : Function.Surjective f) (T : nfgWithOneNonTriv G) :
    (nfgPushforward hf T : Set H) = f '' T.1 := rfl

private lemma lift_kernel_symmConjClosure {G H : Type*} [Group G] [Group H] (f : G →* H)
    (B : Set f.ker) :
    let B' : Set G := Subtype.val '' B
    let U : Set G := symmConjClosure B'
    U ⊆ (f.ker : Set G) ∧
      (∀ n : ℕ, Subtype.val '' setPowLe (symmConjClosure B) n ⊆ setPowLe U n) ∧
      Subtype.val '' setPowInf (symmConjClosure B) ⊆ setPowInf U := by
  intro B' U
  have hUker : U ⊆ (f.ker : Set G) := by
    intro y hy
    rcases mem_symmConjClosure.mp hy with ⟨x, ⟨b, _, rfl⟩ | ⟨b, _, hbx⟩, a, rfl⟩
    · have ha := (f.normal_ker).conj_mem b.1 b.2 a⁻¹
      simpa [inv_inv] using ha
    · have hxker : x ∈ f.ker := by
        have hinv : x⁻¹ ∈ f.ker := hbx ▸ b.2
        simpa using f.ker.inv_mem hinv
      have ha := (f.normal_ker).conj_mem x hxker a⁻¹
      simpa [inv_inv] using ha
  have hCB : Subtype.val '' symmConjClosure B ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_symmConjClosure.mp hy with ⟨b, hb | hb, k, rfl⟩
    · exact mem_symmConjClosure.mpr ⟨b.1, Or.inl ⟨b, hb, rfl⟩, k.1, rfl⟩
    · exact mem_symmConjClosure.mpr ⟨b.1, Or.inr ⟨b⁻¹, hb, rfl⟩, k.1, rfl⟩
  have hpow : ∀ k : ℕ, Subtype.val '' ((symmConjClosure B) ^ k) ⊆ U ^ k := by
    intro k
    have himg := Set.image_pow f.ker.subtype (symmConjClosure B) k
    change Subtype.val '' ((symmConjClosure B) ^ k) = (Subtype.val '' symmConjClosure B) ^ k at himg
    rw [himg]
    exact Set.pow_subset_pow_left hCB
  refine ⟨hUker, fun n ↦ ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases mem_setPowLe.mp hy with ⟨k, hkn, hyk⟩
    exact mem_setPowLe.mpr ⟨k, hkn, hpow k ⟨y, hyk, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases mem_setPowInf.mp hy with ⟨k, hyk⟩
    exact mem_setPowInf.mpr ⟨k, hpow k ⟨y, hyk, rfl⟩⟩

private lemma eta_mem_nfgWithOneNonTriv {G H : Type*} [Group G] [Group H] [Nontrivial G]
    {f : G →* H} (hf : Function.Surjective f) {θ : Set H → Set G}
    (hθ : ∀ S, IsSubsetLift f S (θ S))
    {B : Set f.ker} (hB1 : (1 : f.ker) ∈ B) (hBfin : B.Finite)
    (hBgen : setPowInf (symmConjClosure B) = Set.univ)
    {S : Set H} (hS1 : (1 : H) ∈ S) (hSnfg : IsNFGSet S) :
    ∃ A : Set H, (1 : H) ∈ A ∧ A.Finite ∧ S = symmConjClosure A ∧
      let U : Set G := symmConjClosure (Subtype.val '' B)
      let T : Set G := symmConjClosure (θ A) ∪ U
      T ∈ nfgWithOneNonTriv G ∧ f '' T = S := by
  rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hSnfg with ⟨hSgen, A₀, hA₀fin, hSA₀⟩
  let A := insert (1 : H) A₀
  have hA1 : (1 : H) ∈ A := Set.mem_insert 1 A₀
  have hAfin : A.Finite := hA₀fin.insert 1
  have hSA : S = symmConjClosure A := by
    rw [symmConjClosure_insert_one, ← hSA₀, Set.insert_eq_of_mem hS1]
  refine ⟨A, hA1, hAfin, hSA, ?_⟩
  intro U T
  have hkerLift := lift_kernel_symmConjClosure f B
  have hUker : U ⊆ (f.ker : Set G) := hkerLift.1
  have hKsubU : (f.ker : Set G) ⊆ setPowInf U := by
    intro k hk
    have hkB : (⟨k, hk⟩ : f.ker) ∈ setPowInf (symmConjClosure B) := by rw [hBgen]; trivial
    exact hkerLift.2.2 ⟨⟨k, hk⟩, hkB, rfl⟩
  have h1U : (1 : G) ∈ U := mem_symmConjClosure.mpr ⟨1, Or.inl ⟨1, hB1, rfl⟩, 1, by simp⟩
  have h1T : (1 : G) ∈ T := Or.inr h1U
  have hfCA : f '' symmConjClosure (θ A) = S := by
    rw [image_symmConjClosure_of_surjective hf, (hθ A).1, hSA]
  have hfT : f '' T = S := by
    rw [Set.image_union, hfCA]
    have hfU : f '' U = {1} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨1, h1U, map_one f⟩)
      rintro _ ⟨u, hu, rfl⟩
      exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp (hUker hu))
    rw [hfU, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hS1)]
  have hTgen : IsGenSet T := by
    rw [isGenSet_iff]
    refine Set.eq_univ_of_subset ?_ rfl
    intro x _
    have hfx : f x ∈ f '' setPowInf (symmConjClosure (θ A)) := by
      rw [image_setPowInf, hfCA, isGenSet_iff.mp hSgen]; trivial
    rcases hfx with ⟨y, hy, hfy⟩
    have hyx : y⁻¹ * x ∈ (f.ker : Set G) := by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hfy, inv_mul_cancel]
    have hyT : y ∈ setPowInf T := by
      rcases mem_setPowInf.mp hy with ⟨k, hyk⟩
      exact mem_setPowInf.mpr ⟨k, Set.pow_subset_pow_left Set.subset_union_left hyk⟩
    have hkT : y⁻¹ * x ∈ setPowInf T := by
      rcases mem_setPowInf.mp (hKsubU hyx) with ⟨l, hkl⟩
      exact mem_setPowInf.mpr ⟨l, Set.pow_subset_pow_left Set.subset_union_right hkl⟩
    have hprod : y * (y⁻¹ * x) ∈ setPowInf T * setPowInf T := ⟨y, hyT, y⁻¹ * x, hkT, rfl⟩
    rwa [mul_inv_cancel_left, setPowInf_mul_self] at hprod
  have hTnfg : IsNFGSet T := by
    rw [isNFGSet_iff_exists_finite_symmConjClosure]
    refine ⟨hTgen, θ A ∪ Subtype.val '' B, ((hθ A).finite hAfin).union (hBfin.image _), ?_⟩
    exact (symmConjClosure_union (θ A) (Subtype.val '' B)).symm
  exact ⟨⟨h1T, hTnfg, hTgen.isNonTrivSubset⟩, hfT⟩

/-- Part [I] of the `nfg` epimorphism theorem: if `f : G →* H` is a surjective homomorphism between
nontrivial groups whose kernel `f.ker` is finitely normally generated, then
`nfgPushforward hf : (S''_{nfg}(G)*, ρ̂) → (S''_{nfg}(H)*, ρ̂)` is a 1-Lipschitz surjection with a
right-inverse section `η`. -/
theorem nfgSection_surjective_oneLipschitz {G H : Type*} [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] {f : G →* H} (hf : Function.Surjective f)
    (hK : IsFinitelyNormallyGenerated f.ker) :
    Metric.IsAsymOneLipschitz
      (fun T T' : nfgWithOneNonTriv G ↦ symRho T.1 T'.1)
      (fun S S' : nfgWithOneNonTriv H ↦ symRho S.1 S'.1)
      (nfgPushforward hf) ∧
      Function.Surjective (nfgPushforward hf) ∧
      ∃ η : nfgWithOneNonTriv H → nfgWithOneNonTriv G,
        Function.RightInverse η (nfgPushforward hf) := by
  have h1Lip : Metric.IsAsymOneLipschitz
      (fun T T' : nfgWithOneNonTriv G ↦ symRho T.1 T'.1)
      (fun S S' : nfgWithOneNonTriv H ↦ symRho S.1 S'.1)
      (nfgPushforward hf) := fun T T' ↦ symRho_mapSet_le f T.1 T'.1
  rcases exists_subsetLift_map_withOne hf with ⟨θ, hθ, -⟩
  rcases hK with ⟨SK, hSK⟩
  rcases isNFGSet_iff_exists_finite_symmConjClosure.mp hSK with ⟨hSKgen, B₀, hB₀fin, rfl⟩
  let B : Set f.ker := insert 1 B₀
  have hB1 : (1 : f.ker) ∈ B := Set.mem_insert 1 B₀
  have hBfin : B.Finite := hB₀fin.insert 1
  have hBgen : setPowInf (symmConjClosure B) = Set.univ := by
    rw [symmConjClosure_insert_one]
    ext k; simp only [Set.mem_univ, iff_true]
    have hk : k ∈ setPowInf (symmConjClosure B₀) := by rw [isGenSet_iff.mp hSKgen]; trivial
    rcases mem_setPowInf.mp hk with ⟨n, hkn⟩
    exact mem_setPowInf.mpr ⟨n, Set.pow_subset_pow_left (Set.subset_insert 1 _) hkn⟩
  have hex : ∀ S : nfgWithOneNonTriv H,
      ∃ T : nfgWithOneNonTriv G, nfgPushforward hf T = S := fun S ↦ by
    rcases eta_mem_nfgWithOneNonTriv hf hθ hB1 hBfin hBgen S.2.1 S.2.2.1 with
      ⟨A, -, -, -, hTmem, hfT⟩
    exact ⟨⟨_, hTmem⟩, Subtype.ext hfT⟩
  classical
  let η : nfgWithOneNonTriv H → nfgWithOneNonTriv G := fun S ↦ (hex S).choose
  have hη : Function.RightInverse η (nfgPushforward hf) := fun S ↦ (hex S).choose_spec
  exact ⟨h1Lip, hη.surjective, η, hη⟩

/-- Restriction of `nfgPushforward` to `S''_{nfg, Q_m}(G)*`. -/
def nfgPushforwardQm {G H : Type*} [Group G] [Group H] [Nontrivial H]
    {f : G →* H} (hf : Function.Surjective f) (m : ℕ)
    (T : nfgWithOneQm f m) : nfgWithOneNonTriv H :=
  nfgPushforward hf ⟨T.1, T.2.1⟩

@[simp, grind =]
theorem nfgPushforwardQm_coe {G H : Type*} [Group G] [Group H] [Nontrivial H]
    {f : G →* H} (hf : Function.Surjective f) (m : ℕ) (T : nfgWithOneQm f m) :
    (nfgPushforwardQm hf m T : Set H) = f '' T.1 := rfl

/-- If `f : G →* H` is a surjective homomorphism
between nontrivial groups whose kernel `f.ker` is weak-uniformly finitely normally generated, then
there exist `m₀ : ℕ` with `diamNFG f.ker = m₀` and a section
`η : S''_{nfg}(H)* → S''_{nfg, Q_{m₀}}(G)*` of `f_*` such that for every `m ≥ m₀`:
(1) `η` is a right inverse of `nfgPushforwardQm hf m`,
(2) `symRho (η S) (η S') ≤ symRho S S' + asymLog (m₀ + 1)`,
(3) `symRho T (η (f_* T)) ≤ asymLog (m + 1)` for all `T ∈ S''_{nfg, Q_m}(G)*`, and
(4) `nfgPushforwardQm hf m` is an additive quasi-isometry with respect to `symRho`. -/
theorem nfgQuasiIsometry_of_isWeakUniformlyFNG {G H : Type*} [Group G] [Group H]
    [Nontrivial G] [Nontrivial H] {f : G →* H} (hf : Function.Surjective f)
    (hK : IsWeakUniformlyFNG f.ker) :
    ∃ (m₀ : ℕ) (η : nfgWithOneNonTriv H → nfgWithOneQm f m₀),
      diamNFG f.ker = m₀ ∧
      (∀ S : nfgWithOneNonTriv H, f '' (η S).1 = S.1) ∧
      (∀ S S' : nfgWithOneNonTriv H,
        symRho (η S).1 (η S').1 ≤ symRho S.1 S'.1 + Metric.asymLog ((m₀ + 1 : ℕ) : ℝ≥0∞)) ∧
      ∀ {m : ℕ} (hm : m₀ ≤ m),
        let incl : nfgWithOneQm f m₀ → nfgWithOneQm f m :=
          fun T ↦ ⟨T.1, T.2.1, hasKerBound_iff.mpr
            ((hasKerBound_iff.mp T.2.2).trans (setPowLe_mono_right T.1 hm))⟩
        let ηm : nfgWithOneNonTriv H → nfgWithOneQm f m := incl ∘ η
        Function.RightInverse ηm (nfgPushforwardQm hf m) ∧
        (∀ T : nfgWithOneQm f m,
          symRho T.1 (ηm (nfgPushforwardQm hf m T)).1 ≤
            Metric.asymLog ((m + 1 : ℕ) : ℝ≥0∞)) ∧
        Metric.IsAsymQuasiIsometry
          (fun T T' : nfgWithOneQm f m ↦ symRho T.1 T'.1)
          (fun S S' : nfgWithOneNonTriv H ↦ symRho S.1 S'.1)
          (nfgPushforwardQm hf m) := by
  rcases exists_attaining_diamNFG hK with ⟨m₀, B, hdiam, hB1, hBfin, -, hBpow⟩
  rcases exists_subsetLift_map_withOne hf with ⟨θ, hθ, -⟩
  have hBgen : setPowInf (symmConjClosure B) = Set.univ := by
    refine Set.eq_univ_of_subset ?_ rfl
    rw [← hBpow]
    intro x hx; rcases mem_setPowLe.mp hx with ⟨k, -, hxk⟩
    exact mem_setPowInf.mpr ⟨k, hxk⟩
  have hkerLift := lift_kernel_symmConjClosure f B
  let U : Set G := symmConjClosure (Subtype.val '' B)
  have hKpow : (f.ker : Set G) ⊆ setPowLe U m₀ := by
    intro k hk
    have hkB : (⟨k, hk⟩ : f.ker) ∈ setPowLe (symmConjClosure B) m₀ := by rw [hBpow]; trivial
    exact hkerLift.2.1 m₀ ⟨⟨k, hk⟩, hkB, rfl⟩
  have hex : ∀ S : nfgWithOneNonTriv H,
      ∃ T : nfgWithOneQm f m₀, f '' T.1 = S.1 := fun S ↦ by
    rcases eta_mem_nfgWithOneNonTriv hf hθ hB1 hBfin hBgen S.2.1 S.2.2.1 with
      ⟨A, -, -, -, hTmem, hfT⟩
    have hQm₀ : HasKerBound f m₀ (symmConjClosure (θ A) ∪ U) :=
      hasKerBound_iff.mpr (hKpow.trans (setPowLe_mono_left Set.subset_union_right m₀))
    exact ⟨⟨_, hTmem, hQm₀⟩, hfT⟩
  classical
  let η : nfgWithOneNonTriv H → nfgWithOneQm f m₀ := fun S ↦ (hex S).choose
  have hη : ∀ S : nfgWithOneNonTriv H, f '' (η S).1 = S.1 := fun S ↦ (hex S).choose_spec
  have hnotker : ∀ {T : Set G}, IsGenSet T → ¬ T ⊆ (f.ker : Set G) := by
    intro T hTgen hsub
    obtain ⟨y, hy1⟩ := exists_ne (1 : H)
    rcases hf y with ⟨x, rfl⟩
    have hxinf : x ∈ setPowInf T := by rw [isGenSet_iff.mp hTgen]; trivial
    rcases mem_setPowInf.mp hxinf with ⟨k, hxk⟩
    have hxker : x ∈ (f.ker : Set G) ^ k := Set.pow_subset_pow_left hsub hxk
    have hfx1 : f x = 1 := by
      have himg := Set.image_pow f (f.ker : Set G) k
      have hmem : f x ∈ (f '' (f.ker : Set G)) ^ k := himg ▸ ⟨x, hxker, rfl⟩
      have hfker : f '' (f.ker : Set G) ⊆ {1} := by
        rintro _ ⟨z, hz, rfl⟩; exact Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp hz)
      have h1 : f x ∈ ({1} : Set H) ^ k := Set.pow_subset_pow_left hfker hmem
      simpa [Set.singleton_pow] using h1
    exact hy1 hfx1
  have hηbound : ∀ S S' : nfgWithOneNonTriv H,
      symRho (η S).1 (η S').1 ≤ symRho S.1 S'.1 + Metric.asymLog ((m₀ + 1 : ℕ) : ℝ≥0∞) := by
    intro S S'
    have h1 : nuH (η S).1 (η S').1 ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞) * nuH S.1 S'.1 := by
      have hle := nuH_le_mul_image_of_hasKerBound hf (η S).2.1.1
        (hnotker (η S).2.1.2.1.1) (hnotker (η S').2.1.2.1.1) (η S).2.2
      rwa [hη S, hη S'] at hle
    have h2 : nuH (η S').1 (η S).1 ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞) * nuH S'.1 S.1 := by
      have hle := nuH_le_mul_image_of_hasKerBound hf (η S').2.1.1
        (hnotker (η S').2.1.2.1.1) (hnotker (η S).2.1.2.1.1) (η S').2.2
      rwa [hη S', hη S] at hle
    have hsym : symNuH (η S).1 (η S').1 ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞) * symNuH S.1 S'.1 := by
      rw [symNuH_def, symNuH_def, Metric.symmetrize_apply, Metric.symmetrize_apply]
      exact max_le
        (h1.trans (by gcongr; exact le_max_left _ _))
        (h2.trans (by gcongr; exact le_max_right _ _))
    have hm1 : (1 : ℝ≥0∞) ≤ ((m₀ + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos m₀
    have hnu1 : 1 ≤ symNuH S.1 S'.1 :=
      (one_le_nuH S'.2.2.2).trans (Metric.le_symmetrize_left nuH S.1 S'.1)
    rw [symRho_eq_asymLog_symNuH, symRho_eq_asymLog_symNuH, add_comm,
      ← Metric.asymLog_mul hm1 hnu1]
    exact Metric.asymLog_mono hsym
  refine ⟨m₀, η, hdiam, hη, hηbound, fun {m} hm ↦ ?_⟩
  let incl : nfgWithOneQm f m₀ → nfgWithOneQm f m :=
    fun T ↦ ⟨T.1, T.2.1, hasKerBound_iff.mpr
      ((hasKerBound_iff.mp T.2.2).trans (setPowLe_mono_right T.1 hm))⟩
  let ηm : nfgWithOneNonTriv H → nfgWithOneQm f m := incl ∘ η
  have hRightInv : Function.RightInverse ηm (nfgPushforwardQm hf m) := fun S ↦
    Subtype.ext (hη S)
  have hCloseLeft : ∀ T : nfgWithOneQm f m,
      symRho T.1 (ηm (nfgPushforwardQm hf m T)).1 ≤ Metric.asymLog ((m + 1 : ℕ) : ℝ≥0∞) := by
    intro T
    let S := nfgPushforwardQm hf m T
    have hfηS : f '' (ηm S).1 = f '' T.1 := hη S
    have h1 : nuH T.1 (ηm S).1 ≤ ((m + 1 : ℕ) : ℝ≥0∞) * nuH (f '' T.1) (f '' T.1) := by
      have hle := nuH_le_mul_image_of_hasKerBound hf T.2.1.1
        (hnotker T.2.1.2.1.1) (hnotker (ηm S).2.1.2.1.1) T.2.2
      rwa [hfηS] at hle
    have h2 : nuH (ηm S).1 T.1 ≤ ((m + 1 : ℕ) : ℝ≥0∞) * nuH (f '' T.1) (f '' T.1) := by
      have hle := nuH_le_mul_image_of_hasKerBound hf (ηm S).2.1.1
        (hnotker (ηm S).2.1.2.1.1) (hnotker T.2.1.2.1.1) (ηm S).2.2
      rwa [hfηS] at hle
    have hself : nuH (f '' T.1) (f '' T.1) = 1 := nuH_self_of_isNonTrivSubset S.2.2.2
    rw [hself, mul_one] at h1 h2
    rw [symRho_eq_asymLog_symNuH]
    exact Metric.asymLog_mono (max_le h1 h2)
  refine ⟨hRightInv, hCloseLeft, ?_⟩
  have h1Lip : Metric.IsAsymOneLipschitz
      (fun T T' : nfgWithOneQm f m ↦ symRho T.1 T'.1)
      (fun S S' : nfgWithOneNonTriv H ↦ symRho S.1 S'.1)
      (nfgPushforwardQm hf m) := fun T T' ↦ symRho_mapSet_le f T.1 T'.1
  let Cm₀ : ℝ≥0 := (Real.log (m₀ + 1 : ℕ)).toNNReal
  have hCm₀ : (Cm₀ : ℝ≥0∞) = Metric.asymLog ((m₀ + 1 : ℕ) : ℝ≥0∞) := by
    have hge1 : (1 : ℝ≥0) ≤ (m₀ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m₀
    simpa [Cm₀] using (Metric.asymLog_coe_of_one_le hge1).symm
  let rm : ℝ≥0 := (Real.log (m + 1 : ℕ)).toNNReal
  have hrm : (rm : ℝ≥0∞) = Metric.asymLog ((m + 1 : ℕ) : ℝ≥0∞) := by
    have hge1 : (1 : ℝ≥0) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    simpa [rm] using (Metric.asymLog_coe_of_one_le hge1).symm
  have hηQI : Metric.IsAsymQuasiIsometricMap
      (fun S S' : nfgWithOneNonTriv H ↦ symRho S.1 S'.1)
      (fun T T' : nfgWithOneQm f m ↦ symRho T.1 T'.1) ηm :=
    ⟨1, Cm₀, le_rfl, fun S S' ↦ by
      have hb := hηbound S S'
      simpa [ηm, incl, one_mul, hCm₀] using hb⟩
  refine ⟨h1Lip.isAsymQuasiIsometricMap, ηm, rm, hηQI, fun T ↦ ?_, fun S ↦ ?_⟩
  · simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq]
    have hsymm : symRho (ηm (nfgPushforwardQm hf m T)).1 T.1 =
        symRho T.1 (ηm (nfgPushforwardQm hf m T)).1 :=
      Metric.symmetrize_comm rho _ _
    rw [hsymm, max_self, hrm]
    exact hCloseLeft T
  · simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq, hRightInv S, max_self]
    have hself : symRho S.1 S.1 = 0 := by
      rw [symRho_eq_asymLog_symNuH, symNuH_def, Metric.symmetrize_apply,
        nuH_self_of_isNonTrivSubset S.2.2.2, max_self, Metric.asymLog_one]
    rw [hself]
    exact zero_le

/-- Every finite group is weak-uniformly finitely normally generated. -/
theorem isWeakUniformlyFNG_of_finite (K : Type*) [Group K] [Finite K] :
    IsWeakUniformlyFNG K := by
  have huniv_fin : (Set.univ : Set K).Finite := Set.finite_univ
  have hsymm_univ : symmConjClosure (Set.univ : Set K) = Set.univ := by
    refine Set.eq_univ_of_subset ?_ rfl
    intro x _
    exact mem_symmConjClosure.mpr ⟨x, Or.inl trivial, 1, by simp⟩
  have hnu : nuH (symmConjClosure (Set.univ : Set K)) Set.univ ≤ (1 : ℕ) := by
    rw [hsymm_univ, nuH_le_natCast_iff]
    exact fun x _ ↦ mem_setPowLe.mpr ⟨1, le_rfl, by simp⟩
  have h4 : ∃ A : Set K, A.Finite ∧ nuH (symmConjClosure A) Set.univ < ⊤ :=
    ⟨Set.univ, huniv_fin, lt_of_le_of_lt hnu (ENNReal.natCast_lt_top 1)⟩
  exact ((isWeakUniformlyFNG_tfae K).out 4 1).mp h4

/-- Concrete non-abelian instantiation of the `nfg` quasi-isometry theorem on the symmetric group
sign epimorphism `Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ` (whose kernel is the alternating
group `A_3 ≅ C_3` inside the non-direct-product semidirect extension `S_3`). -/
theorem nfgQuasiIsometry_permFin3_sign :
    let _ : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
    ∃ (hf : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ))
      (m₀ : ℕ) (η : nfgWithOneNonTriv ℤˣ → nfgWithOneQm (Equiv.Perm.sign (α := Fin 3)) m₀),
      diamNFG (Equiv.Perm.sign (α := Fin 3)).ker = m₀ ∧
      1 ≤ m₀ ∧
      (∀ S : nfgWithOneNonTriv ℤˣ, Equiv.Perm.sign '' (η S).1 = S.1) ∧
      Metric.IsAsymQuasiIsometry
        (fun T T' : nfgWithOneQm (Equiv.Perm.sign (α := Fin 3)) m₀ ↦ symRho T.1 T'.1)
        (fun S S' : nfgWithOneNonTriv ℤˣ ↦ symRho S.1 S'.1)
        (nfgPushforwardQm hf m₀) := by
  let _ : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hf : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have hK : IsWeakUniformlyFNG (Equiv.Perm.sign (α := Fin 3)).ker :=
    isWeakUniformlyFNG_of_finite _
  have hKnt : Nontrivial (Equiv.Perm.sign (α := Fin 3)).ker := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσker : σ ∈ (Equiv.Perm.sign (α := Fin 3)).ker := by
      rw [MonoidHom.mem_ker, map_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      decide
    have hσne1 : (⟨σ, hσker⟩ : (Equiv.Perm.sign (α := Fin 3)).ker) ≠ 1 := by
      intro h1
      have h0 : σ 0 = 0 := congrFun (congrArg DFunLike.coe (congrArg Subtype.val h1)) 0
      revert h0
      decide
    exact ⟨⟨σ, hσker⟩, 1, hσne1⟩
  rcases nfgQuasiIsometry_of_isWeakUniformlyFNG hf hK with ⟨m₀, η, hdiam, hη, -, hQm⟩
  have hm₀1 : 1 ≤ m₀ := by
    have h1 := (one_le_normalRank_and_diamNFG (G := (Equiv.Perm.sign (α := Fin 3)).ker)).2
    rw [hdiam] at h1
    exact_mod_cast h1
  exact ⟨hf, m₀, η, hdiam, hm₀1, hη, (hQm le_rfl).2.2⟩

end TheoremNFG

end Group

end Papers.arxiv_2504_04184
