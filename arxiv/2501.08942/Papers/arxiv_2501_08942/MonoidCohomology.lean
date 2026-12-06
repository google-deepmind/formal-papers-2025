module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Bazlov, Runyang Chen, "Quantum Segre
   maps via cocycle twists", arXiv:2501.08942 (v1), https://arxiv.org/abs/2501.08942v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Second Cohomology of Multiplicative Monoids and Yamazaki Factorization

This module develops under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
second cohomology theory of multiplicative monoids with coefficients in a trivial-action
multiplicative abelian group, together with cocycle pullbacks, direct-product restrictions, the
Yamazaki factorization isomorphism on cocycles and cohomology, factorizable cocycles, and abelian
cocycles on commutative monoids.

## Main declarations

* `Papers.arxiv_2501_08942.MonoidTwoCocycle`: Normalized 2-cocycles `Z²(S, Γ)` on a
  multiplicative monoid `S` with values in a commutative group `Γ`, forming a `CommGroup` under
  pointwise multiplication, with contravariant functoriality `MonoidTwoCocycle.comap`,
  `MonoidTwoCocycle.comapHom`, and `MonoidTwoCocycle.comapMulEquiv`.
* `Papers.arxiv_2501_08942.coboundary`, `Papers.arxiv_2501_08942.coboundarySubgroup`,
  `Papers.arxiv_2501_08942.MonoidSecondCohomology`, `Papers.arxiv_2501_08942.IsCohomologous`:
  Coboundaries `B²(S, Γ)`, the second cohomology group `H²(S, Γ) = Z²(S, Γ) / B²(S, Γ)`, the
  cohomology relation, and functorial pullback `secondCohomologyComap` / `secondCohomologyCongr`.
* `Papers.arxiv_2501_08942.restrictLeft`, `Papers.arxiv_2501_08942.restrictRight`,
  `Papers.arxiv_2501_08942.restrictProd`, `Papers.arxiv_2501_08942.cocycleProd`,
  `Papers.arxiv_2501_08942.restrictCohomology`, `Papers.arxiv_2501_08942.IsFactorizable`:
  Restriction of cocycles and cohomology classes on `S × T` to the factors `S` and `T`, direct
  products of cocycles, and factorizable cocycles.
* `Papers.arxiv_2501_08942.BimultPairing`, `Papers.arxiv_2501_08942.yamazakiPairing`,
  `Papers.arxiv_2501_08942.pairingLeftCocycle`, `Papers.arxiv_2501_08942.pairingRightCocycle`,
  `Papers.arxiv_2501_08942.yamazakiMap`, `Papers.arxiv_2501_08942.yamazakiCohomologyEquiv`,
  `Papers.arxiv_2501_08942.isFactorizable_iff_yamazakiPairing_eq_one`: Bimultiplicative pairings
  `P(S, T, Γ)`, the surjective Yamazaki homomorphism `Y` on cocycles, the Yamazaki group
  isomorphism `H²(S × T, Γ) ≃* H²(S, Γ) × H²(T, Γ) × P(S, T, Γ)`, explicit coboundary
  decompositions, and the vanishing criterion for factorizability.
* `Papers.arxiv_2501_08942.AntisymPairing`, `Papers.arxiv_2501_08942.antisymMap`,
  `Papers.arxiv_2501_08942.antisymCohomologyHom`, `Papers.arxiv_2501_08942.IsAbelianCocycle`,
  `Papers.arxiv_2501_08942.abelianCohomologySubgroup`,
  `Papers.arxiv_2501_08942.ker_antisymCohomologyHom`,
  `Papers.arxiv_2501_08942.abelianCohomologyProdEquiv`: Antisymmetric bimultiplicative pairings
  `P_{a.s.}(S, Γ)`, the antisymmetrization exact sequence on commutative monoids, the subgroup
  `H²_{abel}(S, Γ)` of abelian cohomology classes, and its direct-product isomorphism.

## Source correspondence (`arXiv:2501.08942v1`)

* Section 2.1–2.3 (`Segre_maps_via_twists.tex:235–449`) — setup and definitions of `Z²(S, Γ)`,
  `B²(S, Γ)`, and `H²(S, Γ)`.
* Definition 2.1 & Eq. (2.1) (`Segre_maps_via_twists.tex:247–268`) — normalized 2-cocycle condition
  `MonoidTwoCocycle`.
* Section 3.2 Definition 3.4 (`μ^f`, `Segre_maps_via_twists.tex:604–609`) — pullback
  `MonoidTwoCocycle.comap` and `secondCohomologyComap`.
* Eq. (2.2) (`Segre_maps_via_twists.tex:274`) — product restriction `restrictProd` and
  `restrictProd_surjective`.
* Eq. (2.3) (`Segre_maps_via_twists.tex:281`) — cohomology restriction `restrictCohomology` and
  `restrictCohomology_surjective`.
* Eq. (2.4) (`Segre_maps_via_twists.tex:303`) — bimultiplicative pairings `BimultPairing`.
* Proposition 2.3 & Eq. (2.6) (`Segre_maps_via_twists.tex:309–340`) — `yamazakiPairing`,
  `pairingLeftCocycle`, `yamazakiMap`, and `yamazakiMap_surjective`.
* Theorem 2.4 & Eq. (2.7) (`Segre_maps_via_twists.tex:348–355`) — `yamazakiCohomologyEquiv`,
  `eq_coboundary_mul_pairingLeftCocycle`, and `eq_coboundary_mul_pairingRightCocycle`.
* Corollary 2.5 (`Segre_maps_via_twists.tex:384–386`) —
  `isFactorizable_iff_yamazakiPairing_eq_one` and
  `isCohomologous_restrictLeft_prod_restrictRight_of_yamazakiPairing_eq_one`.
* Eq. (2.8) (`Segre_maps_via_twists.tex:416`) — antisymmetric bimultiplicative pairings
  `AntisymPairing` and `antisymMap`.
* Eq. (2.9) (`Segre_maps_via_twists.tex:429`) — exactness `ker_antisymCohomologyHom` at
  `MonoidSecondCohomology S Γ`.
* Lemma 2.7 & Eq. (2.10) (`Segre_maps_via_twists.tex:434–442`) — `abelianCohomologyProdEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_08942

/-! ### Normalized 2-cocycles on a multiplicative monoid -/

/-- A normalized 2-cocycle on a multiplicative monoid `S` with values in a multiplicative
commutative group `Γ` (with trivial `S`-action). -/
structure MonoidTwoCocycle (S Γ : Type*) [Monoid S] [CommGroup Γ] where
  /-- The underlying two-variable function `S → S → Γ`. -/
  toFun : S → S → Γ
  /-- The multiplicative 2-cocycle identity `μ x (y * z) * μ y z = μ x y * μ (x * y) z`. -/
  cocycle' (x y z : S) : toFun x (y * z) * toFun y z = toFun x y * toFun (x * y) z
  /-- Right normalization `μ x 1 = 1`. -/
  one_right' (x : S) : toFun x 1 = 1
  /-- Left normalization `μ 1 x = 1`. -/
  one_left' (x : S) : toFun 1 x = 1

namespace MonoidTwoCocycle

section Basic

variable {R S T Γ : Type*} [Monoid R] [Monoid S] [Monoid T] [CommGroup Γ]

/-- Coercion of a normalized 2-cocycle to a two-argument function `S → S → Γ`. -/
instance instCoeFun : CoeFun (MonoidTwoCocycle S Γ) (fun _ ↦ S → S → Γ) :=
  ⟨MonoidTwoCocycle.toFun⟩

/-- Two normalized 2-cocycles are equal if and only if they agree pointwise on all pairs. -/
@[ext]
theorem ext {μ ν : MonoidTwoCocycle S Γ} (h : ∀ x y : S, μ x y = ν x y) : μ = ν := by
  cases μ; cases ν; simp only [mk.injEq]; ext x y; exact h x y

/-- The 2-cocycle associative identity `μ x (y * z) * μ y z = μ x y * μ (x * y) z`. -/
theorem cocycle (μ : MonoidTwoCocycle S Γ) (x y z : S) :
    μ x (y * z) * μ y z = μ x y * μ (x * y) z :=
  μ.cocycle' x y z

/-- Right identity normalization `μ x 1 = 1`. -/
@[simp, grind =]
theorem apply_one_right (μ : MonoidTwoCocycle S Γ) (x : S) : μ x 1 = 1 :=
  μ.one_right' x

/-- Left identity normalization `μ 1 x = 1`. -/
@[simp, grind =]
theorem apply_one_left (μ : MonoidTwoCocycle S Γ) (x : S) : μ 1 x = 1 :=
  μ.one_left' x

/-- Normalized 2-cocycles `Z²(S, Γ)` form a commutative group under pointwise multiplication. -/
instance instCommGroup : CommGroup (MonoidTwoCocycle S Γ) where
  one := ⟨fun _ _ ↦ 1, by simp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul μ ν :=
    { toFun := fun x y ↦ μ x y * ν x y
      cocycle' := fun x y z ↦ by
        calc (μ x (y * z) * ν x (y * z)) * (μ y z * ν y z)
            = (μ x (y * z) * μ y z) * (ν x (y * z) * ν y z) := by ac_rfl
          _ = (μ x y * μ (x * y) z) * (ν x y * ν (x * y) z) := by rw [μ.cocycle, ν.cocycle]
          _ = (μ x y * ν x y) * (μ (x * y) z * ν (x * y) z) := by ac_rfl
      one_right' := by simp
      one_left' := by simp }
  inv μ := ⟨fun x y ↦ (μ x y)⁻¹, fun x y z ↦ by rw [← mul_inv, μ.cocycle, mul_inv],
    by simp, by simp⟩
  div μ ν := ⟨fun x y ↦ μ x y / ν x y,
    fun x y z ↦ by rw [div_mul_div_comm, div_mul_div_comm, μ.cocycle, ν.cocycle],
    by simp, by simp⟩
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _
  mul_comm _ _ := by ext; exact mul_comm _ _
  div_eq_mul_inv _ _ := by ext; exact div_eq_mul_inv _ _

@[simp, grind =]
theorem one_apply (x y : S) : (1 : MonoidTwoCocycle S Γ) x y = 1 := rfl

@[simp, grind =]
theorem mul_apply (μ ν : MonoidTwoCocycle S Γ) (x y : S) : (μ * ν) x y = μ x y * ν x y := rfl

@[simp, grind =]
theorem inv_apply (μ : MonoidTwoCocycle S Γ) (x y : S) : μ⁻¹ x y = (μ x y)⁻¹ := rfl

@[simp, grind =]
theorem div_apply (μ ν : MonoidTwoCocycle S Γ) (x y : S) : (μ / ν) x y = μ x y / ν x y := rfl

/-- Pointwise evaluation `(x, y) ↦ μ x y` as a group homomorphism `Z²(S, Γ) →* Γ`. -/
@[expose]
def evalHom (x y : S) : MonoidTwoCocycle S Γ →* Γ where
  toFun μ := μ x y
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem evalHom_apply (x y : S) (μ : MonoidTwoCocycle S Γ) : evalHom x y μ = μ x y := rfl

@[simp, grind =]
theorem pow_apply (μ : MonoidTwoCocycle S Γ) (n : ℕ) (x y : S) : (μ ^ n) x y = μ x y ^ n :=
  (evalHom x y).map_pow μ n

@[simp, grind =]
theorem zpow_apply (μ : MonoidTwoCocycle S Γ) (n : ℤ) (x y : S) : (μ ^ n) x y = μ x y ^ n :=
  (evalHom x y).map_zpow μ n

/-- Pullback `μ^f` of a normalized 2-cocycle `μ` on `T` along a monoid homomorphism `f : S →* T`,
defined by `(μ.comap f) s s' = μ (f s) (f s')`. -/
@[expose]
def comap (f : S →* T) (μ : MonoidTwoCocycle T Γ) : MonoidTwoCocycle S Γ where
  toFun s s' := μ (f s) (f s')
  cocycle' _ _ _ := by simp only [map_mul, μ.cocycle]
  one_right' _ := by simp
  one_left' _ := by simp

@[simp, grind =]
theorem comap_apply (f : S →* T) (μ : MonoidTwoCocycle T Γ) (s s' : S) :
    μ.comap f s s' = μ (f s) (f s') := rfl

@[simp]
theorem comap_id (μ : MonoidTwoCocycle S Γ) : μ.comap (MonoidHom.id S) = μ := by ext; rfl

/-- Contravariant functoriality `(μ.comap f).comap g = μ.comap (f.comp g)`. -/
theorem comap_comp (g : R →* S) (f : S →* T) (μ : MonoidTwoCocycle T Γ) :
    μ.comap (f.comp g) = (μ.comap f).comap g := by ext; rfl

/-- Pullback of normalized 2-cocycles along `f : S →* T` bundled as a group homomorphism
`Z²(T, Γ) →* Z²(S, Γ)`. -/
@[expose]
def comapHom (f : S →* T) : MonoidTwoCocycle T Γ →* MonoidTwoCocycle S Γ where
  toFun := comap f
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem comapHom_apply (f : S →* T) (μ : MonoidTwoCocycle T Γ) : comapHom f μ = μ.comap f := rfl

@[simp]
theorem comapHom_id : comapHom (MonoidHom.id S) = MonoidHom.id (MonoidTwoCocycle S Γ) := by
  ext; rfl

/-- Contravariant composition identity for bundled cocycle pullback homomorphisms. -/
theorem comapHom_comp (g : R →* S) (f : S →* T) :
    comapHom (Γ := Γ) (f.comp g) = (comapHom g).comp (comapHom f) := by ext; rfl

/-- Multiplicative equivalence `Z²(T, Γ) ≃* Z²(S, Γ)` induced by a monoid isomorphism
`e : S ≃* T`. -/
@[expose]
def comapMulEquiv (e : S ≃* T) : MonoidTwoCocycle T Γ ≃* MonoidTwoCocycle S Γ where
  toFun := comap e.toMonoidHom
  invFun := comap e.symm.toMonoidHom
  left_inv μ := by ext x y; simp
  right_inv μ := by ext x y; simp
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem comapMulEquiv_apply (e : S ≃* T) (μ : MonoidTwoCocycle T Γ) :
    comapMulEquiv e μ = μ.comap e.toMonoidHom := rfl

@[simp, grind =]
theorem comapMulEquiv_symm_apply (e : S ≃* T) (μ : MonoidTwoCocycle S Γ) :
    (comapMulEquiv e).symm μ = μ.comap e.symm.toMonoidHom := rfl

end Basic

end MonoidTwoCocycle

/-! ### Coboundaries and second monoid cohomology -/

section SecondCohomology

variable {R S T Γ : Type*} [Monoid R] [Monoid S] [Monoid T] [CommGroup Γ]

/-- The coboundary `δh` of a normalized function `h : S → Γ` (`h 1 = 1`), given by
`δh(x, y) = (h x * h y) / h (x * y)`. -/
@[expose]
def coboundary (h : S → Γ) (hh : h 1 = 1) : MonoidTwoCocycle S Γ where
  toFun x y := (h x * h y) / h (x * y)
  cocycle' x y z := by
    rw [div_mul_div_comm, div_mul_div_comm, mul_assoc x y z, div_eq_div_iff_mul_eq_mul]
    calc (h x * h (y * z) * (h y * h z)) * (h (x * y) * h (x * (y * z)))
        = h x * h y * h z * h (x * y) * h (y * z) * h (x * (y * z)) := by
          simp only [mul_comm, mul_left_comm]
      _ = (h x * h y * (h (x * y) * h z)) * (h (x * (y * z)) * h (y * z)) := by
          simp only [mul_comm, mul_left_comm]
  one_right' x := by simp [hh]
  one_left' x := by simp [hh]

@[simp, grind =]
theorem coboundary_apply (h : S → Γ) (hh : h 1 = 1) (x y : S) :
    coboundary h hh x y = (h x * h y) / h (x * y) := rfl

@[simp]
theorem coboundary_one : coboundary (1 : S → Γ) rfl = 1 := by ext; simp

/-- The coboundary of a pointwise product of normalized functions is the product of their
coboundaries. -/
theorem coboundary_mul (h₁ h₂ : S → Γ) (hh₁ : h₁ 1 = 1) (hh₂ : h₂ 1 = 1) :
    coboundary (h₁ * h₂) (by simp [hh₁, hh₂]) = coboundary h₁ hh₁ * coboundary h₂ hh₂ := by
  ext x y
  simp only [coboundary_apply, Pi.mul_apply, MonoidTwoCocycle.mul_apply, div_mul_div_comm]
  congr 1
  simp only [mul_comm, mul_left_comm]

/-- The coboundary of the pointwise inverse of a normalized function is the inverse coboundary. -/
theorem coboundary_inv (h : S → Γ) (hh : h 1 = 1) :
    coboundary h⁻¹ (by simp [hh]) = (coboundary h hh)⁻¹ := by
  ext x y
  simp only [coboundary_apply, Pi.inv_apply, MonoidTwoCocycle.inv_apply, div_eq_mul_inv,
    mul_inv, inv_inv, mul_comm]

/-- Pulling back a coboundary along `f : S →* T` yields the coboundary of `h ∘ f`. -/
theorem comap_coboundary (f : S →* T) (h : T → Γ) (hh : h 1 = 1) :
    (coboundary h hh).comap f = coboundary (h ∘ f) (by simp [hh]) := by
  ext x y; simp

/-- If two normalized 2-cocycles `μ` and `ν` satisfy `μ x y = (h x * h y / h (x * y)) * ν x y`
for an arbitrary function `h : S → Γ`, then `h` is automatically normalized (`h 1 = 1`). -/
theorem eq_one_of_coboundary_mul {μ ν : MonoidTwoCocycle S Γ} {h : S → Γ}
    (H : ∀ x y : S, μ x y = (h x * h y / h (x * y)) * ν x y) : h 1 = 1 := by
  have h11 := H 1 1
  simp only [MonoidTwoCocycle.apply_one_left, mul_one, mul_div_cancel_right] at h11
  exact h11.symm

end SecondCohomology

/-- The subgroup `B²(S, Γ) ≤ Z²(S, Γ)` of coboundaries of normalized 1-cochains `h : S → Γ`. -/
@[expose]
def coboundarySubgroup (S Γ : Type*) [Monoid S] [CommGroup Γ] :
    Subgroup (MonoidTwoCocycle S Γ) where
  carrier := { μ | ∃ (h : S → Γ) (hh : h 1 = 1), μ = coboundary h hh }
  one_mem' := ⟨1, rfl, coboundary_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ * h₂, by simp [hh₁, hh₂], (coboundary_mul h₁ h₂ hh₁ hh₂).symm⟩
  inv_mem' := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, by simp [hh], (coboundary_inv h hh).symm⟩

/-- The second cohomology group `H²(S, Γ) = Z²(S, Γ) / B²(S, Γ)` of a multiplicative monoid `S`
with values in a multiplicative commutative group `Γ`. -/
@[expose]
def MonoidSecondCohomology (S Γ : Type*) [Monoid S] [CommGroup Γ] : Type _ :=
  MonoidTwoCocycle S Γ ⧸ coboundarySubgroup S Γ

/-- Commutative group structure on `H²(S, Γ)` inherited from `Z²(S, Γ) / B²(S, Γ)`. -/
instance instCommGroupMonoidSecondCohomology (S Γ : Type*) [Monoid S] [CommGroup Γ] :
    CommGroup (MonoidSecondCohomology S Γ) :=
  inferInstanceAs (CommGroup (MonoidTwoCocycle S Γ ⧸ coboundarySubgroup S Γ))

section SecondCohomologyAPI

variable {R S T Γ : Type*} [Monoid R] [Monoid S] [Monoid T] [CommGroup Γ]

theorem mem_coboundarySubgroup_iff {μ : MonoidTwoCocycle S Γ} :
    μ ∈ coboundarySubgroup S Γ ↔ ∃ (h : S → Γ) (hh : h 1 = 1), μ = coboundary h hh := Iff.rfl

@[simp]
theorem coboundary_mem_coboundarySubgroup (h : S → Γ) (hh : h 1 = 1) :
    coboundary h hh ∈ coboundarySubgroup S Γ := ⟨h, hh, rfl⟩

/-- Characterization of coboundaries without an a priori normalization hypothesis `h 1 = 1`. -/
theorem mem_coboundarySubgroup_iff_exists {μ : MonoidTwoCocycle S Γ} :
    μ ∈ coboundarySubgroup S Γ ↔ ∃ h : S → Γ, ∀ x y : S, μ x y = (h x * h y) / h (x * y) := by
  refine ⟨fun ⟨h, _, hμ⟩ ↦ ⟨h, fun x y ↦ by simp [hμ]⟩, fun ⟨h, H⟩ ↦ ?_⟩
  exact ⟨h, eq_one_of_coboundary_mul (ν := 1) (fun x y ↦ by simpa using H x y),
    MonoidTwoCocycle.ext H⟩

/-- The canonical quotient homomorphism `Z²(S, Γ) →* H²(S, Γ)`. -/
@[expose]
def cohomologyMk : MonoidTwoCocycle S Γ →* MonoidSecondCohomology S Γ :=
  QuotientGroup.mk' (coboundarySubgroup S Γ)

/-- Every second cohomology class is represented by a normalized 2-cocycle. -/
theorem cohomologyMk_surjective : Function.Surjective (cohomologyMk (S := S) (Γ := Γ)) :=
  QuotientGroup.mk'_surjective (coboundarySubgroup S Γ)

@[simp]
theorem cohomologyMk_eq_one_iff {μ : MonoidTwoCocycle S Γ} :
    cohomologyMk μ = 1 ↔ μ ∈ coboundarySubgroup S Γ :=
  QuotientGroup.eq_one_iff μ

@[simp]
theorem cohomologyMk_coboundary (h : S → Γ) (hh : h 1 = 1) :
    cohomologyMk (coboundary h hh) = 1 :=
  cohomologyMk_eq_one_iff.mpr (coboundary_mem_coboundarySubgroup h hh)

theorem cohomologyMk_eq_iff {μ ν : MonoidTwoCocycle S Γ} :
    cohomologyMk μ = cohomologyMk ν ↔ μ / ν ∈ coboundarySubgroup S Γ :=
  QuotientGroup.eq_iff_div_mem

/-- Quotient induction principle for `MonoidSecondCohomology S Γ`. -/
theorem MonoidSecondCohomology.induction_on {motive : MonoidSecondCohomology S Γ → Prop}
    (c : MonoidSecondCohomology S Γ) (h : ∀ μ : MonoidTwoCocycle S Γ, motive (cohomologyMk μ)) :
    motive c :=
  Quotient.inductionOn' c h

/-- Two normalized 2-cocycles `μ` and `ν` are cohomologous if they represent the same class in
`H²(S, Γ)`. -/
@[expose]
def IsCohomologous (μ ν : MonoidTwoCocycle S Γ) : Prop :=
  cohomologyMk μ = cohomologyMk ν

namespace IsCohomologous

@[refl]
theorem refl (μ : MonoidTwoCocycle S Γ) : IsCohomologous μ μ := rfl

@[symm]
theorem symm {μ ν : MonoidTwoCocycle S Γ} (h : IsCohomologous μ ν) : IsCohomologous ν μ :=
  Eq.symm h

@[trans]
theorem trans {μ ν ξ : MonoidTwoCocycle S Γ} (h₁ : IsCohomologous μ ν)
    (h₂ : IsCohomologous ν ξ) : IsCohomologous μ ξ :=
  Eq.trans h₁ h₂

end IsCohomologous

/-- `IsCohomologous` is an equivalence relation on `Z²(S, Γ)`. -/
theorem isCohomologous_equivalence : Equivalence (IsCohomologous (S := S) (Γ := Γ)) :=
  ⟨IsCohomologous.refl, IsCohomologous.symm, IsCohomologous.trans⟩

/-- Explicit 1-cochain characterization of cohomologous 2-cocycles with `h 1 = 1`. -/
theorem isCohomologous_iff {μ ν : MonoidTwoCocycle S Γ} :
    IsCohomologous μ ν ↔
      ∃ h : S → Γ, h 1 = 1 ∧ ∀ x y : S, μ x y = (h x * h y / h (x * y)) * ν x y := by
  rw [IsCohomologous, cohomologyMk_eq_iff, mem_coboundarySubgroup_iff]
  constructor
  · rintro ⟨h, hh, hdiv⟩
    refine ⟨h, hh, fun x y ↦ ?_⟩
    have hxy := congr(($hdiv : MonoidTwoCocycle S Γ) x y)
    simp only [MonoidTwoCocycle.div_apply, coboundary_apply] at hxy
    exact div_eq_iff_eq_mul.mp hxy
  · rintro ⟨h, hh, H⟩
    refine ⟨h, hh, MonoidTwoCocycle.ext fun x y ↦ ?_⟩
    simp only [MonoidTwoCocycle.div_apply, coboundary_apply]
    exact div_eq_iff_eq_mul.mpr (H x y)

/-- Explicit 1-cochain characterization of cohomologous 2-cocycles without requiring `h 1 = 1`
in advance. -/
theorem isCohomologous_iff_exists {μ ν : MonoidTwoCocycle S Γ} :
    IsCohomologous μ ν ↔
      ∃ h : S → Γ, ∀ x y : S, μ x y = (h x * h y / h (x * y)) * ν x y := by
  rw [isCohomologous_iff]
  exact ⟨fun ⟨h, _, H⟩ ↦ ⟨h, H⟩, fun ⟨h, H⟩ ↦ ⟨h, eq_one_of_coboundary_mul H, H⟩⟩

/-- Contravariant pullback `H²(T, Γ) →* H²(S, Γ)` on second cohomology induced by a monoid
homomorphism `f : S →* T`. -/
@[expose]
def secondCohomologyComap (f : S →* T) :
    MonoidSecondCohomology T Γ →* MonoidSecondCohomology S Γ :=
  QuotientGroup.map (coboundarySubgroup T Γ) (coboundarySubgroup S Γ)
    (MonoidTwoCocycle.comapHom f) (by
      rintro _ ⟨h, hh, rfl⟩
      rw [Subgroup.mem_comap, MonoidTwoCocycle.comapHom_apply, comap_coboundary]
      exact coboundary_mem_coboundarySubgroup _ _)

@[simp, grind =]
theorem secondCohomologyComap_mk (f : S →* T) (μ : MonoidTwoCocycle T Γ) :
    secondCohomologyComap f (cohomologyMk μ) = cohomologyMk (μ.comap f) := rfl

@[simp]
theorem secondCohomologyComap_id :
    secondCohomologyComap (MonoidHom.id S) = MonoidHom.id (MonoidSecondCohomology S Γ) := by
  ext c; induction c using MonoidSecondCohomology.induction_on with | h μ => simp

/-- Contravariant composition identity for `secondCohomologyComap`. -/
theorem secondCohomologyComap_comp (g : R →* S) (f : S →* T) :
    secondCohomologyComap (Γ := Γ) (f.comp g) =
      (secondCohomologyComap g).comp (secondCohomologyComap f) := by
  ext c; induction c using MonoidSecondCohomology.induction_on with | h μ => rfl

/-- Multiplicative isomorphism `H²(T, Γ) ≃* H²(S, Γ)` induced by a monoid isomorphism
`e : S ≃* T`. -/
@[expose]
def secondCohomologyCongr (e : S ≃* T) :
    MonoidSecondCohomology T Γ ≃* MonoidSecondCohomology S Γ where
  toFun := secondCohomologyComap e.toMonoidHom
  invFun := secondCohomologyComap e.symm.toMonoidHom
  left_inv c := by
    induction c using MonoidSecondCohomology.induction_on with
    | h μ => simp only [secondCohomologyComap_mk]; congr 1; ext x y; simp
  right_inv c := by
    induction c using MonoidSecondCohomology.induction_on with
    | h μ => simp only [secondCohomologyComap_mk]; congr 1; ext x y; simp
  map_mul' := map_mul _

@[simp, grind =]
theorem secondCohomologyCongr_mk (e : S ≃* T) (μ : MonoidTwoCocycle T Γ) :
    secondCohomologyCongr e (cohomologyMk μ) = cohomologyMk (μ.comap e.toMonoidHom) := rfl

@[simp, grind =]
theorem secondCohomologyCongr_symm_mk (e : S ≃* T) (μ : MonoidTwoCocycle S Γ) :
    (secondCohomologyCongr e).symm (cohomologyMk μ) =
      cohomologyMk (μ.comap e.symm.toMonoidHom) := rfl

end SecondCohomologyAPI

/-! ### Product restrictions, direct products of cocycles, and factorizability -/

section ProductRestriction

variable {S T Γ : Type*} [Monoid S] [Monoid T] [CommGroup Γ]

/-- Restriction `μ|_S` of a 2-cocycle `μ` on `S × T` to the first factor `S × {1}`. -/
@[expose]
def restrictLeft : MonoidTwoCocycle (S × T) Γ →* MonoidTwoCocycle S Γ :=
  MonoidTwoCocycle.comapHom (MonoidHom.inl S T)

@[simp, grind =]
theorem restrictLeft_apply (μ : MonoidTwoCocycle (S × T) Γ) (s s' : S) :
    restrictLeft μ s s' = μ (s, 1) (s', 1) := rfl

/-- Restriction `μ|_T` of a 2-cocycle `μ` on `S × T` to the second factor `{1} × T`. -/
@[expose]
def restrictRight : MonoidTwoCocycle (S × T) Γ →* MonoidTwoCocycle T Γ :=
  MonoidTwoCocycle.comapHom (MonoidHom.inr S T)

@[simp, grind =]
theorem restrictRight_apply (μ : MonoidTwoCocycle (S × T) Γ) (t t' : T) :
    restrictRight μ t t' = μ (1, t) (1, t') := rfl

/-- Combined restriction homomorphism `Z²(S × T, Γ) →* Z²(S, Γ) × Z²(T, Γ)` sending `μ` to
`(μ|_S, μ|_T)`. -/
@[expose]
def restrictProd :
    MonoidTwoCocycle (S × T) Γ →* MonoidTwoCocycle S Γ × MonoidTwoCocycle T Γ :=
  restrictLeft.prod restrictRight

@[simp, grind =]
theorem restrictProd_apply (μ : MonoidTwoCocycle (S × T) Γ) :
    restrictProd μ = (restrictLeft μ, restrictRight μ) := rfl

/-- The direct product `ν × ξ` of cocycles `ν ∈ Z²(S, Γ)` and `ξ ∈ Z²(T, Γ)` on `S × T`, defined
by `(ν × ξ) ((s, t), (s', t')) = ν s s' * ξ t t'`. -/
@[expose]
def cocycleProd (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) :
    MonoidTwoCocycle (S × T) Γ :=
  ν.comap (MonoidHom.fst S T) * ξ.comap (MonoidHom.snd S T)

@[simp, grind =]
theorem cocycleProd_apply (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) (p q : S × T) :
    cocycleProd ν ξ p q = ν p.1 q.1 * ξ p.2 q.2 := rfl

/-- Direct product of cocycles bundled as a homomorphism `Z²(S, Γ) × Z²(T, Γ) →* Z²(S × T, Γ)`. -/
@[expose]
def cocycleProdHom :
    MonoidTwoCocycle S Γ × MonoidTwoCocycle T Γ →* MonoidTwoCocycle (S × T) Γ where
  toFun p := cocycleProd p.1 p.2
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_mul_mul_comm]

@[simp, grind =]
theorem cocycleProdHom_apply (p : MonoidTwoCocycle S Γ × MonoidTwoCocycle T Γ) :
    cocycleProdHom p = cocycleProd p.1 p.2 := rfl

@[simp]
theorem restrictLeft_cocycleProd (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) :
    restrictLeft (cocycleProd ν ξ) = ν := by ext; simp

@[simp]
theorem restrictRight_cocycleProd (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) :
    restrictRight (cocycleProd ν ξ) = ξ := by ext; simp

/-- Restricting the direct product `cocycleProd ν ξ` to `(S, T)` recovers `(ν, ξ)`. -/
theorem restrictProd_cocycleProd (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) :
    restrictProd (cocycleProd ν ξ) = (ν, ξ) := by ext <;> simp

/-- The cocycle restriction homomorphism `Z²(S × T, Γ) →* Z²(S, Γ) × Z²(T, Γ)` is surjective. -/
theorem restrictProd_surjective :
    Function.Surjective (restrictProd (S := S) (T := T) (Γ := Γ)) :=
  fun ⟨ν, ξ⟩ ↦ ⟨cocycleProd ν ξ, restrictProd_cocycleProd ν ξ⟩

/-- The direct product of two coboundaries `δf` and `δg` is the coboundary of
`(s, t) ↦ f s * g t`. -/
theorem cocycleProd_coboundary (f : S → Γ) (hf : f 1 = 1) (g : T → Γ) (hg : g 1 = 1) :
    cocycleProd (coboundary f hf) (coboundary g hg) =
      coboundary (fun p : S × T ↦ f p.1 * g p.2) (by simp [hf, hg]) := by
  ext p q
  simp only [cocycleProd_apply, coboundary_apply, Prod.fst_mul, Prod.snd_mul, div_mul_div_comm]
  congr 1
  simp only [mul_comm, mul_left_comm]

/-- Restriction homomorphism `H²(S × T, Γ) →* H²(S, Γ) × H²(T, Γ)` on second cohomology. -/
@[expose]
def restrictCohomology :
    MonoidSecondCohomology (S × T) Γ →*
      MonoidSecondCohomology S Γ × MonoidSecondCohomology T Γ :=
  (secondCohomologyComap (MonoidHom.inl S T)).prod (secondCohomologyComap (MonoidHom.inr S T))

@[simp, grind =]
theorem restrictCohomology_mk (μ : MonoidTwoCocycle (S × T) Γ) :
    restrictCohomology (cohomologyMk μ) =
      (cohomologyMk (restrictLeft μ), cohomologyMk (restrictRight μ)) := rfl

/-- Direct product homomorphism `H²(S, Γ) × H²(T, Γ) →* H²(S × T, Γ)` on second cohomology,
right-inverse to `restrictCohomology`. -/
@[expose]
def cohomologyProd :
    MonoidSecondCohomology S Γ × MonoidSecondCohomology T Γ →*
      MonoidSecondCohomology (S × T) Γ :=
  (secondCohomologyComap (MonoidHom.fst S T)).comp
      (MonoidHom.fst (MonoidSecondCohomology S Γ) (MonoidSecondCohomology T Γ)) *
    (secondCohomologyComap (MonoidHom.snd S T)).comp
      (MonoidHom.snd (MonoidSecondCohomology S Γ) (MonoidSecondCohomology T Γ))

@[simp, grind =]
theorem cohomologyProd_mk (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) :
    cohomologyProd (cohomologyMk ν, cohomologyMk ξ) = cohomologyMk (cocycleProd ν ξ) := rfl

@[simp]
theorem restrictCohomology_cohomologyProd
    (p : MonoidSecondCohomology S Γ × MonoidSecondCohomology T Γ) :
    restrictCohomology (cohomologyProd p) = p := by
  rcases p with ⟨c₁, c₂⟩
  induction c₁ using MonoidSecondCohomology.induction_on with
  | h ν => induction c₂ using MonoidSecondCohomology.induction_on with | h ξ => simp

/-- The cohomology restriction homomorphism `H²(S × T, Γ) →* H²(S, Γ) × H²(T, Γ)` is
surjective. -/
theorem restrictCohomology_surjective :
    Function.Surjective (restrictCohomology (S := S) (T := T) (Γ := Γ)) :=
  fun p ↦ ⟨cohomologyProd p, restrictCohomology_cohomologyProd p⟩

/-- A cocycle `μ ∈ Z²(S × T, Γ)` is factorizable if it is cohomologous to a direct product
`cocycleProd ν ξ` for some `ν ∈ Z²(S, Γ)` and `ξ ∈ Z²(T, Γ)`. -/
@[expose]
def IsFactorizable (μ : MonoidTwoCocycle (S × T) Γ) : Prop :=
  ∃ (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ), IsCohomologous μ (cocycleProd ν ξ)

/-- Factorizability of a 2-cocycle on `S × T` depends only on its cohomology class. -/
theorem IsCohomologous.isFactorizable_iff {μ μ' : MonoidTwoCocycle (S × T) Γ}
    (h : IsCohomologous μ μ') : IsFactorizable μ ↔ IsFactorizable μ' :=
  ⟨fun ⟨ν, ξ, hμ⟩ ↦ ⟨ν, ξ, h.symm.trans hμ⟩, fun ⟨ν, ξ, hμ'⟩ ↦ ⟨ν, ξ, h.trans hμ'⟩⟩

end ProductRestriction

/-! ### Bimultiplicative pairings and the Yamazaki factorization -/

/-- A bimultiplicative pairing `α : S → T → Γ` from multiplicative monoids `S` and `T` to a
multiplicative commutative group `Γ`. -/
structure BimultPairing (S T Γ : Type*) [Monoid S] [Monoid T] [CommGroup Γ] where
  /-- The underlying two-argument map `S → T → Γ`. -/
  toFun : S → T → Γ
  /-- Multiplicativity in the left variable `α (s * s') t = α s t * α s' t`. -/
  map_mul_left' (s s' : S) (t : T) : toFun (s * s') t = toFun s t * toFun s' t
  /-- Multiplicativity in the right variable `α s (t * t') = α s t * α s t'`. -/
  map_mul_right' (s : S) (t t' : T) : toFun s (t * t') = toFun s t * toFun s t'

namespace BimultPairing

variable {S S' T T' Γ : Type*} [Monoid S] [Monoid S'] [Monoid T] [Monoid T'] [CommGroup Γ]

/-- Coercion of a bimultiplicative pairing to `S → T → Γ`. -/
instance instCoeFun : CoeFun (BimultPairing S T Γ) (fun _ ↦ S → T → Γ) :=
  ⟨BimultPairing.toFun⟩

/-- Two bimultiplicative pairings are equal if and only if they agree on all pairs `(s, t)`. -/
@[ext]
theorem ext {α β : BimultPairing S T Γ} (h : ∀ (s : S) (t : T), α s t = β s t) : α = β := by
  cases α; cases β; simp only [mk.injEq]; ext s t; exact h s t

/-- Left multiplicativity `α (s * s') t = α s t * α s' t`. -/
theorem map_mul_left (α : BimultPairing S T Γ) (s s' : S) (t : T) :
    α (s * s') t = α s t * α s' t := α.map_mul_left' s s' t

/-- Right multiplicativity `α s (t * t') = α s t * α s t'`. -/
theorem map_mul_right (α : BimultPairing S T Γ) (s : S) (t t' : T) :
    α s (t * t') = α s t * α s t' := α.map_mul_right' s t t'

/-- Any bimultiplicative pairing into a group satisfies `α 1 t = 1` by cancellation. -/
@[simp, grind =]
theorem map_one_left (α : BimultPairing S T Γ) (t : T) : α 1 t = 1 := by
  apply mul_left_cancel (a := α 1 t)
  rw [← α.map_mul_left, one_mul, mul_one]

/-- Any bimultiplicative pairing into a group satisfies `α s 1 = 1` by cancellation. -/
@[simp, grind =]
theorem map_one_right (α : BimultPairing S T Γ) (s : S) : α s 1 = 1 := by
  apply mul_left_cancel (a := α s 1)
  rw [← α.map_mul_right, one_mul, mul_one]

/-- Bimultiplicative pairings `P(S, T, Γ)` form a commutative group under pointwise
multiplication. -/
instance instCommGroup : CommGroup (BimultPairing S T Γ) where
  one := ⟨fun _ _ ↦ 1, by simp, by simp⟩
  mul α β := ⟨fun s t ↦ α s t * β s t,
    fun s s' t ↦ by rw [α.map_mul_left, β.map_mul_left]; ac_rfl,
    fun s t t' ↦ by rw [α.map_mul_right, β.map_mul_right]; ac_rfl⟩
  inv α := ⟨fun s t ↦ (α s t)⁻¹,
    fun s s' t ↦ by rw [α.map_mul_left, mul_inv],
    fun s t t' ↦ by rw [α.map_mul_right, mul_inv]⟩
  div α β := ⟨fun s t ↦ α s t / β s t,
    fun s s' t ↦ by rw [α.map_mul_left, β.map_mul_left, div_mul_div_comm],
    fun s t t' ↦ by rw [α.map_mul_right, β.map_mul_right, div_mul_div_comm]⟩
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _
  mul_comm _ _ := by ext; exact mul_comm _ _
  div_eq_mul_inv _ _ := by ext; exact div_eq_mul_inv _ _

@[simp, grind =]
theorem one_apply (s : S) (t : T) : (1 : BimultPairing S T Γ) s t = 1 := rfl

@[simp, grind =]
theorem mul_apply (α β : BimultPairing S T Γ) (s : S) (t : T) : (α * β) s t = α s t * β s t := rfl

@[simp, grind =]
theorem inv_apply (α : BimultPairing S T Γ) (s : S) (t : T) : α⁻¹ s t = (α s t)⁻¹ := rfl

@[simp, grind =]
theorem div_apply (α β : BimultPairing S T Γ) (s : S) (t : T) : (α / β) s t = α s t / β s t := rfl

/-- Evaluation `(s, t) ↦ α s t` as a group homomorphism `P(S, T, Γ) →* Γ`. -/
@[expose]
def evalHom (s : S) (t : T) : BimultPairing S T Γ →* Γ where
  toFun α := α s t
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem evalHom_apply (s : S) (t : T) (α : BimultPairing S T Γ) : evalHom s t α = α s t := rfl

@[simp, grind =]
theorem pow_apply (α : BimultPairing S T Γ) (n : ℕ) (s : S) (t : T) : (α ^ n) s t = α s t ^ n :=
  (evalHom s t).map_pow α n

@[simp, grind =]
theorem zpow_apply (α : BimultPairing S T Γ) (n : ℤ) (s : S) (t : T) : (α ^ n) s t = α s t ^ n :=
  (evalHom s t).map_zpow α n

/-- Contravariant pullback `P(S, T, Γ) →* P(S', T', Γ)` along monoid homomorphisms
`f : S' →* S` and `g : T' →* T`. -/
@[expose]
def comap (f : S' →* S) (g : T' →* T) :
    BimultPairing S T Γ →* BimultPairing S' T' Γ where
  toFun α := ⟨fun s' t' ↦ α (f s') (g t'),
    fun _ _ _ ↦ by simp [α.map_mul_left], fun _ _ _ ↦ by simp [α.map_mul_right]⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem comap_apply (f : S' →* S) (g : T' →* T) (α : BimultPairing S T Γ) (s' : S') (t' : T') :
    comap f g α s' t' = α (f s') (g t') := rfl

/-- Multiplicative isomorphism `P(S, T, Γ) ≃* P(S', T', Γ)` induced by monoid isomorphisms
`e₁ : S' ≃* S` and `e₂ : T' ≃* T`. -/
@[expose]
def congr (e₁ : S' ≃* S) (e₂ : T' ≃* T) :
    BimultPairing S T Γ ≃* BimultPairing S' T' Γ where
  toFun := comap e₁.toMonoidHom e₂.toMonoidHom
  invFun := comap e₁.symm.toMonoidHom e₂.symm.toMonoidHom
  left_inv α := by ext s t; simp
  right_inv α := by ext s' t'; simp
  map_mul' := map_mul _

@[simp, grind =]
theorem congr_apply (e₁ : S' ≃* S) (e₂ : T' ≃* T) (α : BimultPairing S T Γ)
    (s' : S') (t' : T') : congr e₁ e₂ α s' t' = α (e₁ s') (e₂ t') := rfl

@[simp, grind =]
theorem congr_symm_apply (e₁ : S' ≃* S) (e₂ : T' ≃* T) (α : BimultPairing S' T' Γ)
    (s : S) (t : T) : (congr e₁ e₂).symm α s t = α (e₁.symm s) (e₂.symm t) := rfl

end BimultPairing

section Yamazaki

variable {S T Γ : Type*} [Monoid S] [Monoid T] [CommGroup Γ]

/-- Core commutator-ratio identity for a 2-cocycle: whenever `x₁` and `x₂` commute with `y`,
the ratio `x ↦ μ x y / μ y x` is multiplicative on `(x₁, x₂)`. -/
private lemma div_swap_mul_left {M : Type*} [Monoid M] (μ : MonoidTwoCocycle M Γ)
    {x₁ x₂ y : M} (hc₁ : x₁ * y = y * x₁) (hc₂ : x₂ * y = y * x₂) :
    μ (x₁ * x₂) y / μ y (x₁ * x₂) = (μ x₁ y / μ y x₁) * (μ x₂ y / μ y x₂) := by
  have h1 := μ.cocycle x₁ x₂ y
  have h2 := μ.cocycle y x₁ x₂
  rw [← hc₁] at h2
  have h3 := μ.cocycle x₁ y x₂
  rw [← hc₂] at h3
  have key :
      μ (x₁ * x₂) y * (μ y x₁ * μ y x₂) = (μ x₁ y * μ x₂ y) * μ y (x₁ * x₂) := by
    apply mul_left_cancel (a := μ x₁ x₂ * μ (x₁ * y) x₂)
    calc (μ x₁ x₂ * μ (x₁ * y) x₂) * (μ (x₁ * x₂) y * (μ y x₁ * μ y x₂))
        = (μ x₁ x₂ * μ (x₁ * x₂) y) * (μ y x₁ * μ (x₁ * y) x₂) * μ y x₂ := by ac_rfl
      _ = (μ x₁ (x₂ * y) * μ x₂ y) * (μ y (x₁ * x₂) * μ x₁ x₂) * μ y x₂ := by rw [← h1, ← h2]
      _ = (μ x₁ (x₂ * y) * μ y x₂) * μ x₂ y * μ y (x₁ * x₂) * μ x₁ x₂ := by ac_rfl
      _ = (μ x₁ y * μ (x₁ * y) x₂) * μ x₂ y * μ y (x₁ * x₂) * μ x₁ x₂ := by rw [h3]
      _ = (μ x₁ x₂ * μ (x₁ * y) x₂) * ((μ x₁ y * μ x₂ y) * μ y (x₁ * x₂)) := by ac_rfl
  rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  exact key

/-- Dual commutator-ratio identity: whenever `y₁` and `y₂` commute with `x`, the ratio
`y ↦ μ x y / μ y x` is multiplicative on `(y₁, y₂)`. -/
private lemma div_swap_mul_right {M : Type*} [Monoid M] (μ : MonoidTwoCocycle M Γ)
    {x y₁ y₂ : M} (hc₁ : y₁ * x = x * y₁) (hc₂ : y₂ * x = x * y₂) :
    μ x (y₁ * y₂) / μ (y₁ * y₂) x = (μ x y₁ / μ y₁ x) * (μ x y₂ / μ y₂ x) := by
  simpa only [inv_div, mul_inv] using congrArg Inv.inv (div_swap_mul_left μ hc₁ hc₂)

/-- The Yamazaki bimultiplicative pairing homomorphism `Z²(S × T, Γ) →* P(S, T, Γ)` sending
`μ` to `α_μ(s, t) = μ (s, 1) (1, t) / μ (1, t) (s, 1)`. -/
@[expose]
def yamazakiPairing : MonoidTwoCocycle (S × T) Γ →* BimultPairing S T Γ where
  toFun μ :=
    { toFun := fun s t ↦ μ (s, 1) (1, t) / μ (1, t) (s, 1)
      map_mul_left' := by
        intro s s' t
        have h := div_swap_mul_left μ
          (show ((s, (1 : T)) * ((1 : S), t)) = (1, t) * (s, 1) by ext <;> simp)
          (show ((s', (1 : T)) * ((1 : S), t)) = (1, t) * (s', 1) by ext <;> simp)
        simpa using h
      map_mul_right' := by
        intro s t t'
        have h := div_swap_mul_right μ
          (show (((1 : S), t) * (s, (1 : T))) = (s, 1) * (1, t) by ext <;> simp)
          (show (((1 : S), t') * (s, (1 : T))) = (s, 1) * (1, t') by ext <;> simp)
        simpa using h }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [div_mul_div_comm]

@[simp, grind =]
theorem yamazakiPairing_apply (μ : MonoidTwoCocycle (S × T) Γ) (s : S) (t : T) :
    yamazakiPairing μ s t = μ (s, 1) (1, t) / μ (1, t) (s, 1) := rfl

@[simp]
theorem yamazakiPairing_coboundary (h : S × T → Γ) (hh : h 1 = 1) :
    yamazakiPairing (coboundary h hh) = 1 := by
  ext s t; simp [mul_comm (h (s, 1)) (h (1, t))]

@[simp]
theorem yamazakiPairing_cocycleProd (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) :
    yamazakiPairing (cocycleProd ν ξ) = 1 := by ext; simp

/-- Left cross-pairing cocycle homomorphism `P(S, T, Γ) →* Z²(S × T, Γ)` sending a
bimultiplicative pairing `α` to `σ((s, t), (s', t')) = α s t'`. -/
@[expose]
def pairingLeftCocycle : BimultPairing S T Γ →* MonoidTwoCocycle (S × T) Γ where
  toFun α :=
    { toFun := fun p q ↦ α p.1 q.2
      cocycle' := fun p q r ↦ by
        simp only [Prod.snd_mul, Prod.fst_mul, α.map_mul_right, α.map_mul_left, mul_assoc]
      one_right' := by simp
      one_left' := by simp }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem pairingLeftCocycle_apply (α : BimultPairing S T Γ) (p q : S × T) :
    pairingLeftCocycle α p q = α p.1 q.2 := rfl

@[simp]
theorem restrictLeft_pairingLeftCocycle (α : BimultPairing S T Γ) :
    restrictLeft (pairingLeftCocycle α) = 1 := by ext; simp

@[simp]
theorem restrictRight_pairingLeftCocycle (α : BimultPairing S T Γ) :
    restrictRight (pairingLeftCocycle α) = 1 := by ext; simp

@[simp]
theorem yamazakiPairing_pairingLeftCocycle (α : BimultPairing S T Γ) :
    yamazakiPairing (pairingLeftCocycle α) = α := by ext; simp

/-- Right cross-pairing cocycle homomorphism `P(S, T, Γ) →* Z²(S × T, Γ)` sending a
bimultiplicative pairing `α` to `τ((s, t), (s', t')) = α s' t`. -/
@[expose]
def pairingRightCocycle : BimultPairing S T Γ →* MonoidTwoCocycle (S × T) Γ where
  toFun α :=
    { toFun := fun p q ↦ α q.1 p.2
      cocycle' := fun p q r ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, α.map_mul_left, α.map_mul_right, mul_assoc]
      one_right' := by simp
      one_left' := by simp }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem pairingRightCocycle_apply (α : BimultPairing S T Γ) (p q : S × T) :
    pairingRightCocycle α p q = α q.1 p.2 := rfl

@[simp]
theorem restrictLeft_pairingRightCocycle (α : BimultPairing S T Γ) :
    restrictLeft (pairingRightCocycle α) = 1 := by ext; simp

@[simp]
theorem restrictRight_pairingRightCocycle (α : BimultPairing S T Γ) :
    restrictRight (pairingRightCocycle α) = 1 := by ext; simp

@[simp]
theorem yamazakiPairing_pairingRightCocycle (α : BimultPairing S T Γ) :
    yamazakiPairing (pairingRightCocycle α) = α⁻¹ := by ext; simp

/-- The Yamazaki factorization homomorphism
`Y : Z²(S × T, Γ) →* Z²(S, Γ) × Z²(T, Γ) × P(S, T, Γ)` sending `μ` to `(μ|_S, μ|_T, α_μ)`. -/
@[expose]
def yamazakiMap :
    MonoidTwoCocycle (S × T) Γ →*
      MonoidTwoCocycle S Γ × MonoidTwoCocycle T Γ × BimultPairing S T Γ :=
  restrictLeft.prod (restrictRight.prod yamazakiPairing)

@[simp, grind =]
theorem yamazakiMap_apply (μ : MonoidTwoCocycle (S × T) Γ) :
    yamazakiMap μ = (restrictLeft μ, restrictRight μ, yamazakiPairing μ) := rfl

/-- Evaluating the Yamazaki factorization map on `pairingRightCocycle α` yields `(1, 1, α⁻¹)`. -/
theorem yamazakiMap_pairingRightCocycle (α : BimultPairing S T Γ) :
    yamazakiMap (pairingRightCocycle α) = (1, 1, α⁻¹) := by
  simp [yamazakiMap_apply]

/-- The Yamazaki factorization homomorphism on normalized 2-cocycles is surjective:
`cocycleProd ν ξ * pairingLeftCocycle α` is a preimage of `(ν, ξ, α)`. -/
theorem yamazakiMap_surjective :
    Function.Surjective (yamazakiMap (S := S) (T := T) (Γ := Γ)) := fun ⟨ν, ξ, α⟩ ↦
  ⟨cocycleProd ν ξ * pairingLeftCocycle α, by simp [yamazakiMap_apply]⟩

/-- Explicit coboundary factorization of an arbitrary normalized 2-cocycle `μ` on `S × T` in terms
of `restrictLeft μ`, `restrictRight μ`, and `pairingRightCocycle (yamazakiPairing μ)⁻¹`. -/
theorem eq_coboundary_mul_pairingRightCocycle (μ : MonoidTwoCocycle (S × T) Γ) :
    μ = coboundary (fun p : S × T ↦ (μ (p.1, 1) (1, p.2))⁻¹)
        (inv_eq_one.mpr (μ.apply_one_left (1, 1))) *
      (cocycleProd (restrictLeft μ) (restrictRight μ) *
        pairingRightCocycle (yamazakiPairing μ)⁻¹) := by
  ext ⟨s, t⟩ ⟨s', t'⟩
  let x : S × T := (s, 1)
  let y : S × T := (1, t)
  let x' : S × T := (s', 1)
  let y' : S × T := (1, t')
  have hxy : x * y = (s, t) := by ext <;> simp [x, y]
  have hx'y' : x' * y' = (s', t') := by ext <;> simp [x', y']
  have hyx' : y * x' = x' * y := by ext <;> simp [y, x']
  have hy_x'y' : y * (x' * y') = x' * (y * y') := by ext <;> simp [y, x', y']
  have hxx' : (s * s', (1 : T)) = x * x' := by ext <;> simp [x, x']
  have hyy' : ((1 : S), t * t') = y * y' := by ext <;> simp [y, y']
  have c1 := μ.cocycle x y (x' * y'); rw [hy_x'y'] at c1
  have c2 := μ.cocycle y x' y'; rw [hyx'] at c2
  have c3 := μ.cocycle x' y y'
  have c4 := μ.cocycle x x' (y * y')
  have key :
      μ (x * y) (x' * y') * (μ x y * μ x' y' * μ x' y) =
        μ (x * x') (y * y') * μ x x' * μ y y' * μ y x' := by
    apply mul_left_cancel (a := μ (x' * y) y')
    calc μ (x' * y) y' * (μ (x * y) (x' * y') * (μ x y * μ x' y' * μ x' y))
        = (μ x y * μ (x * y) (x' * y')) * (μ x' y * μ (x' * y) y') * μ x' y' := by ac_rfl
      _ = (μ x (x' * (y * y')) * μ y (x' * y')) * (μ x' (y * y') * μ y y') * μ x' y' := by
            rw [← c1, ← c3]
      _ = (μ x (x' * (y * y')) * μ x' (y * y')) * (μ y (x' * y') * μ x' y') * μ y y' := by ac_rfl
      _ = (μ x x' * μ (x * x') (y * y')) * (μ y x' * μ (x' * y) y') * μ y y' := by rw [c4, c2]
      _ = μ (x' * y) y' * (μ (x * x') (y * y') * μ x x' * μ y y' * μ y x') := by ac_rfl
  simp only [MonoidTwoCocycle.mul_apply, coboundary_apply, Prod.fst_mul, Prod.snd_mul,
    cocycleProd_apply, restrictLeft_apply, restrictRight_apply, pairingRightCocycle_apply,
    BimultPairing.inv_apply, yamazakiPairing_apply, inv_div]
  rw [← hxy, ← hx'y', hxx', hyy']
  change μ (x * y) (x' * y') =
      ((μ x y)⁻¹ * (μ x' y')⁻¹ / (μ (x * x') (y * y'))⁻¹) *
        ((μ x x' * μ y y') * (μ y x' / μ x' y))
  rw [← mul_inv, div_inv_eq_mul, inv_mul_eq_div, ← mul_div_assoc (μ x x' * μ y y'),
    div_mul_div_comm]
  exact eq_div_of_mul_eq' (by simpa only [mul_assoc] using key)

/-- Explicit coboundary relation between `pairingLeftCocycle α` and `pairingRightCocycle α⁻¹`. -/
theorem pairingLeftCocycle_eq_coboundary_mul_pairingRightCocycle (α : BimultPairing S T Γ) :
    pairingLeftCocycle α =
      coboundary (fun p : S × T ↦ (α p.1 p.2)⁻¹) (by simp) * pairingRightCocycle α⁻¹ := by
  ext ⟨s, t⟩ ⟨s', t'⟩
  simp only [pairingLeftCocycle_apply, MonoidTwoCocycle.mul_apply, coboundary_apply,
    Prod.fst_mul, Prod.snd_mul, pairingRightCocycle_apply, BimultPairing.inv_apply,
    α.map_mul_left, α.map_mul_right]
  rw [← mul_inv, div_inv_eq_mul, inv_mul_eq_div, div_mul_eq_mul_div]
  apply eq_div_of_mul_eq'
  calc α s t' * (α s t * α s' t')
      = α s t * α s t' * ((α s' t * (α s' t)⁻¹) * α s' t') := by
          rw [mul_inv_cancel, one_mul]; ac_rfl
    _ = α s t * α s t' * (α s' t * α s' t') * (α s' t)⁻¹ := by ac_rfl

/-- Explicit coboundary factorization of an arbitrary normalized 2-cocycle `μ` on `S × T` in terms
of `restrictLeft μ`, `restrictRight μ`, and `pairingLeftCocycle (yamazakiPairing μ)`. -/
theorem eq_coboundary_mul_pairingLeftCocycle (μ : MonoidTwoCocycle (S × T) Γ) :
    μ = coboundary (fun p : S × T ↦ (μ (1, p.2) (p.1, 1))⁻¹)
        (inv_eq_one.mpr (μ.apply_one_left (1, 1))) *
      (cocycleProd (restrictLeft μ) (restrictRight μ) *
        pairingLeftCocycle (yamazakiPairing μ)) := by
  have h0 : (μ (1, 1) (1, 1))⁻¹ = 1 := inv_eq_one.mpr (μ.apply_one_left (1, 1))
  have h1 := eq_coboundary_mul_pairingRightCocycle μ
  have h2 := pairingLeftCocycle_eq_coboundary_mul_pairingRightCocycle (yamazakiPairing μ)
  have hc :
      coboundary (fun p : S × T ↦ (μ (p.1, 1) (1, p.2))⁻¹) h0 =
        coboundary (fun p : S × T ↦ (μ (1, p.2) (p.1, 1))⁻¹) h0 *
          coboundary (fun p : S × T ↦ (yamazakiPairing μ p.1 p.2)⁻¹) (by simp) := by
    rw [← coboundary_mul]
    congr 1
    ext ⟨s, t⟩
    simp only [Pi.mul_apply, yamazakiPairing_apply]
    rw [inv_div, div_eq_mul_inv, inv_mul_cancel_left]
  calc
    μ = coboundary (fun p : S × T ↦ (μ (p.1, 1) (1, p.2))⁻¹) h0 *
          (cocycleProd (restrictLeft μ) (restrictRight μ) *
            pairingRightCocycle (yamazakiPairing μ)⁻¹) := h1
    _ = coboundary (fun p : S × T ↦ (μ (1, p.2) (p.1, 1))⁻¹) h0 *
          (cocycleProd (restrictLeft μ) (restrictRight μ) *
            (coboundary (fun p : S × T ↦ (yamazakiPairing μ p.1 p.2)⁻¹) (by simp) *
              pairingRightCocycle (yamazakiPairing μ)⁻¹)) := by
          rw [hc]; ac_rfl
    _ = coboundary (fun p : S × T ↦ (μ (1, p.2) (p.1, 1))⁻¹) h0 *
          (cocycleProd (restrictLeft μ) (restrictRight μ) *
            pairingLeftCocycle (yamazakiPairing μ)) := by
          rw [← h2]

/-- Every normalized 2-cocycle `μ` on `S × T` is cohomologous to
`cocycleProd (restrictLeft μ) (restrictRight μ) * pairingLeftCocycle (yamazakiPairing μ)`. -/
theorem isCohomologous_cocycleProd_mul_pairingLeftCocycle (μ : MonoidTwoCocycle (S × T) Γ) :
    IsCohomologous μ
      (cocycleProd (restrictLeft μ) (restrictRight μ) *
        pairingLeftCocycle (yamazakiPairing μ)) := by
  rw [IsCohomologous]
  conv_lhs => rw [eq_coboundary_mul_pairingLeftCocycle μ]
  simp [map_mul]

/-- Every normalized 2-cocycle `μ` on `S × T` is cohomologous to
`cocycleProd (restrictLeft μ) (restrictRight μ) * pairingRightCocycle (yamazakiPairing μ)⁻¹`. -/
theorem isCohomologous_cocycleProd_mul_pairingRightCocycle (μ : MonoidTwoCocycle (S × T) Γ) :
    IsCohomologous μ
      (cocycleProd (restrictLeft μ) (restrictRight μ) *
        pairingRightCocycle (yamazakiPairing μ)⁻¹) := by
  rw [IsCohomologous]
  conv_lhs => rw [eq_coboundary_mul_pairingRightCocycle μ]
  simp [map_mul]

/-- The Yamazaki pairing descended to second cohomology `H²(S × T, Γ) →* P(S, T, Γ)`. -/
@[expose]
def yamazakiCohomologyPairing :
    MonoidSecondCohomology (S × T) Γ →* BimultPairing S T Γ :=
  QuotientGroup.lift (coboundarySubgroup (S × T) Γ) yamazakiPairing (by
    rintro _ ⟨h, hh, rfl⟩
    exact MonoidHom.mem_ker.mpr (yamazakiPairing_coboundary h hh))

@[simp, grind =]
theorem yamazakiCohomologyPairing_mk (μ : MonoidTwoCocycle (S × T) Γ) :
    yamazakiCohomologyPairing (cohomologyMk μ) = yamazakiPairing μ := rfl

/-- Cohomologous 2-cocycles on `S × T` have equal Yamazaki pairings. -/
theorem IsCohomologous.yamazakiPairing_eq {μ ν : MonoidTwoCocycle (S × T) Γ}
    (h : IsCohomologous μ ν) : yamazakiPairing μ = yamazakiPairing ν :=
  congrArg yamazakiCohomologyPairing h

/-- The Yamazaki multiplicative isomorphism
`H²(S × T, Γ) ≃* H²(S, Γ) × H²(T, Γ) × P(S, T, Γ)` for arbitrary multiplicative monoids `S`, `T`
and commutative group `Γ`. -/
@[expose]
def yamazakiCohomologyEquiv :
    MonoidSecondCohomology (S × T) Γ ≃*
      MonoidSecondCohomology S Γ × MonoidSecondCohomology T Γ × BimultPairing S T Γ where
  toFun :=
    (secondCohomologyComap (MonoidHom.inl S T)).prod
      ((secondCohomologyComap (MonoidHom.inr S T)).prod yamazakiCohomologyPairing)
  invFun q := cohomologyProd (q.1, q.2.1) * cohomologyMk (pairingLeftCocycle q.2.2)
  left_inv c := by
    induction c using MonoidSecondCohomology.induction_on with
    | h μ =>
      change cohomologyProd (cohomologyMk (restrictLeft μ), cohomologyMk (restrictRight μ)) *
          cohomologyMk (pairingLeftCocycle (yamazakiPairing μ)) = cohomologyMk μ
      rw [cohomologyProd_mk, ← map_mul]
      exact (isCohomologous_cocycleProd_mul_pairingLeftCocycle μ).symm
  right_inv := by
    rintro ⟨c₁, c₂, α⟩
    induction c₁ using MonoidSecondCohomology.induction_on with
    | h ν =>
      induction c₂ using MonoidSecondCohomology.induction_on with
      | h ξ =>
        change (secondCohomologyComap (MonoidHom.inl S T)
            (cohomologyMk (cocycleProd ν ξ * pairingLeftCocycle α)),
          secondCohomologyComap (MonoidHom.inr S T)
            (cohomologyMk (cocycleProd ν ξ * pairingLeftCocycle α)),
          yamazakiCohomologyPairing
            (cohomologyMk (cocycleProd ν ξ * pairingLeftCocycle α))) =
          (cohomologyMk ν, cohomologyMk ξ, α)
        simp only [secondCohomologyComap_mk, yamazakiCohomologyPairing_mk]
        change (cohomologyMk (restrictLeft (cocycleProd ν ξ * pairingLeftCocycle α)),
            cohomologyMk (restrictRight (cocycleProd ν ξ * pairingLeftCocycle α)),
            yamazakiPairing (cocycleProd ν ξ * pairingLeftCocycle α)) =
          (cohomologyMk ν, cohomologyMk ξ, α)
        simp [map_mul]
  map_mul' := map_mul _

@[simp, grind =]
theorem yamazakiCohomologyEquiv_mk (μ : MonoidTwoCocycle (S × T) Γ) :
    yamazakiCohomologyEquiv (cohomologyMk μ) =
      (cohomologyMk (restrictLeft μ), cohomologyMk (restrictRight μ), yamazakiPairing μ) := rfl

@[simp, grind =]
theorem yamazakiCohomologyEquiv_symm_mk
    (ν : MonoidTwoCocycle S Γ) (ξ : MonoidTwoCocycle T Γ) (α : BimultPairing S T Γ) :
    yamazakiCohomologyEquiv.symm (cohomologyMk ν, cohomologyMk ξ, α) =
      cohomologyMk (cocycleProd ν ξ * pairingLeftCocycle α) := rfl

/-- If the Yamazaki pairing of `μ ∈ Z²(S × T, Γ)` is trivial, then `μ` is cohomologous to the
direct product `cocycleProd (restrictLeft μ) (restrictRight μ)`. -/
theorem isCohomologous_restrictLeft_prod_restrictRight_of_yamazakiPairing_eq_one
    {μ : MonoidTwoCocycle (S × T) Γ} (h : yamazakiPairing μ = 1) :
    IsCohomologous μ (cocycleProd (restrictLeft μ) (restrictRight μ)) := by
  have hc := isCohomologous_cocycleProd_mul_pairingLeftCocycle μ
  rwa [h, map_one, mul_one] at hc

/-- A normalized 2-cocycle `μ ∈ Z²(S × T, Γ)` is factorizable if and only if its Yamazaki
bimultiplicative pairing `yamazakiPairing μ` is equal to `1`. -/
theorem isFactorizable_iff_yamazakiPairing_eq_one (μ : MonoidTwoCocycle (S × T) Γ) :
    IsFactorizable μ ↔ yamazakiPairing μ = 1 :=
  ⟨fun ⟨_, _, h⟩ ↦ by rw [h.yamazakiPairing_eq, yamazakiPairing_cocycleProd],
    fun h ↦ ⟨restrictLeft μ, restrictRight μ,
      isCohomologous_restrictLeft_prod_restrictRight_of_yamazakiPairing_eq_one h⟩⟩

end Yamazaki

/-! ### Abelian cocycles and antisymmetric pairings on commutative monoids -/

/-- An antisymmetric bimultiplicative pairing `b : S → S → Γ` on a multiplicative monoid `S` with
values in a multiplicative commutative group `Γ`, satisfying `b x x = 1` and
`b x y * b y x = 1`. -/
structure AntisymPairing (S Γ : Type*) [Monoid S] [CommGroup Γ] extends BimultPairing S S Γ where
  /-- Diagonal vanishing `b x x = 1`. -/
  diag_eq_one' (x : S) : toFun x x = 1
  /-- Multiplicative antisymmetry `b x y * b y x = 1`. -/
  mul_swap_eq_one' (x y : S) : toFun x y * toFun y x = 1

namespace AntisymPairing

variable {S S' Γ : Type*} [Monoid S] [Monoid S'] [CommGroup Γ]

/-- Coercion of an antisymmetric bimultiplicative pairing to `S → S → Γ`. -/
instance instCoeFun : CoeFun (AntisymPairing S Γ) (fun _ ↦ S → S → Γ) :=
  ⟨fun b ↦ b.toFun⟩

/-- Two antisymmetric bimultiplicative pairings are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {a b : AntisymPairing S Γ} (h : ∀ x y : S, a x y = b x y) : a = b := by
  cases a; cases b; simp only [mk.injEq]; ext x y; exact h x y

/-- Left multiplicativity `b (x * x') y = b x y * b x' y`. -/
theorem map_mul_left (b : AntisymPairing S Γ) (x x' y : S) :
    b (x * x') y = b x y * b x' y := b.map_mul_left' x x' y

/-- Right multiplicativity `b x (y * y') = b x y * b x y'`. -/
theorem map_mul_right (b : AntisymPairing S Γ) (x y y' : S) :
    b x (y * y') = b x y * b x y' := b.map_mul_right' x y y'

/-- Left identity vanishing `b 1 y = 1`. -/
@[grind =]
theorem map_one_left (b : AntisymPairing S Γ) (y : S) : b 1 y = 1 :=
  b.toBimultPairing.map_one_left y

/-- Right identity vanishing `b x 1 = 1`. -/
@[grind =]
theorem map_one_right (b : AntisymPairing S Γ) (x : S) : b x 1 = 1 :=
  b.toBimultPairing.map_one_right x

@[simp, grind =]
theorem diag_eq_one (b : AntisymPairing S Γ) (x : S) : b x x = 1 := b.diag_eq_one' x

/-- Multiplicative antisymmetry `b x y * b y x = 1`. -/
theorem mul_swap_eq_one (b : AntisymPairing S Γ) (x y : S) : b x y * b y x = 1 :=
  b.mul_swap_eq_one' x y

/-- Swapping arguments in an antisymmetric pairing inverts the value: `(b x y)⁻¹ = b y x`. -/
theorem inv_eq_swap (b : AntisymPairing S Γ) (x y : S) : (b x y)⁻¹ = b y x :=
  inv_eq_of_mul_eq_one_right (b.mul_swap_eq_one x y)

/-- Antisymmetric bimultiplicative pairings `P_{a.s.}(S, Γ)` form a commutative group under
pointwise multiplication. -/
instance instCommGroup : CommGroup (AntisymPairing S Γ) where
  one := ⟨1, fun _ ↦ rfl, fun _ _ ↦ mul_one 1⟩
  mul a b := ⟨a.toBimultPairing * b.toBimultPairing, by simp, fun x y ↦ by
    change (a x y * b x y) * (a y x * b y x) = 1
    calc (a x y * b x y) * (a y x * b y x) = (a x y * a y x) * (b x y * b y x) := by ac_rfl
      _ = 1 := by rw [a.mul_swap_eq_one, b.mul_swap_eq_one, mul_one]⟩
  inv b := ⟨b.toBimultPairing⁻¹, by simp, fun x y ↦ by
    change (b x y)⁻¹ * (b y x)⁻¹ = 1
    rw [← mul_inv, b.mul_swap_eq_one, inv_one]⟩
  div a b := ⟨a.toBimultPairing / b.toBimultPairing, by simp, fun x y ↦ by
    change (a x y / b x y) * (a y x / b y x) = 1
    rw [div_mul_div_comm, a.mul_swap_eq_one, b.mul_swap_eq_one, one_div_one]⟩
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _
  mul_comm _ _ := by ext; exact mul_comm _ _
  div_eq_mul_inv _ _ := by ext; exact div_eq_mul_inv _ _

@[simp, grind =]
theorem one_apply (x y : S) : (1 : AntisymPairing S Γ) x y = 1 := rfl

@[simp, grind =]
theorem mul_apply (a b : AntisymPairing S Γ) (x y : S) : (a * b) x y = a x y * b x y := rfl

@[simp, grind =]
theorem inv_apply (b : AntisymPairing S Γ) (x y : S) : b⁻¹ x y = (b x y)⁻¹ := rfl

@[simp, grind =]
theorem div_apply (a b : AntisymPairing S Γ) (x y : S) : (a / b) x y = a x y / b x y := rfl

/-- Evaluation `(x, y) ↦ b x y` as a group homomorphism `P_{a.s.}(S, Γ) →* Γ`. -/
@[expose]
def evalHom (x y : S) : AntisymPairing S Γ →* Γ where
  toFun b := b x y
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem evalHom_apply (x y : S) (b : AntisymPairing S Γ) : evalHom x y b = b x y := rfl

@[simp, grind =]
theorem pow_apply (b : AntisymPairing S Γ) (n : ℕ) (x y : S) : (b ^ n) x y = b x y ^ n :=
  (evalHom x y).map_pow b n

@[simp, grind =]
theorem zpow_apply (b : AntisymPairing S Γ) (n : ℤ) (x y : S) : (b ^ n) x y = b x y ^ n :=
  (evalHom x y).map_zpow b n

/-- Contravariant pullback `P_{a.s.}(S, Γ) →* P_{a.s.}(S', Γ)` along a monoid homomorphism
`f : S' →* S`. -/
@[expose]
def comap (f : S' →* S) : AntisymPairing S Γ →* AntisymPairing S' Γ where
  toFun b := ⟨BimultPairing.comap f f b.toBimultPairing,
    fun x' ↦ b.diag_eq_one (f x'), fun x' y' ↦ b.mul_swap_eq_one (f x') (f y')⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem comap_apply (f : S' →* S) (b : AntisymPairing S Γ) (x' y' : S') :
    comap f b x' y' = b (f x') (f y') := rfl

/-- Multiplicative isomorphism `P_{a.s.}(S, Γ) ≃* P_{a.s.}(S', Γ)` induced by a monoid
isomorphism `e : S' ≃* S`. -/
@[expose]
def congr (e : S' ≃* S) : AntisymPairing S Γ ≃* AntisymPairing S' Γ where
  toFun := comap e.toMonoidHom
  invFun := comap e.symm.toMonoidHom
  left_inv b := by ext x y; simp
  right_inv b := by ext x' y'; simp
  map_mul' := map_mul _

@[simp, grind =]
theorem congr_apply (e : S' ≃* S) (b : AntisymPairing S Γ) (x' y' : S') :
    congr e b x' y' = b (e x') (e y') := rfl

@[simp, grind =]
theorem congr_symm_apply (e : S' ≃* S) (b : AntisymPairing S' Γ) (x y : S) :
    (congr e).symm b x y = b (e.symm x) (e.symm y) := rfl

end AntisymPairing

section AbelianCocycles

variable {S T Γ : Type*} [CommMonoid S] [CommMonoid T] [CommGroup Γ]

/-- The antisymmetrization homomorphism `β : Z²(S, Γ) →* P_{a.s.}(S, Γ)` on a commutative monoid
`S`, sending a cocycle `μ` to `β_μ(x, y) = μ x y / μ y x`. -/
@[expose]
def antisymMap : MonoidTwoCocycle S Γ →* AntisymPairing S Γ where
  toFun μ :=
    { toFun := fun x y ↦ μ x y / μ y x
      map_mul_left' := by
        intro x x' y
        exact div_swap_mul_left μ (mul_comm x y) (mul_comm x' y)
      map_mul_right' := by
        intro x y y'
        exact div_swap_mul_right μ (mul_comm y x) (mul_comm y' x)
      diag_eq_one' := by intro x; exact div_self' (μ x x)
      mul_swap_eq_one' := by intro x y; rw [div_mul_div_cancel', div_self'] }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [div_mul_div_comm]

@[simp, grind =]
theorem antisymMap_apply (μ : MonoidTwoCocycle S Γ) (x y : S) :
    antisymMap μ x y = μ x y / μ y x := rfl

@[simp]
theorem antisymMap_coboundary (h : S → Γ) (hh : h 1 = 1) :
    antisymMap (coboundary h hh) = 1 := by
  ext x y; simp [mul_comm x y, mul_comm (h x) (h y)]

/-- The antisymmetrization homomorphism descended to second cohomology
`H²(S, Γ) →* P_{a.s.}(S, Γ)` on a commutative monoid `S`. -/
@[expose]
def antisymCohomologyHom : MonoidSecondCohomology S Γ →* AntisymPairing S Γ :=
  QuotientGroup.lift (coboundarySubgroup S Γ) antisymMap (by
    rintro _ ⟨h, hh, rfl⟩
    exact MonoidHom.mem_ker.mpr (antisymMap_coboundary h hh))

@[simp, grind =]
theorem antisymCohomologyHom_mk (μ : MonoidTwoCocycle S Γ) :
    antisymCohomologyHom (cohomologyMk μ) = antisymMap μ := rfl

/-- A normalized 2-cocycle `μ` on a commutative monoid `S` is abelian (symmetric) if
`μ x y = μ y x` for all `x, y ∈ S`. -/
@[expose]
def IsAbelianCocycle (μ : MonoidTwoCocycle S Γ) : Prop :=
  ∀ x y : S, μ x y = μ y x

end AbelianCocycles

namespace MonoidTwoCocycle

export Papers.arxiv_2501_08942 (IsCohomologous IsFactorizable IsAbelianCocycle)

end MonoidTwoCocycle

section AbelianCohomology

variable {S T Γ : Type*} [CommMonoid S] [CommMonoid T] [CommGroup Γ]

/-- A 2-cocycle on a commutative monoid is abelian if and only if its antisymmetrization pairing
is trivial. -/
theorem isAbelianCocycle_iff_antisymMap_eq_one {μ : MonoidTwoCocycle S Γ} :
    μ.IsAbelianCocycle ↔ antisymMap μ = 1 := by
  simp only [IsAbelianCocycle, AntisymPairing.ext_iff, antisymMap_apply, AntisymPairing.one_apply,
    div_eq_one]

/-- Every coboundary on a commutative monoid is an abelian 2-cocycle. -/
theorem IsAbelianCocycle.of_coboundary (h : S → Γ) (hh : h 1 = 1) :
    (coboundary h hh).IsAbelianCocycle :=
  isAbelianCocycle_iff_antisymMap_eq_one.mpr (antisymMap_coboundary h hh)

/-- Being an abelian cocycle is invariant under cohomology equivalence. -/
theorem IsCohomologous.isAbelianCocycle_iff {μ ν : MonoidTwoCocycle S Γ}
    (h : IsCohomologous μ ν) : μ.IsAbelianCocycle ↔ ν.IsAbelianCocycle := by
  have hβ : antisymMap μ = antisymMap ν := congrArg antisymCohomologyHom h
  rw [isAbelianCocycle_iff_antisymMap_eq_one, isAbelianCocycle_iff_antisymMap_eq_one, hβ]

/-- Pulling back an abelian 2-cocycle along a monoid homomorphism yields an abelian 2-cocycle. -/
theorem IsAbelianCocycle.comap {S' : Type*} [CommMonoid S'] {μ : MonoidTwoCocycle S Γ}
    (hμ : μ.IsAbelianCocycle) (f : S' →* S) : (μ.comap f).IsAbelianCocycle :=
  fun x y ↦ hμ (f x) (f y)

/-- Restricting an abelian 2-cocycle on `S × T` to `S` yields an abelian 2-cocycle. -/
theorem IsAbelianCocycle.restrictLeft {μ : MonoidTwoCocycle (S × T) Γ}
    (hμ : μ.IsAbelianCocycle) : (restrictLeft μ).IsAbelianCocycle :=
  fun s s' ↦ hμ (s, 1) (s', 1)

/-- Restricting an abelian 2-cocycle on `S × T` to `T` yields an abelian 2-cocycle. -/
theorem IsAbelianCocycle.restrictRight {μ : MonoidTwoCocycle (S × T) Γ}
    (hμ : μ.IsAbelianCocycle) : (restrictRight μ).IsAbelianCocycle :=
  fun t t' ↦ hμ (1, t) (1, t')

/-- Any abelian 2-cocycle on `S × T` has trivial Yamazaki pairing. -/
theorem IsAbelianCocycle.yamazakiPairing_eq_one {μ : MonoidTwoCocycle (S × T) Γ}
    (hμ : μ.IsAbelianCocycle) : yamazakiPairing μ = 1 := by
  ext s t; simp [hμ (s, 1) (1, t)]

/-- The direct product of two abelian 2-cocycles is an abelian 2-cocycle. -/
theorem IsAbelianCocycle.cocycleProd {ν : MonoidTwoCocycle S Γ} {ξ : MonoidTwoCocycle T Γ}
    (hν : ν.IsAbelianCocycle) (hξ : ξ.IsAbelianCocycle) :
    (cocycleProd ν ξ).IsAbelianCocycle :=
  fun p q ↦ by simp [hν p.1 q.1, hξ p.2 q.2]

end AbelianCohomology

/-- The subgroup `H²_{abel}(S, Γ) ≤ H²(S, Γ)` of abelian cohomology classes on a commutative
monoid `S`, defined as those cohomology classes containing at least one abelian 2-cocycle. -/
@[expose]
def abelianCohomologySubgroup (S Γ : Type*) [CommMonoid S] [CommGroup Γ] :
    Subgroup (MonoidSecondCohomology S Γ) where
  carrier := { c | ∃ μ : MonoidTwoCocycle S Γ, μ.IsAbelianCocycle ∧ cohomologyMk μ = c }
  one_mem' := ⟨1, fun _ _ ↦ rfl, map_one cohomologyMk⟩
  mul_mem' := by
    rintro _ _ ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩
    exact ⟨μ * ν, fun x y ↦ by simp [hμ x y, hν x y], map_mul cohomologyMk μ ν⟩
  inv_mem' := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ⁻¹, fun x y ↦ by simp [hμ x y], map_inv cohomologyMk μ⟩

section AbelianCohomologyAPI

variable {S T Γ : Type*} [CommMonoid S] [CommMonoid T] [CommGroup Γ]

/-- A cohomology class `[μ]` belongs to `H²_{abel}(S, Γ)` if and only if `μ` is abelian. -/
@[simp]
theorem cohomologyMk_mem_abelianCohomologySubgroup_iff {μ : MonoidTwoCocycle S Γ} :
    cohomologyMk μ ∈ abelianCohomologySubgroup S Γ ↔ μ.IsAbelianCocycle :=
  ⟨fun ⟨_, hν, hEq⟩ ↦ (IsCohomologous.isAbelianCocycle_iff hEq).mp hν, fun hμ ↦ ⟨μ, hμ, rfl⟩⟩

/-- Exactness at the middle term of `H²_{abel}(S, Γ) ↪ H²(S, Γ) → P_{a.s.}(S, Γ)`: the kernel of
the antisymmetrization homomorphism on cohomology is `abelianCohomologySubgroup S Γ`. -/
theorem ker_antisymCohomologyHom :
    (antisymCohomologyHom (S := S) (Γ := Γ)).ker = abelianCohomologySubgroup S Γ := by
  ext c
  induction c using MonoidSecondCohomology.induction_on with
  | h μ =>
    rw [MonoidHom.mem_ker, antisymCohomologyHom_mk, cohomologyMk_mem_abelianCohomologySubgroup_iff,
      isAbelianCocycle_iff_antisymMap_eq_one]

/-- For commutative monoids `S` and `T`, the cohomology restriction homomorphism induces a
multiplicative isomorphism `H²_{abel}(S × T, Γ) ≃* H²_{abel}(S, Γ) × H²_{abel}(T, Γ)`. -/
@[expose]
def abelianCohomologyProdEquiv :
    abelianCohomologySubgroup (S × T) Γ ≃*
      abelianCohomologySubgroup S Γ × abelianCohomologySubgroup T Γ where
  toFun x :=
    (⟨(restrictCohomology x.1).1, by
        rcases x with ⟨_, μ, hμ, rfl⟩; simp [hμ.restrictLeft]⟩,
      ⟨(restrictCohomology x.1).2, by
        rcases x with ⟨_, μ, hμ, rfl⟩; simp [hμ.restrictRight]⟩)
  invFun y :=
    ⟨cohomologyProd (y.1.1, y.2.1), by
      rcases y with ⟨⟨_, ν, hν, rfl⟩, ⟨_, ξ, hξ, rfl⟩⟩
      simp [hν.cocycleProd hξ]⟩
  left_inv := by
    rintro ⟨_, μ, hμ, rfl⟩
    apply Subtype.ext
    simp only [restrictCohomology_mk, cohomologyProd_mk]
    exact (isCohomologous_restrictLeft_prod_restrictRight_of_yamazakiPairing_eq_one
      hμ.yamazakiPairing_eq_one).symm
  right_inv := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    have hprod := restrictCohomology_cohomologyProd (c₁, c₂)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hprod))
      (Subtype.ext (congrArg Prod.snd hprod))
  map_mul' x y := by
    have hmul := map_mul restrictCohomology x.1 y.1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hmul))
      (Subtype.ext (congrArg Prod.snd hmul))

@[simp]
theorem abelianCohomologyProdEquiv_fst_coe (x : abelianCohomologySubgroup (S × T) Γ) :
    ((abelianCohomologyProdEquiv x).1 : MonoidSecondCohomology S Γ) =
      (restrictCohomology (x : MonoidSecondCohomology (S × T) Γ)).1 := rfl

@[simp]
theorem abelianCohomologyProdEquiv_snd_coe (x : abelianCohomologySubgroup (S × T) Γ) :
    ((abelianCohomologyProdEquiv x).2 : MonoidSecondCohomology T Γ) =
      (restrictCohomology (x : MonoidSecondCohomology (S × T) Γ)).2 := rfl

@[simp]
theorem abelianCohomologyProdEquiv_symm_coe
    (y : abelianCohomologySubgroup S Γ × abelianCohomologySubgroup T Γ) :
    ((abelianCohomologyProdEquiv.symm y : abelianCohomologySubgroup (S × T) Γ) :
        MonoidSecondCohomology (S × T) Γ) = cohomologyProd (y.1.1, y.2.1) := rfl

end AbelianCohomologyAPI

end Papers.arxiv_2501_08942
