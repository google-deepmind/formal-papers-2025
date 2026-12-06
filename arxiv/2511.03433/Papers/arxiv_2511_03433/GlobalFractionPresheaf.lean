module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvid Siqveland, "Categorical construction
   of Schemes", arXiv:2511.03433 (v1), https://arxiv.org/abs/2511.03433v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Global Fraction Presheaf and Sheafness Criterion on Affine Spectra

This module formalizes the affine spectrum constructions from Section 3 of Arvid Siqveland,
*Categorical construction of Schemes* (`arXiv:2511.03433v1`), on canonical `Mathlib` carriers.

Given a commutative ring $A$, we equip $X = \mathrm{Spec}\,A$
(`AlgebraicGeometry.PrimeSpectrum.Top A`) with its Zariski topology, verify the universal property
of the prime localizations $\rho_{\mathfrak{p}} : A \to A_{\mathfrak{p}}$
(`Localization.AtPrime`), construct the ambient product sheaf
$\tilde{O}_X(U) = \prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$, and define the global fraction
presheaf $O_X(U) \subseteq \tilde{O}_X(U)$ generated as a subring by the diagonal image $\rho(A)$
together with inverses $\rho(a)^{-1}$ of all diagonally invertible elements.

We establish the single-fraction characterization of $O_X(U)$, formalize the paper's explicit
annihilator and radical proof that $O_X(D(f)) \simeq A_f$ for every $f \in A$, prove that the
stalk $(O_X)_{\mathfrak{p}}$ is canonically isomorphic to $A_{\mathfrak{p}}$, and construct the
canonical presheaf morphism from $O_X$ to `AlgebraicGeometry.Spec.structureSheaf A`, showing it
is an isomorphism on all basic opens $D(f)$ and on all stalks unconditionally.

Finally, we prove both sides of the sheafness analysis for $O_X$: on the subring
`EventuallyConstZMod2` of eventually constant sequences $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$,
the presheaf $O_X$ fails the sheaf gluing axiom; we establish exact necessary and sufficient
characterizations (`isSheaf_globalFractionPresheaf_iff_isIso` and
`isSheaf_globalFractionPresheaf_iff_exists_const`); we prove the sufficient criterion for
principal ideal rings (`isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing`); and we show
that principal ideal rings do not exhaust the rings for which $O_X$ is a sheaf
(`exists_non_isPrincipalIdealRing_isSheaf_globalFractionPresheaf`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03433.primeLocalizationMap` and
  `Papers.arxiv_2511_03433.primeLocalizationMap_universal`: the canonical prime localization
  homomorphism $\rho_{\mathfrak{p}} : A \to A_{\mathfrak{p}}$ and its universal property.
* `Papers.arxiv_2511_03433.ambientProductPresheaf` and
  `Papers.arxiv_2511_03433.ambientProductSheaf`: the ambient product sheaf $\tilde{O}_X$.
* `Papers.arxiv_2511_03433.diagLocalizationMap` and
  `Papers.arxiv_2511_03433.globalFractionSubring`: the diagonal localization map $\rho$ and
  subring $O_X(U) \subseteq \tilde{O}_X(U)$.
* `Papers.arxiv_2511_03433.mem_globalFractionSubring_iff`: single-fraction representation
  $x = \rho(a)\rho(f)^{-1}$ of elements of $O_X(U)$.
* `Papers.arxiv_2511_03433.globalFractionPresheaf`,
  `Papers.arxiv_2511_03433.globalFractionToAmbient`, and
  `Papers.arxiv_2511_03433.globalFractionToStructurePresheaf`: the presheaf $O_X$ and its
  canonical morphisms to $\tilde{O}_X$ and `Spec.structureSheaf A`.
* `Papers.arxiv_2511_03433.globalFractionBasicOpenEquiv` and
  `Papers.arxiv_2511_03433.globalFractionBasicOpenIso`: the ring isomorphism
  $A_f \simeq O_X(D(f))$ proved via annihilator ideals and radicals.
* `Papers.arxiv_2511_03433.globalFractionStalkIso` and
  `Papers.arxiv_2511_03433.isIso_stalkFunctor_globalFractionToStructurePresheaf`: the stalk
  isomorphism $(O_X)_{\mathfrak{p}} \simeq A_{\mathfrak{p}}$ and stalkwise isomorphism with
  `Spec.structureSheaf A`.
* `Papers.arxiv_2511_03433.EventuallyConstZMod2` and
  `Papers.arxiv_2511_03433.not_isSheaf_globalFractionPresheaf_eventuallyConstZMod2`: genuine
  commutative ring counterexample showing $O_X$ need not be a sheaf in general.
* `Papers.arxiv_2511_03433.isSheaf_globalFractionPresheaf_iff_isIso` and
  `Papers.arxiv_2511_03433.isSheaf_globalFractionPresheaf_iff_exists_const`: exact necessary and
  sufficient characterizations of when $O_X$ is a sheaf.
* `Papers.arxiv_2511_03433.exists_basicOpen_eq_of_isPrincipalIdealRing`,
  `Papers.arxiv_2511_03433.isIso_globalFractionToStructurePresheaf_of_isPrincipalIdealRing`,
  `Papers.arxiv_2511_03433.isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing`, and
  `Papers.arxiv_2511_03433.exists_non_isPrincipalIdealRing_isSheaf_globalFractionPresheaf`:
  principal ideal ring sufficient condition and non-necessity witness.

## Source correspondence

* `S250.tex` (`arXiv:2511.03433v1`), Section 3, lines 85–98 and
  115–120.

## Formalization Notes

* In `S250.tex` (`arXiv:2511.03433v1`, Section 3, lines 94–98), it
  is asserted for an arbitrary commutative ring $A$ that $O_X$ is already a sheaf on
  $X = \mathrm{Spec}\,A$ because every element of $O_X(U)$ has the form $\rho(a)\rho(f)^{-1}$.
  Single-fraction representation on each open $U$ holds unconditionally
  (`mem_globalFractionSubring_iff`), but compatible local fractions on an infinite union of basic
  opens need not admit a common global representation $\rho(a)\rho(f)^{-1}$, as witnessed by
  `not_isSheaf_globalFractionPresheaf_eventuallyConstZMod2`. Exactly, $O_X$ is a sheaf if and
  only if every regular function on every open $U \subseteq \mathrm{Spec}\,A$ is a single global
  fraction $\rho(a)\rho(f)^{-1}$ with $U \subseteq D(f)$
  (`isSheaf_globalFractionPresheaf_iff_exists_const`). In particular, this holds whenever every
  open set is a single basic open $D(g)$ (`isSheaf_globalFractionPresheaf_of_forall_basicOpen`),
  which includes all principal ideal rings
  (`isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing`) as well as non-PIR 0-dimensional
  local rings such as `TrivSqZeroExt ℚ (Fin 2 → ℚ)`
  (`exists_non_isPrincipalIdealRing_isSheaf_globalFractionPresheaf`). For general
  commutative rings, passing to the associated sheaf $\mathcal{O}_X$ of $O_X$ recovers the
  standard structure sheaf because $O_X \to \mathcal{O}_X^{\mathrm{std}}$ is an isomorphism on all
  basic opens and stalks (`isIso_stalkFunctor_globalFractionToStructurePresheaf`).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace Papers.arxiv_2511_03433

universe u v

/-! ### Zariski topology and prime localizations -/

private theorem mem_zeroLocus_ideal_iff (A : Type u) [CommRing A] (𝔞 : Ideal A)
    (𝔭 : PrimeSpectrum A) :
    𝔭 ∈ PrimeSpectrum.zeroLocus (𝔞 : Set A) ↔ 𝔞 ≤ 𝔭.asIdeal := by
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

private theorem isClosed_zariski_iff (A : Type u) [CommRing A] (Z : Set (PrimeSpectrum A)) :
    IsClosed Z ↔ ∃ 𝔞 : Ideal A, Z = PrimeSpectrum.zeroLocus (𝔞 : Set A) :=
  PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z

private theorem mem_basicOpen_iff (A : Type u) [CommRing A] (f : A) (𝔭 : PrimeSpectrum A) :
    𝔭 ∈ PrimeSpectrum.basicOpen f ↔ f ∉ 𝔭.asIdeal :=
  PrimeSpectrum.mem_basicOpen f 𝔭

private theorem isBasis_zariski_basicOpens (A : Type u) [CommRing A] :
    Opens.IsBasis (Set.range (@PrimeSpectrum.basicOpen A _)) :=
  PrimeSpectrum.isBasis_basic_opens

/-- The canonical localization ring homomorphism $\rho_{\mathfrak{p}} : A \to A_{\mathfrak{p}}$
at a prime ideal $\mathfrak{p} \in \mathrm{Spec}\,A$. -/
@[expose]
def primeLocalizationMap (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum A) :
    A →+* Localization.AtPrime 𝔭.asIdeal :=
  algebraMap A (Localization.AtPrime 𝔭.asIdeal)

/-- Unapplied definitional equality for `primeLocalizationMap`. -/
theorem primeLocalizationMap_def (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum A) :
    primeLocalizationMap A 𝔭 = algebraMap A (Localization.AtPrime 𝔭.asIdeal) :=
  rfl

@[simp]
theorem primeLocalizationMap_apply (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum A) (a : A) :
    primeLocalizationMap A 𝔭 a = algebraMap A (Localization.AtPrime 𝔭.asIdeal) a :=
  rfl

/-- An element $a \in A$ becomes a unit under $\rho_{\mathfrak{p}} : A \to A_{\mathfrak{p}}$ if
and only if $a \notin \mathfrak{p}$. -/
theorem isUnit_primeLocalizationMap_iff (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum A)
    (a : A) :
    IsUnit (primeLocalizationMap A 𝔭 a) ↔ a ∉ 𝔭.asIdeal := by
  rw [primeLocalizationMap_apply]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔭.asIdeal) 𝔭.asIdeal a

/-- Universal property of $\rho_{\mathfrak{p}} : A \to A_{\mathfrak{p}}$: any ring homomorphism
$g : A \to R$ inverting all elements outside $\mathfrak{p}$ factors uniquely through
$A_{\mathfrak{p}}$. -/
theorem primeLocalizationMap_universal (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum A)
    {R : Type v} [CommRing R] (g : A →+* R) (hg : ∀ a ∉ 𝔭.asIdeal, IsUnit (g a)) :
    ∃! h : Localization.AtPrime 𝔭.asIdeal →+* R,
      h.comp (primeLocalizationMap A 𝔭) = g := by
  refine ⟨IsLocalization.lift (M := 𝔭.asIdeal.primeCompl) (g := g) fun y ↦ hg y.1 y.2, ?_, ?_⟩
  · rw [primeLocalizationMap_def]
    exact IsLocalization.lift_comp _
  · intro h hh
    apply IsLocalization.ringHom_ext 𝔭.asIdeal.primeCompl
    rw [← primeLocalizationMap_def, hh, primeLocalizationMap_def, IsLocalization.lift_comp]

/-! ### Ambient product sheaf $\tilde{O}_X$ -/

/-- The ambient product ring $\tilde{O}_X(U) = \prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$
over a Zariski open subset $U \subseteq \mathrm{Spec}\,A$. -/
abbrev ambientProductRing (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) : Type u :=
  ∀ 𝔭 : U, Localization.AtPrime 𝔭.1.asIdeal

/-- Restriction homomorphism $\tilde{O}_X(U) \to \tilde{O}_X(V)$ for $V \subseteq U$, given by
restricting dependent sequences of localizations to $\mathfrak{p} \in V$. -/
@[expose]
def ambientProductRestrict (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) :
    ambientProductRing A U →+* ambientProductRing A V where
  toFun s 𝔭 := s (i 𝔭)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem ambientProductRestrict_apply (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U)
    (s : ambientProductRing A U) (𝔭 : V) :
    ambientProductRestrict A i s 𝔭 = s (i 𝔭) :=
  rfl

@[simp]
theorem ambientProductRestrict_id (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    ambientProductRestrict A (𝟙 U) = RingHom.id (ambientProductRing A U) :=
  rfl

@[simp]
theorem ambientProductRestrict_comp (A : Type u) [CommRing A]
    {U V W : Opens (PrimeSpectrum.Top A)} (i : W ⟶ V) (j : V ⟶ U) :
    (ambientProductRestrict A i).comp (ambientProductRestrict A j) =
      ambientProductRestrict A (i ≫ j) :=
  rfl

/-- The ambient product presheaf $\tilde{O}_X$ of commutative rings on $\mathrm{Spec}\,A$, sending
$U \mapsto \prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$. -/
@[expose]
def ambientProductPresheaf (A : Type u) [CommRing A] :
    TopCat.Presheaf CommRingCat.{u} (PrimeSpectrum.Top A) where
  obj U := CommRingCat.of (ambientProductRing A (unop U))
  map i := CommRingCat.ofHom (ambientProductRestrict A i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional equality for `(ambientProductPresheaf A).obj (op U)`. -/
theorem ambientProductPresheaf_obj (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (ambientProductPresheaf A).obj (op U) = CommRingCat.of (ambientProductRing A U) :=
  rfl

@[simp]
theorem ambientProductPresheaf_map (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) :
    (ambientProductPresheaf A).map i.op = CommRingCat.ofHom (ambientProductRestrict A i) :=
  rfl

/-- The ambient product presheaf $\tilde{O}_X$ satisfies the sheaf gluing condition for every
commutative ring $A$. -/
theorem isSheaf_ambientProductPresheaf (A : Type u) [CommRing A] :
    (ambientProductPresheaf A).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hcpt
  classical
  let U : Opens (PrimeSpectrum.Top A) := ⨆ k, V k
  let idx : ∀ 𝔭 : U, ι := fun 𝔭 ↦ (Opens.mem_iSup.mp 𝔭.2).choose
  have hidx : ∀ 𝔭 : U, 𝔭.1 ∈ V (idx 𝔭) :=
    fun 𝔭 ↦ (Opens.mem_iSup.mp 𝔭.2).choose_spec
  refine ⟨fun 𝔭 ↦ sf (idx 𝔭) ⟨𝔭.1, hidx 𝔭⟩, ?_, ?_⟩
  · intro k
    funext 𝔮
    let 𝔭 : U := ⟨𝔮.1, Opens.mem_iSup.mpr ⟨k, 𝔮.2⟩⟩
    exact congr_fun (hcpt (idx 𝔭) k) ⟨𝔮.1, ⟨hidx 𝔭, 𝔮.2⟩⟩
  · intro t ht
    funext 𝔭
    exact congr_fun (ht (idx 𝔭)) ⟨𝔭.1, hidx 𝔭⟩

/-- The bundled sheaf $\tilde{\mathcal{O}}_X$ of dependent localization sequences
$\prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$ on $\mathrm{Spec}\,A$. -/
@[expose]
def ambientProductSheaf (A : Type u) [CommRing A] :
    TopCat.Sheaf CommRingCat.{u} (PrimeSpectrum.Top A) :=
  ⟨ambientProductPresheaf A, isSheaf_ambientProductPresheaf A⟩

@[simp]
theorem ambientProductSheaf_presheaf (A : Type u) [CommRing A] :
    (ambientProductSheaf A).presheaf = ambientProductPresheaf A :=
  rfl

/-! ### Diagonal map $\rho$ and global fraction presheaf $O_X$ -/

/-- The diagonal localization ring homomorphism
$\rho : A \to \prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$ on a Zariski open subset
$U \subseteq \mathrm{Spec}\,A$. -/
@[expose]
def diagLocalizationMap (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    A →+* ambientProductRing A U :=
  RingHom.pi fun 𝔭 ↦ primeLocalizationMap A 𝔭.1

/-- Unapplied definitional equality for `diagLocalizationMap`. -/
theorem diagLocalizationMap_def (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    diagLocalizationMap A U = RingHom.pi fun 𝔭 ↦ primeLocalizationMap A 𝔭.1 :=
  rfl

@[simp]
theorem diagLocalizationMap_apply (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A))
    (a : A) (𝔭 : U) :
    diagLocalizationMap A U a 𝔭 = algebraMap A (Localization.AtPrime 𝔭.1.asIdeal) a :=
  rfl

@[simp]
theorem ambientProductRestrict_diag (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) (a : A) :
    ambientProductRestrict A i (diagLocalizationMap A U a) = diagLocalizationMap A V a :=
  rfl

/-- An element $a \in A$ has invertible diagonal image $\rho(a) \in \tilde{O}_X(U)$ if and only
if $a \notin \mathfrak{p}$ for all $\mathfrak{p} \in U$. -/
@[simp]
theorem isUnit_diagLocalizationMap_iff (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    IsUnit (diagLocalizationMap A U a) ↔ ∀ 𝔭 ∈ U, a ∉ 𝔭.asIdeal := by
  constructor
  · rintro ⟨u, hu⟩ 𝔭 h𝔭
    have hpt : IsUnit (primeLocalizationMap A 𝔭 a) := by
      refine ⟨⟨u.1 ⟨𝔭, h𝔭⟩, u.2 ⟨𝔭, h𝔭⟩, congr_fun u.val_inv ⟨𝔭, h𝔭⟩,
        congr_fun u.inv_val ⟨𝔭, h𝔭⟩⟩, congr_fun hu ⟨𝔭, h𝔭⟩⟩
    exact (isUnit_primeLocalizationMap_iff A 𝔭 a).mp hpt
  · intro h
    have hpt : ∀ 𝔭 : U, IsUnit (primeLocalizationMap A 𝔭.1 a) :=
      fun 𝔭 ↦ (isUnit_primeLocalizationMap_iff A 𝔭.1 a).mpr (h 𝔭.1 𝔭.2)
    refine ⟨⟨diagLocalizationMap A U a, fun 𝔭 ↦ (hpt 𝔭).unit.inv, ?_, ?_⟩, rfl⟩
    · funext 𝔭
      exact (hpt 𝔭).mul_val_inv
    · funext 𝔭
      exact (hpt 𝔭).val_inv_mul

/-- Invertibility of $\rho(a)$ on $U$ is equivalent to $U \le D(a)$. -/
theorem isUnit_diagLocalizationMap_iff_le_basicOpen (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    IsUnit (diagLocalizationMap A U a) ↔ U ≤ PrimeSpectrum.basicOpen a := by
  rw [isUnit_diagLocalizationMap_iff]
  refine ⟨fun h 𝔭 h𝔭 ↦ (mem_basicOpen_iff A a 𝔭).mpr (h 𝔭 h𝔭),
    fun h 𝔭 h𝔭 ↦ (mem_basicOpen_iff A a 𝔭).mp (h h𝔭)⟩

/-- Generating subset of $\tilde{O}_X(U)$ consisting of $\rho(A)$ together with inverses
$\rho(a)^{-1}$ whenever $\rho(a)$ is a unit in $\tilde{O}_X(U)$. -/
@[expose]
def globalFractionGenerators (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) : Set (ambientProductRing A U) :=
  Set.range (diagLocalizationMap A U) ∪
    {x | ∃ a : A, IsUnit (diagLocalizationMap A U a) ∧ diagLocalizationMap A U a * x = 1}

/-- The subring $O_X(U) \subseteq \tilde{O}_X(U)$ generated by $\rho(A)$ and the inverses
$\rho(a)^{-1}$ of all diagonally invertible elements. -/
@[expose]
def globalFractionSubring (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    Subring (ambientProductRing A U) :=
  Subring.closure (globalFractionGenerators A U)

/-- Every diagonal element $\rho(a)$ lies in $O_X(U)$. -/
theorem diagLocalizationMap_mem_globalFractionSubring (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    diagLocalizationMap A U a ∈ globalFractionSubring A U :=
  Subring.subset_closure (Or.inl ⟨a, rfl⟩)

/-- If $\rho(a)$ is a unit in $\tilde{O}_X(U)$, then its inverse lies in $O_X(U)$. -/
theorem inv_mem_globalFractionSubring_of_isUnit (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) {a : A} (ha : IsUnit (diagLocalizationMap A U a)) :
    ha.unit.inv ∈ globalFractionSubring A U :=
  Subring.subset_closure (Or.inr ⟨a, ha, ha.mul_val_inv⟩)

/-- Single-fraction characterization of $O_X(U)$: an element $x \in \tilde{O}_X(U)$ belongs to
$O_X(U)$ if and only if $x = \rho(a)\rho(f)^{-1}$ for some $a, f \in A$ with $\rho(f)$
invertible in $\tilde{O}_X(U)$. -/
theorem mem_globalFractionSubring_iff (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (x : ambientProductRing A U) :
    x ∈ globalFractionSubring A U ↔
      ∃ a f : A, IsUnit (diagLocalizationMap A U f) ∧
        diagLocalizationMap A U f * x = diagLocalizationMap A U a := by
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨a, ha, hya⟩
      · exact ⟨a, 1, by simp, by simp⟩
      · exact ⟨1, a, ha, by simpa using hya⟩
    | zero => exact ⟨0, 1, by simp, by simp⟩
    | one => exact ⟨1, 1, by simp, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨a₁, f₁, hf₁, hy₁⟩
      rcases hz with ⟨a₂, f₂, hf₂, hz₂⟩
      refine ⟨a₁ * f₂ + a₂ * f₁, f₁ * f₂, ?_, ?_⟩
      · rw [map_mul]
        exact hf₁.mul hf₂
      · rw [map_mul, map_add, map_mul, map_mul, mul_add]
        have h1 : diagLocalizationMap A U f₁ * diagLocalizationMap A U f₂ * y =
            diagLocalizationMap A U a₁ * diagLocalizationMap A U f₂ := by
          calc
            diagLocalizationMap A U f₁ * diagLocalizationMap A U f₂ * y
                = diagLocalizationMap A U f₂ * (diagLocalizationMap A U f₁ * y) := by ring
            _ = diagLocalizationMap A U f₂ * diagLocalizationMap A U a₁ := by rw [hy₁]
            _ = diagLocalizationMap A U a₁ * diagLocalizationMap A U f₂ := by ring
        have h2 : diagLocalizationMap A U f₁ * diagLocalizationMap A U f₂ * z =
            diagLocalizationMap A U a₂ * diagLocalizationMap A U f₁ := by
          calc
            diagLocalizationMap A U f₁ * diagLocalizationMap A U f₂ * z
                = diagLocalizationMap A U f₁ * (diagLocalizationMap A U f₂ * z) := by ring
            _ = diagLocalizationMap A U f₁ * diagLocalizationMap A U a₂ := by rw [hz₂]
            _ = diagLocalizationMap A U a₂ * diagLocalizationMap A U f₁ := by ring
        rw [h1, h2]
    | neg y _ hy =>
      rcases hy with ⟨a, f, hf, hy⟩
      exact ⟨-a, f, hf, by rw [mul_neg, hy, map_neg]⟩
    | mul y z _ _ hy hz =>
      rcases hy with ⟨a₁, f₁, hf₁, hy₁⟩
      rcases hz with ⟨a₂, f₂, hf₂, hz₂⟩
      refine ⟨a₁ * a₂, f₁ * f₂, ?_, ?_⟩
      · rw [map_mul]
        exact hf₁.mul hf₂
      · rw [map_mul, map_mul]
        calc
          diagLocalizationMap A U f₁ * diagLocalizationMap A U f₂ * (y * z)
              = (diagLocalizationMap A U f₁ * y) * (diagLocalizationMap A U f₂ * z) := by ring
          _ = diagLocalizationMap A U a₁ * diagLocalizationMap A U a₂ := by rw [hy₁, hz₂]
  · rintro ⟨a, f, hf, hfx⟩
    have hinv : hf.unit.inv * diagLocalizationMap A U f = 1 := hf.val_inv_mul
    have hx : x = diagLocalizationMap A U a * hf.unit.inv := by
      calc
        x = 1 * x := (one_mul x).symm
        _ = hf.unit.inv * (diagLocalizationMap A U f * x) := by rw [← hinv, mul_assoc]
        _ = hf.unit.inv * diagLocalizationMap A U a := by rw [hfx]
        _ = diagLocalizationMap A U a * hf.unit.inv := by ring
    rw [hx]
    exact (globalFractionSubring A U).mul_mem
      (diagLocalizationMap_mem_globalFractionSubring A U a)
      (inv_mem_globalFractionSubring_of_isUnit A U hf)

/-- The diagonal ring homomorphism $A \to O_X(U)$ factoring `diagLocalizationMap A U` through the
subring $O_X(U)$. -/
@[expose]
def diagToGlobalFraction (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A)) :
    A →+* globalFractionSubring A U :=
  RingHom.codRestrict (diagLocalizationMap A U) (globalFractionSubring A U)
    (diagLocalizationMap_mem_globalFractionSubring A U)

@[simp]
theorem diagToGlobalFraction_coe (A : Type u) [CommRing A] (U : Opens (PrimeSpectrum.Top A))
    (a : A) :
    (diagToGlobalFraction A U a : ambientProductRing A U) = diagLocalizationMap A U a :=
  rfl

/-- An element $a \in A$ maps to a unit in $O_X(U)$ if and only if $a \notin \mathfrak{p}$ for
all $\mathfrak{p} \in U$. -/
@[simp]
theorem isUnit_diagToGlobalFraction_iff (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    IsUnit (diagToGlobalFraction A U a) ↔ ∀ 𝔭 ∈ U, a ∉ 𝔭.asIdeal := by
  rw [← isUnit_diagLocalizationMap_iff A U a]
  constructor
  · intro h
    simpa using h.map (globalFractionSubring A U).subtype
  · intro h
    refine ⟨⟨diagToGlobalFraction A U a, ⟨h.unit.inv,
      inv_mem_globalFractionSubring_of_isUnit A U h⟩, ?_, ?_⟩, rfl⟩
    · ext 𝔭
      exact congr_fun h.mul_val_inv 𝔭
    · ext 𝔭
      exact congr_fun h.val_inv_mul 𝔭

/-- Restriction along $V \subseteq U$ preserves membership in the global fraction subring. -/
theorem ambientProductRestrict_mem_globalFractionSubring (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) {s : ambientProductRing A U}
    (hs : s ∈ globalFractionSubring A U) :
    ambientProductRestrict A i s ∈ globalFractionSubring A V := by
  rcases (mem_globalFractionSubring_iff A U s).mp hs with ⟨a, f, hf, hfs⟩
  refine (mem_globalFractionSubring_iff A V _).mpr ⟨a, f, ?_, ?_⟩
  · exact (isUnit_diagLocalizationMap_iff A V f).mpr fun 𝔭 h𝔭 ↦
      (isUnit_diagLocalizationMap_iff A U f).mp hf 𝔭 (i.le h𝔭)
  · have hres := congr_arg (ambientProductRestrict A i) hfs
    simpa [map_mul] using hres

/-- Restriction ring homomorphism $O_X(U) \to O_X(V)$ for $V \subseteq U$, induced by restricting
dependent localization sequences from $U$ to $V$. -/
@[expose]
def globalFractionRestrict (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) :
    globalFractionSubring A U →+* globalFractionSubring A V where
  toFun s :=
    ⟨ambientProductRestrict A i s.1,
      ambientProductRestrict_mem_globalFractionSubring A i s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem globalFractionRestrict_coe (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) (s : globalFractionSubring A U) :
    (globalFractionRestrict A i s : ambientProductRing A V) =
      ambientProductRestrict A i (s : ambientProductRing A U) :=
  rfl

@[simp]
theorem globalFractionRestrict_id (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    globalFractionRestrict A (𝟙 U) = RingHom.id (globalFractionSubring A U) :=
  rfl

@[simp]
theorem globalFractionRestrict_comp (A : Type u) [CommRing A]
    {U V W : Opens (PrimeSpectrum.Top A)} (i : W ⟶ V) (j : V ⟶ U) :
    (globalFractionRestrict A i).comp (globalFractionRestrict A j) =
      globalFractionRestrict A (i ≫ j) :=
  rfl

@[simp]
theorem globalFractionRestrict_diag (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) (a : A) :
    globalFractionRestrict A i (diagToGlobalFraction A U a) = diagToGlobalFraction A V a :=
  rfl

/-- The global fraction presheaf $O_X$ on $\mathrm{Spec}\,A$, sending each open set $U$ to the
subring $O_X(U) \subseteq \prod_{\mathfrak{p} \in U} A_{\mathfrak{p}}$. -/
@[expose]
def globalFractionPresheaf (A : Type u) [CommRing A] :
    TopCat.Presheaf CommRingCat.{u} (PrimeSpectrum.Top A) where
  obj U := CommRingCat.of (globalFractionSubring A (unop U))
  map i := CommRingCat.ofHom (globalFractionRestrict A i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional equality for `(globalFractionPresheaf A).obj (op U)`. -/
theorem globalFractionPresheaf_obj (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (globalFractionPresheaf A).obj (op U) = CommRingCat.of (globalFractionSubring A U) :=
  rfl

@[simp]
theorem globalFractionPresheaf_map (A : Type u) [CommRing A]
    {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) :
    (globalFractionPresheaf A).map i.op = CommRingCat.ofHom (globalFractionRestrict A i) :=
  rfl

/-- The canonical inclusion morphism $O_X \to \tilde{O}_X$ from the global fraction presheaf to
the ambient product presheaf. -/
@[expose]
def globalFractionToAmbient (A : Type u) [CommRing A] :
    globalFractionPresheaf A ⟶ ambientProductPresheaf A where
  app U := CommRingCat.ofHom (globalFractionSubring A (unop U)).subtype
  naturality _ _ _ := rfl

@[simp]
theorem globalFractionToAmbient_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (globalFractionToAmbient A).app (op U) =
      CommRingCat.ofHom (globalFractionSubring A U).subtype :=
  rfl

/-- The inclusion $O_X(U) \to \tilde{O}_X(U)$ is injective for every open set $U$. -/
theorem globalFractionToAmbient_app_injective (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Function.Injective ((globalFractionToAmbient A).app (op U)) :=
  Subtype.coe_injective

/-- The inclusion $O_X(U) \to \tilde{O}_X(U)$ is a monomorphism in `CommRingCat`. -/
theorem mono_globalFractionToAmbient_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Mono ((globalFractionToAmbient A).app (op U)) :=
  ConcreteCategory.mono_of_injective _ (globalFractionToAmbient_app_injective A U)

/-! ### Canonical morphism $O_X \to \mathcal{O}_X^{\mathrm{std}}$ -/

private def primeLocalizationToStructure (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum A) :
    Localization.AtPrime 𝔭.asIdeal ≃ₐ[A] StructureSheaf.Localizations A 𝔭 :=
  IsLocalization.algEquiv 𝔭.asIdeal.primeCompl _ _

private theorem primeLocalizationToStructure_algebraMap (A : Type u) [CommRing A]
    (𝔭 : PrimeSpectrum A) (a : A) :
    primeLocalizationToStructure A 𝔭 (algebraMap A (Localization.AtPrime 𝔭.asIdeal) a) =
      algebraMap A (StructureSheaf.Localizations A 𝔭) a :=
  AlgEquiv.commutes (primeLocalizationToStructure A 𝔭) a

private theorem primeLocalizationToStructure_eq_const (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (s : globalFractionSubring A U) (a f : A)
    (hu : U ≤ PrimeSpectrum.basicOpen f)
    (hfs : diagLocalizationMap A U f * s.1 = diagLocalizationMap A U a) :
    (fun 𝔭 : U ↦ primeLocalizationToStructure A 𝔭.1 (s.1 𝔭)) =
      (StructureSheaf.const a f U hu).1 := by
  ext 𝔭
  have hpoint :
      primeLocalizationToStructure A 𝔭.1 (diagLocalizationMap A U f 𝔭 * s.1 𝔭) =
        primeLocalizationToStructure A 𝔭.1 (diagLocalizationMap A U a 𝔭) :=
    congr_arg (primeLocalizationToStructure A 𝔭.1) (congr_fun hfs 𝔭)
  rw [map_mul, diagLocalizationMap_apply, diagLocalizationMap_apply,
    primeLocalizationToStructure_algebraMap, primeLocalizationToStructure_algebraMap] at hpoint
  have hunit :
      (StructureSheaf.const f 1 U (by simp)).1 𝔭 *
        (StructureSheaf.const 1 f U hu).1 𝔭 = 1 :=
    congr_arg (fun t ↦ t.1 𝔭) (StructureSheaf.const_mul_rev f 1 U (by simp) hu)
  have hconst :
      (StructureSheaf.const f 1 U (by simp)).1 𝔭 * (StructureSheaf.const a f U hu).1 𝔭 =
        (StructureSheaf.const a 1 U (by simp)).1 𝔭 := by
    have hmul2 :
        (StructureSheaf.const f 1 U (by simp)).1 𝔭 *
          (StructureSheaf.const a f U hu).1 𝔭 =
          (StructureSheaf.const (f * a) (1 * f) U (by simp [hu])).1 𝔭 :=
      congr_arg (fun t ↦ t.1 𝔭) (StructureSheaf.const_mul f a 1 f U (by simp) hu)
    have hext :
        (StructureSheaf.const (f * a) (1 * f) U (by simp [hu])).1 𝔭 =
          (StructureSheaf.const a 1 U (by simp)).1 𝔭 :=
      congr_arg (fun t ↦ t.1 𝔭)
        (StructureSheaf.const_ext (f₁ := f * a) (f₂ := a) (g₁ := 1 * f) (g₂ := 1)
          (U := U) (hu₁ := by simp [hu]) (hu₂ := by simp) (by simp [mul_comm]))
    exact hmul2.trans hext
  have halg : ∀ r : A,
      algebraMap A (StructureSheaf.Localizations A 𝔭.1) r =
        (StructureSheaf.const r 1 U (by simp)).1 𝔭 := fun r ↦ rfl
  rw [halg f, halg a] at hpoint
  calc
    primeLocalizationToStructure A 𝔭.1 (s.1 𝔭)
        = (StructureSheaf.const 1 f U hu).1 𝔭 *
            ((StructureSheaf.const f 1 U (by simp)).1 𝔭 *
              primeLocalizationToStructure A 𝔭.1 (s.1 𝔭)) := by
          rw [← mul_assoc, mul_comm ((StructureSheaf.const 1 f U hu).1 𝔭), hunit, one_mul]
    _ = (StructureSheaf.const 1 f U hu).1 𝔭 *
          (StructureSheaf.const a 1 U (by simp)).1 𝔭 := by rw [hpoint]
    _ = (StructureSheaf.const 1 f U hu).1 𝔭 *
          ((StructureSheaf.const f 1 U (by simp)).1 𝔭 *
            (StructureSheaf.const a f U hu).1 𝔭) := by rw [hconst]
    _ = (StructureSheaf.const a f U hu).1 𝔭 := by
          rw [← mul_assoc, mul_comm ((StructureSheaf.const 1 f U hu).1 𝔭), hunit, one_mul]

private def globalFractionToStructureRingHom (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    globalFractionSubring A U →+* (Spec.structureSheaf A).1.obj (op U) where
  toFun s :=
    ⟨fun 𝔭 ↦ primeLocalizationToStructure A 𝔭.1 (s.1 𝔭), by
      classical
      obtain ⟨a, f, hf, hfs⟩ := (mem_globalFractionSubring_iff A U s.1).mp s.2
      have hu : U ≤ PrimeSpectrum.basicOpen f :=
        (isUnit_diagLocalizationMap_iff_le_basicOpen A U f).mp hf
      rw [primeLocalizationToStructure_eq_const A U s a f hu hfs]
      exact (StructureSheaf.const a f U hu).2⟩
  map_one' := Subtype.ext <| funext fun 𝔭 ↦ by
    change primeLocalizationToStructure A 𝔭.1 1 = 1
    rw [map_one]
  map_mul' s t := Subtype.ext <| funext fun 𝔭 ↦ by
    change primeLocalizationToStructure A 𝔭.1 (s.1 𝔭 * t.1 𝔭) = _
    rw [map_mul]
    rfl
  map_zero' := Subtype.ext <| funext fun 𝔭 ↦ by
    change primeLocalizationToStructure A 𝔭.1 0 = 0
    rw [map_zero]
  map_add' s t := Subtype.ext <| funext fun 𝔭 ↦ by
    change primeLocalizationToStructure A 𝔭.1 (s.1 𝔭 + t.1 𝔭) = _
    rw [map_add]
    rfl

/-- Canonical presheaf morphism $O_X \to \mathcal{O}_X^{\mathrm{std}}$ from the global fraction
presheaf to `AlgebraicGeometry.Spec.structureSheaf A`. -/
def globalFractionToStructurePresheaf (A : Type u) [CommRing A] :
    globalFractionPresheaf A ⟶ (Spec.structureSheaf A).1 where
  app U := CommRingCat.ofHom (globalFractionToStructureRingHom A (unop U))
  naturality _ _ _ := rfl

/-- Evaluation of the morphism $O_X(U) \to \mathcal{O}_X^{\mathrm{std}}(U)$ on a single
fraction $x = \rho(a)\rho(f)^{-1}$ equals `StructureSheaf.const a f U hu`. -/
theorem globalFractionToStructurePresheaf_app_eq_const (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (s : globalFractionSubring A U) {a f : A}
    (hu : U ≤ PrimeSpectrum.basicOpen f)
    (hfs : diagLocalizationMap A U f * s.1 = diagLocalizationMap A U a) :
    (globalFractionToStructurePresheaf A).app (op U) s = StructureSheaf.const a f U hu := by
  apply Subtype.ext
  exact primeLocalizationToStructure_eq_const A U s a f hu hfs

/-- On diagonal elements $\rho(a) \in O_X(U)$, the morphism $O_X \to \mathcal{O}_X^{\mathrm{std}}$
agrees with the canonical $A$-algebra structure map of `Spec.structureSheaf A`. -/
@[simp]
theorem globalFractionToStructurePresheaf_app_diag (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    (globalFractionToStructurePresheaf A).app (op U) (diagToGlobalFraction A U a) =
      algebraMap A ((Spec.structureSheaf A).1.obj (op U)) a := by
  rw [globalFractionToStructurePresheaf_app_eq_const A U (diagToGlobalFraction A U a)
    (a := a) (f := 1) (by simp) (by simp)]
  rfl

/-- The component $O_X(U) \to \mathcal{O}_X^{\mathrm{std}}(U)$ is injective for every open set
$U$. -/
theorem globalFractionToStructurePresheaf_app_injective (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Function.Injective ((globalFractionToStructurePresheaf A).app (op U)) := by
  intro s t hst
  apply Subtype.ext
  funext 𝔭
  have hpoint := congr_arg (fun u : (Spec.structureSheaf A).1.obj (op U) ↦ u.1 𝔭) hst
  exact (primeLocalizationToStructure A 𝔭.1).injective hpoint

/-- The component $O_X(U) \to \mathcal{O}_X^{\mathrm{std}}(U)$ is a monomorphism in
`CommRingCat`. -/
theorem mono_globalFractionToStructurePresheaf_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    Mono ((globalFractionToStructurePresheaf A).app (op U)) :=
  ConcreteCategory.mono_of_injective _ (globalFractionToStructurePresheaf_app_injective A U)

/-! ### Annihilator/radical proof of $A_f \simeq O_X(D(f))$ -/

/-- On the basic open $D(f)$, the diagonal image of $f$ is a unit in $O_X(D(f))$. -/
theorem isUnit_diagToGlobalFraction_basicOpen (A : Type u) [CommRing A] (f : A) :
    IsUnit (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) f) := by
  rw [isUnit_diagToGlobalFraction_iff]
  intro 𝔭 h𝔭
  exact (mem_basicOpen_iff A f 𝔭).mp h𝔭

/-- The canonical ring homomorphism $\phi : A_f \to O_X(D(f))$ sending $a/f^n$ to the constant
fraction sequence $(a/f^n)_{\mathfrak{p} \in D(f)}$. -/
def localizationAwayToGlobalFraction (A : Type u) [CommRing A] (f : A) :
    Localization.Away f →+* globalFractionSubring A (PrimeSpectrum.basicOpen f) :=
  IsLocalization.Away.lift f (isUnit_diagToGlobalFraction_basicOpen A f)

@[simp]
theorem localizationAwayToGlobalFraction_algebraMap (A : Type u) [CommRing A] (f a : A) :
    localizationAwayToGlobalFraction A f (algebraMap A (Localization.Away f) a) =
      diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a :=
  IsLocalization.Away.lift_eq f (isUnit_diagToGlobalFraction_basicOpen A f) a

/-- Injectivity of $\phi : A_f \to O_X(D(f))$ following the annihilator and radical argument:
if $a/f^n$ vanishes in every $A_{\mathfrak{p}}$ for $\mathfrak{p} \in D(f)$, then
$V(\mathrm{Ann}(a)) \cap D(f) = \emptyset$, so $f \in \sqrt{\mathrm{Ann}(a)}$ and $f^m a = 0$. -/
theorem localizationAwayToGlobalFraction_injective (A : Type u) [CommRing A] (f : A) :
    Function.Injective (localizationAwayToGlobalFraction A f) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers f) z (S := Localization.Away f)
  have hspec :
      algebraMap A (Localization.Away f) (s : A) *
          IsLocalization.mk' (Localization.Away f) a s =
        algebraMap A (Localization.Away f) a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec (Localization.Away f) a s
  have hmk :
      diagToGlobalFraction A (PrimeSpectrum.basicOpen f) (s : A) *
          localizationAwayToGlobalFraction A f
            (IsLocalization.mk' (Localization.Away f) a s) =
        diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a := by
    rw [← localizationAwayToGlobalFraction_algebraMap A f (s : A), ← map_mul, hspec,
      localizationAwayToGlobalFraction_algebraMap]
  rw [hz, mul_zero] at hmk
  have ha_zero :
      ∀ 𝔭 ∈ PrimeSpectrum.basicOpen f,
        algebraMap A (Localization.AtPrime 𝔭.asIdeal) a = 0 := by
    intro 𝔭 h𝔭
    have hpt := congr_arg
      (fun u : globalFractionSubring A (PrimeSpectrum.basicOpen f) ↦ u.1 ⟨𝔭, h𝔭⟩) hmk
    exact hpt.symm
  let ann : Ideal A := (Ideal.span ({a} : Set A)).annihilator
  have hdisj :
      PrimeSpectrum.zeroLocus (ann : Set A) ∩
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) = ∅ := by
    ext 𝔭
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    intro hV hD
    have hle : ann ≤ 𝔭.asIdeal := (mem_zeroLocus_ideal_iff A ann 𝔭).mp hV
    obtain ⟨⟨h, hh⟩, hha⟩ :=
      (IsLocalization.map_eq_zero_iff 𝔭.asIdeal.primeCompl _ a).mp (ha_zero 𝔭 hD)
    have hann : h ∈ ann := Submodule.mem_annihilator.mpr fun x hx ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
      have hha' : h * a = 0 := hha
      simp only [smul_eq_mul]
      rw [← mul_assoc, hha', zero_mul]
    exact hh (hle hann)
  have hrad : f ∈ ann.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro 𝔮 ⟨hle, hprime⟩
    by_contra hf𝔮
    have hmem :
        (⟨𝔮, hprime⟩ : PrimeSpectrum A) ∈
          PrimeSpectrum.zeroLocus (ann : Set A) ∩
            (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
      ⟨(mem_zeroLocus_ideal_iff A ann ⟨𝔮, hprime⟩).mpr hle,
        (mem_basicOpen_iff A f ⟨𝔮, hprime⟩).mpr hf𝔮⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
  have hfm : f ^ m * a = 0 := by
    simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hm a (Ideal.subset_span rfl)
  let fm : Submonoid.powers f := ⟨f ^ m, m, rfl⟩
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨fm, hfm⟩

/-- Surjectivity of $\phi : A_f \to O_X(D(f))$ following the radical argument: any
$s = \rho(a)\rho(b)^{-1} \in O_X(D(f))$ satisfies $D(f) \subseteq D(b)$, so
$f \in \sqrt{(b)}$ gives $f^n = hb$, and hence $s = \phi(ha/f^n)$. -/
theorem localizationAwayToGlobalFraction_surjective (A : Type u) [CommRing A] (f : A) :
    Function.Surjective (localizationAwayToGlobalFraction A f) := by
  intro s
  obtain ⟨a, b, hb, hbs⟩ :=
    (mem_globalFractionSubring_iff A (PrimeSpectrum.basicOpen f) s.1).mp s.2
  have hsub :
      ∀ 𝔭 : PrimeSpectrum A, Ideal.span ({b} : Set A) ≤ 𝔭.asIdeal → f ∈ 𝔭.asIdeal := by
    intro 𝔭 hle
    by_contra hf𝔭
    have hb𝔭 : b ∉ 𝔭.asIdeal :=
      (isUnit_diagLocalizationMap_iff A (PrimeSpectrum.basicOpen f) b).mp hb 𝔭
        ((mem_basicOpen_iff A f 𝔭).mpr hf𝔭)
    exact hb𝔭 (hle (Ideal.subset_span rfl))
  have hrad : f ∈ (Ideal.span ({b} : Set A)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro 𝔮 ⟨hle, hprime⟩
    exact hsub ⟨𝔮, hprime⟩ hle
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  obtain ⟨h, hfn⟩ := Ideal.mem_span_singleton.mp hn
  have hfn' : f ^ n = h * b := by rw [hfn, mul_comm]
  let sfn : Submonoid.powers f := ⟨f ^ n, n, rfl⟩
  refine ⟨IsLocalization.mk' (Localization.Away f) (h * a) sfn, ?_⟩
  have hunit : IsUnit (diagToGlobalFraction A (PrimeSpectrum.basicOpen f) (f ^ n)) := by
    rw [map_pow]
    exact (isUnit_diagToGlobalFraction_basicOpen A f).pow n
  apply hunit.mul_left_cancel
  have hspec :
      algebraMap A (Localization.Away f) (f ^ n) *
          IsLocalization.mk' (Localization.Away f) (h * a) sfn =
        algebraMap A (Localization.Away f) (h * a) := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec (Localization.Away f) (h * a) sfn
  have hlhs :
      diagToGlobalFraction A (PrimeSpectrum.basicOpen f) (f ^ n) *
          localizationAwayToGlobalFraction A f
            (IsLocalization.mk' (Localization.Away f) (h * a) sfn) =
        diagToGlobalFraction A (PrimeSpectrum.basicOpen f) (h * a) := by
    rw [← localizationAwayToGlobalFraction_algebraMap A f (f ^ n), ← map_mul, hspec,
      localizationAwayToGlobalFraction_algebraMap]
  have hrhs :
      diagToGlobalFraction A (PrimeSpectrum.basicOpen f) (f ^ n) * s =
        diagToGlobalFraction A (PrimeSpectrum.basicOpen f) (h * a) := by
    apply Subtype.ext
    change diagLocalizationMap A (PrimeSpectrum.basicOpen f) (f ^ n) * s.1 =
      diagLocalizationMap A (PrimeSpectrum.basicOpen f) (h * a)
    rw [hfn', map_mul, mul_assoc, hbs, ← map_mul]
  exact hlhs.trans hrhs.symm

/-- Explicit ring isomorphism $A_f \simeq O_X(D(f))$ for every $f \in A$. -/
@[expose]
def globalFractionBasicOpenEquiv (A : Type u) [CommRing A] (f : A) :
    Localization.Away f ≃+* globalFractionSubring A (PrimeSpectrum.basicOpen f) :=
  RingEquiv.ofBijective (localizationAwayToGlobalFraction A f)
    ⟨localizationAwayToGlobalFraction_injective A f,
      localizationAwayToGlobalFraction_surjective A f⟩

@[simp]
theorem globalFractionBasicOpenEquiv_apply (A : Type u) [CommRing A] (f : A)
    (x : Localization.Away f) :
    globalFractionBasicOpenEquiv A f x = localizationAwayToGlobalFraction A f x :=
  rfl

theorem globalFractionBasicOpenEquiv_algebraMap (A : Type u) [CommRing A] (f a : A) :
    globalFractionBasicOpenEquiv A f (algebraMap A (Localization.Away f) a) =
      diagToGlobalFraction A (PrimeSpectrum.basicOpen f) a :=
  localizationAwayToGlobalFraction_algebraMap A f a

/-- Isomorphism $A_f \cong O_X(D(f))$ in `CommRingCat` for every $f \in A$. -/
def globalFractionBasicOpenIso (A : Type u) [CommRing A] (f : A) :
    CommRingCat.of (Localization.Away f) ≅
      (globalFractionPresheaf A).obj (op (PrimeSpectrum.basicOpen f)) :=
  (globalFractionBasicOpenEquiv A f).toCommRingCatIso

/-- The canonical morphism $O_X \to \mathcal{O}_X^{\mathrm{std}}$ is an isomorphism on every
basic open $D(f)$. -/
theorem isIso_globalFractionToStructurePresheaf_basicOpen (A : Type u) [CommRing A] (f : A) :
    IsIso ((globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f))) := by
  let φ : Localization.Away f →+*
      (Spec.structureSheaf A).1.obj (op (PrimeSpectrum.basicOpen f)) :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
      ((Spec.structureSheaf A).1.obj (op (PrimeSpectrum.basicOpen f)))).toRingHom
  have hcomp :
      ((globalFractionToStructurePresheaf A).app
          (op (PrimeSpectrum.basicOpen f))).hom.comp
          (globalFractionBasicOpenEquiv A f).toRingHom = φ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    change ((globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f)))
      (globalFractionBasicOpenEquiv A f (algebraMap A (Localization.Away f) a)) =
      φ (algebraMap A (Localization.Away f) a)
    rw [globalFractionBasicOpenEquiv_algebraMap, globalFractionToStructurePresheaf_app_diag]
    exact (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
      ((Spec.structureSheaf A).1.obj (op (PrimeSpectrum.basicOpen f)))).commutes a |>.symm
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨globalFractionToStructurePresheaf_app_injective A (PrimeSpectrum.basicOpen f), fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
      ((Spec.structureSheaf A).1.obj (op (PrimeSpectrum.basicOpen f)))).surjective y
  refine ⟨globalFractionBasicOpenEquiv A f z, ?_⟩
  have hcomp_z := congr_arg (fun g : Localization.Away f →+* _ ↦ g z) hcomp
  exact hcomp_z.trans hz

/-! ### Stalk isomorphism $(O_X)_{\mathfrak{p}} \simeq A_{\mathfrak{p}}$ -/

/-- The canonical morphism $O_X \to \mathcal{O}_X^{\mathrm{std}}$ induces an isomorphism on
stalks at every prime ideal $\mathfrak{p} \in \mathrm{Spec}\,A$. -/
theorem isIso_stalkFunctor_globalFractionToStructurePresheaf (A : Type u) [CommRing A]
    (𝔭 : PrimeSpectrum.Top A) :
    IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat 𝔭).map
      (globalFractionToStructurePresheaf A)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · exact TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (globalFractionToStructurePresheaf_app_injective A) 𝔭
  · intro t
    obtain ⟨U, h𝔭U, hU, s, rfl⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis (isBasis_zariski_basicOpens A)
        (Spec.structureSheaf A).1 𝔭 t
    rcases hU with ⟨f, rfl⟩
    have : IsIso ((globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f))) :=
      isIso_globalFractionToStructurePresheaf_basicOpen A f
    let s₀ :=
      inv ((globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f))) s
    refine ⟨(globalFractionPresheaf A).germ (PrimeSpectrum.basicOpen f) 𝔭 h𝔭U s₀, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have hs :
        ((globalFractionToStructurePresheaf A).app
            (op (PrimeSpectrum.basicOpen f))) s₀ = s := by
      change (((inv ((globalFractionToStructurePresheaf A).app
        (op (PrimeSpectrum.basicOpen f)))) ≫
        (globalFractionToStructurePresheaf A).app (op (PrimeSpectrum.basicOpen f))) s) = s
      rw [IsIso.inv_hom_id]
      rfl
    rw [hs]

/-- Canonical stalk isomorphism $(O_X)_{\mathfrak{p}} \cong A_{\mathfrak{p}}$ in `CommRingCat`
for every $\mathfrak{p} \in \mathrm{Spec}\,A$. -/
@[expose]
def globalFractionStalkIso (A : Type u) [CommRing A] (𝔭 : PrimeSpectrum.Top A) :
    (globalFractionPresheaf A).stalk 𝔭 ≅ CommRingCat.of (Localization.AtPrime 𝔭.asIdeal) :=
  @asIso _ _ _ _ ((TopCat.Presheaf.stalkFunctor CommRingCat 𝔭).map
    (globalFractionToStructurePresheaf A))
    (isIso_stalkFunctor_globalFractionToStructurePresheaf A 𝔭) ≪≫
    (StructureSheaf.stalkIso A 𝔭).symm.toRingEquiv.toCommRingCatIso

/-- Compatibility of `globalFractionStalkIso` with germs: taking the germ of
$s \in O_X(U)$ at $\mathfrak{p} \in U$ corresponds under `globalFractionStalkIso` to
evaluating $s$ at $\mathfrak{p}$. -/
theorem globalFractionStalkIso_hom_germ (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (𝔭 : PrimeSpectrum.Top A) (h𝔭 : 𝔭 ∈ U)
    (s : globalFractionSubring A U) :
    (globalFractionStalkIso A 𝔭).hom ((globalFractionPresheaf A).germ U 𝔭 h𝔭 s) =
      s.1 ⟨𝔭, h𝔭⟩ := by
  have hdiag : ∀ r : A,
      (globalFractionStalkIso A 𝔭).hom
          ((globalFractionPresheaf A).germ U 𝔭 h𝔭 (diagToGlobalFraction A U r)) =
        primeLocalizationMap A 𝔭 r := by
    intro r
    have h1 :
        (globalFractionStalkIso A 𝔭).hom
            ((globalFractionPresheaf A).germ U 𝔭 h𝔭 (diagToGlobalFraction A U r)) =
          (StructureSheaf.stalkIso A 𝔭).symm
            (((TopCat.Presheaf.stalkFunctor CommRingCat 𝔭).map
              (globalFractionToStructurePresheaf A))
                ((globalFractionPresheaf A).germ U 𝔭 h𝔭 (diagToGlobalFraction A U r))) :=
      rfl
    rw [h1]
    have hstalk :
        ((TopCat.Presheaf.stalkFunctor CommRingCat 𝔭).map
            (globalFractionToStructurePresheaf A))
          ((globalFractionPresheaf A).germ U 𝔭 h𝔭 (diagToGlobalFraction A U r)) =
          TopCat.Presheaf.germ (Spec.structureSheaf A).1 U 𝔭 h𝔭
            ((globalFractionToStructurePresheaf A).app (op U) (diagToGlobalFraction A U r)) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply U 𝔭 h𝔭
        (globalFractionToStructurePresheaf A) (diagToGlobalFraction A U r)
    rw [hstalk, globalFractionToStructurePresheaf_app_diag]
    change (StructureSheaf.stalkIso A 𝔭).symm
        ((CommRingCat.ofHom (algebraMap A ((structureSheafInType A A).obj.obj (op U))) ≫
          (structurePresheafInCommRingCat A).germ U 𝔭 h𝔭) r) =
      primeLocalizationMap A 𝔭 r
    rw [StructureSheaf.algebraMap_germ]
    exact (StructureSheaf.stalkIso A 𝔭).symm.commutes r
  obtain ⟨a, f, hf, hfs⟩ := (mem_globalFractionSubring_iff A U s.1).mp s.2
  have hunit : IsUnit (primeLocalizationMap A 𝔭 f) :=
    (isUnit_primeLocalizationMap_iff A 𝔭 f).mpr
      ((isUnit_diagLocalizationMap_iff A U f).mp hf 𝔭 h𝔭)
  apply hunit.mul_left_cancel
  have hfs_sub : diagToGlobalFraction A U f * s = diagToGlobalFraction A U a := Subtype.ext hfs
  have hmul_eq := congr_arg
    (fun t : globalFractionSubring A U ↦
      (globalFractionStalkIso A 𝔭).hom ((globalFractionPresheaf A).germ U 𝔭 h𝔭 t))
    hfs_sub
  have hg :
      ∀ x y : globalFractionSubring A U,
        (globalFractionPresheaf A).germ U 𝔭 h𝔭 (x * y) =
          (globalFractionPresheaf A).germ U 𝔭 h𝔭 x *
            (globalFractionPresheaf A).germ U 𝔭 h𝔭 y :=
    fun x y ↦ ((globalFractionPresheaf A).germ U 𝔭 h𝔭).hom.map_mul x y
  have hs' :
      ∀ x y : (globalFractionPresheaf A).stalk 𝔭,
        (globalFractionStalkIso A 𝔭).hom (x * y) =
          (globalFractionStalkIso A 𝔭).hom x * (globalFractionStalkIso A 𝔭).hom y :=
    fun x y ↦ (globalFractionStalkIso A 𝔭).hom.hom.map_mul x y
  rw [hg, hs', hdiag f, hdiag a] at hmul_eq
  have hrhs : primeLocalizationMap A 𝔭 f * s.1 ⟨𝔭, h𝔭⟩ = primeLocalizationMap A 𝔭 a :=
    congr_fun hfs ⟨𝔭, h𝔭⟩
  exact hmul_eq.trans hrhs.symm

@[simp]
theorem globalFractionStalkIso_hom_germ_diag (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) (𝔭 : PrimeSpectrum.Top A) (h𝔭 : 𝔭 ∈ U) (a : A) :
    (globalFractionStalkIso A 𝔭).hom
        ((globalFractionPresheaf A).germ U 𝔭 h𝔭 (diagToGlobalFraction A U a)) =
      primeLocalizationMap A 𝔭 a :=
  globalFractionStalkIso_hom_germ A U 𝔭 h𝔭 (diagToGlobalFraction A U a)

/-! ### Lemma 3 counterexample and Principal Ideal Ring repair -/

/-- The subring of eventually constant sequences $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$. -/
def EventuallyConstZMod2 : Subring (ℕ → ZMod 2) where
  carrier := {x | ∃ N : ℕ, ∃ c : ZMod 2, ∀ n, N ≤ n → x n = c}
  zero_mem' := ⟨0, 0, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, 1, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨N₁, c₁, hx⟩ ⟨N₂, c₂, hy⟩
    exact ⟨max N₁ N₂, c₁ + c₂, fun n hn ↦ by
      simp [hx n (le_trans (le_max_left _ _) hn), hy n (le_trans (le_max_right _ _) hn)]⟩
  neg_mem' := by
    rintro x ⟨N, c, hx⟩
    exact ⟨N, -c, fun n hn ↦ by simp [hx n hn]⟩
  mul_mem' := by
    rintro x y ⟨N₁, c₁, hx⟩ ⟨N₂, c₂, hy⟩
    exact ⟨max N₁ N₂, c₁ * c₂, fun n hn ↦ by
      simp [hx n (le_trans (le_max_left _ _) hn), hy n (le_trans (le_max_right _ _) hn)]⟩

@[simp]
theorem mem_eventuallyConstZMod2_iff (x : ℕ → ZMod 2) :
    x ∈ EventuallyConstZMod2 ↔ ∃ N : ℕ, ∃ c : ZMod 2, ∀ n, N ≤ n → x n = c :=
  Iff.rfl

private def evalAtZMod2 (n : ℕ) : EventuallyConstZMod2 →+* ZMod 2 where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def pointPrimeZMod2 (n : ℕ) : PrimeSpectrum EventuallyConstZMod2 where
  asIdeal := RingHom.ker (evalAtZMod2 n)
  isPrime := by
    rw [Ideal.isPrime_iff]
    constructor
    · intro htop
      have h1 : (1 : EventuallyConstZMod2) ∈ RingHom.ker (evalAtZMod2 n) :=
        htop ▸ Submodule.mem_top
      have h10 : (1 : ZMod 2) = 0 := h1
      exact absurd h10 (by decide)
    · intro x y hxy
      have hprod : x.1 n * y.1 n = 0 := hxy
      have hz2 : ∀ a b : ZMod 2, a * b = 0 → a = 0 ∨ b = 0 := by decide
      exact hz2 (x.1 n) (y.1 n) hprod

private def basisElemZMod2 (n : ℕ) : EventuallyConstZMod2 :=
  ⟨fun k ↦ if k = n then 1 else 0, ⟨n + 1, 0, fun k hk ↦ by
    dsimp only
    split_ifs with h
    · omega
    · rfl⟩⟩

private theorem basisElemZMod2_mem_pointPrime (n : ℕ) :
    pointPrimeZMod2 n ∈ PrimeSpectrum.basicOpen (basisElemZMod2 n) := by
  rw [mem_basicOpen_iff]
  change (basisElemZMod2 n).1 n ≠ 0
  simp only [basisElemZMod2, ite_true]
  decide

private theorem basisElemZMod2_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    basisElemZMod2 m * basisElemZMod2 n = 0 := by
  ext k
  change (if k = m then (1 : ZMod 2) else 0) * (if k = n then 1 else 0) = 0
  split_ifs with hm hn
  · exact absurd (hm.symm.trans hn) hmn
  · simp
  · simp
  · simp

/-- Genuine commutative ring counterexample showing that the global fraction presheaf $O_X$ need
not satisfy the sheaf gluing axiom in general: on `EventuallyConstZMod2`, the alternating
sections on the disjoint basic opens $D(e_n)$ fail to glue to a single global fraction on
$\bigsqcup_n D(e_n)$. -/
theorem not_isSheaf_globalFractionPresheaf_eventuallyConstZMod2 :
    ¬ (globalFractionPresheaf EventuallyConstZMod2).IsSheaf := by
  intro hsheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing] at hsheaf
  let V : ℕ → Opens (PrimeSpectrum.Top EventuallyConstZMod2) :=
    fun n ↦ PrimeSpectrum.basicOpen (basisElemZMod2 n)
  let c : ℕ → EventuallyConstZMod2 := fun n ↦ if n % 2 = 0 then 0 else 1
  let sf : ∀ n : ℕ, (globalFractionPresheaf EventuallyConstZMod2).obj (op (V n)) :=
    fun n ↦ diagToGlobalFraction EventuallyConstZMod2 (V n) (c n)
  have hcpt : (globalFractionPresheaf EventuallyConstZMod2).IsCompatible V sf := by
    intro m n
    by_cases hmn : m = n
    · subst hmn
      rfl
    · apply Subtype.ext
      funext 𝔭
      exfalso
      have hm : basisElemZMod2 m ∉ 𝔭.1.asIdeal :=
        (mem_basicOpen_iff EventuallyConstZMod2 (basisElemZMod2 m) 𝔭.1).mp 𝔭.2.1
      have hn : basisElemZMod2 n ∉ 𝔭.1.asIdeal :=
        (mem_basicOpen_iff EventuallyConstZMod2 (basisElemZMod2 n) 𝔭.1).mp 𝔭.2.2
      have hmul : basisElemZMod2 m * basisElemZMod2 n ∉ 𝔭.1.asIdeal :=
        𝔭.1.isPrime.mul_notMem hm hn
      rw [basisElemZMod2_mul_eq_zero hmn] at hmul
      exact hmul 𝔭.1.asIdeal.zero_mem
  obtain ⟨s, hs, -⟩ := hsheaf V sf hcpt
  let U : Opens (PrimeSpectrum.Top EventuallyConstZMod2) := ⨆ n, V n
  obtain ⟨a, f, hf, hfs⟩ := (mem_globalFractionSubring_iff EventuallyConstZMod2 U s.1).mp s.2
  have hf_one : f = 1 := by
    ext n
    have h𝔭U : pointPrimeZMod2 n ∈ U :=
      Opens.mem_iSup.mpr ⟨n, basisElemZMod2_mem_pointPrime n⟩
    have hfn : f ∉ (pointPrimeZMod2 n).asIdeal :=
      (isUnit_diagLocalizationMap_iff EventuallyConstZMod2 U f).mp hf (pointPrimeZMod2 n) h𝔭U
    have hne : f.1 n ≠ 0 := hfn
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact hz2 (f.1 n) hne
  have hsa : s.1 = diagLocalizationMap EventuallyConstZMod2 U a := by
    simpa [hf_one] using hfs
  have ha_val : ∀ n : ℕ, a.1 n = (c n).1 n := by
    intro n
    have hres1 :
        s.1 ⟨pointPrimeZMod2 n,
            Opens.mem_iSup.mpr ⟨n, basisElemZMod2_mem_pointPrime n⟩⟩ =
          (sf n).1 ⟨pointPrimeZMod2 n, basisElemZMod2_mem_pointPrime n⟩ :=
      congr_arg
        (fun u : (globalFractionPresheaf EventuallyConstZMod2).obj (op (V n)) ↦
          u.1 ⟨pointPrimeZMod2 n, basisElemZMod2_mem_pointPrime n⟩) (hs n)
    have hpt :
        primeLocalizationMap EventuallyConstZMod2 (pointPrimeZMod2 n) a =
          primeLocalizationMap EventuallyConstZMod2 (pointPrimeZMod2 n) (c n) := by
      have hl :
          s.1 ⟨pointPrimeZMod2 n,
              Opens.mem_iSup.mpr ⟨n, basisElemZMod2_mem_pointPrime n⟩⟩ =
            primeLocalizationMap EventuallyConstZMod2 (pointPrimeZMod2 n) a := by
        rw [hsa]
        rfl
      exact hl.symm.trans hres1
    have hdiff :
        algebraMap EventuallyConstZMod2
            (Localization.AtPrime (pointPrimeZMod2 n).asIdeal) (a - c n) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hpt
    obtain ⟨⟨h, hh⟩, hprod⟩ :=
      (IsLocalization.map_eq_zero_iff (pointPrimeZMod2 n).asIdeal.primeCompl _
        (a - c n)).mp hdiff
    have hne : h.1 n ≠ 0 := hh
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hh1 : h.1 n = 1 := hz2 (h.1 n) hne
    have hprod_n : h.1 n * (a.1 n - (c n).1 n) = 0 := congr_arg (fun z ↦ z.1 n) hprod
    rw [hh1, one_mul, sub_eq_zero] at hprod_n
    exact hprod_n
  obtain ⟨N, c₀, haN⟩ := (mem_eventuallyConstZMod2_iff a.1).mp a.2
  have heven : a.1 (2 * N) = c₀ := haN (2 * N) (by omega)
  have hodd : a.1 (2 * N + 1) = c₀ := haN (2 * N + 1) (by omega)
  rw [ha_val (2 * N)] at heven
  rw [ha_val (2 * N + 1)] at hodd
  have h0 : (c (2 * N)).1 (2 * N) = 0 := by
    dsimp only [c]
    split_ifs with h
    · rfl
    · simp at h
  have h1 : (c (2 * N + 1)).1 (2 * N + 1) = 1 := by
    dsimp only [c]
    split_ifs with h
    · simp [Nat.add_mod] at h
    · rfl
  have h01 : (0 : ZMod 2) = 1 := h0.symm.trans (heven.trans (hodd.symm.trans h1))
  exact absurd h01 (by decide)

/-- In a principal ideal ring $A$, every Zariski open subset of $\mathrm{Spec}\,A$ is a single
basic open $D(g)$. -/
theorem exists_basicOpen_eq_of_isPrincipalIdealRing (A : Type u) [CommRing A]
    [IsPrincipalIdealRing A] (U : Opens (PrimeSpectrum.Top A)) :
    ∃ g : A, U = PrimeSpectrum.basicOpen g := by
  let S : Set (PrimeSpectrum A) := U.1
  obtain ⟨𝔞, h𝔞⟩ := (isClosed_zariski_iff A Sᶜ).mp U.isOpen.isClosed_compl
  let g : A := Submodule.IsPrincipal.generator 𝔞
  refine ⟨g, ?_⟩
  have hspan : Ideal.span ({g} : Set A) = 𝔞 := Ideal.span_singleton_generator 𝔞
  apply SetLike.coe_injective
  change S = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A))
  calc
    S = (Sᶜ)ᶜ := (compl_compl S).symm
    _ = (PrimeSpectrum.zeroLocus (𝔞 : Set A))ᶜ := by rw [h𝔞]
    _ = (PrimeSpectrum.zeroLocus (Ideal.span ({g} : Set A) : Set A))ᶜ := by rw [hspan]
    _ = (PrimeSpectrum.zeroLocus ({g} : Set A))ᶜ := by rw [PrimeSpectrum.zeroLocus_span]
    _ = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) :=
      (PrimeSpectrum.basicOpen_eq_zeroLocus_compl g).symm

/-- Exact characterization of when $O_X$ is a sheaf: `globalFractionPresheaf A` is a sheaf if
and only if the canonical comparison morphism `globalFractionToStructurePresheaf A` to
`Spec.structureSheaf A` is an isomorphism of presheaves. -/
theorem isSheaf_globalFractionPresheaf_iff_isIso (A : Type u) [CommRing A] :
    (globalFractionPresheaf A).IsSheaf ↔ IsIso (globalFractionToStructurePresheaf A) := by
  constructor
  · intro hsheaf
    let Fsh : TopCat.Sheaf CommRingCat.{u} (PrimeSpectrum.Top A) :=
      ⟨globalFractionPresheaf A, hsheaf⟩
    let φ : Fsh ⟶ Spec.structureSheaf A := ⟨globalFractionToStructurePresheaf A⟩
    have hstalk :
        ∀ 𝔭 : PrimeSpectrum.Top A,
          IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} 𝔭).map φ.hom) :=
      isIso_stalkFunctor_globalFractionToStructurePresheaf A
    have hsheaf_iso : IsIso φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ
    exact (TopCat.Sheaf.forget CommRingCat.{u} (PrimeSpectrum.Top A)).map_isIso φ
  · intro hiso
    exact TopCat.Presheaf.isSheaf_of_iso
      (asIso (globalFractionToStructurePresheaf A)).symm (Spec.structureSheaf A).2

/-- Elementary necessary and sufficient criterion for Lemma 3: `globalFractionPresheaf A` is a
sheaf if and only if every regular section on every open set $U \subseteq \mathrm{Spec}\,A$ is
represented by a single global fraction `StructureSheaf.const a f U hu` with $U \subseteq D(f)$.
-/
theorem isSheaf_globalFractionPresheaf_iff_exists_const (A : Type u) [CommRing A] :
    (globalFractionPresheaf A).IsSheaf ↔
      ∀ (U : Opens (PrimeSpectrum.Top A)) (s : (Spec.structureSheaf A).1.obj (op U)),
        ∃ (a f : A) (hu : U ≤ PrimeSpectrum.basicOpen f),
          s = StructureSheaf.const a f U hu := by
  rw [isSheaf_globalFractionPresheaf_iff_isIso, NatTrans.isIso_iff_isIso_app]
  constructor
  · intro hiso U s
    have := hiso (op U)
    let t : globalFractionSubring A U :=
      inv ((globalFractionToStructurePresheaf A).app (op U)) s
    have ht : (globalFractionToStructurePresheaf A).app (op U) t = s := by
      change (((inv ((globalFractionToStructurePresheaf A).app (op U))) ≫
        (globalFractionToStructurePresheaf A).app (op U)) s) = s
      rw [IsIso.inv_hom_id]
      rfl
    obtain ⟨a, f, hf, hfs⟩ := (mem_globalFractionSubring_iff A U t.1).mp t.2
    have hu : U ≤ PrimeSpectrum.basicOpen f :=
      (isUnit_diagLocalizationMap_iff_le_basicOpen A U f).mp hf
    refine ⟨a, f, hu, ?_⟩
    rw [← ht]
    exact globalFractionToStructurePresheaf_app_eq_const A U t hu hfs
  · intro hconst U
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨globalFractionToStructurePresheaf_app_injective A (unop U), fun s ↦ ?_⟩
    obtain ⟨a, f, hu, rfl⟩ := hconst (unop U) s
    have hf : IsUnit (diagLocalizationMap A (unop U) f) :=
      (isUnit_diagLocalizationMap_iff_le_basicOpen A (unop U) f).mpr hu
    let t : globalFractionSubring A (unop U) :=
      diagToGlobalFraction A (unop U) a *
        ⟨hf.unit.inv, inv_mem_globalFractionSubring_of_isUnit A (unop U) hf⟩
    have hft : diagLocalizationMap A (unop U) f * t.1 = diagLocalizationMap A (unop U) a := by
      change diagLocalizationMap A (unop U) f *
        (diagLocalizationMap A (unop U) a * hf.unit.inv) =
        diagLocalizationMap A (unop U) a
      rw [mul_left_comm]
      change diagLocalizationMap A (unop U) a *
        (diagLocalizationMap A (unop U) f * ↑hf.unit⁻¹) =
        diagLocalizationMap A (unop U) a
      rw [hf.mul_val_inv, mul_one]
    exact ⟨t, globalFractionToStructurePresheaf_app_eq_const A (unop U) t hu hft⟩

/-- Whenever every Zariski open subset of $\mathrm{Spec}\,A$ equals a single basic open $D(g)$,
the global fraction presheaf $O_X$ on $\mathrm{Spec}\,A$ is a sheaf. -/
theorem isSheaf_globalFractionPresheaf_of_forall_basicOpen (A : Type u) [CommRing A]
    (hU : ∀ U : Opens (PrimeSpectrum.Top A), ∃ g : A, U = PrimeSpectrum.basicOpen g) :
    (globalFractionPresheaf A).IsSheaf := by
  rw [isSheaf_globalFractionPresheaf_iff_isIso, NatTrans.isIso_iff_isIso_app]
  intro U
  obtain ⟨g, hg⟩ := hU (unop U)
  rw [← op_unop U, hg]
  exact isIso_globalFractionToStructurePresheaf_basicOpen A g

/-- When $A$ is a principal ideal ring, the canonical morphism
$O_X \to \mathcal{O}_X^{\mathrm{std}}$ is an isomorphism of presheaves. -/
theorem isIso_globalFractionToStructurePresheaf_of_isPrincipalIdealRing (A : Type u) [CommRing A]
    [IsPrincipalIdealRing A] :
    IsIso (globalFractionToStructurePresheaf A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  obtain ⟨g, hg⟩ := exists_basicOpen_eq_of_isPrincipalIdealRing A (unop U)
  rw [← op_unop U, hg]
  exact isIso_globalFractionToStructurePresheaf_basicOpen A g

/-- Sufficient condition for Lemma 3: whenever $A$ is a principal ideal ring, the global fraction
presheaf $O_X$ on $\mathrm{Spec}\,A$ is a sheaf. -/
theorem isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing (A : Type u) [CommRing A]
    [IsPrincipalIdealRing A] :
    (globalFractionPresheaf A).IsSheaf :=
  isSheaf_globalFractionPresheaf_of_forall_basicOpen A
    (exists_basicOpen_eq_of_isPrincipalIdealRing A)

/-- The principal ideal ring hypothesis in `isSheaf_globalFractionPresheaf_of_isPrincipalIdealRing`
is strictly sufficient and not necessary: on the 0-dimensional local ring
`TrivSqZeroExt ℚ (Fin 2 → ℚ)`, `globalFractionPresheaf` is a sheaf even though the ring is not a
principal ideal ring. -/
theorem exists_non_isPrincipalIdealRing_isSheaf_globalFractionPresheaf :
    ∃ (A : Type) (_ : CommRing A),
      ¬ IsPrincipalIdealRing A ∧ (globalFractionPresheaf A).IsSheaf := by
  let A := TrivSqZeroExt ℚ (Fin 2 → ℚ)
  refine ⟨A, inferInstance, ?_, ?_⟩
  · intro hpir
    let e₀ : A := TrivSqZeroExt.inr ![1, 0]
    let e₁ : A := TrivSqZeroExt.inr ![0, 1]
    let I : Ideal A := Ideal.span {e₀, e₁}
    obtain ⟨g, hg⟩ := hpir.principal I
    have hI_le : I ≤ RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ (Fin 2 → ℚ)) := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · rfl
      · rfl
    have hg_mem : g ∈ I := by
      rw [hg]
      exact Submodule.subset_span (Set.mem_singleton g)
    have hg_fst : g.fst = 0 := hI_le hg_mem
    have he₀_mem : e₀ ∈ Submodule.span A {g} := hg ▸ Ideal.subset_span (by simp)
    have he₁_mem : e₁ ∈ Submodule.span A {g} := hg ▸ Ideal.subset_span (by simp)
    obtain ⟨h₀, hh₀⟩ := Ideal.mem_span_singleton.mp he₀_mem
    obtain ⟨h₁, hh₁⟩ := Ideal.mem_span_singleton.mp he₁_mem
    have hsnd₀ : (![(1 : ℚ), 0] : Fin 2 → ℚ) = h₀.fst • g.snd := by
      have h := congr_arg TrivSqZeroExt.snd hh₀
      rw [TrivSqZeroExt.snd_mul, hg_fst, zero_smul, zero_add] at h
      simpa [e₀] using h
    have hsnd₁ : (![(0 : ℚ), 1] : Fin 2 → ℚ) = h₁.fst • g.snd := by
      have h := congr_arg TrivSqZeroExt.snd hh₁
      rw [TrivSqZeroExt.snd_mul, hg_fst, zero_smul, zero_add] at h
      simpa [e₁] using h
    have h00 : (1 : ℚ) = h₀.fst * g.snd 0 := congr_fun hsnd₀ 0
    have h01 : (0 : ℚ) = h₀.fst * g.snd 1 := congr_fun hsnd₀ 1
    have h10 : (0 : ℚ) = h₁.fst * g.snd 0 := congr_fun hsnd₁ 0
    have h11 : (1 : ℚ) = h₁.fst * g.snd 1 := congr_fun hsnd₁ 1
    nlinarith [h00, h01, h10, h11]
  · have hunit : ∀ x : A, x.fst ≠ 0 → IsUnit x := by
      intro x hx
      let y : A := TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ ^ 2) • x.snd)
      have hy_fst : y.fst = x.fst⁻¹ := by
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      have hy_snd : y.snd = -(x.fst⁻¹ ^ 2) • x.snd := by
        rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
      · apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_mul, hy_fst, TrivSqZeroExt.fst_one, mul_inv_cancel₀ hx]
        · rw [TrivSqZeroExt.snd_mul, hy_fst, hy_snd, TrivSqZeroExt.snd_one, op_smul_eq_smul]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [pow_two, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
            neg_add_cancel]
      · apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_mul, hy_fst, TrivSqZeroExt.fst_one, inv_mul_cancel₀ hx]
        · rw [TrivSqZeroExt.snd_mul, hy_fst, hy_snd, TrivSqZeroExt.snd_one, op_smul_eq_smul]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [pow_two, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
            add_neg_cancel]
    have hsq : ∀ x : A, x.fst = 0 → x * x = 0 := by
      intro x hx
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, hx, mul_zero]
      · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_zero, hx, zero_smul, zero_add,
          op_smul_eq_smul, zero_smul]
    have hmem : ∀ (𝔭 : PrimeSpectrum A) (x : A), x ∈ 𝔭.asIdeal ↔ x.fst = 0 := by
      intro 𝔭 x
      constructor
      · intro hx
        by_contra hne
        exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (hunit x hne))
      · intro hx
        have hmul : x * x ∈ 𝔭.asIdeal := by
          rw [hsq x hx]
          exact 𝔭.asIdeal.zero_mem
        exact (𝔭.isPrime.mem_or_mem hmul).elim id id
    have hsub : Subsingleton (PrimeSpectrum A) := by
      refine ⟨fun 𝔭 𝔮 ↦ PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
      rw [hmem 𝔭 x, hmem 𝔮 x]
    apply isSheaf_globalFractionPresheaf_of_forall_basicOpen
    intro U
    by_cases hne : ∃ 𝔭₀ : PrimeSpectrum A, 𝔭₀ ∈ U
    · obtain ⟨𝔭₀, h𝔭₀⟩ := hne
      refine ⟨1, SetLike.coe_injective ?_⟩
      ext 𝔮
      simp only [SetLike.mem_coe, PrimeSpectrum.basicOpen_one, Opens.coe_top, Set.mem_univ,
        iff_true]
      rw [hsub.elim 𝔮 𝔭₀]
      exact h𝔭₀
    · refine ⟨0, SetLike.coe_injective ?_⟩
      ext 𝔮
      simp only [SetLike.mem_coe, PrimeSpectrum.basicOpen_zero, Opens.coe_bot,
        Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hne ⟨𝔮, h⟩

end Papers.arxiv_2511_03433
