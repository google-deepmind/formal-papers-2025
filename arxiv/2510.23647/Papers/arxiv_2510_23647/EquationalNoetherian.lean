module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. van Nispen, "Coherent Conditions:
   Algebraic Geometry for Arbitrary Classes of Algebras", arXiv:2510.23647,
   https://arxiv.org/abs/2510.23647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23647.FreeAlgebraSpectrum
public import Papers.arxiv_2510_23647.IrreducibleSpectrum
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Order.CompactlyGenerated

/-!
# Equationally Noetherian Algebras, Classes, and Prime Decompositions

Formalizes Section 4 (Theorem 4.2, Corollaries 4.3–4.4, Remark 4.5, Theorem 4.6, and Corollary 4.7)
and the Section 5.2 combined prime decomposition theorem (Theorem 5.11) of `arXiv:2510.23647v1`
inside `namespace Papers.arxiv_2510_23647` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with Hilbert's basis theorem for commutative rings.

## Main declarations

- `IsEquationallyNoetherianAlg`, `IsEquationallyNoetherianClass`, `CoherentCondition.IsNoetherian`,
  `equationalNoetherian_tfae`, `coherentCondition_isNoetherian_iff_fg_noetherianSpace`,
  `isEquationallyNoetherianClass_of_wellFoundedGT_freeObj`.
- `CoherentCondition.IsNoetherian.radical`, `isCompact_subset_spec_of_isNoetherian_fg`,
  `compactSpace_spec_of_isCompactElement_top`.
- `radCong_ker_evalFree_eq_of_mem_classQ`, `fg_quasivariety_isp_reduced_separated_tfae`,
  `localClosure`, `IsEquationallyNoetherianClass.localClosure`,
  `classQ_eq_localClosure_classISP`, `IsEquationallyNoetherianClass.classQ`.
- `exists_finset_primeRadical_sInf_eq`, `exists_finset_primeRadical_phi_sInf_eq`,
  `isEquationallyNoetherianClass_of_subset_commRing`, `isEquationallyNoetherianAlg_of_commRing`,
  `int_commRing_equationalNoetherian_nonvacuity`.

## Source correspondence

- `UAGfromCoherentConditions.tex` (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29):
  Section 4 (Definitions 4.1–4.2, Proposition 4.1, Theorem 4.2, Corollaries 4.3–4.4, Remark 4.5,
  Theorem 4.6, Corollary 4.7) and Section 5.2 (Theorem 5.11).

## Formalization notes

Proposition 4.1 requires binary-intersection closure of `ℬ` (`ClosureSystem.lean`), and finite prime
decomposition in Theorem 5.11 uses `primeRadical` (`IrreducibleSpectrum.lean`).
-/

public section

universe u v w w' w''

open FirstOrder CategoryTheory TopologicalSpace
open FirstOrder.Language (Congruence FreeAlgebra Quasivariety Term Variety)
open Papers.arxiv_2510_23647.ClosureSys
open scoped Papers.arxiv_2510_23647.ClosureSys

namespace Papers.arxiv_2510_23647

/-! ### Equationally Noetherian Algebras -/
section EquationalNoetherianAlg
variable {L : Language.{u, v}}

/-- An `L`-structure `A` is equationally Noetherian if every system `T` in `Fin n` admits a
finite subsystem `T₀ ⊆ T` with `algSet A (↑T₀) = algSet A T`. -/
def IsEquationallyNoetherianAlg (A : Type w) [L.Structure A] : Prop :=
  ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
    ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
      (↑T₀ : Set _) ⊆ T ∧ algSet (L := L) A ↑T₀ = algSet A T
/-- Definitional equality for `IsEquationallyNoetherianAlg`. -/
theorem isEquationallyNoetherianAlg_def (A : Type w) [L.Structure A] :
    IsEquationallyNoetherianAlg (L := L) A = ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
      ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
        (↑T₀ : Set _) ⊆ T ∧ algSet (L := L) A ↑T₀ = algSet A T := by rfl
/-- Unfolding characterization of `IsEquationallyNoetherianAlg`. -/
@[simp, grind =] theorem isEquationallyNoetherianAlg_iff {A : Type w} [L.Structure A] :
    IsEquationallyNoetherianAlg (L := L) A ↔ ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
      ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
        (↑T₀ : Set _) ⊆ T ∧ algSet (L := L) A ↑T₀ = algSet A T := by rfl

private theorem algSet_of_embedding {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (e : B ↪[L] A) {n : ℕ} {T₀ : Finset (L.Term (Fin n) × L.Term (Fin n))}
    {T : Set (L.Term (Fin n) × L.Term (Fin n))} (h : algSet (L := L) A ↑T₀ ⊆ algSet A T) :
    algSet (L := L) B ↑T₀ ⊆ algSet B T := fun _ hb ↦ mem_algSet_iff.mpr fun p hp ↦ e.injective <| by
  rw [← Language.HomClass.realize_term e, ← Language.HomClass.realize_term e]
  refine mem_algSet_iff.mp (h (mem_algSet_iff.mpr fun q hq ↦ ?_)) p hp
  rw [Language.HomClass.realize_term e, Language.HomClass.realize_term e, mem_algSet_iff.mp hb q hq]

/-- `A` is equationally Noetherian iff every `T` has finite `T₀ ⊆ T` with `algSet A ↑T₀ ⊆
algSet A T`. -/
theorem isEquationallyNoetherianAlg_iff_subset {A : Type w} [L.Structure A] :
    IsEquationallyNoetherianAlg (L := L) A ↔ ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
      ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
        (↑T₀ : Set _) ⊆ T ∧ algSet (L := L) A ↑T₀ ⊆ algSet A T := by
  rw [isEquationallyNoetherianAlg_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun hsub ↦
    ⟨fun heq ↦ heq.le, fun hle ↦ Set.Subset.antisymm hle (fun _ ha ↦
      mem_algSet_iff.mpr fun p hp ↦ mem_algSet_iff.mp ha p (hsub hp))⟩

/-- Equational Noetherianness passes to subalgebras and arbitrary `L`-embeddings. -/
theorem IsEquationallyNoetherianAlg.of_embedding {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (e : B ↪[L] A) (hA : IsEquationallyNoetherianAlg (L := L) A) :
    IsEquationallyNoetherianAlg (L := L) B := by
  rw [isEquationallyNoetherianAlg_iff_subset (L := L)] at hA ⊢
  exact fun n T ↦ let ⟨T₀, hsub, hT₀⟩ := hA n T; ⟨T₀, hsub, algSet_of_embedding e hT₀⟩
/-- Equational Noetherianness transfers along `L`-isomorphisms. -/
theorem IsEquationallyNoetherianAlg.of_equiv {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (e : A ≃[L] B) (hA : IsEquationallyNoetherianAlg (L := L) A) :
    IsEquationallyNoetherianAlg (L := L) B := hA.of_embedding e.symm.toEmbedding
/-- Isomorphic `L`-structures are simultaneously equationally Noetherian. -/
theorem isEquationallyNoetherianAlg_equiv_iff {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    IsEquationallyNoetherianAlg (L := L) A ↔ IsEquationallyNoetherianAlg (L := L) B :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end EquationalNoetherianAlg

/-! ### Equationally Noetherian Classes and Noetherian Coherent Conditions -/
section EquationalNoetherianClass
variable {L : Language.{u, v}}

/-- A class `K` of bundled `L`-structures is equationally Noetherian if every system `T` in
`Fin n` has a finite subsystem `T₀ ⊆ T` entailing `T` across `K`. -/
def IsEquationallyNoetherianClass (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
    ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
      (↑T₀ : Set _) ⊆ T ∧ ∀ A ∈ K, algSet (L := L) A ↑T₀ ⊆ algSet A T
/-- Definitional equality for `IsEquationallyNoetherianClass`. -/
theorem isEquationallyNoetherianClass_def (K : Set (Bundled.{w} L.Structure)) :
    IsEquationallyNoetherianClass K = ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
      ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
        (↑T₀ : Set _) ⊆ T ∧ ∀ A ∈ K, algSet (L := L) A ↑T₀ ⊆ algSet A T := by rfl
/-- Unfolding characterization of `IsEquationallyNoetherianClass`. -/
@[simp, grind =] theorem isEquationallyNoetherianClass_iff {K : Set (Bundled.{w} L.Structure)} :
    IsEquationallyNoetherianClass K ↔ ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
      ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
        (↑T₀ : Set _) ⊆ T ∧ ∀ A ∈ K, algSet (L := L) A ↑T₀ ⊆ algSet A T := by rfl

/-- Equivalent formulation of `IsEquationallyNoetherianClass` via `algSet A (↑T₀) = algSet A T`. -/
theorem isEquationallyNoetherianClass_iff_algSet_eq {K : Set (Bundled.{w} L.Structure)} :
    IsEquationallyNoetherianClass K ↔ ∀ (n : ℕ) (T : Set (L.Term (Fin n) × L.Term (Fin n))),
      ∃ T₀ : Finset (L.Term (Fin n) × L.Term (Fin n)),
        (↑T₀ : Set _) ⊆ T ∧ ∀ A ∈ K, algSet (L := L) A ↑T₀ = algSet A T := by
  rw [isEquationallyNoetherianClass_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun hsub ↦
    forall₂_congr fun _ _ ↦ ⟨fun hle ↦ Set.Subset.antisymm hle (fun _ ha ↦
      mem_algSet_iff.mpr fun p hp ↦ mem_algSet_iff.mp ha p (hsub hp)), fun h ↦ h.le⟩
/-- Any subclass of an equationally Noetherian class is equationally Noetherian. -/
theorem IsEquationallyNoetherianClass.mono {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hsub : K₁ ⊆ K₂) (hK₂ : IsEquationallyNoetherianClass K₂) : IsEquationallyNoetherianClass K₁ :=
  isEquationallyNoetherianClass_iff.mpr fun n T ↦
    let ⟨T₀, hT₀, hall⟩ := isEquationallyNoetherianClass_iff.mp hK₂ n T
    ⟨T₀, hT₀, fun A hA ↦ hall A (hsub hA)⟩
/-- A singleton class `{A}` is equationally Noetherian iff `A` is equationally Noetherian. -/
theorem isEquationallyNoetherianClass_singleton_iff {A : Type w} [L.Structure A] :
    IsEquationallyNoetherianClass
        ({Bundled.of (c := L.Structure) A} : Set (Bundled.{w} L.Structure)) ↔
      IsEquationallyNoetherianAlg (L := L) A := by
  rw [isEquationallyNoetherianClass_iff, isEquationallyNoetherianAlg_iff_subset (L := L)]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h (Bundled.of (c := L.Structure) A) rfl,
     fun h B hB ↦ by rw [Set.mem_singleton_iff] at hB; subst hB; exact h⟩
/-- Closing a class under `Language.classS` preserves and reflects equational Noetherianness. -/
theorem isEquationallyNoetherianClass_classS_iff {K : Set (Bundled.{w} L.Structure)} :
    IsEquationallyNoetherianClass (Language.classS K) ↔ IsEquationallyNoetherianClass K := by
  refine ⟨fun h ↦ h.mono (Language.subset_classS K), fun h ↦ ?_⟩
  rw [isEquationallyNoetherianClass_iff] at h ⊢
  intro n T; obtain ⟨T₀, hT₀, hall⟩ := h n T
  exact ⟨T₀, hT₀, fun B ⟨A, hAK, ⟨e⟩⟩ ↦ algSet_of_embedding e (hall A hAK)⟩

/-- `K ⊆ Mod(V.equations)` is equationally Noetherian iff equational systems on `F_V(Fin n)`
reduce to finite subsystems in `K`. -/
theorem isEquationallyNoetherianClass_iff_entailsEq_freeObj (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    IsEquationallyNoetherianClass K ↔
      ∀ (n : ℕ) (T : Set (Quasivariety.freeObj V.toQuasivariety (Fin n) ×
          Quasivariety.freeObj V.toQuasivariety (Fin n))),
        ∃ T₀ : Finset (Quasivariety.freeObj V.toQuasivariety (Fin n) ×
            Quasivariety.freeObj V.toQuasivariety (Fin n)),
          (↑T₀ : Set _) ⊆ T ∧ entailsEq K hKV (↑T₀) T := by
  classical
  rw [isEquationallyNoetherianClass_iff]; constructor
  · intro hK n T
    let π := Prod.map (freeObjQuotMk V (Fin n)) (freeObjQuotMk V (Fin n))
    have hπ := (freeObjQuotMk_surjective V (Fin n)).prodMap (freeObjQuotMk_surjective V (Fin n))
    obtain ⟨T₀', hsub', hall⟩ := hK n (π ⁻¹' T)
    refine ⟨T₀'.image π, ?_, (entailsEq_iff K hKV _ _).mpr fun A hAK a hsat ↦ ?_⟩
    · rw [Finset.coe_image]; exact (Set.image_mono hsub').trans (Set.image_preimage_subset π T)
    · let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK); rw [Finset.coe_image] at hsat
      have hsat' := (satisfiesFreeSystem_image_freeObjQuotMk_iff hA (π ⁻¹' T) a).mpr <|
        mem_algSet_iff.mp <| hall A hAK <| mem_algSet_iff.mpr <|
          (satisfiesFreeSystem_image_freeObjQuotMk_iff hA (↑T₀' : Set _) a).mp hsat
      rwa [hπ.image_preimage T] at hsat'
  · intro hF n T'
    let π := Prod.map (freeObjQuotMk V (Fin n)) (freeObjQuotMk V (Fin n))
    obtain ⟨T₀, hT₀sub, hent⟩ := hF n (π '' T')
    choose f hf_mem hf_eq using fun q (hq : q ∈ T₀) ↦ hT₀sub (Finset.mem_coe.mpr hq)
    let T₀' : Finset (L.Term (Fin n) × L.Term (Fin n)) := T₀.attach.image fun q ↦ f q.1 q.2
    refine ⟨T₀', fun _ hp ↦ let ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
        hq ▸ hf_mem q.1 q.2, fun A hAK a ha ↦ ?_⟩
    let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)
    refine mem_algSet_iff.mpr ((satisfiesFreeSystem_image_freeObjQuotMk_iff hA T' a).mp
      ((entailsEq_iff K hKV _ _).mp hent A hAK a
        ((satisfiesFreeSystem_iff _ _ _).mpr fun q hq ↦ ?_)))
    have hq' := Finset.mem_coe.mp hq
    rw [← congrArg Prod.fst (hf_eq q hq'), ← congrArg Prod.snd (hf_eq q hq')]
    change evalFree hA a (freeObjQuotMk V (Fin n) (f q hq').1) =
      evalFree hA a (freeObjQuotMk V (Fin n) (f q hq').2)
    rw [evalFree_freeObjQuotMk, evalFree_freeObjQuotMk]
    exact mem_algSet_iff.mp ha (f q hq')
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hq'⟩, Finset.mem_attach _ _, rfl⟩))

/-- A coherent condition `φ` on `V` is Noetherian if `F(φ)` is equationally Noetherian. -/
def CoherentCondition.IsNoetherian {V : L.Variety} (φ : CoherentCondition.{u, v, w} V) : Prop :=
  IsEquationallyNoetherianClass (fundamentalClass φ)
/-- Definitional equality for `CoherentCondition.IsNoetherian`. -/
theorem CoherentCondition.isNoetherian_def {V : L.Variety} (φ : CoherentCondition.{u, v, w} V) :
    φ.IsNoetherian = IsEquationallyNoetherianClass (fundamentalClass φ) := by rfl
/-- Unfolding characterization of `CoherentCondition.IsNoetherian`. -/
@[simp, grind =] theorem CoherentCondition.isNoetherian_iff {V : L.Variety}
    {φ : CoherentCondition.{u, v, w} V} :
    φ.IsNoetherian ↔ IsEquationallyNoetherianClass (fundamentalClass φ) := by rfl
/-- `Φ_V(K)` is Noetherian iff `K ⊆ Mod(V.equations)` is equationally Noetherian. -/
theorem isNoetherian_phi_iff [L.IsAlgebraic] (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    (phi V K : CoherentCondition.{u, v, w} V).IsNoetherian ↔ IsEquationallyNoetherianClass K := by
  rw [CoherentCondition.isNoetherian_iff, fundamentalClass_phi V hKV,
    isEquationallyNoetherianClass_classS_iff]

end EquationalNoetherianClass

/-! ### Equivalent Characterizations of Equational Noetherianness -/
section EquivalentConditions
variable {L : Language.{u, v}}

section GeneralSpectrumChainConditions
variable {A : Type w} [L.Structure A]

/-- DCC on `(zariskiClosureSpec S).Closeds` is equivalent to ACC on `rspecCong S`. -/
theorem wellFoundedLT_zariskiClosureSpec_closeds_iff_wellFoundedGT_rspecCong
    (S : Set (L.Congruence A)) :
    WellFoundedLT (zariskiClosureSpec S).Closeds ↔ WellFoundedGT (rspecCong S) :=
  let e := rspecOrderIsoCloseds S
  ⟨fun _ ↦ (wellFoundedLT_dual_iff (rspecCong S)).mp e.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ e.symm.toOrderEmbedding.wellFoundedLT⟩
/-- `zariskiTopologySpec S` is Noetherian iff `(zariskiClosureSpec S).Closeds` satisfies DCC. -/
theorem noetherianSpace_zariskiTopologySpec_iff_wellFoundedLT_closeds
    (S : Set (L.Congruence A)) :
    @NoetherianSpace S (zariskiTopologySpec S) ↔ WellFoundedLT (zariskiClosureSpec S).Closeds := by
  let _ : TopologicalSpace S := zariskiTopologySpec S
  let ℬ : Set (Set S) := {X : Set S | (zariskiClosureSpec S).IsClosed X}
  have hℬ_inter : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ∩ B₂ ∈ ℬ := fun B₁ hB₁ B₂ hB₂ ↦ by
    have hinf := (zariskiClosureSpec S).sInf_isClosed (S := {B₁, B₂}) fun _ h ↦
      by rcases h with rfl | rfl <;> assumption
    change (zariskiClosureSpec S).IsClosed (B₁ ∩ B₂)
    rwa [Set.sInf_eq_sInter, Set.sInter_pair] at hinf
  rw [Prebasis.noetherianSpace_iff_wellFoundedLT_of_prebasis_inter ℬ rfl hℬ_inter]
  exact ⟨fun hwf ↦ Subrelation.wf (r := InvImage (fun B₁ B₂ : ℬ ↦ B₁.1 ⊂ B₂.1)
      (fun C : (zariskiClosureSpec S).Closeds ↦ (⟨C.1, C.2⟩ : ℬ)))
      (fun {_ _} h ↦ h) (InvImage.wf _ hwf),
    fun hwf ↦ Subrelation.wf (r := InvImage (· < ·)
      (fun B : ℬ ↦ (⟨B.1, B.2⟩ : (zariskiClosureSpec S).Closeds)))
      (fun {_ _} h ↦ h) (InvImage.wf _ hwf)⟩
/-- `zariskiTopologySpec S` is Noetherian iff `rspecCong S` satisfies ACC. -/
theorem noetherianSpace_zariskiTopologySpec_iff_wellFoundedGT_rspecCong
    (S : Set (L.Congruence A)) :
    @NoetherianSpace S (zariskiTopologySpec S) ↔ WellFoundedGT (rspecCong S) :=
  (noetherianSpace_zariskiTopologySpec_iff_wellFoundedLT_closeds S).trans
    (wellFoundedLT_zariskiClosureSpec_closeds_iff_wellFoundedGT_rspecCong S)

end GeneralSpectrumChainConditions

private def freeObjCongrEquiv (V : L.Variety) {X : Type w'} {Y : Type w''} (e : X ≃ Y) :
    Quasivariety.freeObj V.toQuasivariety X ≃[L] Quasivariety.freeObj V.toQuasivariety Y :=
  let f := evalFree (freeObj_models_variety V Y) (Quasivariety.freeVar V.toQuasivariety Y ∘ e)
  let g := evalFree (freeObj_models_variety V X) (Quasivariety.freeVar V.toQuasivariety X ∘ e.symm)
  have hl : g.comp f = Language.Hom.id L _ := Quasivariety.freeObj_hom_ext fun _ ↦ by simp [f, g]
  have hr : f.comp g = Language.Hom.id L _ := Quasivariety.freeObj_hom_ext fun _ ↦ by simp [f, g]
  { toFun := f, invFun := g, left_inv := DFunLike.congr_fun hl, map_fun' := f.map_fun',
    right_inv := DFunLike.congr_fun hr, map_rel' := fun r xs ↦ ⟨fun h ↦ by
      have h' := g.map_rel r (f ∘ xs) h
      rwa [show g ∘ f ∘ xs = xs from funext fun i ↦ DFunLike.congr_fun hl (xs i)] at h',
      f.map_rel r xs⟩ }

private theorem freeObj_fg (V : L.Variety) (X : Type w') [Finite X] :
    Language.Structure.FG L (Quasivariety.freeObj V.toQuasivariety X) := by
  have hall : ∀ t : L.Term X,
      t ∈ Language.Substructure.closure L (Set.range (Term.var : X → L.Term X)) := fun t ↦ by
    induction t with
    | var x => exact Language.Substructure.subset_closure ⟨x, rfl⟩
    | func f ts ih => exact (Language.Substructure.closure L _).fun_mem f ts ih
  exact (Language.Structure.fg_iff.mpr
    ⟨Set.range (Term.var : X → L.Term X), Set.finite_range _, top_unique fun t _ ↦ hall t⟩
    ).map_of_surjective (freeObjQuotMk V X) (freeObjQuotMk_surjective V X)

private theorem exists_evalFree_surjective_of_fg {V : L.Variety} {B : Type w''} [L.Structure B]
    (hB : V.Models B) (hFG : Language.Structure.FG L B) :
    ∃ (n : ℕ) (b : Fin n → B), Function.Surjective (evalFree hB b) := by
  obtain ⟨S, hSfin, hScl⟩ := Language.Structure.fg_iff.mp hFG
  let s := hSfin.toFinset; let e := s.equivFin.symm; let b : Fin s.card → B := fun i ↦ (e i).1
  have hsurj : Function.Surjective (Term.evalHom (L := L) b) := by
    rw [← Language.Hom.range_eq_top]; refine top_unique (hScl ▸ Language.Substructure.closure_le.mpr
      fun x hx ↦ ⟨Term.var (e.symm ⟨x, hSfin.mem_toFinset.mpr hx⟩), ?_⟩)
    change b (e.symm ⟨x, hSfin.mem_toFinset.mpr hx⟩) = x; simp [b]
  exact ⟨s.card, b, fun x ↦ let ⟨t, ht⟩ := hsurj x
    ⟨freeObjQuotMk V (Fin s.card) t, (evalFree_freeObjQuotMk hB b t).trans ht⟩⟩

/-- If `K ⊆ Mod(V.equations)` is equationally Noetherian, then for every `n : ℕ` the poset of
`Φ_V(K)`-radical congruences on `F_V(Fin n)` satisfies ACC. -/
theorem wellFoundedGT_rspecCong_freeObj_of_isEquationallyNoetherianClass [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K) (n : ℕ) :
    WellFoundedGT (rspecCong (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))) := by
  classical
  let F := Quasivariety.freeObj V.toQuasivariety (Fin n); let S := specOfClass K F
  rw [wellFoundedGT_iff_monotone_chain_condition]; intro θ
  let U : Set (F × F) := ⋃ i : ℕ, {p : F × F | (θ i).1 p.1 p.2}
  have hconU : Congruence.conGenSet U = ⨆ i : ℕ, (θ i).1 := le_antisymm
    (Congruence.conGenSet_le_iff.mpr fun _ hp ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp hp; le_iSup (fun j : ℕ ↦ (θ j).1) i hi)
    (iSup_le fun i _ _ hxy ↦ Congruence.le_conGenSet_of_mem (Set.mem_iUnion.mpr ⟨i, hxy⟩))
  obtain ⟨T₀, hT₀sub, hent⟩ := (isEquationallyNoetherianClass_iff_entailsEq_freeObj V hKV).mp hK n U
  have hjoin_le : radCong S (⨆ i : ℕ, (θ i).1) ≤ radSetSpec S (↑T₀) := by
    rw [← hconU, radSetSpec_def, ← radCong_idem S (Congruence.conGenSet (↑T₀))]
    exact radCong_mono S (Congruence.conGenSet_le_iff.mpr
      ((subset_radSet_freeObj_iff_entailsEq V hKV (Fin n) U (↑T₀)).mpr hent))
  choose idx hidx using fun p (hp : p ∈ T₀) ↦ Set.mem_iUnion.mp (hT₀sub (Finset.mem_coe.mpr hp))
  let N : ℕ := T₀.attach.sup fun p ↦ idx p.1 p.2
  have hstab : ∀ k : ℕ, N ≤ k → (θ k).1 = radCong S (⨆ i : ℕ, (θ i).1) := fun k hk ↦
    le_antisymm ((le_iSup (fun i : ℕ ↦ (θ i).1) k).trans (le_radCong S _))
      (hjoin_le.trans ((radCong_mono S (Congruence.conGenSet_le_iff.mpr fun p hp ↦
        θ.monotone ((Finset.le_sup (f := fun q : {x // x ∈ T₀} ↦ idx q.1 q.2)
          (Finset.mem_attach T₀ ⟨p, Finset.mem_coe.mp hp⟩)).trans hk)
          (hidx p (Finset.mem_coe.mp hp)))).trans_eq (radCong_eq_self_of_mem (θ k).2)))
  exact ⟨N, fun m hm ↦ Subtype.ext (by rw [hstab N le_rfl, hstab m hm])⟩
/-- If `K ⊆ Mod(V.equations)` is equationally Noetherian, Zariski closed sets on
`Spec^{Φ_V(K)} F_V(Fin n)` satisfy DCC. -/
theorem wellFoundedLT_zariskiClosureSpec_freeObj_of_isEquationallyNoetherianClass [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K) (n : ℕ) :
    WellFoundedLT (zariskiClosureSpec
      (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))).Closeds :=
  (wellFoundedLT_zariskiClosureSpec_closeds_iff_wellFoundedGT_rspecCong _).mpr
    (wellFoundedGT_rspecCong_freeObj_of_isEquationallyNoetherianClass V hKV hK n)
/-- If `K ⊆ Mod(V.equations)` is equationally Noetherian, `Spec^{Φ_V(K)} F_V(Fin n)` is
Noetherian. -/
theorem noetherianSpace_specOfClass_freeObj_of_isEquationallyNoetherianClass [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K) (n : ℕ) :
    @NoetherianSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))
      (zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))) :=
  (noetherianSpace_zariskiTopologySpec_iff_wellFoundedGT_rspecCong _).mpr
    (wellFoundedGT_rspecCong_freeObj_of_isEquationallyNoetherianClass V hKV hK n)

/-- Whenever `Spec^{Φ_V(K)} F_V(X)` is Noetherian, every disjunctive system `S` over `F_V(X)`
admits a finite subsystem `S₀ ⊆ S` logically equivalent to `S` in `K`. -/
theorem exists_finset_entailsDisj_of_noetherianSpace_freeObj [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) {X : Type w'}
    (hN : @NoetherianSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))
      (zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))))
    (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))) :
    ∃ S₀ : Finset (DisjEq (Quasivariety.freeObj V.toQuasivariety X)),
      (↑S₀ : Set _) ⊆ S ∧ entailsDisj K hKV (↑S₀) S ∧ entailsDisj K hKV S (↑S₀) := by
  classical
  let F := Quasivariety.freeObj V.toQuasivariety X; let Sp := specOfClass K F
  let _ : TopologicalSpace Sp := zariskiTopologySpec Sp
  let 𝒞 : Set (Closeds Sp) :=
    {C | ∃ S' : Finset (DisjEq F), (↑S' : Set (DisjEq F)) ⊆ S ∧ C.1 = disjZero K hKV (↑S')}
  obtain ⟨C₀, ⟨S₀, hS₀sub, hC₀eq⟩, hC₀min⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Closeds Sp → Closeds Sp → Prop)).has_min 𝒞
      ⟨⟨disjZero K hKV (↑(∅ : Finset (DisjEq F))), isClosed_zariskiTopologySpec_disjZero K hKV _⟩,
        ∅, by simp, rfl⟩
  refine ⟨S₀, hS₀sub, ?_, (entailsDisj_iff K hKV _ _).mpr fun _ _ _ hsat ↦
    (satisfiesDisjSystem_iff _ _ _).mpr fun Φ hΦ ↦
      (satisfiesDisjSystem_iff _ _ _).mp hsat Φ (hS₀sub hΦ)⟩
  rw [← disjZero_subset_iff_entailsDisj K hKV]; intro θ hθ
  rw [mem_disjZero_iff K hKV, entailsCongDisj_iff K hKV]; intro A hAK a hθa
  rw [satisfiesDisjSystem_iff]; intro Φ hΦ
  let C₁ : Closeds Sp :=
    ⟨disjZero K hKV (↑(insert Φ S₀)), isClosed_zariskiTopologySpec_disjZero K hKV _⟩
  have hC₁_inter : C₁.1 = disjZero K hKV (↑S₀) ∩ disjZero K hKV {Φ} := by
    ext ψ; simp only [C₁, Finset.coe_insert, mem_disjZero_iff K hKV, entailsCongDisj_iff K hKV,
      satisfiesDisjSystem_iff, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fun B hB b hψ Ψ hΨ ↦ h B hB b hψ Ψ (.inr hΨ),
      fun B hB b hψ Ψ hEq ↦ hEq ▸ h B hB b hψ Φ (.inl rfl)⟩,
      fun ⟨h₀, hΦ'⟩ B hB b hψ Ψ hΨ ↦ hΨ.elim (hΦ' B hB b hψ Ψ) (h₀ B hB b hψ Ψ)⟩
  have heq : C₁.1 = C₀.1 := by_contra fun hne ↦ hC₀min C₁
    ⟨insert Φ S₀, Finset.coe_insert Φ S₀ ▸ Set.insert_subset hΦ hS₀sub, rfl⟩
    (lt_of_le_of_ne (show C₁.1 ⊆ C₀.1 from hC₁_inter ▸ hC₀eq ▸ Set.inter_subset_left) fun h ↦
      hne (congrArg Closeds.carrier h))
  have hθ₁ : θ ∈ C₁.1 := by rwa [heq, hC₀eq]
  rw [hC₁_inter] at hθ₁
  exact (satisfiesDisjSystem_iff _ _ _).mp
    ((entailsCongDisj_iff K hKV _ _).mp ((mem_disjZero_iff K hKV).mp hθ₁.2) A hAK a hθa) Φ rfl

/-- Cross-universe Noetherianness of `Spec^{Φ_V(K)} B` for finitely generated `B ∈ V`. -/
theorem noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K)
    {B : Type w''} [L.Structure B] (hB : V.Models B) (hFG : Language.Structure.FG L B) :
    @NoetherianSpace (specOfClass K B) (zariskiTopologySpec (specOfClass K B)) := by
  obtain ⟨n, b, hsurj⟩ := exists_evalFree_surjective_of_fg hB hFG
  let F := Quasivariety.freeObj V.toQuasivariety (Fin n)
  let _ : TopologicalSpace (specOfClass K F) := zariskiTopologySpec (specOfClass K F)
  let _ : TopologicalSpace (specOfClass K B) := zariskiTopologySpec (specOfClass K B)
  have _ : NoetherianSpace (specOfClass K F) :=
    noetherianSpace_specOfClass_freeObj_of_isEquationallyNoetherianClass V hKV hK n
  have _ : NoetherianSpace
      (zariskiZeroSpec (specOfClass K F) {p | Congruence.ker (evalFree hB b) p.1 p.2}) :=
    Topology.IsInducing.subtypeVal.noetherianSpace
  exact (specOfClassSurjectiveHomeomorph K (evalFree hB b) hsurj).symm.isInducing.noetherianSpace
/-- Cross-universe DCC on Zariski closed sets of `specOfClass K B` for f.g. `B ∈ V`. -/
theorem wellFoundedLT_zariskiClosureSpec_of_isEquationallyNoetherianClass_fg [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K)
    {B : Type w''} [L.Structure B] (hB : V.Models B) (hFG : Language.Structure.FG L B) :
    WellFoundedLT (zariskiClosureSpec (specOfClass K B)).Closeds :=
  (noetherianSpace_zariskiTopologySpec_iff_wellFoundedLT_closeds _).mp
    (noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg V hKV hK hB hFG)
/-- Cross-universe ACC on `rspecCong (specOfClass K B)` for f.g. `B ∈ V`. -/
theorem wellFoundedGT_rspecCong_of_isEquationallyNoetherianClass_fg [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K)
    {B : Type w''} [L.Structure B] (hB : V.Models B) (hFG : Language.Structure.FG L B) :
    WellFoundedGT (rspecCong (specOfClass K B)) :=
  (noetherianSpace_zariskiTopologySpec_iff_wellFoundedGT_rspecCong _).mp
    (noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg V hKV hK hB hFG)
/-- If `φ` is Noetherian on `V` and `A ∈ V` is finitely generated, `Spec^φ A` is Noetherian. -/
theorem noetherianSpace_spec_of_isNoetherian_fg [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) (hφ : φ.IsNoetherian)
    {A : Type w} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A) :
    @NoetherianSpace (φ.spec A hA) (zariskiTopology φ hA) := by
  have hN := noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg V
    (fundamentalClass_subset_models φ) hφ hA hFG
  have hphi : phi V (fundamentalClass φ) = φ := phi_fundamentalClass φ
  change @NoetherianSpace ((phi V (fundamentalClass φ)).spec A hA)
    (zariskiTopology (phi V (fundamentalClass φ)) hA) at hN
  rwa [hphi] at hN

private theorem freeObjCongr_noetherianSpace [L.IsAlgebraic] (V : L.Variety)
    (K : Set (Bundled.{w} L.Structure)) {X : Type w'} {Y : Type w''} (e : X ≃ Y)
    (hN : @NoetherianSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety X))
      (zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety X)))) :
    @NoetherianSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety Y))
      (zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety Y))) :=
  let tX : TopologicalSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety X)) :=
    zariskiTopologySpec _
  let tY : TopologicalSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety Y)) :=
    zariskiTopologySpec _
  @Topology.IsInducing.noetherianSpace _ _ tX tY hN _ (@Homeomorph.isInducing _ _ tY tX
    (specOfClassHomeomorphOfEquiv (K := K) (freeObjCongrEquiv V e)))

private theorem evalFree_ulift_comp_symm {V : L.Variety} {n : ℕ}
    {A : Type w} [L.Structure A] (hA : V.Models A) (a : Fin n → A)
    (z : Quasivariety.freeObj V.toQuasivariety (Fin n)) :
    evalFree hA (a ∘ Equiv.ulift)
        ((freeObjCongrEquiv V (Equiv.ulift : ULift.{w'} (Fin n) ≃ Fin n)).symm z) =
      evalFree hA a z := by
  have hhom : (evalFree hA (a ∘ Equiv.ulift)).comp
      (freeObjCongrEquiv V (Equiv.ulift : ULift.{w'} (Fin n) ≃ Fin n)).symm.toHom =
      evalFree hA a := Quasivariety.freeObj_hom_ext fun i ↦ by
    rw [Language.Hom.comp_apply, Language.Equiv.coe_toHom]
    change evalFree hA (a ∘ Equiv.ulift)
      (evalFree (freeObj_models_variety V (ULift.{w'} (Fin n)))
        (Quasivariety.freeVar V.toQuasivariety (ULift.{w'} (Fin n)) ∘ Equiv.ulift.symm)
        (Quasivariety.freeVar V.toQuasivariety (Fin n) i)) = _
    rw [evalFree_freeVar, Function.comp_apply, evalFree_freeVar, Function.comp_apply,
      Equiv.apply_symm_apply, evalFree_freeVar]
  exact DFunLike.congr_fun hhom z

/-- Six-way equivalence characterizing equational Noetherianness of `K ⊆ Mod(V.equations)`. -/
theorem equationalNoetherian_tfae [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    List.TFAE
      [IsEquationallyNoetherianClass K,
       ∀ n : ℕ, WellFoundedLT (zariskiClosureSpec
           (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))).Closeds ∧
         WellFoundedGT (rspecCong (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))),
       ∀ n : ℕ, @NoetherianSpace (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))
         (zariskiTopologySpec (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))),
       ∀ (X : Type w') [Finite X] (S : Set (DisjEq (Quasivariety.freeObj V.toQuasivariety X))),
         ∃ S₀ : Finset (DisjEq (Quasivariety.freeObj V.toQuasivariety X)),
           (↑S₀ : Set _) ⊆ S ∧ entailsDisj K hKV (↑S₀) S ∧ entailsDisj K hKV S (↑S₀),
       ∀ (B : Type (max u w'')) [L.Structure B], V.Models B → Language.Structure.FG L B →
         WellFoundedLT (zariskiClosureSpec (specOfClass K B)).Closeds ∧
           WellFoundedGT (rspecCong (specOfClass K B)),
       ∀ (B : Type (max u w'')) [L.Structure B], V.Models B → Language.Structure.FG L B →
         @NoetherianSpace (specOfClass K B) (zariskiTopologySpec (specOfClass K B))] := by
  classical
  tfae_have 1 → 2 := fun hK n ↦
    ⟨wellFoundedLT_zariskiClosureSpec_freeObj_of_isEquationallyNoetherianClass V hKV hK n,
     wellFoundedGT_rspecCong_freeObj_of_isEquationallyNoetherianClass V hKV hK n⟩
  tfae_have 2 → 3 := fun h2 n ↦
    (noetherianSpace_zariskiTopologySpec_iff_wellFoundedLT_closeds _).mpr (h2 n).1
  tfae_have 3 → 4 := fun h3 X _ S ↦ by
    cases nonempty_fintype X
    exact exists_finset_entailsDisj_of_noetherianSpace_freeObj V hKV
      (freeObjCongr_noetherianSpace V K (Fintype.equivFin X).symm (h3 (Fintype.card X))) S
  tfae_have 4 → 1 := fun h4 ↦
      (isEquationallyNoetherianClass_iff_entailsEq_freeObj V hKV).mpr fun n T ↦ by
    let X := ULift.{w'} (Fin n); let eF := freeObjCongrEquiv V (Equiv.ulift : X ≃ Fin n)
    obtain ⟨S₀, hS₀sub, hent, _⟩ := h4 X (DisjEq.ofPair '' (Prod.map eF.symm eF.symm '' T))
    have hch : ∀ Φ ∈ S₀, ∃ p ∈ T, DisjEq.ofPair (Prod.map eF.symm eF.symm p) = Φ := fun Φ hΦ ↦
      let ⟨_, ⟨p, hpT, rfl⟩, hpΦ⟩ := hS₀sub (Finset.mem_coe.mpr hΦ); ⟨p, hpT, hpΦ⟩
    choose f hf_mem hf_eq using hch
    let T₀ := S₀.attach.image fun Φ ↦ f Φ.1 Φ.2
    refine ⟨T₀, fun _ hp ↦ let ⟨Φ, _, hΦ⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
        hΦ ▸ hf_mem Φ.1 Φ.2, (entailsEq_iff K hKV _ _).mpr fun A hAK a hsat ↦
      (satisfiesFreeSystem_iff _ _ _).mpr fun p hpT ↦ ?_⟩
    let hA := (V.models_iff_mem_modelsFinEquations A).mpr (hKV hAK)
    have hsat_disj : satisfiesDisjSystem hA (↑S₀) (a ∘ Equiv.ulift) :=
      (satisfiesDisjSystem_iff _ _ _).mpr fun Φ hΦ ↦ by
        have hΦ' := Finset.mem_coe.mp hΦ; rw [← hf_eq Φ hΦ', DisjEq.holdsAt_ofPair_iff]
        change evalFree hA (a ∘ Equiv.ulift) (eF.symm (f Φ hΦ').1) =
          evalFree hA (a ∘ Equiv.ulift) (eF.symm (f Φ hΦ').2)
        rw [evalFree_ulift_comp_symm hA a, evalFree_ulift_comp_symm hA a]
        exact (satisfiesFreeSystem_iff _ _ _).mp hsat (f Φ hΦ')
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨Φ, hΦ'⟩, Finset.mem_attach _ _, rfl⟩))
    have hp_res := (satisfiesDisjSystem_iff _ _ _).mp
      ((entailsDisj_iff K hKV _ _).mp hent A hAK (a ∘ Equiv.ulift) hsat_disj)
      (DisjEq.ofPair (Prod.map eF.symm eF.symm p)) ⟨_, ⟨p, hpT, rfl⟩, rfl⟩
    rw [DisjEq.holdsAt_ofPair_iff] at hp_res
    change evalFree hA (a ∘ Equiv.ulift) (eF.symm p.1) =
      evalFree hA (a ∘ Equiv.ulift) (eF.symm p.2) at hp_res
    rwa [evalFree_ulift_comp_symm hA a, evalFree_ulift_comp_symm hA a] at hp_res
  tfae_have 1 → 6 := fun hK _ _ hB hFG ↦
    noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg V hKV hK hB hFG
  tfae_have 6 → 5 := fun h6 B _ hB hFG ↦
    ⟨(noetherianSpace_zariskiTopologySpec_iff_wellFoundedLT_closeds _).mp (h6 B hB hFG),
     (noetherianSpace_zariskiTopologySpec_iff_wellFoundedGT_rspecCong _).mp (h6 B hB hFG)⟩
  tfae_have 5 → 3 := fun h5 n ↦
    freeObjCongr_noetherianSpace V K (Equiv.ulift : ULift.{w''} (Fin n) ≃ Fin n)
      ((noetherianSpace_zariskiTopologySpec_iff_wellFoundedLT_closeds _).mpr
        (h5 _ (freeObj_models_variety V _) (freeObj_fg V _)).1)
  tfae_finish

/-- Intrinsic Noetherianness characterization on finitely generated `B ∈ V`. -/
theorem coherentCondition_isNoetherian_iff_fg_noetherianSpace [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, max u w} V) :
    φ.IsNoetherian ↔
      ∀ (B : Type (max u w)) [L.Structure B] (hB : V.Models B),
        Language.Structure.FG L B → @NoetherianSpace (φ.spec B hB) (zariskiTopology φ hB) := by
  have htfae :=
    (equationalNoetherian_tfae.{u, v, max u w, 0, w} V (fundamentalClass_subset_models φ)).out 1 6
  rw [CoherentCondition.isNoetherian_iff, htfae]
  have hphi : phi V (fundamentalClass φ) = φ := phi_fundamentalClass φ
  refine forall_congr' fun B ↦ forall_congr' fun _ ↦ forall₂_congr fun hB _ ↦ ?_
  change @NoetherianSpace ((phi V (fundamentalClass φ)).spec B hB)
      (zariskiTopology (phi V (fundamentalClass φ)) hB) ↔ _
  rw [hphi]

/-- Every class `K ⊆ Mod(V.equations)` with congruence-Noetherian `F_V(Fin n)` is equationally
Noetherian. -/
theorem isEquationallyNoetherianClass_of_wellFoundedGT_freeObj [L.IsAlgebraic] (V : L.Variety)
    (hV : ∀ n : ℕ, WellFoundedGT (L.Congruence (Quasivariety.freeObj V.toQuasivariety (Fin n))))
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    IsEquationallyNoetherianClass K :=
  ((equationalNoetherian_tfae.{u, v, w, 0, 0} V hKV).out 3 1).mp fun n ↦
    noetherianSpace_zariskiTopologySpec_of_wellFoundedGT _ (hV n)

end EquivalentConditions

/-! ### Radical Preservation, Hereditary Compactness, and Compact Top Radical Congruence -/
section CorollariesAndRemark
variable {L : Language.{u, v}}

/-- Idempotence of the meet-completion `rspecCong`. -/
@[simp] theorem rspecCong_idem {A : Type w} [L.Structure A] (S : Set (L.Congruence A)) :
    rspecCong (rspecCong S) = rspecCong S :=
  Set.Subset.antisymm (fun _ ⟨_, hT, hθ⟩ ↦ hθ ▸ sInf_mem_rspecCong hT) (subset_rspecCong _)
/-- The `√φ`-radical congruences of `A` coincide with its `φ`-radical congruences. -/
@[simp] theorem rspec_radical {V : L.Variety} (φ : CoherentCondition.{u, v, w} V)
    {A : Type w} [L.Structure A] (hA : V.Models A) : rspec (radical φ) hA = rspec φ hA :=
  rspecCong_idem (φ.spec A hA)

/-- Across universes, `rspecCong (specOfClass (classISP K) B) = rspecCong (specOfClass K B)`. -/
theorem rspecCong_specOfClass_classISP [L.IsAlgebraic] (K : Set (Bundled.{w} L.Structure))
    (B : Type w') [L.Structure B] :
    rspecCong (specOfClass (classISP K) B) = rspecCong (specOfClass K B) := by
  refine Set.Subset.antisymm ?_
    (fun _ ⟨_, hT, hθ⟩ ↦ ⟨_, hT.trans (specOfClass_mono (subset_classISP K) B), hθ⟩)
  have hsub : specOfClass (classISP K) B ⊆ rspecCong (specOfClass K B) := by
    rintro θ ⟨A, ⟨C, ⟨ι, fam, hfamK, ⟨eC⟩⟩, ⟨eA⟩⟩, ⟨eQ⟩⟩
    let proj : ∀ i : ι, B →[L] fam i := fun i ↦
      (Language.Hom.proj L (fun j ↦ fam j) i).comp
        (eC.toHom.comp (eA.toHom.comp (eQ.toHom.comp θ.quotMk)))
    refine ⟨Set.range fun i ↦ Congruence.ker (proj i), fun _ ⟨i, hi⟩ ↦ hi ▸
      mem_specOfClass_iff_exists_ker.mpr ⟨fam i, hfamK i, proj i, rfl⟩, Congruence.ext fun x y ↦ ?_⟩
    simp only [Congruence.sInf_rel, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      Congruence.ker_rel, proj, Language.Hom.comp_apply, Language.Hom.proj_apply]
    exact ⟨fun hxy _ ↦ by rw [Congruence.quotMk_eq_iff.mpr hxy], fun hall ↦
      Congruence.quotMk_eq_iff.mp (eQ.injective (eA.injective (eC.injective (funext hall))))⟩
  rintro _ ⟨_, hT, rfl⟩; exact sInf_mem_rspecCong (hT.trans hsub)

/-- Prevariety closure `classISP K` is equationally Noetherian iff `K` is. -/
theorem isEquationallyNoetherianClass_classISP_iff [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} :
    IsEquationallyNoetherianClass (classISP K) ↔ IsEquationallyNoetherianClass K := by
  have hKV : K ⊆ Language.modelsFinEquations.{u, v, w} (univVariety L).equations :=
    fun A _ ↦ ((univVariety L).models_iff_mem_modelsFinEquations A).mp (univVariety_models A)
  have h1 := (equationalNoetherian_tfae.{u, v, w, 0, 0} (univVariety L)
    (classISP_subset_modelsFinEquations hKV)).out 1 3
  have h2 := (equationalNoetherian_tfae.{u, v, w, 0, 0} (univVariety L) hKV).out 1 3
  rw [h1, h2]; refine forall_congr' fun _ ↦ ?_
  rw [noetherianSpace_zariskiTopologySpec_iff_wellFoundedGT_rspecCong,
    noetherianSpace_zariskiTopologySpec_iff_wellFoundedGT_rspecCong, rspecCong_specOfClass_classISP]

/-- Over an algebraic language, `√φ` is Noetherian iff `φ` is Noetherian. -/
theorem CoherentCondition.isNoetherian_radical_iff [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) : (radical φ).IsNoetherian ↔ φ.IsNoetherian := by
  have hradF : fundamentalClass (radical φ) = classISP (fundamentalClass φ) :=
    congrArg radical (phi_fundamentalClass φ).symm ▸
      fundamentalClass_radical_phi V (fundamentalClass_subset_models φ)
  rw [CoherentCondition.isNoetherian_iff, CoherentCondition.isNoetherian_iff, hradF,
    isEquationallyNoetherianClass_classISP_iff]
/-- If a coherent condition `φ` is Noetherian, then its radical `√φ` is also Noetherian. -/
theorem CoherentCondition.IsNoetherian.radical [L.IsAlgebraic] {V : L.Variety}
    {φ : CoherentCondition.{u, v, w} V} (hφ : φ.IsNoetherian) : (radical φ).IsNoetherian :=
  (CoherentCondition.isNoetherian_radical_iff φ).mpr hφ

/-- Every subset of `specOfClass K A` is compact for equationally Noetherian `K` and f.g.
`A ∈ V`. -/
theorem isCompact_subset_specOfClass_of_isEquationallyNoetherianClass_fg [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K)
    {A : Type w'} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A)
    (s : Set (specOfClass K A)) :
    @IsCompact (specOfClass K A) (zariskiTopologySpec (specOfClass K A)) s := by
  let _ : TopologicalSpace (specOfClass K A) := zariskiTopologySpec (specOfClass K A)
  have _ : NoetherianSpace (specOfClass K A) :=
    noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg V hKV hK hA hFG
  exact NoetherianSpace.isCompact s
/-- Hereditary compactness on `Φ_V(K)`-spectra for finitely generated `A ∈ V`. -/
theorem isCompact_subset_spec_of_isEquationallyNoetherianClass_fg [L.IsAlgebraic]
    (V : L.Variety) {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K)
    {A : Type w'} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A)
    (s : Set ((phi V K : CoherentCondition.{u, v, w'} V).spec A hA)) :
    @IsCompact ((phi V K : CoherentCondition.{u, v, w'} V).spec A hA)
      (zariskiTopology (phi V K : CoherentCondition.{u, v, w'} V) hA) s :=
  isCompact_subset_specOfClass_of_isEquationallyNoetherianClass_fg V hKV hK hA hFG s
/-- Every subset `s ⊆ Spec^φ A` is compact when `φ` is Noetherian and `A ∈ V` is f.g. -/
theorem isCompact_subset_spec_of_isNoetherian_fg [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) (hφ : φ.IsNoetherian)
    {A : Type w} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A)
    (s : Set (φ.spec A hA)) : @IsCompact (φ.spec A hA) (zariskiTopology φ hA) s := by
  let _ : TopologicalSpace (φ.spec A hA) := zariskiTopology φ hA
  have _ : NoetherianSpace (φ.spec A hA) := noetherianSpace_spec_of_isNoetherian_fg φ hφ hA hFG
  exact NoetherianSpace.isCompact s
/-- Every subspace of `Spec^φ A` is a `CompactSpace` when `φ` is Noetherian and `A ∈ V` is f.g. -/
theorem compactSpace_subspace_spec_of_isNoetherian_fg [L.IsAlgebraic] {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) (hφ : φ.IsNoetherian)
    {A : Type w} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A)
    (s : Set (φ.spec A hA)) :
    @CompactSpace s (TopologicalSpace.induced Subtype.val (zariskiTopology φ hA)) := by
  let _ : TopologicalSpace (φ.spec A hA) := zariskiTopology φ hA
  exact isCompact_iff_compactSpace.mp (isCompact_subset_spec_of_isNoetherian_fg φ hφ hA hFG s)

/-- The top congruence `⊤ = ∇_A` always belongs to `rspecCong S` as the infimum of `∅`. -/
theorem top_mem_rspecCong {A : Type w} [L.Structure A] (S : Set (L.Congruence A)) :
    (⊤ : L.Congruence A) ∈ rspecCong S := ⟨∅, Set.empty_subset S, sInf_empty.symm⟩
/-- The top congruence `⊤ = ∇_A` always belongs to `rspec φ hA`. -/
theorem top_mem_rspec {V : L.Variety} (φ : CoherentCondition.{u, v, w} V)
    {A : Type w} [L.Structure A] (hA : V.Models A) : (⊤ : L.Congruence A) ∈ rspec φ hA :=
  top_mem_rspecCong (φ.spec A hA)

/-- Whenever `⊤` is a compact element in `rspecCong S`, `(S, zariskiTopologySpec S)` is compact. -/
theorem compactSpace_zariskiTopologySpec_of_isCompactElement_top {A : Type w} [L.Structure A]
    (S : Set (L.Congruence A)) (hc : IsCompactElement (⟨⊤, top_mem_rspecCong S⟩ : rspecCong S)) :
    @CompactSpace S (zariskiTopologySpec S) := by
  classical
  let _ : TopologicalSpace S := zariskiTopologySpec S
  refine ⟨isCompact_generateFrom rfl fun P hP hcov ↦ ?_⟩
  have htop_rel : ∀ x y : A, (⊤ : L.Congruence A) x y := fun _ _ ↦ by simp only [Congruence.top_rel]
  by_cases htop : (⊤ : L.Congruence A) ∈ S
  · exfalso; obtain ⟨U, hUP, hpU⟩ := Set.mem_sUnion.mp (hcov (Set.mem_univ (⟨⊤, htop⟩ : S)))
    obtain ⟨X, hXcl, rfl⟩ := hP hUP; obtain ⟨T, rfl⟩ := (zariskiClosureSpec_isClosed_iff S).mp hXcl
    exact hpU (mem_zariskiZeroSpec_iff.mpr fun p _ ↦ htop_rel p.1 p.2)
  rcases P.eq_empty_or_nonempty with rfl | ⟨U₀, hU₀P⟩
  · exact ⟨∅, Set.Subset.rfl, Set.finite_empty, hcov⟩
  have hempty : zariskiZeroSpec S {q : A × A | (⊤ : L.Congruence A) q.1 q.2} = ∅ := by
    ext ψ; simp only [mem_zariskiZeroSpec_iff, Set.mem_empty_iff_false, iff_false]; intro hall
    exact htop ((Congruence.ext fun x y ↦
      ⟨fun _ ↦ htop_rel x y, fun _ ↦ hall (x, y) (htop_rel x y)⟩ : ψ.1 = ⊤) ▸ ψ.2)
  have hempty_cl : (zariskiClosureSpec S).IsClosed ∅ :=
    hempty ▸ (zariskiClosureSpec_isClosed_iff S).mpr ⟨_, rfl⟩
  have hc_empty : IsCompactElement
      (OrderDual.toDual (⟨∅, hempty_cl⟩ : (zariskiClosureSpec S).Closeds)) := by
    simpa only [show (rspecOrderIsoCloseds S).dual ⟨⊤, top_mem_rspecCong S⟩ =
        OrderDual.toDual (⟨∅, hempty_cl⟩ : (zariskiClosureSpec S).Closeds) from
      OrderDual.ofDual.injective (Subtype.ext hempty)] using
      OrderIso.isCompactElement (rspecOrderIsoCloseds S).dual hc
  let clFin (F : Finset P) : (zariskiClosureSpec S).Closeds :=
    ⟨⋂ u ∈ F, (u.1)ᶜ, by
      have hinf := (zariskiClosureSpec S).sInf_isClosed (S := (fun u : P ↦ (u.1)ᶜ) '' ↑F)
        fun _ ⟨u, _, hBu⟩ ↦ by
          obtain ⟨X, hXcl, hX⟩ := hP u.2; rw [← hBu]; change (zariskiClosureSpec S).IsClosed (u.1)ᶜ
          rwa [← hX, compl_compl]
      change (zariskiClosureSpec S).IsClosed (⋂ u ∈ F, (u.1)ᶜ)
      simpa only [Set.sInf_eq_sInter, Set.sInter_image, Finset.mem_coe] using hinf⟩
  let D : Set ((zariskiClosureSpec S).Closeds)ᵒᵈ :=
    {d | ∃ F : Finset P, F.Nonempty ∧ d = OrderDual.toDual (clFin F)}
  have hDdir : DirectedOn (· ≤ ·) D := fun _ ⟨F₁, hF₁, h1⟩ _ ⟨F₂, _, h2⟩ ↦
    ⟨OrderDual.toDual (clFin (F₁ ∪ F₂)), ⟨F₁ ∪ F₂, hF₁.mono Finset.subset_union_left, rfl⟩,
      h1 ▸ Set.biInter_subset_biInter_left Finset.subset_union_left,
      h2 ▸ Set.biInter_subset_biInter_left Finset.subset_union_right⟩
  have hDlub : IsLUB D (OrderDual.toDual (⟨∅, hempty_cl⟩ : (zariskiClosureSpec S).Closeds)) :=
    ⟨by rintro _ ⟨_, _, rfl⟩; exact Set.empty_subset _, fun M hM x hxM ↦ by
      obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp (hcov (Set.mem_univ x))
      exact (by simpa [clFin] using (hM ⟨{⟨U, hUP⟩}, Finset.singleton_nonempty _, rfl⟩ :
        M.ofDual.1 ⊆ (clFin {⟨U, hUP⟩}).1) hxM : x ∈ Uᶜ) hxU⟩
  obtain ⟨_, ⟨F, _, rfl⟩, hF_empty⟩ := hc_empty D (OrderDual.toDual ⟨∅, hempty_cl⟩)
    ⟨OrderDual.toDual (clFin {⟨U₀, hU₀P⟩}), {⟨U₀, hU₀P⟩}, Finset.singleton_nonempty _, rfl⟩
    hDdir hDlub le_rfl
  refine ⟨(Subtype.val : P → Set S) '' ↑F, fun _ ⟨u, _, h⟩ ↦ h ▸ u.2, F.finite_toSet.image _,
    fun x _ ↦ by_contra fun hxnot ↦ Set.notMem_empty x <| hF_empty <| Set.mem_iInter₂.mpr
      fun u huF hxu ↦ hxnot ⟨u.1, ⟨u, Finset.mem_coe.mpr huF, rfl⟩, hxu⟩⟩
/-- Whenever `⊤` is a compact element in `rspec φ hA`, `Spec^φ A` is a compact topological space. -/
theorem compactSpace_spec_of_isCompactElement_top {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    (hc : IsCompactElement (⟨⊤, top_mem_rspec φ hA⟩ : rspec φ hA)) :
    @CompactSpace (φ.spec A hA) (zariskiTopology φ hA) :=
  compactSpace_zariskiTopologySpec_of_isCompactElement_top (φ.spec A hA) hc

end CorollariesAndRemark

/-! ### Finitely Generated Algebras in `Q(K)` and `ISP(K)` -/
section FinitelyGeneratedQuasivariety
variable {L : Language.{u, v}}

/-- Over an equationally Noetherian class `K ⊆ Mod(V.equations)`, the `Φ_V(K)`-radical of
`ker (evalFree hA a)` into `A ∈ Q(K)` equals `ker (evalFree hA a)`. -/
theorem radCong_ker_evalFree_eq_of_mem_classQ [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K) {A : Type w} [L.Structure A] (hA : V.Models A)
    (hAQ : Bundled.of (c := L.Structure) A ∈ classQ K) {n : ℕ} (a : Fin n → A) :
    radCong (specOfClass K (Quasivariety.freeObj V.toQuasivariety (Fin n)))
        (Congruence.ker (evalFree hA a)) = Congruence.ker (evalFree hA a) := by
  classical
  let F := Quasivariety.freeObj V.toQuasivariety (Fin n); let f := evalFree hA a
  refine le_antisymm ?_ (le_radCong _ _); intro p q _
  obtain ⟨t₁, rfl⟩ := freeObjQuotMk_surjective V (Fin n) p
  obtain ⟨t₂, rfl⟩ := freeObjQuotMk_surjective V (Fin n) q
  let T' : Set (L.Term (Fin n) × L.Term (Fin n)) := {r | r.1.realize a = r.2.realize a}
  let π := Prod.map (freeObjQuotMk V (Fin n)) (freeObjQuotMk V (Fin n))
  have hcon : Congruence.conGenSet (π '' T') = Congruence.ker f :=
    le_antisymm (Congruence.conGenSet_le_iff.mpr fun _ ⟨⟨s₁, s₂⟩, hs, h⟩ ↦ h ▸ by
      change evalFree hA a (freeObjQuotMk V (Fin n) s₁) =
        evalFree hA a (freeObjQuotMk V (Fin n) s₂)
      rwa [evalFree_freeObjQuotMk, evalFree_freeObjQuotMk]) fun x y hxy ↦ by
        obtain ⟨s₁, rfl⟩ := freeObjQuotMk_surjective V (Fin n) x
        obtain ⟨s₂, rfl⟩ := freeObjQuotMk_surjective V (Fin n) y
        refine Congruence.le_conGenSet_of_mem ⟨(s₁, s₂), ?_, rfl⟩
        change evalFree hA a (freeObjQuotMk V (Fin n) s₁) =
          evalFree hA a (freeObjQuotMk V (Fin n) s₂) at hxy
        rwa [evalFree_freeObjQuotMk, evalFree_freeObjQuotMk] at hxy
  have hrad : radSet (phi V K : CoherentCondition.{u, v, u} V)
      (freeObj_models_variety V (Fin n)) (π '' T')
      (freeObjQuotMk V (Fin n) t₁) (freeObjQuotMk V (Fin n) t₂) := by
    change radCong (specOfClass K F) (Congruence.conGenSet (π '' T')) _ _; rwa [hcon]
  have hent := (radSet_freeObj_iff_entailsEq_singleton V hKV (Fin n) (π '' T')
    (freeObjQuotMk V (Fin n) t₁) (freeObjQuotMk V (Fin n) t₂)).mp hrad
  obtain ⟨T₀, hT₀sub, hall⟩ := isEquationallyNoetherianClass_iff.mp hK n T'
  let qi : L.QuasiIdentity := ⟨n, T₀.toList, t₁, t₂⟩
  have hqiK : ∀ B ∈ K, qi.Holds B := fun B hBK ↦ (Language.QuasiIdentity.holds_iff qi B).mpr
    fun v hv ↦ by
      let hB := (V.models_iff_mem_modelsFinEquations B).mpr (hKV hBK)
      have hres := (satisfiesFreeSystem_iff _ _ _).mp
        ((entailsEq_iff K hKV _ _).mp hent B hBK v
          ((satisfiesFreeSystem_image_freeObjQuotMk_iff hB T' v).mpr (mem_algSet_iff.mp
            (hall B hBK (mem_algSet_iff.mpr fun r hr ↦
              hv r (Finset.mem_toList.mpr (Finset.mem_coe.mp hr)))))))
        (freeObjQuotMk V (Fin n) t₁, freeObjQuotMk V (Fin n) t₂) rfl
      simpa only [evalFree_freeObjQuotMk] using hres
  have heq : t₁.realize a = t₂.realize a :=
    (Language.QuasiIdentity.holds_iff qi A).mp (mem_classQ_iff.mp hAQ qi hqiK) a fun r hr ↦
      hT₀sub (Finset.mem_coe.mpr (Finset.mem_toList.mp hr))
  change evalFree hA a (freeObjQuotMk V (Fin n) t₁) = evalFree hA a (freeObjQuotMk V (Fin n) t₂)
  simpa only [evalFree_freeObjQuotMk] using heq

/-- For equationally Noetherian `K ⊆ Mod(V.equations)` and f.g. `A ∈ V`, `A ∈ Q(K)`, `A ∈ ISP(K)`,
`Φ_V(K)`-reducedness, and separation by `K` are equivalent. -/
theorem fg_quasivariety_isp_reduced_separated_tfae [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations)
    (hK : IsEquationallyNoetherianClass K)
    {A : Type w} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A) :
    List.TFAE [Bundled.of (c := L.Structure) A ∈ classQ K,
      Bundled.of (c := L.Structure) A ∈ classISP K,
      IsReduced (phi V K : CoherentCondition.{u, v, w} V) hA, IsSeparatedBy K A] := by
  tfae_have 2 → 1 := fun h2 ↦ classISP_subset_classQ K h2
  tfae_have 3 ↔ 4 := isReduced_phi_iff_isSeparatedBy V K hA
  tfae_have 4 → 2 := fun h4 ↦ classRes_subset_classISP K h4
  tfae_have 1 → 3 := fun h1 ↦ by
    obtain ⟨n, a, hsurj⟩ := exists_evalFree_surjective_of_fg hA hFG
    let f := evalFree hA a; rw [isReduced_def, isReducedCong_iff, nilCong_eq_sInf, phi_spec]
    ext x y; rw [Congruence.sInf_rel, Congruence.bot_rel]
    refine ⟨fun hxy ↦ ?_, fun heq ψ _ ↦ heq ▸ ψ.refl x⟩
    obtain ⟨p, rfl⟩ := hsurj x; obtain ⟨q, rfl⟩ := hsurj y; change Congruence.ker f p q
    rw [← radCong_ker_evalFree_eq_of_mem_classQ V hKV hK hA h1 a, radCong_def, Congruence.sInf_rel]
    rintro ψ ⟨hψspec, hker_le⟩; let e := Congruence.quotientKerEquivOfSurjective f hsurj
    have he_symm : ∀ z, e.symm (f z) = (Congruence.ker f).quotMk z :=
      fun _ ↦ e.symm_apply_eq.mpr rfl
    have hη_rel : ((Congruence.quotCongruence hker_le).comap e.symm.toHom) (f p) (f q) :=
      hxy _ (comap_mem_specOfClass e.symm.toHom (quotCongruence_mem_specOfClass hker_le hψspec))
    change Congruence.quotCongruence hker_le (e.symm (f p)) (e.symm (f q)) at hη_rel
    rwa [he_symm p, he_symm q, Congruence.quotCongruence_quotMk] at hη_rel
  tfae_finish

end FinitelyGeneratedQuasivariety

/-! ### Local Closure `L_ω(K)` and Quasivariety Corollaries -/
section LocalClosure
variable {L : Language.{u, v}}

/-- Local closure `L_ω(K)`: structures whose f.g. substructures are isomorphic to members of `K`. -/
def localClosure (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {A : Bundled.{w} L.Structure |
    ∀ S : L.Substructure A, Language.Structure.FG L S → ∃ B ∈ K, Nonempty (S ≃[L] B)}
/-- Definitional equality for `localClosure`. -/
theorem localClosure_def (K : Set (Bundled.{w} L.Structure)) :
    localClosure K = {A : Bundled.{w} L.Structure |
      ∀ S : L.Substructure A, Language.Structure.FG L S → ∃ B ∈ K, Nonempty (S ≃[L] B)} := by rfl
/-- Membership characterization for `localClosure K`. -/
@[simp, grind =] theorem mem_localClosure_iff {K : Set (Bundled.{w} L.Structure)}
    {A : Bundled.{w} L.Structure} :
    A ∈ localClosure K ↔
      ∀ S : L.Substructure A, Language.Structure.FG L S → ∃ B ∈ K, Nonempty (S ≃[L] B) := by rfl
/-- Monotonicity of `localClosure`. -/
theorem localClosure_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    localClosure K₁ ⊆ localClosure K₂ := fun _ hA ↦
  mem_localClosure_iff.mpr fun S hSFG ↦
    let ⟨B, hB, he⟩ := mem_localClosure_iff.mp hA S hSFG; ⟨B, h hB, he⟩

private theorem closure_range_fg {A : Type w} [L.Structure A] {X : Type w'} [Finite X]
    (v : X → A) : Language.Structure.FG L (Language.Substructure.closure L (Set.range v)) :=
  (Language.Substructure.fg_iff_structure_fg _).mp
    (Language.Substructure.fg_def.mpr ⟨Set.range v, Set.finite_range v, rfl⟩)

/-- Because `Q(K)` is axiomatized by finitary quasi-identities, `L_ω(Q(K)) = Q(K)`. -/
@[simp] theorem localClosure_classQ (K : Set (Bundled.{w} L.Structure)) :
    localClosure (classQ K) = classQ K := by
  refine Set.Subset.antisymm (fun A hA ↦ mem_classQ_iff.mpr fun q hqK ↦ ?_)
    (fun A hA ↦ mem_localClosure_iff.mpr fun S _ ↦ ⟨Bundled.of (c := L.Structure) S,
      mem_classQ_iff.mpr fun q hqK ↦ (mem_classQ_iff.mp hA q hqK).substructure S,
      ⟨Language.Equiv.refl L S⟩⟩)
  rw [Language.QuasiIdentity.holds_iff]; intro v hv
  let S : L.Substructure A := Language.Substructure.closure L (Set.range v)
  obtain ⟨B, hBQ, ⟨e⟩⟩ := mem_localClosure_iff.mp hA S (closure_range_fg v)
  let v' : Fin q.arity → S := fun i ↦ ⟨v i, Language.Substructure.subset_closure ⟨i, rfl⟩⟩
  have hv_sub : (S.subtype : S → A) ∘ v' = v := rfl
  have hq_res := (Language.QuasiIdentity.holds_iff q S).mp
    ((mem_classQ_iff.mp hBQ q hqK).of_equiv e.symm) v' fun p hp ↦ S.subtype.injective <| by
      rw [← Language.HomClass.realize_term S.subtype, ← Language.HomClass.realize_term S.subtype,
        hv_sub]; exact hv p hp
  have hlhs := congrArg (S.subtype : S → A) hq_res
  rwa [← Language.HomClass.realize_term S.subtype,
    ← Language.HomClass.realize_term S.subtype, hv_sub] at hlhs
/-- For finitely generated `A`, `specOfClass (localClosure K) A ⊆ specOfClass K A`. -/
theorem specOfClass_localClosure_subset_of_fg (K : Set (Bundled.{w} L.Structure))
    {A : Type w'} [L.Structure A] (hFG : Language.Structure.FG L A) :
    specOfClass (localClosure K) A ⊆ specOfClass K A := by
  rintro θ ⟨C, hC, ⟨e⟩⟩
  obtain ⟨B, hBK, ⟨eS⟩⟩ := mem_localClosure_iff.mp hC e.toHom.range
    ((Language.Equiv.fg_iff e.equivRange).mp (hFG.map_of_surjective θ.quotMk θ.quotMk_surjective))
  exact ⟨B, hBK, ⟨(eS.comp e.equivRange).toEmbedding⟩⟩
/-- For finitely generated `A`, `specOfClass (localClosure (classS K)) A = specOfClass K A`. -/
theorem specOfClass_localClosure_classS_eq_of_fg (K : Set (Bundled.{w} L.Structure))
    {A : Type w'} [L.Structure A] (hFG : Language.Structure.FG L A) :
    specOfClass (localClosure (Language.classS K)) A = specOfClass K A := by
  have hclassS : specOfClass (Language.classS K) A = specOfClass K A := by
    ext θ; simp only [mem_specOfClass_iff]
    exact ⟨fun ⟨_, ⟨C, hCK, ⟨eBC⟩⟩, ⟨eQ⟩⟩ ↦ ⟨C, hCK, ⟨eBC.comp eQ⟩⟩,
      fun ⟨C, hCK, he⟩ ↦ ⟨C, Language.subset_classS K hCK, he⟩⟩
  have hsub : K ⊆ localClosure (Language.classS K) := fun C hCK ↦ mem_localClosure_iff.mpr fun S _ ↦
    ⟨Bundled.of (c := L.Structure) S, ⟨C, hCK, ⟨S.subtype⟩⟩, ⟨Language.Equiv.refl L S⟩⟩
  exact Set.Subset.antisymm
    ((specOfClass_localClosure_subset_of_fg (Language.classS K) hFG).trans_eq hclassS)
    (specOfClass_mono hsub A)

/-- If `K` is equationally Noetherian, then `L_ω(K)` is equationally Noetherian. -/
theorem IsEquationallyNoetherianClass.localClosure {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationallyNoetherianClass K) :
    IsEquationallyNoetherianClass (Papers.arxiv_2510_23647.localClosure K) := by
  rw [isEquationallyNoetherianClass_iff] at hK ⊢; intro n T; obtain ⟨T₀, hT₀sub, hall⟩ := hK n T
  refine ⟨T₀, hT₀sub, fun A hAL a ha ↦ mem_algSet_iff.mpr fun p hp ↦ ?_⟩
  let S : L.Substructure A := Language.Substructure.closure L (Set.range a)
  obtain ⟨B, hBK, ⟨e⟩⟩ := mem_localClosure_iff.mp hAL S (closure_range_fg a)
  let a' : Fin n → S := fun i ↦ ⟨a i, Language.Substructure.subset_closure ⟨i, rfl⟩⟩
  have ha_sub : (S.subtype : S → A) ∘ a' = a := rfl; let emb : S ↪[L] B := e.toEmbedding
  have hbT := mem_algSet_iff.mp (hall B hBK (mem_algSet_iff.mpr fun q hq ↦ by
    rw [Language.HomClass.realize_term emb, Language.HomClass.realize_term emb]
    exact congrArg emb <| S.subtype.injective <| by
      rw [← Language.HomClass.realize_term S.subtype,
        ← Language.HomClass.realize_term S.subtype, ha_sub]
      exact mem_algSet_iff.mp ha q hq)) p hp
  rw [Language.HomClass.realize_term emb, Language.HomClass.realize_term emb] at hbT
  have ha' := congrArg (S.subtype : S → A) (emb.injective hbT)
  rwa [← Language.HomClass.realize_term S.subtype,
    ← Language.HomClass.realize_term S.subtype, ha_sub] at ha'
/-- Over an algebraic language, equationally Noetherian `K` satisfies `Q(K) = L_ω(ISP(K))`. -/
theorem classQ_eq_localClosure_classISP [L.IsAlgebraic] {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationallyNoetherianClass K) : classQ K = localClosure (classISP K) := by
  refine Set.Subset.antisymm (fun A hAQ ↦ mem_localClosure_iff.mpr fun S hSFG ↦ ?_)
    ((localClosure_mono (classISP_subset_classQ K)).trans_eq (localClosure_classQ K))
  have hSQ : Bundled.of (c := L.Structure) S ∈ classQ K :=
    mem_classQ_iff.mpr fun q hqK ↦ (mem_classQ_iff.mp hAQ q hqK).substructure S
  have hKV : K ⊆ Language.modelsFinEquations.{u, v, w} (univVariety L).equations :=
    fun B _ ↦ ((univVariety L).models_iff_mem_modelsFinEquations B).mp (univVariety_models B)
  exact ⟨Bundled.of (c := L.Structure) S, ((fg_quasivariety_isp_reduced_separated_tfae
    (univVariety L) hKV hK (univVariety_models S) hSFG).out 1 2).mp hSQ, ⟨Language.Equiv.refl L S⟩⟩
/-- If `K` is equationally Noetherian, then `Q(K)` is also equationally Noetherian. -/
theorem IsEquationallyNoetherianClass.classQ {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationallyNoetherianClass K) :
    IsEquationallyNoetherianClass (Papers.arxiv_2510_23647.classQ K) := by
  classical
  rw [isEquationallyNoetherianClass_iff] at hK ⊢; intro n T; obtain ⟨T₀, hT₀sub, hall⟩ := hK n T
  refine ⟨T₀, hT₀sub, fun A hAQ a ha ↦ mem_algSet_iff.mpr fun p hp ↦ ?_⟩
  let qi : L.QuasiIdentity := ⟨n, T₀.toList, p.1, p.2⟩
  have hqiK : ∀ B ∈ K, qi.Holds B := fun B hBK ↦ (Language.QuasiIdentity.holds_iff qi B).mpr
    fun v hv ↦ mem_algSet_iff.mp (hall B hBK (mem_algSet_iff.mpr fun q hq ↦
      hv q (Finset.mem_toList.mpr (Finset.mem_coe.mp hq)))) p hp
  exact (Language.QuasiIdentity.holds_iff qi A).mp (mem_classQ_iff.mp hAQ qi hqiK) a fun q hq ↦
    mem_algSet_iff.mp ha q (Finset.mem_coe.mpr (Finset.mem_toList.mp hq))
/-- `Q(K)` is equationally Noetherian iff `K` is equationally Noetherian. -/
theorem isEquationallyNoetherianClass_classQ_iff {K : Set (Bundled.{w} L.Structure)} :
    IsEquationallyNoetherianClass (classQ K) ↔ IsEquationallyNoetherianClass K :=
  ⟨fun h ↦ h.mono (subset_classQ K), fun h ↦ h.classQ⟩

end LocalClosure

/-! ### Combined Finite Prime Decomposition Theorem -/
section CombinedPrimeDecomposition
variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- If `φ` is Noetherian on `V` and `A ∈ V` is f.g., every `θ ∈ rspec φ hA` is a finite infimum
in `(primeRadical φ).spec A hA`. -/
theorem exists_finset_primeRadical_sInf_eq_of_isNoetherian_fg {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) (hφ : φ.IsNoetherian)
    {A : Type w} [L.Structure A] (hA : V.Models A) (hFG : Language.Structure.FG L A)
    {θ : L.Congruence A} (hθ : θ ∈ rspec φ hA) :
    ∃ P : Finset (L.Congruence A),
      (↑P : Set _) ⊆ (primeRadical φ).spec A hA ∧ sInf (↑P : Set _) = θ :=
  exists_finset_primeRadical_sInf_eq_of_noetherianSpace φ hA
    (noetherianSpace_spec_of_isNoetherian_fg φ hφ hA hFG) hθ
/-- Combined prime decomposition: if `A ∈ V` is congruence-Noetherian or f.g. with Noetherian `φ`,
every `θ ∈ rspec φ hA` is a finite infimum in `(primeRadical φ).spec A hA`. -/
theorem exists_finset_primeRadical_sInf_eq {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    (hNoeth : WellFoundedGT (L.Congruence A) ∨ (φ.IsNoetherian ∧ Language.Structure.FG L A))
    {θ : L.Congruence A} (hθ : θ ∈ rspec φ hA) :
    ∃ P : Finset (L.Congruence A),
      (↑P : Set _) ⊆ (primeRadical φ).spec A hA ∧ sInf (↑P : Set _) = θ :=
  hNoeth.elim (fun hWF ↦ exists_finset_primeRadical_sInf_eq_of_congruenceNoetherian φ hA hWF hθ)
    (fun ⟨hφ, hFG⟩ ↦ exists_finset_primeRadical_sInf_eq_of_isNoetherian_fg φ hφ hA hFG hθ)
/-- Cross-universe class version of the combined prime decomposition theorem for `Φ_V(K)`. -/
theorem exists_finset_primeRadical_phi_sInf_eq (V : L.Variety)
    {K : Set (Bundled.{w'} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w'} V.equations)
    {A : Type w} [L.Structure A] (hA : V.Models A)
    (hNoeth : WellFoundedGT (L.Congruence A) ∨
      (IsEquationallyNoetherianClass K ∧ Language.Structure.FG L A))
    {θ : L.Congruence A} (hθ : θ ∈ rspec (phi V K : CoherentCondition.{u, v, w} V) hA) :
    ∃ P : Finset (L.Congruence A),
      (↑P : Set _) ⊆ (primeRadical (phi V K : CoherentCondition.{u, v, w} V)).spec A hA ∧
        sInf (↑P : Set _) = θ :=
  hNoeth.elim (exists_finset_primeRadical_sInf_eq_of_congruenceNoetherian _ hA · hθ)
    fun ⟨hK, hFG⟩ ↦ exists_finset_primeRadical_sInf_eq_of_noetherianSpace _ hA
      (noetherianSpace_specOfClass_of_isEquationallyNoetherianClass_fg V hKV hK hA hFG) hθ

end CombinedPrimeDecomposition

/-! ### Hilbert's Basis Theorem for Commutative Rings and Concrete Non-Vacuity -/
section CommRingHilbertBasis

private def ringHomToLangHom {R : Type w} {S : Type w'} [Ring R] [Ring S] (f : R →+* S) :
    @Language.Hom Language.ring R S (Language.ringStructureOfRing R)
      (Language.ringStructureOfRing S) :=
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  let _ : Language.ring.Structure S := Language.ringStructureOfRing S
  { toFun := f, map_rel' := fun {_} r ↦ isEmptyElim r, map_fun' := fun {_} fn xs ↦ by
      cases fn with
      | add => exact map_add f (xs 0) (xs 1) | mul => exact map_mul f (xs 0) (xs 1)
      | neg => exact map_neg f (xs 0) | zero => exact map_zero f | one => exact map_one f }

private noncomputable def ringTermToMvPoly {n : ℕ} (t : Language.ring.Term (Fin n)) :
    MvPolynomial (Fin n) ℤ :=
  @Term.realize Language.ring (MvPolynomial (Fin n) ℤ)
    (Language.ringStructureOfRing (MvPolynomial (Fin n) ℤ)) (Fin n) MvPolynomial.X t

private theorem eval₂_ringTermToMvPoly {R : Type w} [CommRing R] {n : ℕ} (v : Fin n → R)
    (t : Language.ring.Term (Fin n)) :
    MvPolynomial.eval₂ (Int.castRingHom R) v (ringTermToMvPoly t) =
      @Term.realize Language.ring R (Language.ringStructureOfRing R) (Fin n) v t := by
  let _ : Language.ring.Structure (MvPolynomial (Fin n) ℤ) :=
    Language.ringStructureOfRing (MvPolynomial (Fin n) ℤ)
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  let hom := ringHomToLangHom (MvPolynomial.eval₂Hom (Int.castRingHom R) v)
  change hom (t.realize MvPolynomial.X) = t.realize v
  rw [← Language.HomClass.realize_term hom, show (hom : MvPolynomial (Fin n) ℤ → R) ∘
    MvPolynomial.X = v from funext fun i ↦ MvPolynomial.eval₂_X (Int.castRingHom R) v i]

private theorem exists_finset_mvPoly_span (n : ℕ)
    (T : Set (Language.ring.Term (Fin n) × Language.ring.Term (Fin n))) :
    let g : Language.ring.Term (Fin n) × Language.ring.Term (Fin n) → MvPolynomial (Fin n) ℤ :=
      fun p ↦ ringTermToMvPoly p.1 - ringTermToMvPoly p.2
    ∃ T₀ : Finset (Language.ring.Term (Fin n) × Language.ring.Term (Fin n)),
      (↑T₀ : Set _) ⊆ T ∧ Ideal.span (g '' T) ≤ Ideal.span (g '' (↑T₀ : Set _)) := by
  classical
  intro g; let P := MvPolynomial (Fin n) ℤ
  have _ : IsNoetherianRing P := MvPolynomial.isNoetherianRing_fin
  let I : Ideal P := Ideal.span (g '' T); let 𝒮 : Set (Ideal P) := (fun p ↦ Ideal.span {g p}) '' T
  have hI_le : I ≤ sSup 𝒮 := Ideal.span_le.mpr fun _ ⟨p, hpT, h⟩ ↦ h ▸
    (le_sSup ⟨p, hpT, rfl⟩ : Ideal.span {g p} ≤ sSup 𝒮) (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨t, ht, hIle⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup I).mp
    ((Submodule.fg_iff_compact I).mp (IsNoetherian.noetherian I)) 𝒮 hI_le
  choose orig hmem heq using fun J (hJ : J ∈ t) ↦ ht (Finset.mem_coe.mpr hJ)
  let T₀ := t.attach.image fun J ↦ orig J.1 J.2
  refine ⟨T₀, fun _ hp ↦ let ⟨J, _, hJ⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      hJ ▸ hmem J.1 J.2, hIle.trans (Finset.sup_le fun J hJ ↦ ?_)⟩
  rw [id_eq, ← heq J hJ, Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.subset_span ⟨orig J hJ,
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨J, hJ⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩

private theorem commRing_algSet_subset_of_span_le {R : Type w} [CommRing R] {n : ℕ}
    {T : Set (Language.ring.Term (Fin n) × Language.ring.Term (Fin n))}
    {T₀ : Finset (Language.ring.Term (Fin n) × Language.ring.Term (Fin n))}
    (hle : Ideal.span ((fun p ↦ ringTermToMvPoly p.1 - ringTermToMvPoly p.2) '' T) ≤
      Ideal.span ((fun p ↦ ringTermToMvPoly p.1 - ringTermToMvPoly p.2) ''
        (↑T₀ : Set (Language.ring.Term (Fin n) × Language.ring.Term (Fin n))))) :
    let _ : Language.ring.Structure R := Language.ringStructureOfRing R
    algSet (L := Language.ring) R (↑T₀ : Set _) ⊆ algSet (L := Language.ring) R T := fun v hv ↦ by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  refine mem_algSet_iff (L := Language.ring) (A := R).mpr fun p hpT ↦ ?_
  let φ : MvPolynomial (Fin n) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) v
  have hker : Ideal.span ((fun q ↦ ringTermToMvPoly q.1 - ringTermToMvPoly q.2) ''
      (↑T₀ : Set (Language.ring.Term (Fin n) × Language.ring.Term (Fin n)))) ≤ RingHom.ker φ :=
    Ideal.span_le.mpr fun _ ⟨q, hq₀, h⟩ ↦ h ▸ by
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change MvPolynomial.eval₂ (Int.castRingHom R) v (ringTermToMvPoly q.1) -
        MvPolynomial.eval₂ (Int.castRingHom R) v (ringTermToMvPoly q.2) = 0
      rw [eval₂_ringTermToMvPoly, eval₂_ringTermToMvPoly, mem_algSet_iff.mp hv q hq₀, sub_self]
  have hp := RingHom.mem_ker.mp (hker (hle (Ideal.subset_span ⟨p, hpT, rfl⟩)))
  rw [map_sub] at hp
  change MvPolynomial.eval₂ (Int.castRingHom R) v (ringTermToMvPoly p.1) -
    MvPolynomial.eval₂ (Int.castRingHom R) v (ringTermToMvPoly p.2) = 0 at hp
  rwa [eval₂_ringTermToMvPoly, eval₂_ringTermToMvPoly, sub_eq_zero] at hp

/-- Every subclass `K` of commutative rings is equationally Noetherian via Hilbert's basis
theorem on `ℤ[x_1, …, x_n]`. -/
theorem isEquationallyNoetherianClass_of_subset_commRing
    {K : Set (Bundled.{w} Language.ring.Structure)}
    (hK : K ⊆ Language.modelsFinEquations.{0, 0, w} Language.commRingFinEquations) :
    IsEquationallyNoetherianClass K := by
  rw [isEquationallyNoetherianClass_iff]; intro n T
  obtain ⟨T₀, hT₀sub, hspan⟩ := exists_finset_mvPoly_span n T
  refine ⟨T₀, hT₀sub, fun B hBK ↦ ?_⟩
  have hBcomm : B ∈ Language.commRingClass.{w} := by rw [Language.commRingClass_def]; exact hK hBK
  obtain ⟨inst, hstr⟩ := Language.mem_commRingClass_iff.mp hBcomm
  rcases B with ⟨R, str⟩; dsimp at inst hstr
  have hstr' : str = @Language.ringStructureOfRing R inst.toRing :=
    hstr.symm.trans (Language.ringStructureOfRing_def R).symm
  subst hstr'; exact @commRing_algSet_subset_of_span_le R inst n T T₀ hspan
/-- `Language.commRingClass` is equationally Noetherian. -/
theorem isEquationallyNoetherianClass_commRingClass :
    IsEquationallyNoetherianClass Language.commRingClass.{w} :=
  Language.commRingClass_def ▸ isEquationallyNoetherianClass_of_subset_commRing fun _ h ↦ h
/-- Every commutative ring `R` is equationally Noetherian over `Language.ring`. -/
theorem isEquationallyNoetherianAlg_of_commRing (R : Type w) [CommRing R] :
    let _ : Language.ring.Structure R := Language.ringStructureOfRing R
    IsEquationallyNoetherianAlg (L := Language.ring) R := by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  rw [← isEquationallyNoetherianClass_singleton_iff]
  refine isEquationallyNoetherianClass_of_subset_commRing fun _ h ↦ ?_
  rw [Set.mem_singleton_iff] at h; subst h
  rw [← Language.commRingClass_def, Language.mem_commRingClass_iff]
  exact ⟨‹CommRing R›, (Language.ringStructureOfRing_def R).symm⟩

/-- Order isomorphism between `Language.ring`-congruences on `R` and ideals of `R`. -/
def ringCongruenceOrderIsoIdeal (R : Type w) [CommRing R] :
    let _ : Language.ring.Structure R := Language.ringStructureOfRing R
    Language.ring.Congruence R ≃o Ideal R := by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  have hadd : ∀ (c : Language.ring.Congruence R) {a₁ b₁ a₂ b₂ : R},
      c a₁ a₂ → c b₁ b₂ → c (a₁ + b₁) (a₂ + b₂) := fun c {a₁ b₁ a₂ b₂} ha hb ↦
    c.fun_equiv FirstOrder.Ring.addFunc (x := ![a₁, b₁]) (y := ![a₂, b₂]) fun i ↦ by
      fin_cases i <;> assumption
  have hsub : ∀ (c : Language.ring.Congruence R) (x y : R), c x y ↔ c (x - y) 0 := fun c x y ↦
    ⟨fun h ↦ by simpa [sub_eq_add_neg] using hadd c h (c.refl (-y)),
     fun h ↦ by simpa [sub_add_cancel] using hadd c h (c.refl y)⟩
  refine
    { toFun := fun c ↦
        { carrier := {x : R | c x 0}, add_mem' := fun ha hb ↦ by simpa using hadd c ha hb
          zero_mem' := c.refl 0, smul_mem' := fun r {x} hx ↦ by
            simpa [smul_eq_mul] using c.fun_equiv FirstOrder.Ring.mulFunc
              (x := ![r, x]) (y := ![r, 0]) fun i ↦ by fin_cases i <;> [exact c.refl r; exact hx] }
      invFun := fun I ↦
        { r := fun x y ↦ x - y ∈ I
          iseqv := ⟨fun _ ↦ by simp, fun h ↦ by simpa [neg_sub] using I.neg_mem h,
            fun h₁ h₂ ↦ by simpa [sub_add_sub_cancel] using I.add_mem h₁ h₂⟩
          fun_equiv' := fun {_} fn {xs ys} hxy ↦ by
            cases fn with
            | zero | one => simp
            | add => simpa [add_sub_add_comm] using I.add_mem (hxy 0) (hxy 1)
            | mul =>
              have h := I.add_mem (I.mul_mem_left (xs 0) (hxy 1)) (I.mul_mem_right (ys 1) (hxy 0))
              rwa [show xs 0 * (xs 1 - ys 1) + (xs 0 - ys 0) * ys 1 = xs 0 * xs 1 - ys 0 * ys 1
                by ring] at h
            | neg => simpa [show -(xs 0 - ys 0) = -xs 0 - -ys 0 by ring] using I.neg_mem (hxy 0) }
      left_inv := fun c ↦ Congruence.ext fun x y ↦
        (show x - y ∈ {z | c z 0} ↔ c x y from (hsub c x y).symm)
      right_inv := fun I ↦ Ideal.ext fun x ↦ by change x - 0 ∈ I ↔ x ∈ I; rw [sub_zero]
      map_rel_iff' := fun {c₁ c₂} ↦
        ⟨fun h x y hxy ↦ (hsub c₂ x y).mpr (h ((hsub c₁ x y).mp hxy)), fun h _ hx ↦ h hx⟩ }

/-- A commutative ring `R` is congruence-Noetherian (`WellFoundedGT`) iff `R` is Noetherian. -/
theorem wellFoundedGT_congruence_iff_isNoetherianRing (R : Type w) [CommRing R] :
    let _ : Language.ring.Structure R := Language.ringStructureOfRing R
    WellFoundedGT (Language.ring.Congruence R) ↔ IsNoetherianRing R := by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  rw [isNoetherianRing_iff, isNoetherian_iff]
  exact ⟨fun _ ↦ (ringCongruenceOrderIsoIdeal R).symm.toOrderEmbedding.wellFoundedGT,
    fun _ ↦ (ringCongruenceOrderIsoIdeal R).toOrderEmbedding.wellFoundedGT⟩

private theorem ulift_int_fg :
    let _ : Language.ring.Structure (ULift.{w} ℤ) := Language.ringStructureOfRing (ULift.{w} ℤ)
    Language.Structure.FG Language.ring (ULift.{w} ℤ) := by
  let _ : Language.ring.Structure (ULift.{w} ℤ) := Language.ringStructureOfRing (ULift.{w} ℤ)
  rw [Language.Structure.fg_iff]
  let S : Language.ring.Substructure (ULift.{w} ℤ) := Language.Substructure.closure Language.ring ∅
  have h1 : (1 : ULift.{w} ℤ) ∈ S :=
    S.fun_mem FirstOrder.Ring.oneFunc (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  have hadd : ∀ {x y : ULift.{w} ℤ}, x ∈ S → y ∈ S → x + y ∈ S := fun {x y} hx hy ↦
    S.fun_mem FirstOrder.Ring.addFunc ![x, y] fun i ↦ by fin_cases i <;> assumption
  have hall : ∀ z : ℤ, (ULift.up z : ULift.{w} ℤ) ∈ S := fun z ↦ by
    induction z using Int.induction_on with
    | zero => exact S.fun_mem FirstOrder.Ring.zeroFunc (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    | succ _ ih => exact hadd ih h1
    | pred _ ih =>
      exact hadd ih (S.fun_mem FirstOrder.Ring.negFunc ![1] fun i ↦ by fin_cases i; exact h1)
  exact ⟨∅, Set.finite_empty, top_unique fun x _ ↦ hall x.down⟩

/-- Concrete instantiation on `Language.commRingClass.{w}` and `ULift.{w} ℤ` verifying Hilbert's
basis theorem, local closure characterization, and finite prime decomposition. -/
theorem int_commRing_equationalNoetherian_nonvacuity :
    let _ : Language.ring.Structure (ULift.{w} ℤ) := Language.ringStructureOfRing (ULift.{w} ℤ)
    let V_comm : Language.ring.Variety := ⟨Language.commRingFinEquations⟩
    let φ : CoherentCondition.{0, 0, w} V_comm := phi V_comm Language.commRingClass.{w}
    Language.uliftIntBundled.{w} ∈ Language.commRingClass.{w} ∧
      Infinite (ULift.{w} ℤ) ∧ IsEquationallyNoetherianClass Language.commRingClass.{w} ∧
      IsEquationallyNoetherianAlg (L := Language.ring) (ULift.{w} ℤ) ∧
      WellFoundedGT (Language.ring.Congruence (ULift.{w} ℤ)) ∧
      Language.Structure.FG Language.ring (ULift.{w} ℤ) ∧
      classQ Language.commRingClass.{w} = localClosure (classISP Language.commRingClass.{w}) ∧
      ∃ hZ : V_comm.Models (ULift.{w} ℤ), φ.IsNoetherian ∧
        ∀ {θ : Language.ring.Congruence (ULift.{w} ℤ)}, θ ∈ rspec φ hZ →
          ∃ P : Finset (Language.ring.Congruence (ULift.{w} ℤ)),
            (↑P : Set _) ⊆ (primeRadical φ).spec _ hZ ∧ sInf (↑P : Set _) = θ := by
  let _ : Language.ring.Structure (ULift.{w} ℤ) := Language.ringStructureOfRing (ULift.{w} ℤ)
  let V_comm : Language.ring.Variety := ⟨Language.commRingFinEquations⟩
  let φ : CoherentCondition.{0, 0, w} V_comm := phi V_comm Language.commRingClass.{w}
  have hZ : V_comm.Models (ULift.{w} ℤ) := (V_comm.models_iff_mem_modelsFinEquations _).mpr <|
    (Language.commRingClass_def ▸ Language.mem_commRingClass_iff.mpr
      ⟨inferInstance, (Language.ringStructureOfRing_def (ULift.{w} ℤ)).symm⟩ :
      Bundled.mk (ULift.{w} ℤ) (Language.ringStructureOfRing (ULift.{w} ℤ)) ∈ _)
  have hφNoeth : φ.IsNoetherian :=
    (isNoetherian_phi_iff V_comm (by rw [Language.commRingClass_def])).mpr
      isEquationallyNoetherianClass_commRingClass
  let eZ : ℤ ≃+* ULift.{w} ℤ :=
    { Equiv.ulift.symm with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨Language.uliftIntBundled_mem_commRingClass, inferInstance,
    isEquationallyNoetherianClass_commRingClass,
    isEquationallyNoetherianAlg_of_commRing (ULift.{w} ℤ),
    (wellFoundedGT_congruence_iff_isNoetherianRing (ULift.{w} ℤ)).mpr
      (isNoetherianRing_of_ringEquiv ℤ eZ),
    ulift_int_fg.{w}, classQ_eq_localClosure_classISP isEquationallyNoetherianClass_commRingClass,
    hZ, hφNoeth,
    fun hθ ↦ exists_finset_primeRadical_sInf_eq φ hZ (Or.inr ⟨hφNoeth, ulift_int_fg.{w}⟩) hθ⟩

end CommRingHilbertBasis

end Papers.arxiv_2510_23647
