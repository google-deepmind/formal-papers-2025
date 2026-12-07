module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ApproachSpace.UnitInterval
public import Papers.arxiv_2506_10951.Defs
import Mathlib.Topology.Constructions


/-!
# Adherence Contractions, Complete Lattice of Contractions, and Lower Hull

This module formalizes the first part of Section 2 (`sec:Closure`, lines 751–910) of Frédéric
Mynard, *"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2506_10951.isContraction_adhSet_iff_diagonal`,
  `Papers.arxiv_2506_10951.isApproachSpace_iff_adhSet_contraction`: diagonal axiom as
  contractivity of subset adherence.
- `Papers.arxiv_2506_10951.contraction_mul_const`,
  `Papers.arxiv_2506_10951.contraction_res_const`,
  `Papers.arxiv_2506_10951.contraction_sInf_mem`,
  `Papers.arxiv_2506_10951.contraction_sup_mem`: lattice and quantale closure operations on
  unit-interval contractions.
- `Papers.arxiv_2506_10951.instCompleteLatticeContractionUnit` and
  `Papers.arxiv_2506_10951.exists_isApproachSpace_not_isContraction_sSup`: complete lattice
  structure on `ContractionUnit X` and cofinite-topology `ℕ` counterexample for pointwise suprema.
- `Papers.arxiv_2506_10951.isContraction_lowerHull`,
  `Papers.arxiv_2506_10951.lowerHull_eq_self`,
  `Papers.arxiv_2506_10951.lowerHull_mono`,
  `Papers.arxiv_2506_10951.lowerHull_sup_eq`,
  `Papers.arxiv_2506_10951.lowerHull_idem_eq`,
  `Papers.arxiv_2506_10951.lowerHull_mul_const_eq`,
  `Papers.arxiv_2506_10951.lowerHull_eq_iInf_upper`: lower-hull operator properties.

## Source correspondence

- `APinCaprevisedApril25.tex`, Section 2 (`sec:Closure`,
  lines 751–910): `prop:adhcont` (`isContraction_adhSet_iff_diagonal`), `cor:approachadh`
  (`isApproachSpace_iff_adhSet_contraction`), `prop:constantoperationpointwise`
  (`contraction_mul_const`, `contraction_res_const`), complete lattice `C(X, V)`
  (`instCompleteLatticeContractionUnit`, `exists_isApproachSpace_not_isContraction_sSup`), and
  `prop:Cregfunctionframe` (`lowerHull_sup_eq`, `lowerHull_idem_eq`, `lowerHull_mul_const_eq`,
  `lowerHull_eq_iInf_upper`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology ConvergenceApproachSpace unitInterval
open scoped Papers.arxiv_2506_10951

section AdherenceContractionsAndLattice

attribute [local instance] ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval

variable {X : Type*}

/-- Subset adherence `adhSet A : X → unitInterval` is a contraction iff `A` satisfies the
diagonal inequality `adhSet (adhLevel A ε) x * ε ≤ adhSet A x` for every `x` and `ε`. -/
theorem isContraction_adhSet_iff_diagonal [ConvergenceApproachSpace X] (A : Set X) :
    IsContraction (adhSet A) ↔
      ∀ (x : X) (ε : unitInterval), adhSet (adhLevel A ε) x * ε ≤ adhSet A x := by
  rw [isContraction_unitInterval_iff]
  constructor
  · intro h x ε
    rw [mul_comm, mul_le_iff_le_res, adhSet_eq_iSup_grill]
    refine iSup₂_le (f := fun (F : Filter X) (_ : adhLevel A ε ∈ F.grill) ↦ limit F x)
      fun F hF ↦ ?_
    have h1 : ε ≤ ⨅ y ∈ adhLevel A ε, adhSet A y :=
      le_iInf₂ fun y hy ↦ mem_adhLevel_iff.mp hy
    have h2 : (⨅ y ∈ adhLevel A ε, adhSet A y) ≤ Filter.unitLimsup F (adhSet A) := by
      rw [← Filter.iSup_grill_iInf_eq_unitLimsup]
      exact le_iSup₂ (f := fun (C : Set X) (_ : C ∈ F.grill) ↦ ⨅ y ∈ C, adhSet A y)
        (adhLevel A ε) hF
    exact (h F x).trans (res_anti_right (adhSet A x) (h1.trans h2))
  · intro hdiag F x
    rw [← Filter.iSup_grill_iInf_eq_unitLimsup, res_iSup₂]
    refine le_iInf₂ (f := fun (B : Set X) (_ : B ∈ F.grill) ↦
      res (adhSet A x) (⨅ y ∈ B, adhSet A y)) fun B hB ↦ ?_
    let ε : unitInterval := ⨅ y ∈ B, adhSet A y
    have hsub : B ⊆ adhLevel A ε := fun y hy ↦ mem_adhLevel_iff.mpr (iInf₂_le y hy)
    have hlim_le : limit F x ≤ adhSet (adhLevel A ε) x := by
      rw [adhSet_eq_iSup_grill]
      exact le_iSup₂ (f := fun G (_ : adhLevel A ε ∈ G.grill) ↦ limit G x)
        F (Filter.grill_mono_set hsub hB)
    exact hlim_le.trans (mul_le_iff_le_res.mp ((mul_comm ε _).trans_le (hdiag x ε)))

/-- A convergence approach space is an approach space iff it is a pre-approach space and
`adhSet A` is a contraction `X → unitInterval` for every subset `A : Set X`. -/
theorem isApproachSpace_iff_adhSet_contraction [ConvergenceApproachSpace X] :
    IsApproachSpace X ↔ IsPreApproachSpace X ∧ ∀ A : Set X, IsContraction (adhSet A) := by
  refine ⟨fun h ↦ ⟨h.toIsPreApproachSpace, fun A ↦
      (isContraction_adhSet_iff_diagonal A).mpr (fun x ε ↦ h.diagonal A x ε)⟩,
    fun ⟨hpre, hcont⟩ ↦ { toIsPreApproachSpace := hpre, diagonal := fun A ↦
      (isContraction_adhSet_iff_diagonal A).mp (hcont A) }⟩

/-- Pointwise right multiplication by a constant preserves contractions `X → unitInterval`. -/
theorem contraction_mul_const [ConvergenceApproachSpace X] {f : X → unitInterval}
    (hf : IsContraction f) (v : unitInterval) :
    IsContraction (fun x ↦ f x * v) := by
  rw [isContraction_unitInterval_iff] at hf ⊢
  intro F x
  rw [← mul_le_iff_le_res, ← Filter.unitLimsup_mul F f v, mul_right_comm]
  exact mul_le_mul_left (mul_le_iff_le_res.mpr (hf F x)) v

/-- Pointwise residuum by a constant in the denominator preserves contractions
`X → unitInterval`. -/
theorem contraction_res_const [ConvergenceApproachSpace X] {f : X → unitInterval}
    (hf : IsContraction f) (v : unitInterval) :
    IsContraction (fun x ↦ res (f x) v) := by
  rw [isContraction_unitInterval_iff] at hf ⊢
  intro F x
  rw [← mul_le_iff_le_res, ← mul_le_iff_le_res, ← mul_assoc, mul_comm v _,
    Filter.unitLimsup_mul F (fun y ↦ res (f y) v) v]
  have hle : Filter.unitLimsup F (fun y ↦ res (f y) v * v) ≤ Filter.unitLimsup F f :=
    Filter.unitLimsup_mono_fun F fun y ↦ res_mul_le (f y) v
  exact (mul_le_mul_left hle _).trans (mul_le_iff_le_res.mpr (hf F x))

/-- The pointwise infimum of any set of contractions `X → unitInterval` is a contraction. -/
theorem contraction_sInf_mem [ConvergenceApproachSpace X] (S : Set (X → unitInterval))
    (hS : ∀ f ∈ S, IsContraction f) :
    IsContraction (sInf S) := by
  rw [isContraction_unitInterval_iff]
  intro F x
  rw [← mul_le_iff_le_res, sInf_apply]
  refine le_iInf fun f ↦ ?_
  have hfc := (isContraction_unitInterval_iff f.1).mp (hS f.1 f.2) F x
  have hle : Filter.unitLimsup F (sInf S) ≤ Filter.unitLimsup F f.1 :=
    Filter.unitLimsup_mono_fun F (sInf_le f.2)
  exact (mul_le_mul_left hle _).trans (mul_le_iff_le_res.mpr hfc)

/-- The binary pointwise supremum of two contractions `X → unitInterval` is a contraction. -/
theorem contraction_sup_mem [ConvergenceApproachSpace X] {f g : X → unitInterval}
    (hf : IsContraction f) (hg : IsContraction g) :
    IsContraction (f ⊔ g) := by
  rw [isContraction_unitInterval_iff] at hf hg ⊢
  intro F x
  rw [← mul_le_iff_le_res, Filter.unitLimsup_sup, mul_comm]
  have hdist : limit F x * (Filter.unitLimsup F f ⊔ Filter.unitLimsup F g) =
      (limit F x * Filter.unitLimsup F f) ⊔ (limit F x * Filter.unitLimsup F g) := by
    rcases le_total (Filter.unitLimsup F f) (Filter.unitLimsup F g) with h | h
    · rw [sup_of_le_right h, sup_of_le_right (mul_le_mul_right h _)]
    · rw [sup_of_le_left h, sup_of_le_left (mul_le_mul_right h _)]
  rw [hdist]
  refine sup_le_sup ?_ ?_
  · rw [mul_comm]; exact mul_le_iff_le_res.mpr (hf F x)
  · rw [mul_comm]; exact mul_le_iff_le_res.mpr (hg F x)

/-- Complete lattice structure on `ContractionUnit X`, with pointwise infima (`sInf`) and
lower-hull suprema (`sSup`). -/
noncomputable scoped instance instCompleteLatticeContractionUnit [ConvergenceApproachSpace X] :
    CompleteLattice (ContractionUnit X) where
  le f g := ∀ x : X, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := DFunLike.coe_injective (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))
  sup f g := ⟨(f : X → unitInterval) ⊔ g, contraction_sup_mem f.isContraction g.isContraction⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf f g := ⟨(f : X → unitInterval) ⊓ g, by
    have hEq : (f : X → unitInterval) ⊓ (g : X → unitInterval) =
        sInf ({(f : X → unitInterval), (g : X → unitInterval)} : Set (X → unitInterval)) :=
      sInf_pair.symm
    rw [hEq]
    refine contraction_sInf_mem
      ({(f : X → unitInterval), (g : X → unitInterval)} : Set (X → unitInterval)) fun h hh ↦ ?_
    rcases Set.mem_insert_iff.mp hh with rfl | hh'
    · exact f.isContraction
    · rw [Set.mem_singleton_iff.mp hh']
      exact g.isContraction⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  top := ⟨fun _ ↦ 1, isContraction_const 1⟩
  le_top _ _ := le_top
  bot := ⟨fun _ ↦ 0, isContraction_const 0⟩
  bot_le _ _ := bot_le
  sInf S := ⟨sInf (DFunLike.coe '' S), by
    refine contraction_sInf_mem _ ?_
    rintro _ ⟨f, _, rfl⟩
    exact f.isContraction⟩
  isGLB_sInf S := ⟨fun f hf x ↦ by
    change sInf ((DFunLike.coe : ContractionUnit X → X → unitInterval) '' S) x ≤ f x
    rw [sInf_apply]
    exact iInf_le (fun g : ↑((DFunLike.coe : ContractionUnit X → X → unitInterval) '' S) ↦ g.1 x)
      ⟨(f : X → unitInterval), ⟨f, hf, rfl⟩⟩,
    fun f hf x ↦ by
    change f x ≤ sInf ((DFunLike.coe : ContractionUnit X → X → unitInterval) '' S) x
    rw [sInf_apply]
    refine le_iInf fun g ↦ ?_
    rcases g.2 with ⟨k, hk, hgk⟩
    exact (hf hk x).trans_eq (congrFun hgk x)⟩
  sSup S := ⟨lowerHull (⨆ f ∈ S, (f : X → unitInterval)), contraction_sInf_mem _ fun _ hg ↦ hg.1⟩
  isLUB_sSup S := ⟨fun f hf x ↦
    (le_iSup₂ (f := fun (g : ContractionUnit X) (_ : g ∈ S) ↦ (g : X → unitInterval)) f hf x).trans
      (le_lowerHull _ x),
    fun f hf x ↦
    lowerHull_minimal f.isContraction (iSup₂_le fun g hg y ↦ (hf hg y)) x⟩

lemma ContractionUnit.coe_le_coe [ConvergenceApproachSpace X] {f g : ContractionUnit X} :
    (f : X → unitInterval) ≤ g ↔ f ≤ g := Iff.rfl

@[simp, grind =]
lemma ContractionUnit.top_apply [ConvergenceApproachSpace X] (x : X) :
    (⊤ : ContractionUnit X) x = 1 := rfl

@[simp, grind =]
lemma ContractionUnit.bot_apply [ConvergenceApproachSpace X] (x : X) :
    (⊥ : ContractionUnit X) x = 0 := rfl

@[simp, grind =]
lemma ContractionUnit.inf_apply [ConvergenceApproachSpace X] (f g : ContractionUnit X) (x : X) :
    (f ⊓ g) x = f x ⊓ g x := rfl

@[simp, grind =]
lemma ContractionUnit.sup_apply [ConvergenceApproachSpace X] (f g : ContractionUnit X) (x : X) :
    (f ⊔ g) x = f x ⊔ g x := rfl

lemma ContractionUnit.coe_sInf [ConvergenceApproachSpace X] (S : Set (ContractionUnit X)) :
    ((sInf S : ContractionUnit X) : X → unitInterval) = sInf (DFunLike.coe '' S) := rfl

lemma ContractionUnit.coe_sSup [ConvergenceApproachSpace X] (S : Set (ContractionUnit X)) :
    ((sSup S : ContractionUnit X) : X → unitInterval) =
      lowerHull (⨆ f ∈ S, (f : X → unitInterval)) := rfl

@[simp, grind =]
lemma ContractionUnit.sInf_apply [ConvergenceApproachSpace X]
    (S : Set (ContractionUnit X)) (x : X) :
    (sInf S) x = ⨅ f ∈ S, f x := by
  change sInf (DFunLike.coe '' S) x = ⨅ f ∈ S, f x
  rw [_root_.sInf_apply]
  apply le_antisymm
  · refine le_iInf₂ fun f hf ↦ ?_
    exact iInf_le (fun g : ↑(DFunLike.coe '' S) ↦ g.1 x) ⟨f, ⟨f, hf, rfl⟩⟩
  · refine le_iInf fun g ↦ ?_
    rcases g.2 with ⟨f, hf, hfg⟩
    rw [← hfg]
    exact iInf₂_le f hf

@[simp, grind =]
lemma ContractionUnit.sSup_apply [ConvergenceApproachSpace X]
    (S : Set (ContractionUnit X)) (x : X) :
    (sSup S) x = lowerHull (⨆ f ∈ S, (f : X → unitInterval)) x := rfl

@[simp, grind =]
lemma ContractionUnit.iInf_apply [ConvergenceApproachSpace X] {ι : Sort*}
    (f : ι → ContractionUnit X) (x : X) :
    (⨅ i, f i) x = ⨅ i, f i x := by
  change (sInf (Set.range f)) x = ⨅ i, f i x
  rw [ContractionUnit.sInf_apply]
  apply le_antisymm
  · exact le_iInf fun i ↦ iInf₂_le (f i) ⟨i, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨i, rfl⟩
    exact iInf_le (fun j ↦ f j x) i

@[instance_reducible]
private noncomputable def cofiniteCapNat : ConvergenceApproachSpace (CofiniteTopology ℕ) where
  limit F x := by
    classical
    exact if F ≤ nhds x then 1 else 0
  pure_limit x := by
    classical
    exact ite_eq_left (pure_le_nhds x)
  antitone_limit F G hFG x := by
    classical
    dsimp only
    by_cases hG : G ≤ nhds x
    · rw [ite_eq_left hG, ite_eq_left (hFG.trans hG)]
    · rw [ite_eq_right hG]
      exact bot_le

private lemma cofiniteCapNat_limit (F : Filter (CofiniteTopology ℕ)) (x : CofiniteTopology ℕ) :
    @limit (CofiniteTopology ℕ) cofiniteCapNat F x =
      @ite unitInterval (F ≤ nhds x) (Classical.propDecidable _) 1 0 := rfl

private lemma cofiniteCapNat_isApproachSpace :
    @IsApproachSpace (CofiniteTopology ℕ) cofiniteCapNat := by
  let _ := cofiniteCapNat
  have hpre : @IsPreApproachSpace (CofiniteTopology ℕ) cofiniteCapNat := by
    refine ⟨fun {D} hD x ↦ ?_⟩
    classical
    simp_rw [cofiniteCapNat_limit]
    by_cases h : ∀ F ∈ D, F ≤ nhds x
    · have hsup : sSup D ≤ nhds x := sSup_le h
      rw [ite_eq_left hsup]
      exact (top_unique (le_iInf₂ fun F hF ↦ (ite_eq_left (h F hF)).symm.le)).symm
    · push Not at h
      obtain ⟨F, hFD, hFn⟩ := h
      have hnsup : ¬ sSup D ≤ nhds x := fun hsup ↦ hFn ((le_sSup hFD).trans hsup)
      rw [ite_eq_right hnsup]
      exact le_antisymm bot_le ((iInf₂_le F hFD).trans (ite_eq_right hFn).le)
  refine { toIsPreApproachSpace := hpre, diagonal := ?_ }
  intro A x ε
  by_cases hε0 : ε = 0
  · subst hε0; rw [mul_zero]; exact bot_le
  · have hεpos : 0 < ε := unitInterval.pos_iff_ne_zero.mpr hε0
    have hadh_pos : ∀ (B : Set (CofiniteTopology ℕ)) (z : CofiniteTopology ℕ),
        0 < adhSet B z → z ∈ closure B := by
      intro B z hpos
      rw [adhSet_eq_iSup_grill] at hpos
      obtain ⟨G, hG⟩ := lt_iSup_iff.mp hpos
      obtain ⟨hBG, hGlim⟩ := lt_iSup_iff.mp hG
      classical
      rw [cofiniteCapNat_limit] at hGlim
      by_cases hGz : G ≤ nhds z
      · rw [mem_closure_iff_nhds]
        intro t ht
        exact Filter.mem_grill_iff.mp hBG t (hGz ht)
      · rw [ite_eq_right hGz] at hGlim
        exact False.elim ((lt_irrefl (0 : unitInterval)) hGlim)
    have hlevel_sub : adhLevel A ε ⊆ closure A := fun y hy ↦
      hadh_pos A y (lt_of_lt_of_le hεpos hy)
    by_cases hxcl : x ∈ closure (adhLevel A ε)
    · have hxA : x ∈ closure A := closure_closure (s := A) ▸ closure_mono hlevel_sub hxcl
      have hAgr : A ∈ (nhds x).grill := Filter.mem_grill_iff.mpr fun t ht ↦
        (mem_closure_iff_nhds.mp hxA t ht)
      have hadh1 : adhSet A x = 1 := by
        rw [adhSet_eq_iSup_grill]
        refine top_unique ?_
        have h1 : (1 : unitInterval) = limit (nhds x) x := by
          classical
          exact (ite_eq_left le_rfl).symm
        exact h1.le.trans (le_iSup₂ (f := fun G (_ : A ∈ G.grill) ↦ limit G x) (nhds x) hAgr)
      rw [hadh1]
      exact le_top
    · have hadh0 : adhSet (adhLevel A ε) x = 0 := by
        refine le_antisymm ?_ bot_le
        rw [← not_lt]
        exact fun hpos ↦ hxcl (hadh_pos (adhLevel A ε) x hpos)
      rw [hadh0, zero_mul]
      exact bot_le

/-- Pointwise suprema of sets of contractions `X → unitInterval` need not remain contractions, even
when `X` is an approach space: witnessed on `CofiniteTopology ℕ` by `{theta {of n} | n ≥ 1}`. -/
theorem exists_isApproachSpace_not_isContraction_sSup :
    ∃ (X : Type) (inst : ConvergenceApproachSpace X) (S : Set (X → unitInterval)),
      @IsApproachSpace X inst ∧
      (∀ f ∈ S,
        @IsContraction X unitInterval inst instConvergenceApproachSpaceUnitInterval f) ∧
      ¬ @IsContraction X unitInterval inst instConvergenceApproachSpaceUnitInterval (sSup S) := by
  let _ := cofiniteCapNat
  let S : Set (CofiniteTopology ℕ → unitInterval) :=
    {f : CofiniteTopology ℕ → unitInterval | ∃ n : ℕ, 1 ≤ n ∧ f = theta {CofiniteTopology.of n}}
  refine ⟨CofiniteTopology ℕ, cofiniteCapNat, S, cofiniteCapNat_isApproachSpace, ?_, ?_⟩
  · rintro _ ⟨n, _, rfl⟩
    rw [isContraction_unitInterval_iff]
    intro F x
    classical
    by_cases hFx : F ≤ nhds x
    · rw [cofiniteCapNat_limit, ite_eq_left hFx]
      by_cases hxp : x = CofiniteTopology.of n
      · have hxmem : x ∈ ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ)) := hxp
        rw [theta_apply_mem hxmem, one_res]
      · have hxnot : x ∉ ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ)) := hxp
        have hcompl : ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ))ᶜ ∈ F :=
          hFx (isOpen_compl_singleton.mem_nhds hxp)
        have hsup0 : Filter.unitLimsup F (theta {CofiniteTopology.of n}) = 0 := by
          rw [Filter.unitLimsup_def]
          refine le_antisymm ((iInf₂_le _ hcompl).trans (iSup₂_le fun y hy ↦ ?_)) bot_le
          rw [theta_apply_notMem hy]
        rw [hsup0, res_zero]
    · rw [cofiniteCapNat_limit, ite_eq_right hFx]
      exact bot_le
  · intro hcont
    rw [isContraction_unitInterval_iff] at hcont
    let x₀ : CofiniteTopology ℕ := CofiniteTopology.of 0
    have hcof_le : (Filter.cofinite : Filter (CofiniteTopology ℕ)) ≤ nhds x₀ := by
      intro s hs
      obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hs
      have hUne : U.Nonempty := ⟨x₀, hxU⟩
      have hUfin : Uᶜ.Finite :=
        (CofiniteTopology.isOpen_iff'.mp hUopen).resolve_left hUne.ne_empty
      exact Filter.mem_of_superset (Filter.mem_cofinite.mpr hUfin) hUsub
    have hlim1 : limit (Filter.cofinite : Filter (CofiniteTopology ℕ)) x₀ = 1 := by
      classical
      exact ite_eq_left hcof_le
    have hsSup0 : sSup S x₀ = 0 := by
      rw [sSup_apply]
      refine le_antisymm ?_ bot_le
      refine iSup_le fun ⟨f, hf⟩ ↦ ?_
      rcases hf with ⟨n, hn, rfl⟩
      have hne : x₀ ≠ CofiniteTopology.of n := by
        intro heq
        have h0n : (0 : ℕ) = n := CofiniteTopology.of.injective heq
        omega
      exact (theta_apply_notMem hne).le
    have hinf : Infinite (CofiniteTopology ℕ) :=
      Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
    have hne_cof : (Filter.cofinite : Filter (CofiniteTopology ℕ)).NeBot :=
      @Filter.cofinite_neBot _ hinf
    have hlimsup1 :
        Filter.unitLimsup (Filter.cofinite : Filter (CofiniteTopology ℕ)) (sSup S) = 1 := by
      rw [Filter.unitLimsup_def]
      refine top_unique (le_iInf₂ fun s hs ↦ ?_)
      have hcompl_mem : ({x₀}ᶜ : Set (CofiniteTopology ℕ)) ∈
          (Filter.cofinite : Filter (CofiniteTopology ℕ)) :=
        Filter.mem_cofinite.mpr (by simp)
      obtain ⟨y, hys, hy0⟩ := hne_cof.nonempty_of_mem (Filter.inter_mem hs hcompl_mem)
      let n : ℕ := CofiniteTopology.of.symm y
      have hn1 : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := by omega
        apply hy0
        calc
          y = CofiniteTopology.of n := (CofiniteTopology.of.apply_symm_apply y).symm
          _ = x₀ := congrArg CofiniteTopology.of hn0
      have hmemS : theta ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ)) ∈ S :=
        ⟨n, hn1, rfl⟩
      have hy_eq : theta ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ)) y = 1 :=
        theta_apply_mem ((CofiniteTopology.of.apply_symm_apply y).symm)
      have hsSup_y : sSup S y = 1 := by
        refine top_unique ?_
        change (1 : unitInterval) ≤ sSup S y
        rw [← hy_eq, sSup_apply]
        exact le_iSup (fun f : S ↦ f.1 y)
          ⟨theta ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ)), hmemS⟩
      exact hsSup_y.symm.le.trans (le_iSup₂ (f := fun z _ ↦ sSup S z) y hys)
    have hle := hcont Filter.cofinite x₀
    rw [hlim1, hsSup0, hlimsup1, res_one] at hle
    exact zero_ne_one (le_antisymm bot_le hle)

/-- `lowerHull f` is always a contraction `X → unitInterval`. -/
theorem isContraction_lowerHull [ConvergenceApproachSpace X] (f : X → unitInterval) :
    IsContraction (lowerHull f) := by
  rw [lowerHull_def]
  exact contraction_sInf_mem _ fun _ hg ↦ hg.1

/-- Fixed points of `lowerHull`: `lowerHull f = f` whenever `IsContraction f`. -/
theorem lowerHull_eq_self [ConvergenceApproachSpace X] {f : X → unitInterval}
    (hf : IsContraction f) : lowerHull f = f :=
  le_antisymm (lowerHull_minimal hf le_rfl) (le_lowerHull f)

/-- Monotonicity of `lowerHull`: `f ≤ g → lowerHull f ≤ lowerHull g`. -/
theorem lowerHull_mono [ConvergenceApproachSpace X] {f g : X → unitInterval} (hfg : f ≤ g) :
    lowerHull f ≤ lowerHull g :=
  lowerHull_minimal (isContraction_lowerHull g) (hfg.trans (le_lowerHull g))

/-- Lower-hull preserves binary suprema: `lowerHull (f ⊔ g) = lowerHull f ⊔ lowerHull g`. -/
theorem lowerHull_sup_eq [ConvergenceApproachSpace X] (f g : X → unitInterval) :
    lowerHull (f ⊔ g) = lowerHull f ⊔ lowerHull g := by
  apply le_antisymm
  · exact lowerHull_minimal
      (contraction_sup_mem (isContraction_lowerHull f) (isContraction_lowerHull g))
      (sup_le_sup (le_lowerHull f) (le_lowerHull g))
  · exact sup_le (lowerHull_mono le_sup_left) (lowerHull_mono le_sup_right)

/-- Lower-hull idempotence: `lowerHull (lowerHull f) = lowerHull f`. -/
@[simp]
theorem lowerHull_idem_eq [ConvergenceApproachSpace X] (f : X → unitInterval) :
    lowerHull (lowerHull f) = lowerHull f :=
  lowerHull_eq_self (isContraction_lowerHull f)

/-- Lower-hull commutes with scalar multiplication:
`lowerHull (fun x ↦ f x * v) = fun x ↦ lowerHull f x * v`. -/
theorem lowerHull_mul_const_eq [ConvergenceApproachSpace X]
    (f : X → unitInterval) (v : unitInterval) :
    lowerHull (fun x ↦ f x * v) = fun x ↦ lowerHull f x * v := by
  apply le_antisymm
  · exact lowerHull_minimal (contraction_mul_const (isContraction_lowerHull f) v)
      fun x ↦ mul_le_mul_left (le_lowerHull f x) v
  · have hle : f ≤ fun x ↦ res (lowerHull (fun y ↦ f y * v) x) v := fun x ↦
      mul_le_iff_le_res.mp (by rw [mul_comm]; exact le_lowerHull (fun y ↦ f y * v) x)
    have hC : lowerHull f ≤ fun x ↦ res (lowerHull (fun y ↦ f y * v) x) v :=
      lowerHull_minimal (contraction_res_const (isContraction_lowerHull _) v) hle
    intro x
    change lowerHull f x * v ≤ lowerHull (fun y ↦ f y * v) x
    rw [mul_comm]
    exact mul_le_iff_le_res.mpr (hC x)

/-- Infimum representation of `lowerHull` over `ContractionUnit X`:
`lowerHull f = ⨅ (g : ContractionUnit X), ⨅ (_ : f ≤ (g : X → unitInterval)), (g : X →`
`unitInterval)`. -/
theorem lowerHull_eq_iInf_upper [ConvergenceApproachSpace X] (f : X → unitInterval) :
    lowerHull f =
      ⨅ (g : ContractionUnit X), ⨅ (_ : f ≤ (g : X → unitInterval)), (g : X → unitInterval) := by
  apply le_antisymm
  · exact le_iInf₂ fun g hfg ↦ lowerHull_minimal g.isContraction hfg
  · rw [lowerHull_def]
    refine le_sInf ?_
    rintro g ⟨hg, hfg⟩
    exact iInf₂_le (⟨g, hg⟩ : ContractionUnit X) hfg

end AdherenceContractionsAndLattice

end Papers.arxiv_2506_10951
