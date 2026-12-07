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

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.ConvergenceMetric
public import Papers.arxiv_2506_10951.Defs
import Papers.arxiv_2506_10951.ClosureLattice


/-!
# Indicator Asymptotics, Approach Closure Calculus, and Non-Indicator Examples

This module formalizes the middle part of Section 2 (`sec:Closure`, lines 911–1040) of Frédéric
Mynard, *"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2506_10951.mem_grill_iff_unitLimsup_thetaLevel`,
  `Papers.arxiv_2506_10951.mem_grill_iff_unitLimsup_thetaLevel_gt`,
  `Papers.arxiv_2506_10951.mem_iff_unitLiminf_thetaLevel_gt`,
  `Papers.arxiv_2506_10951.mem_iff_unitLiminf_thetaLevel`,
  `Papers.arxiv_2506_10951.mem_grill_iff_unitLimsup_theta_eq_one`,
  `Papers.arxiv_2506_10951.mem_grill_iff_unitLimsup_theta_pos`,
  `Papers.arxiv_2506_10951.mem_iff_unitLiminf_theta_eq_one`,
  `Papers.arxiv_2506_10951.mem_iff_unitLiminf_theta_pos`: filter and grill membership
  characterizations via level-$\varepsilon$ and indicator functions.
- `Papers.arxiv_2506_10951.isContraction_thetaLevel_iff_isClosed`,
  `Papers.arxiv_2506_10951.isContraction_approachClosure`,
  `Papers.arxiv_2506_10951.adhSet_le_approachClosure`,
  `Papers.arxiv_2506_10951.lowerHull_adhSet_eq_approachClosure`,
  `Papers.arxiv_2506_10951.isContraction_theta_iff_three`: $\tau_\varepsilon$-closedness,
  `lowerHull (adhSet A) = approachClosure A`, and $r(\lambda)$-closedness characterizations.
- `Papers.arxiv_2506_10951.approachClosure_empty_eq`,
  `Papers.arxiv_2506_10951.approachClosure_mono_le`,
  `Papers.arxiv_2506_10951.approachClosure_union_eq`,
  `Papers.arxiv_2506_10951.approachClosure_biUnion_finset`,
  `Papers.arxiv_2506_10951.approachClosure_level_one_eq`,
  `Papers.arxiv_2506_10951.isClosed_reflectLimit_iff_theta_eq_approachClosure`,
  `Papers.arxiv_2506_10951.approachClosure_le_theta_closure_reflectLimit`: Kuratowski-like
  closure axioms for `approachClosure`.
- `Papers.arxiv_2506_10951.approachClosure_ofPseudoEMetricSpace`,
  `Papers.arxiv_2506_10951.approachClosure_Icc_real_eq`,
  `Papers.arxiv_2506_10951.approachClosure_Icc_real_at_four`,
  `Papers.arxiv_2506_10951.approachClosure_Icc_real_not_theta`: Euclidean `ℝ` witness showing
  closure functions need not be indicator functions.

## Source correspondence

- `APinCaprevisedApril25.tex`, Section 2 (`sec:Closure`,
  lines 911–1040): `eq:grilltheta`, `eq:belongthetaA`, `lem:tauepsilonclosed`
  (`isContraction_thetaLevel_iff_isClosed`), `thm:adhcont`
  (`lowerHull_adhSet_eq_approachClosure`, `isContraction_theta_iff_three`),
  `prop:closurelikeKuratowski` (`approachClosure_empty_eq`, `approachClosure_mono_le`,
  `approachClosure_union_eq`, `approachClosure_level_one_eq`), and `exa:closurenonindicator`
  (`approachClosure_Icc_real_eq`, `approachClosure_Icc_real_at_four`,
  `approachClosure_Icc_real_not_theta`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace unitInterval

section IndicatorsAndTauEpsilon

attribute [local instance] ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval

variable {X : Type*}

/-- Grill membership via level-`ε` indicator `unitLimsup`: for `ε < 1`,
`A ∈ F.grill ↔ Filter.unitLimsup F (thetaLevel A ε) = 1`. -/
theorem mem_grill_iff_unitLimsup_thetaLevel (F : Filter X) (A : Set X) {ε : unitInterval}
    (hε : ε < 1) :
    A ∈ F.grill ↔ Filter.unitLimsup F (thetaLevel A ε) = 1 := by
  rw [Filter.mem_grill_iff]
  constructor
  · intro hA
    rw [Filter.unitLimsup_def]
    refine top_unique (le_iInf₂ fun s hs ↦ ?_)
    obtain ⟨x, hxs, hxA⟩ := hA s hs
    have h1top : (⊤ : unitInterval) ≤ thetaLevel A ε x := by
      rw [thetaLevel_apply_mem hxA]; exact le_rfl
    exact h1top.trans (le_iSup₂ (f := fun y _ ↦ thetaLevel A ε y) x hxs)
  · intro hlim s hs
    by_contra hnone
    have hle : ∀ y ∈ s, thetaLevel A ε y ≤ ε := fun y hy ↦ by
      have hyA : y ∉ A := fun hyA ↦ hnone ⟨y, hy, hyA⟩
      exact (thetaLevel_apply_notMem hyA).le
    have hsup : Filter.unitLimsup F (thetaLevel A ε) ≤ ε :=
      (iInf₂_le s hs).trans (iSup₂_le hle)
    rw [hlim] at hsup
    exact not_le_of_gt hε hsup

private lemma unitLimsup_thetaLevel_eq_of_notMem_grill {F : Filter X} [F.NeBot] {A : Set X}
    (hA : A ∉ F.grill) (ε : unitInterval) :
    Filter.unitLimsup F (thetaLevel A ε) = ε := by
  rw [Filter.mem_grill_iff] at hA
  push Not at hA
  obtain ⟨s, hs, hdisj⟩ := hA
  apply le_antisymm
  · refine (iInf₂_le s hs).trans (iSup₂_le fun x hx ↦ ?_)
    have hxA : x ∉ A := fun hxA ↦ Set.disjoint_iff_forall_ne.mp
      (Set.disjoint_iff_inter_eq_empty.mpr hdisj) hx hxA rfl
    exact (thetaLevel_apply_notMem hxA).le
  · refine le_iInf₂ fun t ht ↦ ?_
    obtain ⟨y, hyt⟩ := ‹F.NeBot›.nonempty_of_mem ht
    have hge : ε ≤ thetaLevel A ε y := by
      by_cases hyA : y ∈ A
      · rw [thetaLevel_apply_mem hyA]; exact le_top
      · rw [thetaLevel_apply_notMem hyA]
    exact hge.trans (le_iSup₂ (f := fun z _ ↦ thetaLevel A ε z) y hyt)

/-- Strict level-`ε` characterization of grill membership via `unitLimsup`: for `ε < 1`,
`A ∈ F.grill ↔ ε < Filter.unitLimsup F (thetaLevel A ε)`. -/
theorem mem_grill_iff_unitLimsup_thetaLevel_gt (F : Filter X) (A : Set X) {ε : unitInterval}
    (hε : ε < 1) :
    A ∈ F.grill ↔ ε < Filter.unitLimsup F (thetaLevel A ε) := by
  constructor
  · intro hA
    rw [(mem_grill_iff_unitLimsup_thetaLevel F A hε).mp hA]
    exact hε
  · intro hlt
    by_cases hFne : F.NeBot
    · by_contra hnot
      have hEq := unitLimsup_thetaLevel_eq_of_notMem_grill hnot ε
      rw [hEq] at hlt
      exact lt_irrefl ε hlt
    · have hbot : F = ⊥ := Filter.not_neBot.mp hFne
      subst hbot
      rw [Filter.unitLimsup_bot] at hlt
      exact absurd hlt (not_lt_of_ge bot_le)

/-- Strict level-`ε` characterization of filter membership via `unitLiminf`: for `ε < 1`,
`A ∈ F ↔ ε < Filter.unitLiminf F (thetaLevel A ε)`. -/
theorem mem_iff_unitLiminf_thetaLevel_gt (F : Filter X) (A : Set X) {ε : unitInterval}
    (hε : ε < 1) :
    A ∈ F ↔ ε < Filter.unitLiminf F (thetaLevel A ε) := by
  constructor
  · intro hAF
    have h1 : Filter.unitLiminf F (thetaLevel A ε) = 1 := by
      apply top_unique
      rw [Filter.unitLiminf_def]
      refine le_trans ?_ (le_iSup₂ (f := fun s _ ↦ ⨅ x ∈ s, thetaLevel A ε x) A hAF)
      exact le_iInf₂ fun x hx ↦ (thetaLevel_apply_mem hx).symm.le
    rw [h1]
    exact hε
  · intro hlt
    by_contra hnot
    have hle : Filter.unitLiminf F (thetaLevel A ε) ≤ ε := by
      rw [Filter.unitLiminf_def]
      refine iSup₂_le fun s hs ↦ ?_
      have hnsub : ¬ s ⊆ A := fun hsub ↦ hnot (Filter.mem_of_superset hs hsub)
      rw [Set.not_subset] at hnsub
      obtain ⟨x, hxs, hxA⟩ := hnsub
      exact (iInf₂_le x hxs).trans (thetaLevel_apply_notMem hxA).le
    exact not_lt_of_ge hle hlt

/-- Filter membership via level-`ε` indicator `unitLiminf`: for `ε < 1`,
`A ∈ F ↔ Filter.unitLiminf F (thetaLevel A ε) = 1`. -/
theorem mem_iff_unitLiminf_thetaLevel (F : Filter X) (A : Set X) {ε : unitInterval}
    (hε : ε < 1) :
    A ∈ F ↔ Filter.unitLiminf F (thetaLevel A ε) = 1 := by
  constructor
  · intro hAF
    apply top_unique
    rw [Filter.unitLiminf_def]
    refine le_trans ?_ (le_iSup₂ (f := fun s _ ↦ ⨅ x ∈ s, thetaLevel A ε x) A hAF)
    exact le_iInf₂ fun x hx ↦ (thetaLevel_apply_mem hx).symm.le
  · intro h1
    exact (mem_iff_unitLiminf_thetaLevel_gt F A hε).mpr (h1 ▸ hε)

/-- Grill membership via indicator `unitLimsup`: `A ∈ F.grill ↔ Filter.unitLimsup F (theta A) = 1`.
-/
theorem mem_grill_iff_unitLimsup_theta_eq_one (F : Filter X) (A : Set X) :
    A ∈ F.grill ↔ Filter.unitLimsup F (theta A) = 1 := by
  rw [← thetaLevel_zero]
  exact mem_grill_iff_unitLimsup_thetaLevel F A zero_lt_one

/-- Grill membership via positivity of indicator `unitLimsup`:
`A ∈ F.grill ↔ 0 < Filter.unitLimsup F (theta A)`. -/
theorem mem_grill_iff_unitLimsup_theta_pos (F : Filter X) (A : Set X) :
    A ∈ F.grill ↔ 0 < Filter.unitLimsup F (theta A) := by
  rw [← thetaLevel_zero]
  exact mem_grill_iff_unitLimsup_thetaLevel_gt F A zero_lt_one

/-- Filter membership via indicator `unitLiminf`: `A ∈ F ↔ Filter.unitLiminf F (theta A) = 1`. -/
theorem mem_iff_unitLiminf_theta_eq_one (F : Filter X) (A : Set X) :
    A ∈ F ↔ Filter.unitLiminf F (theta A) = 1 := by
  rw [← thetaLevel_zero]
  exact mem_iff_unitLiminf_thetaLevel F A zero_lt_one

/-- Filter membership via positivity of indicator `unitLiminf`:
`A ∈ F ↔ 0 < Filter.unitLiminf F (theta A)`. -/
theorem mem_iff_unitLiminf_theta_pos (F : Filter X) (A : Set X) :
    A ∈ F ↔ 0 < Filter.unitLiminf F (theta A) := by
  rw [← thetaLevel_zero]
  exact mem_iff_unitLiminf_thetaLevel_gt F A zero_lt_one

/-- `thetaLevel A ε` is a contraction `X → unitInterval` iff `A` is closed with respect to
`tauEpsilonLimit X ε`. -/
theorem isContraction_thetaLevel_iff_isClosed [ConvergenceApproachSpace X]
    (A : Set X) (ε : unitInterval) :
    IsContraction (thetaLevel A ε) ↔
      FilterConvergence.IsClosed (tauEpsilonLimit X ε) A := by
  rw [isContraction_unitInterval_iff, FilterConvergence.isClosed_iff]
  constructor
  · intro hcont F hAF x hx
    rw [mem_tauEpsilonLimit_iff] at hx
    by_contra hxA
    by_cases hε1 : ε = 1
    · rw [hε1] at hx
      exact not_lt_of_ge (le_top : limit F x ≤ 1) hx
    · have hεlt : ε < 1 := lt_of_le_of_ne le_top hε1
      have hsup := (mem_grill_iff_unitLimsup_thetaLevel F A hεlt).mp hAF
      have hle := hcont F x
      rw [hsup, thetaLevel_apply_notMem hxA, res_one] at hle
      exact not_lt_of_ge hle hx
  · intro hcl F x
    by_cases hFne : F.NeBot
    · by_cases hxA : x ∈ A
      · rw [thetaLevel_apply_mem hxA, one_res]
        exact le_top
      · by_cases hAF : A ∈ F.grill
        · by_cases hε1 : ε = 1
          · subst hε1
            have hxval : thetaLevel A 1 x = 1 := thetaLevel_apply_notMem hxA
            rw [hxval, one_res]
            exact le_top
          · have hεlt : ε < 1 := lt_of_le_of_ne le_top hε1
            have hsup := (mem_grill_iff_unitLimsup_thetaLevel F A hεlt).mp hAF
            rw [hsup, thetaLevel_apply_notMem hxA, res_one]
            by_contra hlt
            rw [not_le] at hlt
            exact hxA (hcl hAF ((mem_tauEpsilonLimit_iff X ε F x).mpr hlt))
        · have hsup := unitLimsup_thetaLevel_eq_of_notMem_grill hAF ε
          rw [hsup, thetaLevel_apply_notMem hxA, res_self]
          exact le_top
    · have hbot : F = ⊥ := Filter.not_neBot.mp hFne
      subst hbot
      rw [limit_bot, Filter.unitLimsup_bot, res_zero]

/-- `approachClosure A` is always a contraction `X → unitInterval`. -/
theorem isContraction_approachClosure [ConvergenceApproachSpace X] (A : Set X) :
    IsContraction (approachClosure A) := by
  rw [approachClosure_def]
  exact isContraction_lowerHull (theta A)

/-- Subset adherence `adhSet A` is bounded pointwise by `approachClosure A`. -/
theorem adhSet_le_approachClosure [ConvergenceApproachSpace X] (A : Set X) :
    adhSet A ≤ approachClosure A := by
  intro x
  rw [adhSet_eq_iSup_ultrafilter]
  refine iSup₂_le fun U hUA ↦ ?_
  have h1 : Filter.unitLimsup (U : Filter X) (approachClosure A) = 1 := by
    refine top_unique (le_iInf₂ fun s hs ↦ ?_)
    obtain ⟨y, hys, hyA⟩ := U.neBot.nonempty_of_mem (U.inter_mem hs hUA)
    have hle1 : (⊤ : unitInterval) ≤ approachClosure A y := by
      have h := theta_le_approachClosure A y
      rwa [theta_apply_mem hyA] at h
    exact hle1.trans (le_iSup₂ (f := fun z _ ↦ approachClosure A z) y hys)
  have hcont := (isContraction_unitInterval_iff (approachClosure A)).mp
    (isContraction_approachClosure A) (U : Filter X) x
  rwa [h1, res_one] at hcont

/-- The lower hull of `adhSet A` equals `approachClosure A`. -/
theorem lowerHull_adhSet_eq_approachClosure [ConvergenceApproachSpace X] (A : Set X) :
    lowerHull (adhSet A) = approachClosure A :=
  le_antisymm
    (lowerHull_minimal (isContraction_approachClosure A) (adhSet_le_approachClosure A))
    (lowerHull_mono (by
      intro x
      by_cases hx : x ∈ A
      · rw [theta_apply_mem hx, self_mem_le_adhSet hx]
      · rw [theta_apply_notMem hx]; exact bot_le))

/-- Three-way equivalence characterizing when `theta A` is a contraction `X → unitInterval`:
`IsContraction (theta A)`, `∀ ε > 0, IsContraction (thetaLevel A ε)`, and `r(λ)`-closedness of
`A`. -/
theorem isContraction_theta_iff_three [ConvergenceApproachSpace X] (A : Set X) :
    (IsContraction (theta A) ↔
      ∀ ε : unitInterval, 0 < ε → IsContraction (thetaLevel A ε)) ∧
    ((∀ ε : unitInterval, 0 < ε → IsContraction (thetaLevel A ε)) ↔
      FilterConvergence.IsClosed (reflectLimit X) A) ∧
    (IsContraction (theta A) ↔ FilterConvergence.IsClosed (reflectLimit X) A) := by
  have h0 : tauEpsilonLimit X 0 = reflectLimit X := by
    ext F x
    rw [mem_tauEpsilonLimit_iff, mem_reflectLimit_iff]
  have h13 : IsContraction (theta A) ↔ FilterConvergence.IsClosed (reflectLimit X) A := by
    rw [← thetaLevel_zero A, isContraction_thetaLevel_iff_isClosed, h0]
  have h12 : IsContraction (theta A) ↔
      ∀ ε : unitInterval, 0 < ε → IsContraction (thetaLevel A ε) := by
    refine ⟨fun h ε _ ↦ ?_, fun h ↦ ?_⟩
    · have hcl : FilterConvergence.IsClosed (reflectLimit X) A := h13.mp h
      rw [isContraction_thetaLevel_iff_isClosed, FilterConvergence.isClosed_iff]
      intro F hAF x hx
      rw [mem_tauEpsilonLimit_iff] at hx
      exact hcl hAF ((mem_reflectLimit_iff F x).mpr (lt_of_le_of_lt bot_le hx))
    · let S : Set (X → unitInterval) :=
        {f : X → unitInterval | ∃ ε > (0 : unitInterval), f = thetaLevel A ε}
      have hEq : theta A = sInf S := by
        funext x
        rw [sInf_apply]
        apply le_antisymm
        · refine le_iInf (α := unitInterval) fun f ↦ ?_
          rcases f.2 with ⟨ε, _, hf⟩
          rw [hf]
          exact theta_le_thetaLevel A ε x
        · by_cases hx : x ∈ A
          · rw [theta_apply_mem hx]
            exact le_top
          · rw [theta_apply_notMem hx, ← not_lt]
            intro hlt
            have hpos : (0 : unitInterval) < ⨅ (f : S), f.1 x := hlt
            obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hpos)
            let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
              hr2.le.trans (unitInterval.le_one _)⟩
            have hrIpos : 0 < rI := Subtype.coe_lt_coe.mp hr1
            have hle : (⨅ f : S, f.1 x) ≤ thetaLevel A rI x :=
              iInf_le (fun f : S ↦ f.1 x) ⟨thetaLevel A rI, ⟨rI, hrIpos, rfl⟩⟩
            rw [thetaLevel_apply_notMem hx] at hle
            exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hr2
      rw [hEq]
      exact contraction_sInf_mem S fun _ ⟨ε, hε, hf⟩ ↦ hf ▸ h ε hε
  exact ⟨h12, h12.symm.trans h13, h13⟩

/-- `approachClosure ∅` is `theta ∅` (the constant zero function). -/
theorem approachClosure_empty_eq [ConvergenceApproachSpace X] :
    approachClosure (∅ : Set X) = theta (∅ : Set X) := by
  have h0 : theta (∅ : Set X) = ⊥ := theta_empty
  have hconst : IsContraction (⊥ : X → unitInterval) := isContraction_const 0
  rw [approachClosure_def, h0]
  exact lowerHull_eq_self hconst

/-- `approachClosure` is monotone under set inclusion. -/
theorem approachClosure_mono_le [ConvergenceApproachSpace X] {A B : Set X} (hAB : A ⊆ B) :
    approachClosure A ≤ approachClosure B := by
  rw [approachClosure_def, approachClosure_def]
  exact lowerHull_mono (theta_le_theta_iff.mpr hAB)

/-- `approachClosure` preserves binary unions: `approachClosure (A ∪ B) = approachClosure A ⊔
approachClosure B`. -/
theorem approachClosure_union_eq [ConvergenceApproachSpace X] (A B : Set X) :
    approachClosure (A ∪ B) = approachClosure A ⊔ approachClosure B := by
  have htheta : theta (A ∪ B) = theta A ⊔ theta B := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  rw [approachClosure_def, approachClosure_def, approachClosure_def, htheta, lowerHull_sup_eq]

/-- `approachClosure` distributes over finite indexed unions `⋃ i ∈ D, u i`. -/
theorem approachClosure_biUnion_finset [ConvergenceApproachSpace X] {ι : Type*}
    (D : Finset ι) (u : ι → Set X) (x : X) :
    approachClosure (⋃ i ∈ D, u i) x = ⨆ i ∈ D, approachClosure (u i) x := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      approachClosure_empty_eq, theta_empty, Pi.bot_apply, iSup_false, iSup_bot]
  | insert a t hat ih =>
    have hEq : (⋃ i ∈ insert a t, u i) = u a ∪ ⋃ i ∈ t, u i := by
      ext y; simp [Finset.mem_insert]
    rw [hEq, approachClosure_union_eq, Pi.sup_apply, ih]
    simp [Finset.mem_insert, iSup_or, iSup_sup_eq]

/-- Applying `approachClosure` to `{x | approachClosure A x = 1}` yields `approachClosure A`. -/
theorem approachClosure_level_one_eq [ConvergenceApproachSpace X] (A : Set X) :
    approachClosure {x : X | approachClosure A x = 1} = approachClosure A := by
  rw [approachClosure_def]
  apply le_antisymm
  · refine lowerHull_minimal (isContraction_approachClosure A) fun x ↦ ?_
    by_cases hx : approachClosure A x = 1
    · have hmem : x ∈ {y : X | approachClosure A y = 1} := hx
      rw [theta_apply_mem hmem, hx]
    · have hnot : x ∉ {y : X | approachClosure A y = 1} := hx
      rw [theta_apply_notMem hnot]; exact bot_le
  · refine approachClosure_mono_le fun x hxA ↦ top_unique ?_
    have h := theta_le_approachClosure A x
    rwa [theta_apply_mem hxA] at h

/-- `A` is `r(λ)`-closed iff `theta A = approachClosure A`. -/
theorem isClosed_reflectLimit_iff_theta_eq_approachClosure [ConvergenceApproachSpace X]
    (A : Set X) :
    FilterConvergence.IsClosed (reflectLimit X) A ↔ theta A = approachClosure A := by
  rw [← (isContraction_theta_iff_three A).2.2]
  constructor
  · intro hcont
    rw [approachClosure_def]
    exact (lowerHull_eq_self hcont).symm
  · intro heq
    rw [heq]
    exact isContraction_approachClosure A

/-- `approachClosure A` is pointwise bounded by the indicator of the `r(λ)`-closure of `A`. -/
theorem approachClosure_le_theta_closure_reflectLimit [ConvergenceApproachSpace X] (A : Set X) :
    approachClosure A ≤ theta (FilterConvergence.closure (reflectLimit X) A) := by
  have hsub := approachClosure_mono_le (FilterConvergence.subset_closure (reflectLimit X) A)
  have hcl : theta (FilterConvergence.closure (reflectLimit X) A) =
      approachClosure (FilterConvergence.closure (reflectLimit X) A) :=
    (isClosed_reflectLimit_iff_theta_eq_approachClosure _).mp
      (FilterConvergence.isClosed_closure (reflectLimit X) A)
  rwa [hcl]

end IndicatorsAndTauEpsilon

section NonIndicatorExample

/-- In an extended pseudometric approach space `ofPseudoEMetricSpace X`, `approachClosure A x`
equals `expNegEDist (Metric.infEDist x A)`. -/
theorem approachClosure_ofPseudoEMetricSpace (X : Type*) [PseudoEMetricSpace X]
    (A : Set X) (x : X) :
    @approachClosure X (ofPseudoEMetricSpace X) A x = expNegEDist (Metric.infEDist x A) := by
  let _ := ofPseudoEMetricSpace X
  have hap : IsApproachSpace X := isApproachSpace_ofPseudoEMetricSpace X
  have hcont : @IsContraction X unitInterval (ofPseudoEMetricSpace X)
      instConvergenceApproachSpaceUnitInterval (adhSet A) :=
    (isContraction_adhSet_iff_diagonal A).mpr (fun y ε ↦ hap.diagonal A y ε)
  have heq : approachClosure A = adhSet A := by
    rw [← lowerHull_adhSet_eq_approachClosure A, lowerHull_eq_self hcont]
  rw [heq, adhSet_ofPseudoEMetricSpace]

/-- On Euclidean `ℝ`, `approachClosure (Set.Icc (1 : ℝ) 2) x` equals
`expNegEDist (Metric.infEDist x (Set.Icc (1 : ℝ) 2))`. -/
theorem approachClosure_Icc_real_eq (x : ℝ) :
    @approachClosure ℝ (ofPseudoEMetricSpace ℝ) (Set.Icc (1 : ℝ) 2) x =
      expNegEDist (Metric.infEDist x (Set.Icc (1 : ℝ) 2)) :=
  approachClosure_ofPseudoEMetricSpace ℝ (Set.Icc (1 : ℝ) 2) x

/-- On Euclidean `ℝ`, `approachClosure (Set.Icc (1 : ℝ) 2) 4 = expNegEDist 2`. -/
theorem approachClosure_Icc_real_at_four :
    @approachClosure ℝ (ofPseudoEMetricSpace ℝ) (Set.Icc (1 : ℝ) 2) 4 = expNegEDist 2 := by
  rw [approachClosure_Icc_real_eq]
  congr 1
  apply le_antisymm
  · refine (Metric.infEDist_le_edist_of_mem (x := (4 : ℝ)) (y := (2 : ℝ))
      (by norm_num : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)).trans_eq ?_
    rw [edist_dist, Real.dist_eq]
    norm_num
  · rw [Metric.infEDist]
    refine le_iInf₂ fun y hy ↦ ?_
    have hy2 : y ≤ 2 := hy.2
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
    calc
      (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (4 - y) := ENNReal.ofReal_le_ofReal (by linarith)

/-- On Euclidean `ℝ`, `approachClosure (Set.Icc (1 : ℝ) 2)` is not of the form `theta B` for any
subset `B : Set ℝ`. -/
theorem approachClosure_Icc_real_not_theta :
    ¬ ∃ B : Set ℝ, @approachClosure ℝ (ofPseudoEMetricSpace ℝ) (Set.Icc (1 : ℝ) 2) = theta B := by
  rintro ⟨B, hB⟩
  have h4 := congrArg Subtype.val (congrFun hB 4)
  rw [approachClosure_Icc_real_at_four, expNegEDist_def,
    ite_eq_right (ENNReal.ofNat_ne_top : (2 : ENNReal) ≠ ⊤)] at h4
  have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
  rw [htoReal] at h4
  have hpos : (0 : ℝ) < Real.exp (-2) := Real.exp_pos (-2)
  have hlt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  by_cases hx : (4 : ℝ) ∈ B
  · rw [theta_apply_mem hx, Set.Icc.coe_one] at h4
    linarith
  · rw [theta_apply_notMem hx, Set.Icc.coe_zero] at h4
    linarith

end NonIndicatorExample

end Papers.arxiv_2506_10951
