module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Hulls of Free
   Linear Codes over a Non-Unital Ring", arXiv:2512.12335 (v2),
   https://arxiv.org/abs/2512.12335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.NonUnitalCode.Duality

/-!
# Section 2: Hulls over the Non-Unital Ring $E$ (`arXiv:2512.12335v2`)

This module formalizes Section 2 (`L111–L466`) of Anup Kushwaha and Om Prakash, *Hulls of Free
Linear Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`), developing left, right, and two-sided
hulls of left linear codes over Fine's non-unital ring $E$ of order $4$
(`InformationTheory.Coding.FineRingE`) on top of the general theory in
`PaperLib.InformationTheory.Coding.NonUnitalCode.Duality`.

## Main declarations

* `Papers.«arxiv-2512.12335».leftHull`, `rightHull`, `hull`, `hullRank`: left, right, and
  two-sided Euclidean hulls of a `FineRingECode`, together with their rank and lattice API.
* `Papers.«arxiv-2512.12335».generatingSet_union_not_closed_counterexample`,
  `generatingSet_union_eq_span_of_kappa_mul`: concrete counterexample and exact condition for the
  generating-set union-vs-sum erratum at `L173`.
* `Papers.«arxiv-2512.12335».thm1b`: residue/torsion properties of codes and their three duals
  (`\label{Thm1b}`, `L192–L204`).
* `Papers.«arxiv-2512.12335».leftDual_isFree`, `rightDual_isFree_bot_counterexample`,
  `rightDual_isFree_bot`, `rightDual_not_isFree_of_ne_bot`, `dual_isFree_iff`: freeness of left,
  right, and two-sided duals (`L210–L216`), including the `C = ⊥` counterexample and sharp repair.
* `Papers.«arxiv-2512.12335».thm2_hull_res_tor` (plus individual `residueCode_*` / `torsionCode_*`
  lemmas): residue and torsion codes of the three hulls (`\label{Thm2}`, `L222–L244`).
* `Papers.«arxiv-2512.12335».cor1_hull_sub_and_free_eq`: residue/torsion hull inclusions and
  equalities for free codes (`\label{Cor1}`, `L247–L260`).
* `Papers.«arxiv-2512.12335».thm4e_dual_involution`: double-duality identities (`\label{Thm4e}`,
  `L266–L305`).
* `Papers.«arxiv-2512.12335».hull_dual_invariance`: hull invariance under left, right, and
  two-sided duals (`L310–L381`).
* `Papers.«arxiv-2512.12335».thm3a_free_hulls`: freeness of `leftHull C` and `hull C` for free
  codes (`\label{Thm3a}`, `L391–L403`).
* `Papers.«arxiv-2512.12335».example_rightHull_not_free`: length-4 free code whose right hull is
  not free (`L409–L427`).
* `Papers.«arxiv-2512.12335».leftHull_eq_hull_of_isFree`: equality `leftHull C = hull C` for
  free codes (`L430–L441`).
* `Papers.«arxiv-2512.12335».thm1a_hull_generatorMatrix`: generator matrix `κ G` for `hull C`
  (`\label{thm1a}`, `L448–L454`).
* `Papers.«arxiv-2512.12335».thm3_hullRank_eq_hullDim`: `hullRank C = C.residueCode.hullDim`
  (`\label{thm3}`, `L459–L465`).

## Source correspondence

* `Hulls_of_free_linear_codes_over_a_non-unital_ring.tex`,
  Section 2 (`L111–L466`), under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding
open InformationTheory.Coding.FineRingECode
open scoped Matrix

section HullDefinitions

variable {ι : Type*} [Fintype ι]

/-- The left Euclidean hull `C ⊓ C.leftDual` of a left `FineRingE`-linear code `C`. -/
def leftHull (C : FineRingECode ι) : FineRingECode ι :=
  C ⊓ C.leftDual

/-- The right Euclidean hull `C ⊓ C.rightDual` of a left `FineRingE`-linear code `C`. -/
def rightHull (C : FineRingECode ι) : FineRingECode ι :=
  C ⊓ C.rightDual

/-- The two-sided Euclidean hull `C ⊓ C.dual` of a left `FineRingE`-linear code `C`. -/
def hull (C : FineRingECode ι) : FineRingECode ι :=
  C ⊓ C.dual

/-- The hull rank of a left `FineRingE`-linear code `C`, defined as `C.hull.codeRank`. -/
noncomputable def hullRank (C : FineRingECode ι) : ℕ :=
  (hull C).codeRank

/-- Definitional unfolding of `leftHull`. -/
theorem leftHull_def (C : FineRingECode ι) : leftHull C = C ⊓ C.leftDual := by
  rfl

/-- Definitional unfolding of `rightHull`. -/
theorem rightHull_def (C : FineRingECode ι) : rightHull C = C ⊓ C.rightDual := by
  rfl

/-- Definitional unfolding of `hull`. -/
theorem hull_def (C : FineRingECode ι) : hull C = C ⊓ C.dual := by
  rfl

/-- Definitional unfolding of `hullRank`. -/
theorem hullRank_def (C : FineRingECode ι) : hullRank C = (hull C).codeRank := by
  rfl

/-- Membership characterization for `leftHull C`. -/
@[simp] theorem mem_leftHull {C : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ leftHull C ↔ x ∈ C ∧ x ∈ C.leftDual := by
  rw [leftHull_def, mem_inf]

/-- Membership characterization for `rightHull C`. -/
@[simp] theorem mem_rightHull {C : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ rightHull C ↔ x ∈ C ∧ x ∈ C.rightDual := by
  rw [rightHull_def, mem_inf]

/-- Membership characterization for `hull C`. -/
@[simp] theorem mem_hull {C : FineRingECode ι} {x : ι → FineRingE} :
    x ∈ hull C ↔ x ∈ C ∧ x ∈ C.dual := by
  rw [hull_def, mem_inf]

/-- `leftHull C` is contained in `C`. -/
theorem leftHull_le_self (C : FineRingECode ι) : leftHull C ≤ C :=
  inf_le_left

/-- `leftHull C` is contained in `C.leftDual`. -/
theorem leftHull_le_leftDual (C : FineRingECode ι) : leftHull C ≤ C.leftDual :=
  inf_le_right

/-- `rightHull C` is contained in `C`. -/
theorem rightHull_le_self (C : FineRingECode ι) : rightHull C ≤ C :=
  inf_le_left

/-- `rightHull C` is contained in `C.rightDual`. -/
theorem rightHull_le_rightDual (C : FineRingECode ι) : rightHull C ≤ C.rightDual :=
  inf_le_right

/-- `hull C` is contained in `C`. -/
theorem hull_le_self (C : FineRingECode ι) : hull C ≤ C :=
  inf_le_left

/-- `hull C` is contained in `C.dual`. -/
theorem hull_le_dual (C : FineRingECode ι) : hull C ≤ C.dual :=
  inf_le_right

/-- `hull C` equals `leftHull C ⊓ rightHull C`. -/
theorem hull_eq_leftHull_inf_rightHull (C : FineRingECode ι) :
    hull C = leftHull C ⊓ rightHull C := by
  ext x
  rw [mem_carrier, mem_carrier, mem_hull, mem_dual, mem_inf, mem_leftHull, mem_rightHull]
  tauto

/-- The left hull of the zero code is `⊥`. -/
@[simp] theorem leftHull_bot : leftHull (⊥ : FineRingECode ι) = ⊥ := by
  rw [leftHull_def, bot_inf_eq]

/-- The right hull of the zero code is `⊥`. -/
@[simp] theorem rightHull_bot : rightHull (⊥ : FineRingECode ι) = ⊥ := by
  rw [rightHull_def, bot_inf_eq]

/-- The two-sided hull of the zero code is `⊥`. -/
@[simp] theorem hull_bot : hull (⊥ : FineRingECode ι) = ⊥ := by
  rw [hull_def, bot_inf_eq]

/-- The left hull of the ambient code `⊤` is `⊥`. -/
@[simp] theorem leftHull_top : leftHull (⊤ : FineRingECode ι) = ⊥ := by
  rw [leftHull_def, leftDual_top, top_inf_eq]

/-- The right hull of the ambient code `⊤` is `(⊤ : FineRingECode ι).rightDual`. -/
@[simp] theorem rightHull_top_eq :
    rightHull (⊤ : FineRingECode ι) = (⊤ : FineRingECode ι).rightDual := by
  rw [rightHull_def, top_inf_eq]

/-- The two-sided hull of the ambient code `⊤` is `⊥`. -/
@[simp] theorem hull_top : hull (⊤ : FineRingECode ι) = ⊥ := by
  rw [hull_def, dual_top, top_inf_eq]

/-- The hull rank of the zero code is `0`. -/
@[simp] theorem hullRank_bot : hullRank (⊥ : FineRingECode ι) = 0 := by
  rw [hullRank_def, hull_bot, codeRank_bot]

/-- The hull rank of the ambient code `⊤` is `0`. -/
@[simp] theorem hullRank_top : hullRank (⊤ : FineRingECode ι) = 0 := by
  rw [hullRank_def, hull_top, codeRank_bot]

end HullDefinitions

/-! ### Generating-Set Union vs. Sum Erratum (Section 2, L173) -/

section GeneratingSetErratum

/-- Concrete counterexample to the paper's union characterization `⟨X⟩_E ∪ ⟨X⟩_{F_2} = C`
(`L173`): for `X = {![κ, 0], ![0, ζ]}`, `![τ, 0] ∈ leftSpan X` and `![0, ζ] ∈ addSpan X`, yet
their sum `![τ, ζ]` lies in `span X` while lying outside
`(leftSpan X : Set _) ∪ (addSpan X : Set _)`. -/
theorem generatingSet_union_not_closed_counterexample :
    let X : Set (Fin 2 → FineRingE) :=
      {![FineRingE.kappa, 0], ![0, FineRingE.zeta]}
    ![FineRingE.tau, 0] ∈ leftSpan X ∧
      ![0, FineRingE.zeta] ∈ addSpan X ∧
      ![FineRingE.tau, FineRingE.zeta] ∉
        (leftSpan X : Set (Fin 2 → FineRingE)) ∪
          (addSpan X : Set (Fin 2 → FineRingE)) ∧
      ![FineRingE.tau, FineRingE.zeta] ∈ span X := by
  intro X
  have hτ0 : ![FineRingE.tau, 0] ∈ leftSpan X := by
    rw [leftSpan_def]
    refine Submodule.subset_span ⟨FineRingE.tau, ![FineRingE.kappa, 0], ?_, ?_⟩
    · exact Set.mem_insert _ _
    · funext i
      fin_cases i <;> simp
  have h0ζ : ![0, FineRingE.zeta] ∈ addSpan X := by
    rw [addSpan_def]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hnot_left : ![FineRingE.tau, FineRingE.zeta] ∉ leftSpan X := by
    intro hmem
    let P : (Fin 2 → FineRingE) → Prop := fun y ↦ (y 1).res = 0 ∧ (y 1).tor = 0
    have hsub : leftSpan X ≤
        { carrier := {y | P y}
          zero_mem' := by simp [P]
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, P, Pi.add_apply, FineRingE.add_res,
              FineRingE.add_tor] at ha hb ⊢
            exact ⟨by rw [ha.1, hb.1, add_zero], by rw [ha.2, hb.2, add_zero]⟩
          smul_mem' := fun c y hy ↦ by
            simp only [Set.mem_ofPred_eq, P, Pi.smul_apply, FineRingE.smul_res,
              FineRingE.smul_tor] at hy ⊢
            exact ⟨by rw [hy.1, mul_zero], by rw [hy.2, mul_zero]⟩ } := by
      rw [leftSpan_def, Submodule.span_le]
      rintro y ⟨a, x, hx, rfl⟩
      rcases hx with rfl | rfl
      · simp [P]
      · simp [P]
    have h1 := (hsub hmem).2
    simp at h1
  have hnot_add : ![FineRingE.tau, FineRingE.zeta] ∉ addSpan X := by
    intro hmem
    let P : (Fin 2 → FineRingE) → Prop := fun y ↦ (y 0).tor = 0
    have hsub : addSpan X ≤
        { carrier := {y | P y}
          zero_mem' := by simp [P]
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, P, Pi.add_apply, FineRingE.add_tor] at ha hb ⊢
            rw [ha, hb, add_zero]
          smul_mem' := fun c y hy ↦ by
            simp only [Set.mem_ofPred_eq, P, Pi.smul_apply, FineRingE.smul_tor] at hy ⊢
            rw [hy, mul_zero] } := by
      rw [addSpan_def, Submodule.span_le]
      rintro y (rfl | rfl) <;> simp [P]
    have h0 := hsub hmem
    simp [P] at h0
  have hsum : ![FineRingE.tau, 0] + ![0, FineRingE.zeta] =
      ![FineRingE.tau, FineRingE.zeta] := by
    ext i <;> fin_cases i <;> simp
  have hspan : ![FineRingE.tau, FineRingE.zeta] ∈ span X := by
    rw [← hsum]
    have h1 : ![FineRingE.tau, 0] ∈ span X :=
      (mem_toZMod2Submodule).mp (leftSpan_le_span X hτ0)
    have h2 : ![0, FineRingE.zeta] ∈ span X :=
      (mem_toZMod2Submodule).mp (addSpan_le_span X h0ζ)
    exact add_mem h1 h2
  exact ⟨hτ0, h0ζ, fun h ↦ h.elim hnot_left hnot_add, hspan⟩

/-- **Ideal structure of `E` (`L104`)**: any additive subgroup `J : AddSubgroup FineRingE` closed
under left multiplication by `FineRingE` (i.e., any left ideal of `FineRingE`) has carrier `{0}`,
`{0, zeta}`, or `Set.univ`. Thus `{0, zeta}` is the unique proper nontrivial left (and two-sided)
ideal of `FineRingE`. -/
theorem fineRingE_leftIdeal_eq (J : AddSubgroup FineRingE)
    (hmul : ∀ (a : FineRingE) {x : FineRingE}, x ∈ J → a * x ∈ J) :
    (J : Set FineRingE) = {0} ∨ (J : Set FineRingE) = {0, FineRingE.zeta} ∨
      (J : Set FineRingE) = Set.univ := by
  by_cases hres : ∃ x ∈ J, x.res = 1
  · right; right
    obtain ⟨x, hx, hxr⟩ := hres
    have hk : FineRingE.kappa ∈ J := by
      have h := hmul FineRingE.kappa hx
      rwa [FineRingE.kappa_mul, hxr, one_smul] at h
    have ht : FineRingE.tau ∈ J := by
      have h := hmul FineRingE.tau hx
      rwa [FineRingE.tau_mul, hxr, one_smul] at h
    have hz : FineRingE.zeta ∈ J := by
      have h := hmul FineRingE.zeta hx
      rwa [FineRingE.zeta_mul, hxr, one_smul] at h
    ext y
    simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
    rcases FineRingE.eq_zero_or_kappa_or_tau_or_zeta y with rfl | rfl | rfl | rfl
    · exact J.zero_mem
    · exact hk
    · exact ht
    · exact hz
  · push Not at hres
    have hsub : (J : Set FineRingE) ⊆ {0, FineRingE.zeta} := by
      intro x hx
      have hpi0 : FineRingE.pi x = 0 := by
        have hx01 : x.res = 0 ∨ x.res = 1 :=
          (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.res
        exact hx01.resolve_right (hres x hx)
      exact (FineRingE.pi_eq_zero_iff x).mp hpi0
    by_cases hz : FineRingE.zeta ∈ J
    · right; left
      refine Set.Subset.antisymm hsub ?_
      rintro y (rfl | rfl)
      · exact J.zero_mem
      · exact hz
    · left
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr J.zero_mem)
      intro x hx
      rcases hsub hx with rfl | rfl
      · rfl
      · exact absurd hx hz

/-- **Counterexample refuting the literal generating-set union condition (`L173`)**: there exists
a finite set `X ⊆ E^2` for which `(leftSpan X : Set _) ∪ (addSpan X : Set _)` is not the
underlying set of any `FineRingECode (Fin 2)`. -/
theorem generatingSet_union_literal_false :
    ¬ ∀ X : Set (Fin 2 → FineRingE), ∃ C : FineRingECode (Fin 2),
      (C : Set (Fin 2 → FineRingE)) =
        (leftSpan X : Set (Fin 2 → FineRingE)) ∪ (addSpan X : Set (Fin 2 → FineRingE)) := by
  intro hall
  obtain ⟨C, hC⟩ := hall {![FineRingE.kappa, 0], ![0, FineRingE.zeta]}
  obtain ⟨h1, h2, hnot, _⟩ := generatingSet_union_not_closed_counterexample
  have h1C : ![FineRingE.tau, 0] ∈ C := by
    change ![FineRingE.tau, 0] ∈ (C : Set (Fin 2 → FineRingE))
    rw [hC]
    exact Or.inl h1
  have h2C : ![0, FineRingE.zeta] ∈ C := by
    change ![0, FineRingE.zeta] ∈ (C : Set (Fin 2 → FineRingE))
    rw [hC]
    exact Or.inr h2
  have hsum : ![FineRingE.tau, 0] + ![0, FineRingE.zeta] =
      ![FineRingE.tau, FineRingE.zeta] := by
    ext i <;> fin_cases i <;> simp
  have hsumC : ![FineRingE.tau, FineRingE.zeta] ∈ C := by
    rw [← hsum]
    exact add_mem h1C h2C
  change ![FineRingE.tau, FineRingE.zeta] ∈ (C : Set (Fin 2 → FineRingE)) at hsumC
  rw [hC] at hsumC
  exact hnot hsumC

/-- **Direct-sum characterization of free codes (`L178–L180`)**: on a finite index type `ι`,
`C` is free iff there exist `k : ℕ` and left-`kappa`-fixed generators `g : Fin k → C` such that
`a ↦ ∑ r, (fun i ↦ a r * (g r : ι → FineRingE) i)` is a bijection `(Fin k → FineRingE) ≃ C`
commuting with addition and left `FineRingE`-multiplication (i.e., `C ≅ E ⊕ ... ⊕ E`). -/
theorem isFree_iff_exists_directSum_fineRingE {ι : Type*} [Finite ι] (C : FineRingECode ι) :
    C.IsFree ↔ ∃ (k : ℕ) (g : Fin k → C),
      (∀ r, (fun i ↦ FineRingE.kappa * (g r : ι → FineRingE) i) = (g r : ι → FineRingE)) ∧
      Function.Bijective (fun a : Fin k → FineRingE ↦
        (⟨∑ r : Fin k, fun i ↦ a r * (g r : ι → FineRingE) i,
          sum_mem fun r _ ↦ C.left_mul_mem (a r) (g r).2⟩ : C)) := by
  constructor
  · intro hC
    obtain ⟨k, b, hb, hCeq⟩ := hC.exists_kappa_basis
    have hmem : ∀ r : Fin k, FineRingE.kappaVec (b r) ∈ C := by
      intro r
      rw [hCeq]
      exact row_mem_generatedBy (FineRingE.kappaMatrix (Matrix.of b)) r
    refine ⟨k, fun r ↦ ⟨FineRingE.kappaVec (b r), hmem r⟩, ?_, ?_⟩
    · intro r
      ext i <;> simp
    · constructor
      · intro a₁ a₂ h
        have hval := congrArg Subtype.val h
        have hpi := congrArg FineRingE.piVec hval
        have hzp := congrArg FineRingE.zetaPartVec hval
        have hpi' : ∀ x : Fin k → FineRingE,
            FineRingE.piVec (∑ r : Fin k, fun i ↦ x r * FineRingE.kappaVec (b r) i) =
              ∑ r : Fin k, (x r).res • b r := by
          intro x
          ext i
          rw [FineRingE.piVec_apply, Finset.sum_apply, ← FineRingE.pi_apply, map_sum,
            Finset.sum_apply]
          simp
        have hzp' : ∀ x : Fin k → FineRingE,
            FineRingE.zetaPartVec (∑ r : Fin k, fun i ↦ x r * FineRingE.kappaVec (b r) i) =
              ∑ r : Fin k, (x r).tor • b r := by
          intro x
          ext i
          rw [FineRingE.zetaPartVec_apply, Finset.sum_apply, ← FineRingE.zetaPart_apply, map_sum,
            Finset.sum_apply]
          simp
        rw [hpi', hpi'] at hpi
        rw [hzp', hzp'] at hzp
        have hres : ∀ r, (a₁ r).res = (a₂ r).res := fun r ↦ by
          have hsub : ∑ r : Fin k, ((a₁ r).res - (a₂ r).res) • b r = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
            exact hpi
          have h0 := Fintype.linearIndependent_iff.mp hb _ hsub r
          exact sub_eq_zero.mp h0
        have htor : ∀ r, (a₁ r).tor = (a₂ r).tor := fun r ↦ by
          have hsub : ∑ r : Fin k, ((a₁ r).tor - (a₂ r).tor) • b r = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
            exact hzp
          have h0 := Fintype.linearIndependent_iff.mp hb _ hsub r
          exact sub_eq_zero.mp h0
        funext r
        exact FineRingE.ext (hres r) (htor r)
      · rintro ⟨x, hx⟩
        have hgen : (Matrix.of b).generatedBy = C.residueCode := by
          rw [← residueCode_generatedBy_kappaMatrix (Matrix.of b), ← hCeq]
        have hxres : FineRingE.piVec x ∈ (Matrix.of b).generatedBy := by
          rw [hgen]
          exact mem_residueCode.mpr ⟨x, hx, rfl⟩
        have hxzp : FineRingE.zetaPartVec x ∈ (Matrix.of b).generatedBy := by
          rw [hgen, (isFree_def C).mp hC]
          exact (mem_iff_piVec_mem_residueCode_and_zetaPartVec_mem_torsionCode.mp hx).2
        obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp hxres
        obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hxzp
        refine ⟨fun r ↦ ⟨u r, v r⟩, Subtype.ext ?_⟩
        ext i
        · have hu_i : ∑ r : Fin k, u r * b r i = FineRingE.piVec x i := by
            simpa [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
              congrFun hu i
          dsimp only
          rw [Finset.sum_apply, ← FineRingE.pi_apply, map_sum]
          simpa using hu_i
        · have hv_i : ∑ r : Fin k, v r * b r i = FineRingE.zetaPartVec x i := by
            simpa [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
              congrFun hv i
          dsimp only
          rw [Finset.sum_apply, ← FineRingE.zetaPart_apply, map_sum]
          simpa using hv_i
  · rintro ⟨k, g, _, hbij⟩
    rw [isFree_iff_torsionCode_le_residueCode]
    intro v hv
    obtain ⟨a, ha⟩ := hbij.2 ⟨FineRingE.zetaVec v, mem_torsionCode.mp hv⟩
    have hval := congrArg Subtype.val ha
    have hzp := congrArg FineRingE.zetaPartVec hval
    have hzp_sum : ∑ r : Fin k, (a r).tor • FineRingE.piVec (g r : ι → FineRingE) = v := by
      have hsum : FineRingE.zetaPartVec (∑ r : Fin k, fun i ↦ a r * (g r : ι → FineRingE) i) =
          ∑ r : Fin k, (a r).tor • FineRingE.piVec (g r : ι → FineRingE) := by
        ext i
        rw [FineRingE.zetaPartVec_apply, Finset.sum_apply, ← FineRingE.zetaPart_apply, map_sum,
          Finset.sum_apply]
        simp
      rw [← hsum, hzp, FineRingE.zetaPartVec_zetaVec]
    have hmem_res : ∀ r : Fin k, FineRingE.piVec (g r : ι → FineRingE) ∈ C.residueCode :=
      fun r ↦ mem_residueCode.mpr ⟨_, (g r).2, rfl⟩
    rw [← hzp_sum]
    exact C.residueCode.sum_mem fun r _ ↦ C.residueCode.smul_mem _ (hmem_res r)

/-- Under left `kappa`-invariance on `X` (`∀ x ∈ X, (fun i ↦ κ * x i) = x`), the generating-set
union `(leftSpan X : Set _) ∪ (addSpan X : Set _)` coincides with `(span X : Set _)`. -/
theorem generatingSet_union_eq_span_of_kappa_mul {ι : Type*} {X : Set (ι → FineRingE)}
    (hX : ∀ x ∈ X, (fun i ↦ FineRingE.kappa * x i) = x) :
    (span X : Set (ι → FineRingE)) =
      (leftSpan X : Set (ι → FineRingE)) ∪ (addSpan X : Set (ι → FineRingE)) :=
  coe_span_eq_leftSpan_union_addSpan_of_kappa_mul hX

end GeneratingSetErratum

/-! ### Dual Residue/Torsion Identities and Dual Freeness (L192–L216) -/

section Theorem1bAndDualFreeness

variable {ι : Type*} [Fintype ι]

/-- **Theorem (`\label{Thm1b}`, L192–L204)**: basic residue, torsion, and dual identities for an
$E$-linear code `C`:
1. `κ C_{Res} ⊆ C` and `ζ C_{Tor} ⊆ C`;
2. `(C^{⊥_L})_{Res} = (C_{Res})^⊥ = (C^{⊥_L})_{Tor}`;
3. `(C^{⊥_R})_{Res} = (C_{Tor})^⊥` and `(C^{⊥_R})_{Tor} = F_2^n`;
4. `(C^⊥)_{Res} = (C_{Tor})^⊥` and `(C^⊥)_{Tor} = (C_{Res})^⊥`. -/
theorem thm1b (C : FineRingECode ι) :
    ((∀ u ∈ C.residueCode, FineRingE.kappaVec u ∈ C) ∧
        (∀ v ∈ C.torsionCode, FineRingE.zetaVec v ∈ C)) ∧
      (C.leftDual.residueCode = C.residueCode.euclideanDual ∧
        C.leftDual.torsionCode = C.residueCode.euclideanDual) ∧
      (C.rightDual.residueCode = C.torsionCode.euclideanDual ∧
        C.rightDual.torsionCode = ⊤) ∧
      (C.dual.residueCode = C.torsionCode.euclideanDual ∧
        C.dual.torsionCode = C.residueCode.euclideanDual) :=
  ⟨⟨fun _ hu ↦ kappaVec_mem_of_mem_residueCode hu,
      fun _ hv ↦ zetaVec_mem_of_mem_torsionCode hv⟩,
    ⟨residueCode_leftDual C, torsionCode_leftDual C⟩,
    ⟨residueCode_rightDual C, torsionCode_rightDual C⟩,
    ⟨residueCode_dual C, torsionCode_dual C⟩⟩

/-- **Left dual freeness (`L210`)**: `C.leftDual` is always free. -/
theorem leftDual_isFree (C : FineRingECode ι) : C.leftDual.IsFree :=
  isFree_leftDual C

/-- **Counterexample to unconditional non-freeness of `C^{⊥_R}` (`L210`)**: over `Fin 2`,
`(⊥ : FineRingECode (Fin 2)).rightDual` is `⊤`, hence free. -/
theorem rightDual_isFree_bot_counterexample :
    (⊥ : FineRingECode (Fin 2)).rightDual.IsFree := by
  rw [rightDual_bot]
  exact isFree_top

/-- **Disproof of the literal `C^{⊥_R}` non-freeness statement (`L210`)**: over `Fin 2`, it is
false that every `E`-linear code has a non-free right dual. -/
theorem rightDual_never_free_literal_false :
    ¬ ∀ C : FineRingECode (Fin 2), ¬ C.rightDual.IsFree :=
  fun h ↦ h ⊥ rightDual_isFree_bot_counterexample

/-- Over any finite coordinate type `ι`, `(⊥ : FineRingECode ι).rightDual` is free. -/
theorem rightDual_isFree_bot : (⊥ : FineRingECode ι).rightDual.IsFree := by
  rw [rightDual_bot]
  exact isFree_top

/-- **Sharp repair of `L210`**: for any nonzero code `C ≠ ⊥`, `C.rightDual` is not free. -/
theorem rightDual_not_isFree_of_ne_bot {C : FineRingECode ι} (hC : C ≠ ⊥) :
    ¬ C.rightDual.IsFree :=
  not_isFree_rightDual hC

/-- **Two-sided dual freeness (`L211`)**: `C.dual` is free if and only if `C` is free. -/
theorem dual_isFree_iff (C : FineRingECode ι) : C.dual.IsFree ↔ C.IsFree :=
  isFree_dual_iff C

end Theorem1bAndDualFreeness

/-! ### Residue and Torsion Codes of the Three Hulls (`\label{Thm2}`, `\label{Cor1}`) -/

section Theorem2AndCorollary1

variable {ι : Type*} [Fintype ι]

/-- Residue code of `leftHull C`: `(LHull(C))_{Res} = C_{Res} ⊓ (C_{Res})^⊥`. -/
@[simp] theorem residueCode_leftHull (C : FineRingECode ι) :
    (leftHull C).residueCode = C.residueCode ⊓ C.residueCode.euclideanDual := by
  rw [leftHull_def, residueCode_inf, residueCode_leftDual]

/-- Torsion code of `leftHull C`: `(LHull(C))_{Tor} = (C_{Res})^⊥ ⊓ C_{Tor}`. -/
@[simp] theorem torsionCode_leftHull (C : FineRingECode ι) :
    (leftHull C).torsionCode = C.residueCode.euclideanDual ⊓ C.torsionCode := by
  rw [leftHull_def, torsionCode_inf, torsionCode_leftDual, inf_comm]

/-- Residue code of `rightHull C`: `(RHull(C))_{Res} = C_{Res} ⊓ (C_{Tor})^⊥`. -/
@[simp] theorem residueCode_rightHull (C : FineRingECode ι) :
    (rightHull C).residueCode = C.residueCode ⊓ C.torsionCode.euclideanDual := by
  rw [rightHull_def, residueCode_inf, residueCode_rightDual]

/-- Torsion code of `rightHull C`: `(RHull(C))_{Tor} = C_{Tor}`. -/
@[simp] theorem torsionCode_rightHull (C : FineRingECode ι) :
    (rightHull C).torsionCode = C.torsionCode := by
  rw [rightHull_def, torsionCode_inf, torsionCode_rightDual, inf_top_eq]

/-- Residue code of `hull C`: `(Hull(C))_{Res} = C_{Res} ⊓ (C_{Tor})^⊥`. -/
@[simp] theorem residueCode_hull (C : FineRingECode ι) :
    (hull C).residueCode = C.residueCode ⊓ C.torsionCode.euclideanDual := by
  rw [hull_def, residueCode_inf, residueCode_dual]

/-- Torsion code of `hull C`: `(Hull(C))_{Tor} = (C_{Res})^⊥ ⊓ C_{Tor}`. -/
@[simp] theorem torsionCode_hull (C : FineRingECode ι) :
    (hull C).torsionCode = C.residueCode.euclideanDual ⊓ C.torsionCode := by
  rw [hull_def, torsionCode_inf, torsionCode_dual, inf_comm]

/-- **Theorem (`\label{Thm2}`, L222–L244)**: residue and torsion codes of the left, right, and
two-sided hulls of a left `FineRingE`-linear code `C`. -/
theorem thm2_hull_res_tor (C : FineRingECode ι) :
    ((leftHull C).residueCode = C.residueCode ⊓ C.residueCode.euclideanDual ∧
        (leftHull C).torsionCode = C.residueCode.euclideanDual ⊓ C.torsionCode) ∧
      ((rightHull C).residueCode = C.residueCode ⊓ C.torsionCode.euclideanDual ∧
        (rightHull C).torsionCode = C.torsionCode) ∧
      ((hull C).residueCode = C.residueCode ⊓ C.torsionCode.euclideanDual ∧
        (hull C).torsionCode = C.residueCode.euclideanDual ⊓ C.torsionCode) :=
  ⟨⟨residueCode_leftHull C, torsionCode_leftHull C⟩,
    ⟨residueCode_rightHull C, torsionCode_rightHull C⟩,
    ⟨residueCode_hull C, torsionCode_hull C⟩⟩

/-- **Corollary (`\label{Cor1}`, L247–L260)**: for every `C`,
`(Hull(C))_{Res} ≤ Hull(C_{Res})` and `Hull(C_{Tor}) ≤ (Hull(C))_{Tor}`, with equality in both
positions whenever `C` is free. -/
theorem cor1_hull_sub_and_free_eq (C : FineRingECode ι) :
    ((hull C).residueCode ≤ C.residueCode.euclideanHull ∧
        C.torsionCode.euclideanHull ≤ (hull C).torsionCode) ∧
      (C.IsFree →
        (hull C).residueCode = C.residueCode.euclideanHull ∧
        (hull C).torsionCode = C.torsionCode.euclideanHull) := by
  refine ⟨⟨?_, ?_⟩, fun hC ↦ ⟨?_, ?_⟩⟩
  · rw [residueCode_hull, Submodule.euclideanHull_def]
    exact inf_le_inf_left _ (Submodule.euclideanDual_antitone C.residueCode_le_torsionCode)
  · rw [torsionCode_hull, Submodule.euclideanHull_def, inf_comm]
    exact inf_le_inf_right _ (Submodule.euclideanDual_antitone C.residueCode_le_torsionCode)
  · rw [residueCode_hull, (isFree_def C).mp hC, Submodule.euclideanHull_def]
  · rw [torsionCode_hull, (isFree_def C).mp hC, Submodule.euclideanHull_def, inf_comm]

end Theorem2AndCorollary1

/-! ### Double-Dual Identities and Hull Duality Invariance (`\label{Thm4e}`, L310–L381) -/

section DualInvolutionAndHullInvariance

variable {ι : Type*} [Fintype ι]

/-- **Theorem (`\label{Thm4e}`, L266–L305)**: double-duality identities for the left, right, and
two-sided Euclidean duals of a `FineRingECode`. -/
theorem thm4e_dual_involution (C : FineRingECode ι) :
    (C.IsFree → C.leftDual.leftDual = C) ∧
      (C.residueCode = ⊥ ∧ C.torsionCode = ⊤ → C.rightDual.rightDual = C) ∧
      (C.dual.dual = C) ∧
      (C.torsionCode = ⊤ → C.leftDual.rightDual = C) ∧
      (C.IsFree → C.rightDual.leftDual = C) := by
  refine ⟨fun hC ↦ ?_, fun ⟨hres, htor⟩ ↦ ?_, dual_dual C, fun htor ↦ ?_, fun hC ↦ ?_⟩
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [(isFree_def C).mp hC]
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [hres, htor]
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [htor]
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [(isFree_def C).mp hC]

/-- **Unnumbered Theorem (`L310–L381`)**: invariance of `leftHull`, `rightHull`, and `hull` under
taking left, right, and two-sided duals. -/
theorem hull_dual_invariance (C : FineRingECode ι) :
    (C.IsFree → leftHull C = leftHull C.leftDual) ∧
      (hull C = hull C.dual) ∧
      (C.residueCode ⊓ C.torsionCode.euclideanDual = ⊥ ∧ C.torsionCode = ⊤ →
        rightHull C = rightHull C.rightDual) ∧
      (C.IsFree → rightHull C = leftHull C.rightDual) ∧
      (C.residueCode.IsSelfDual ∧ C.IsFree → leftHull C = rightHull C.leftDual) := by
  refine ⟨fun hC ↦ ?_, ?_, fun ⟨_, htor⟩ ↦ ?_, fun hC ↦ ?_, fun ⟨hsd, hC⟩ ↦ ?_⟩
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [residueCode_leftHull, torsionCode_leftHull, (isFree_def C).mp hC, inf_comm]
  · rw [hull_def, hull_def, dual_dual, inf_comm]
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [residueCode_rightHull, torsionCode_rightHull, htor]
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    simp [residueCode_rightHull, torsionCode_rightHull, residueCode_leftHull,
      torsionCode_leftHull, (isFree_def C).mp hC, inf_comm]
  · rw [eq_iff_residueCode_eq_and_torsionCode_eq]
    have hsd' : C.residueCode.euclideanDual = C.residueCode := hsd.euclideanDual_eq
    simp only [residueCode_leftHull, torsionCode_leftHull, residueCode_rightHull,
      torsionCode_rightHull, residueCode_leftDual, torsionCode_leftDual,
      ← (isFree_def C).mp hC, hsd', inf_idem, and_self]

end DualInvolutionAndHullInvariance

/-! ### Free Code Hull Freeness, Counterexample, Generator Matrix, and Hull Rank -/

section FreeHullsAndRank

variable {ι ρ : Type*} [Fintype ι]

/-- **Theorem (`\label{Thm3a}`, L391–L403)**: if `C` is free, then both `leftHull C` and
`hull C` are free. -/
theorem thm3a_free_hulls {C : FineRingECode ι} (hC : C.IsFree) :
    (leftHull C).IsFree ∧ (hull C).IsFree := by
  have hres : C.residueCode = C.torsionCode := (isFree_def C).mp hC
  refine ⟨?_, ?_⟩
  · rw [isFree_def, residueCode_leftHull, torsionCode_leftHull, ← hres, inf_comm]
  · rw [isFree_def, residueCode_hull, torsionCode_hull, ← hres, inf_comm]

/-- **Example (`L409–L427`)**: the length-`4` code `C` generated by
`![![κ, 0, 0, 0], ![0, κ, 0, 0]]` is free, yet `rightHull C` is not free
(`(RHull(C))_{Res} = ⊥ ≠ (RHull(C))_{Tor}`). -/
theorem example_rightHull_not_free :
    let G : Matrix (Fin 2) (Fin 4) FineRingE :=
      Matrix.of
        ![![FineRingE.kappa, 0, 0, 0],
          ![0, FineRingE.kappa, 0, 0]]
    let C : FineRingECode (Fin 4) := generatedBy G
    C.IsFree ∧ ¬ (rightHull C).IsFree := by
  let Gbin : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
    Matrix.of
      ![![1, 0, 0, 0],
        ![0, 1, 0, 0]]
  have hG : (Matrix.of ![![FineRingE.kappa, 0, 0, 0],
      ![0, FineRingE.kappa, 0, 0]] : Matrix (Fin 2) (Fin 4) FineRingE) =
      FineRingE.kappaMatrix Gbin := by
    ext r c <;> fin_cases r <;> fin_cases c <;> decide
  intro G C
  have hCeq : C = generatedBy (FineRingE.kappaMatrix Gbin) := by
    change generatedBy (Matrix.of ![![FineRingE.kappa, 0, 0, 0],
      ![0, FineRingE.kappa, 0, 0]] : Matrix (Fin 2) (Fin 4) FineRingE) =
      generatedBy (FineRingE.kappaMatrix Gbin)
    rw [hG]
  have hfree : C.IsFree := by
    rw [hCeq]
    exact isFree_generatedBy_kappaMatrix Gbin
  have hne : (rightHull C).IsFree → False := by
    intro hr
    have heq : (rightHull C).residueCode = (rightHull C).torsionCode :=
      (isFree_def _).mp hr
    rw [residueCode_rightHull, torsionCode_rightHull, hCeq,
      residueCode_generatedBy_kappaMatrix, torsionCode_generatedBy_kappaMatrix] at heq
    have hmem : Gbin 0 ∈ Gbin.generatedBy := Matrix.row_mem_generatedBy Gbin 0
    rw [← heq] at hmem
    have hdual : Gbin 0 ∈ Gbin.generatedBy.euclideanDual := hmem.2
    have hself :=
      (Submodule.mem_euclideanDual.mp hdual) (Gbin 0) (Matrix.row_mem_generatedBy Gbin 0)
    have hdot : Gbin 0 ⬝ᵥ Gbin 0 = (1 : ZMod 2) := by decide
    rw [hdot] at hself
    exact one_ne_zero hself
  exact ⟨hfree, hne⟩

/-- **Unnumbered Theorem (`L430–L441`)**: if `C` is free, then `leftHull C = hull C`. -/
theorem leftHull_eq_hull_of_isFree {C : FineRingECode ι} (hC : C.IsFree) :
    leftHull C = hull C := by
  have hres : C.residueCode = C.torsionCode := (isFree_def C).mp hC
  rw [eq_iff_residueCode_eq_and_torsionCode_eq]
  simp [residueCode_leftHull, torsionCode_leftHull, residueCode_hull, torsionCode_hull, hres]

/-- **Theorem (`\label{thm1a}`, L448–L454)**: if `C` is free and `G` is a generator matrix of
`C.residueCode.euclideanHull`, then `FineRingE.kappaMatrix G` is a generator matrix of
`hull C`. -/
theorem thm1a_hull_generatorMatrix [Fintype ρ] {C : FineRingECode ι} (hC : C.IsFree)
    {G : Matrix ρ ι (ZMod 2)}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C.residueCode.euclideanHull G) :
    (hull C).IsGeneratorMatrix (FineRingE.kappaMatrix G) := by
  have hhull_free : (hull C).IsFree := (thm3a_free_hulls hC).2
  have hhull_res : (hull C).residueCode = C.residueCode.euclideanHull :=
    (cor1_hull_sub_and_free_eq C).2 hC |>.1
  apply hhull_free.isGeneratorMatrix_kappaMatrix
  rwa [hhull_res]

/-- **Theorem (`\label{thm3}`, L459–L465)**: if `C` is free, then
`hullRank C = C.residueCode.hullDim`. -/
theorem thm3_hullRank_eq_hullDim {C : FineRingECode ι} (hC : C.IsFree) :
    hullRank C = C.residueCode.hullDim := by
  rw [hullRank_def, codeRank_def, Submodule.hullDim_def,
    (cor1_hull_sub_and_free_eq C).2 hC |>.1]

end FreeHullsAndRank

end Papers.arxiv_2512_12335
