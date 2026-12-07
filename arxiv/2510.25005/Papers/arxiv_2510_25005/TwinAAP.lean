module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Saha, Dhruv Vansraj Rathore,
   Utpal Garain, "Cyclic Counterfactuals under Shift-Scale Interventions", arXiv:2510.25005
   (v2), https://arxiv.org/abs/2510.25005v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.CyclicSCM
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Equivalence of Twin SCM and Pearl's Abduction-Action-Prediction Procedure

This module formalizes Appendix A (`\label{AAP_TwinSCM}`, Theorem 3 `thm:twin_vs_pearl` and the
associated `X ~ M` solution remark) of Saha, Rathore, and Garain, "Cyclic Counterfactuals under
Shift-Scale Interventions" (`arXiv:2510.25005v2`, `neurips_2025.tex:1955-2048`).

## Main declarations

- `Papers.arxiv_2510_25005.solutionMap`,
  `Papers.arxiv_2510_25005.solves_iff_ae_eq_solutionMap`,
  `Papers.arxiv_2510_25005.map_eq_of_solves`: global measurable solution map of a simple
  cyclic SCM and characterization of `M.Solves P X` ($\mathbf{X} \sim \mathcal{M}$).
- `Papers.arxiv_2510_25005.twinDoPrimed`, `Papers.arxiv_2510_25005.twinDoFirst`,
  `Papers.arxiv_2510_25005.isSolution_twinDoPrimed_iff`,
  `Papers.arxiv_2510_25005.isSolution_twinDoFirst_iff`: intervened twin-network models applying
  `do(X_A := \xi_A)` to the primed copy (theorem statement convention) or the first copy (proof
  convention), together with exact factual/counterfactual marginal solution characterizations.
- `Papers.arxiv_2510_25005.abduction_ae_eq_obs`: abduction posterior support on
  `{e | g e = x_obs}` for `P.map X`-almost every observed outcome `x_obs`.
- `Papers.arxiv_2510_25005.twin_vs_pearl_condDistrib`,
  `Papers.arxiv_2510_25005.twin_vs_pearl_condDistrib_eq`,
  `Papers.arxiv_2510_25005.twin_vs_pearl_condDistrib_first`,
  `Papers.arxiv_2510_25005.twin_vs_pearl_of_isProductExogenous`: equivalence between twin-SCM
  counterfactual conditional distributions and Pearl's abduction-action-prediction (AAP) procedure
  for simple cyclic SCMs, together with exogenous coordinate independence under product noise.
- `Papers.arxiv_2510_25005.exists_twin_vs_pearl_witness`: joint non-vacuity witness lifting
  the concrete two-variable simple cyclic SCM `exists_cyclicSCM_isSimple_witness` under
  surgical intervention `do(X_0 := 1)`.
-/

public section

namespace Papers.arxiv_2510_25005

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Global Solution Map and the `X ~ M` Shorthand -/

section SolutionMap

variable {ι J : Type*} {Val : ι → Type*} {Ex : J → Type*}
  [Fintype ι] [Fintype J]
  [∀ i, MeasurableSpace (Val i)] [∀ j, MeasurableSpace (Ex j)]

/-- Canonical global measurable solution map $g : \mathcal{E} \to \mathcal{X}$ of a simple
cyclic SCM `M`. -/
noncomputable def solutionMap (M : CyclicSCM ι J Val Ex) (hM : M.IsSimple) :
    (∀ j, Ex j) → (∀ i, Val i) :=
  Classical.choose
    (CyclicSCM.exists_solutionMap_of_isUniquelySolvable_univ
      ((CyclicSCM.isSimple_iff M).mp hM univ))

/-- The canonical global solution map `solutionMap M hM` is measurable. -/
@[fun_prop]
theorem measurable_solutionMap (M : CyclicSCM ι J Val Ex) (hM : M.IsSimple) :
    Measurable (solutionMap M hM) :=
  (Classical.choose_spec
    (CyclicSCM.exists_solutionMap_of_isUniquelySolvable_univ
      ((CyclicSCM.isSimple_iff M).mp hM univ))).1

/-- Almost everywhere fixed-point characterization of `solutionMap M hM`. -/
theorem solutionMap_ae_iff (M : CyclicSCM ι J Val Ex) (hM : M.IsSimple) :
    ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = solutionMap M hM e ↔ x = M.mech x e :=
  (Classical.choose_spec
    (CyclicSCM.exists_solutionMap_of_isUniquelySolvable_univ
      ((CyclicSCM.isSimple_iff M).mp hM univ))).2

/-- Any two global solution maps of `M` agree `M.exMeasure`-almost everywhere. -/
theorem solutionMap_ae_unique {M : CyclicSCM ι J Val Ex}
    {g₁ g₂ : (∀ j, Ex j) → (∀ i, Val i)}
    (hg₁ : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g₁ e ↔ x = M.mech x e)
    (hg₂ : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g₂ e ↔ x = M.mech x e) :
    g₁ =ᵐ[M.exMeasure] g₂ := by
  filter_upwards [hg₁, hg₂] with e h₁ h₂
  exact (h₂ (g₁ e)).mpr ((h₁ (g₁ e)).mp rfl)

/-- Characterization of `M.Solves P X` ($\mathbf{X} \sim \mathcal{M}$) for any global
solution map `g`. -/
theorem solves_iff_ae_eq_of_solutionMap {M : CyclicSCM ι J Val Ex}
    {g : (∀ j, Ex j) → (∀ i, Val i)}
    (hg : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g e ↔ x = M.mech x e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ∀ i, Val i} :
    M.Solves P X ↔
      Measurable X ∧ ∃ E : Ω → ∀ j, Ex j, HasLaw E M.exMeasure P ∧ X =ᵐ[P] g ∘ E := by
  rw [CyclicSCM.solves_iff]
  constructor
  · rintro ⟨E, hsol⟩
    have hsol' := (CyclicSCM.isSolution_iff M P X E).mp hsol
    exact ⟨hsol'.1, E, hsol'.2.1, CyclicSCM.solution_ae_eq_solutionMap hg hsol⟩
  · rintro ⟨hX, E, hE, hX_ae⟩
    refine ⟨E, (CyclicSCM.isSolution_iff M P X E).mpr ⟨hX, hE, ?_⟩⟩
    have hE_ae : ∀ᵐ ω ∂P, ∀ x : ∀ i, Val i, x = g (E ω) ↔ x = M.mech x (E ω) :=
      ae_of_ae_map hE.aemeasurable (by rw [hE.map_eq]; exact hg)
    filter_upwards [hX_ae, hE_ae] with ω hω hchar
    exact (hchar (X ω)).mp hω

/-- Characterization of `M.Solves P X` ($\mathbf{X} \sim \mathcal{M}$) for a simple SCM `M`
via `solutionMap M hM`. -/
theorem solves_iff_ae_eq_solutionMap {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ∀ i, Val i} :
    M.Solves P X ↔
      Measurable X ∧ ∃ E : Ω → ∀ j, Ex j,
        HasLaw E M.exMeasure P ∧ X =ᵐ[P] solutionMap M hM ∘ E :=
  solves_iff_ae_eq_of_solutionMap (solutionMap_ae_iff M hM)

/-- Pushforward law of any solution `M.Solves P X` under a measurable global solution map `g`. -/
theorem map_eq_of_solves_of_solutionMap {M : CyclicSCM ι J Val Ex}
    {g : (∀ j, Ex j) → (∀ i, Val i)} (hg_meas : Measurable g)
    (hg : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g e ↔ x = M.mech x e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ∀ i, Val i}
    (hsol : M.Solves P X) :
    P.map X = M.exMeasure.map g := by
  obtain ⟨E, hE⟩ := (CyclicSCM.solves_iff M P X).mp hsol
  have hE' := (CyclicSCM.isSolution_iff M P X E).mp hE
  have h_ae : X =ᵐ[P] g ∘ E := CyclicSCM.solution_ae_eq_solutionMap hg hE
  rw [Measure.map_congr h_ae,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hE'.2.1.aemeasurable,
    hE'.2.1.map_eq]

/-- Pushforward law of `M.Solves P X` for a simple SCM equals
`M.exMeasure.map (solutionMap M hM)`. -/
theorem map_eq_of_solves {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ∀ i, Val i}
    (hsol : M.Solves P X) :
    P.map X = M.exMeasure.map (solutionMap M hM) :=
  map_eq_of_solves_of_solutionMap (measurable_solutionMap M hM) (solutionMap_ae_iff M hM) hsol

end SolutionMap

/-! ### 2. Intervened Twin SCMs and Marginal Solutions -/

section TwinDo

variable {ι J : Type*} {Val : ι → Type*} {Ex : J → Type*}
  [Fintype ι] [Fintype J]
  [∀ i, MeasurableSpace (Val i)] [∀ j, MeasurableSpace (Ex j)]

/-- Twin SCM with a surgical `do`-intervention applied to the primed (`Sum.inr`) coordinates,
corresponding to the statement of Theorem 3 (`neurips_2025.tex:1970`). -/
noncomputable def twinDoPrimed (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    CyclicSCM (ι ⊕ ι) J (CyclicSCM.twinVal Val) Ex :=
  M.twin.doIntervene (Sum.inr '' A) ((CyclicSCM.twinSplit Val).symm (ξ, ξ))

/-- Definitional equation for `twinDoPrimed`. -/
theorem twinDoPrimed_def (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    twinDoPrimed M A ξ =
      M.twin.doIntervene (Sum.inr '' A) ((CyclicSCM.twinSplit Val).symm (ξ, ξ)) := by rfl

/-- Exogenous measure of `twinDoPrimed M A ξ` equals `M.exMeasure`. -/
@[simp]
theorem twinDoPrimed_exMeasure (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    (twinDoPrimed M A ξ).exMeasure = M.exMeasure := by
  rw [twinDoPrimed_def, CyclicSCM.doIntervene_exMeasure, CyclicSCM.twin_exMeasure]

/-- Unprimed (`Sum.inl`) mechanism of `twinDoPrimed M A ξ` agrees with `M.mech`. -/
@[simp]
theorem twinDoPrimed_mech_inl (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    (u : ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k) (e : ∀ j, Ex j) (i : ι) :
    (twinDoPrimed M A ξ).mech u e (.inl i) = M.mech (CyclicSCM.twinSplit Val u).1 e i := by
  classical
  rw [twinDoPrimed_def, CyclicSCM.doIntervene_mech_apply]
  have hnot : (Sum.inl i : ι ⊕ ι) ∉ Sum.inr '' A := by rintro ⟨_, _, h⟩; cases h
  simp [hnot, CyclicSCM.twinSplit_apply]; rfl

/-- Primed (`Sum.inr`) mechanism of `twinDoPrimed M A ξ` agrees with `(M.doIntervene A ξ).mech`.
-/
@[simp]
theorem twinDoPrimed_mech_inr (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    (u : ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k) (e : ∀ j, Ex j) (i : ι) :
    (twinDoPrimed M A ξ).mech u e (.inr i) =
      (M.doIntervene A ξ).mech (CyclicSCM.twinSplit Val u).2 e i := by
  classical
  rw [twinDoPrimed_def, CyclicSCM.doIntervene_mech_apply, CyclicSCM.doIntervene_mech_apply]
  have hin : (Sum.inr i : ι ⊕ ι) ∈ Sum.inr '' A ↔ i ∈ A := by simp [Set.mem_image]
  by_cases hi : i ∈ A <;> (simp [hin, hi, CyclicSCM.twinSplit_apply]; rfl)

/-- Simplicity of `twinDoPrimed M A ξ` whenever `M` is simple. -/
theorem isSimple_twinDoPrimed {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple)
    (A : Set ι) (ξ : ∀ i, Val i) : (twinDoPrimed M A ξ).IsSimple :=
  CyclicSCM.isSimple_doIntervene _ (M.isSimple_twin hM) _ _

/-- Twin SCM with a surgical `do`-intervention applied to the first (`Sum.inl`) coordinates,
corresponding to the proof convention (`neurips_2025.tex:1992`). -/
noncomputable def twinDoFirst (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    CyclicSCM (ι ⊕ ι) J (CyclicSCM.twinVal Val) Ex :=
  M.twin.doIntervene (Sum.inl '' A) ((CyclicSCM.twinSplit Val).symm (ξ, ξ))

/-- Definitional equation for `twinDoFirst`. -/
theorem twinDoFirst_def (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    twinDoFirst M A ξ =
      M.twin.doIntervene (Sum.inl '' A) ((CyclicSCM.twinSplit Val).symm (ξ, ξ)) := by rfl

/-- Exogenous measure of `twinDoFirst M A ξ` equals `M.exMeasure`. -/
@[simp]
theorem twinDoFirst_exMeasure (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i) :
    (twinDoFirst M A ξ).exMeasure = M.exMeasure := by
  rw [twinDoFirst_def, CyclicSCM.doIntervene_exMeasure, CyclicSCM.twin_exMeasure]

/-- First (`Sum.inl`) mechanism of `twinDoFirst M A ξ` agrees with `(M.doIntervene A ξ).mech`. -/
@[simp]
theorem twinDoFirst_mech_inl (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    (u : ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k) (e : ∀ j, Ex j) (i : ι) :
    (twinDoFirst M A ξ).mech u e (.inl i) =
      (M.doIntervene A ξ).mech (CyclicSCM.twinSplit Val u).1 e i := by
  classical
  rw [twinDoFirst_def, CyclicSCM.doIntervene_mech_apply, CyclicSCM.doIntervene_mech_apply]
  have hin : (Sum.inl i : ι ⊕ ι) ∈ Sum.inl '' A ↔ i ∈ A := by simp [Set.mem_image]
  by_cases hi : i ∈ A <;> (simp [hin, hi, CyclicSCM.twinSplit_apply]; rfl)

/-- Second (`Sum.inr`) mechanism of `twinDoFirst M A ξ` agrees with `M.mech`. -/
@[simp]
theorem twinDoFirst_mech_inr (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    (u : ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k) (e : ∀ j, Ex j) (i : ι) :
    (twinDoFirst M A ξ).mech u e (.inr i) = M.mech (CyclicSCM.twinSplit Val u).2 e i := by
  classical
  rw [twinDoFirst_def, CyclicSCM.doIntervene_mech_apply]
  have hnot : (Sum.inr i : ι ⊕ ι) ∉ Sum.inl '' A := by rintro ⟨_, _, h⟩; cases h
  simp [hnot, CyclicSCM.twinSplit_apply]; rfl

/-- Simplicity of `twinDoFirst M A ξ` whenever `M` is simple. -/
theorem isSimple_twinDoFirst {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple)
    (A : Set ι) (ξ : ∀ i, Val i) : (twinDoFirst M A ξ).IsSimple :=
  CyclicSCM.isSimple_doIntervene _ (M.isSimple_twin hM) _ _

private lemma isSolution_twin_iff_aux (M₁ M₂ : CyclicSCM ι J Val Ex)
    (M_twin : CyclicSCM (ι ⊕ ι) J (CyclicSCM.twinVal Val) Ex)
    (hex : M_twin.exMeasure = M₁.exMeasure) (hex2 : M₂.exMeasure = M₁.exMeasure)
    (hm1 : ∀ u e i, M_twin.mech u e (.inl i) = M₁.mech (CyclicSCM.twinSplit Val u).1 e i)
    (hm2 : ∀ u e i, M_twin.mech u e (.inr i) = M₂.mech (CyclicSCM.twinSplit Val u).2 e i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j} :
    M_twin.IsSolution P X_twin E ↔
      M₁.IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) E ∧
        M₂.IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) E := by
  let X₁ : Ω → ∀ i, Val i := fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1
  let X₂ : Ω → ∀ i, Val i := fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2
  have hmeas_iff : Measurable X_twin ↔ Measurable X₁ ∧ Measurable X₂ := by
    refine ⟨fun h ↦ ⟨measurable_fst.comp ((CyclicSCM.twinSplit Val).measurable.comp h),
        measurable_snd.comp ((CyclicSCM.twinSplit Val).measurable.comp h)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hcomp : Measurable (fun ω ↦ (CyclicSCM.twinSplit Val).symm (X₁ ω, X₂ ω)) :=
      (CyclicSCM.twinSplit Val).symm.measurable.comp (h1.prodMk h2)
    have heq : (fun ω ↦ (CyclicSCM.twinSplit Val).symm (X₁ ω, X₂ ω)) = X_twin := by
      ext ω k; exact congr_fun ((CyclicSCM.twinSplit Val).left_inv (X_twin ω)) k
    rwa [← heq]
  have hfp_iff : (X_twin =ᵐ[P] fun ω ↦ M_twin.mech (X_twin ω) (E ω)) ↔
      (X₁ =ᵐ[P] fun ω ↦ M₁.mech (X₁ ω) (E ω)) ∧
        (X₂ =ᵐ[P] fun ω ↦ M₂.mech (X₂ ω) (E ω)) := by
    refine ⟨fun h ↦ ⟨h.mono fun ω hω ↦ funext fun i ↦ ?_,
        h.mono fun ω hω ↦ funext fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hi := congr_fun hω (.inl i); dsimp only at hi; rw [hm1] at hi
      simp only [X₁, CyclicSCM.twinSplit_apply]; rw [CyclicSCM.twinSplit_apply] at hi; exact hi
    · have hi := congr_fun hω (.inr i); dsimp only at hi; rw [hm2] at hi
      simp only [X₂, CyclicSCM.twinSplit_apply]; rw [CyclicSCM.twinSplit_apply] at hi; exact hi
    · filter_upwards [h1, h2] with ω hω1 hω2
      funext k; rcases k with i | i
      · have hi := congr_fun hω1 i; dsimp only [X₁] at hi
        rw [hm1, CyclicSCM.twinSplit_apply]; rw [CyclicSCM.twinSplit_apply] at hi; exact hi
      · have hi := congr_fun hω2 i; dsimp only [X₂] at hi
        rw [hm2, CyclicSCM.twinSplit_apply]; rw [CyclicSCM.twinSplit_apply] at hi; exact hi
  rw [CyclicSCM.isSolution_iff, CyclicSCM.isSolution_iff, CyclicSCM.isSolution_iff,
    hex, hex2, hmeas_iff, hfp_iff]
  change (Measurable X₁ ∧ Measurable X₂) ∧ HasLaw E M₁.exMeasure P ∧
      (X₁ =ᵐ[P] fun ω ↦ M₁.mech (X₁ ω) (E ω)) ∧
      (X₂ =ᵐ[P] fun ω ↦ M₂.mech (X₂ ω) (E ω)) ↔
    (Measurable X₁ ∧ HasLaw E M₁.exMeasure P ∧ X₁ =ᵐ[P] fun ω ↦ M₁.mech (X₁ ω) (E ω)) ∧
    (Measurable X₂ ∧ HasLaw E M₁.exMeasure P ∧ X₂ =ᵐ[P] fun ω ↦ M₂.mech (X₂ ω) (E ω))
  tauto

/-- A pair `(X_twin, E)` solves `twinDoPrimed M A ξ` iff its unprimed marginal solves `M` and its
primed marginal solves `M.doIntervene A ξ`. -/
theorem isSolution_twinDoPrimed_iff (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j} :
    (twinDoPrimed M A ξ).IsSolution P X_twin E ↔
      M.IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) E ∧
        (M.doIntervene A ξ).IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) E :=
  isSolution_twin_iff_aux M (M.doIntervene A ξ) (twinDoPrimed M A ξ)
    (twinDoPrimed_exMeasure M A ξ) (CyclicSCM.doIntervene_exMeasure M A ξ)
    (twinDoPrimed_mech_inl M A ξ) (twinDoPrimed_mech_inr M A ξ)

/-- A pair `(X_twin, E)` solves `twinDoFirst M A ξ` iff its first marginal solves
`M.doIntervene A ξ` and its second marginal solves `M`. -/
theorem isSolution_twinDoFirst_iff (M : CyclicSCM ι J Val Ex) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j} :
    (twinDoFirst M A ξ).IsSolution P X_twin E ↔
      (M.doIntervene A ξ).IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) E ∧
        M.IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) E :=
  isSolution_twin_iff_aux (M.doIntervene A ξ) M (twinDoFirst M A ξ)
    (by simp) (by simp) (twinDoFirst_mech_inl M A ξ) (twinDoFirst_mech_inr M A ξ)

end TwinDo

/-! ### 3. Abduction Posterior Support and Theorem 3 (`thm:twin_vs_pearl`) -/

section AbductionAndTwinVsPearl

variable {ι J : Type*} {Val : ι → Type*} {Ex : J → Type*}
  [Fintype ι] [Fintype J]
  [∀ i, MeasurableSpace (Val i)] [∀ j, MeasurableSpace (Ex j)]
  [∀ i, StandardBorelSpace (Val i)] [∀ j, StandardBorelSpace (Ex j)]

/-- **Abduction posterior support** with respect to a measurable global solution map `g`:
for `P.map X`-almost every observed `x_obs`, `condDistrib E X P x_obs` is supported on
`{e | g e = x_obs}`. -/
theorem abduction_ae_eq_obs_of_solutionMap [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex}
    {g : (∀ j, Ex j) → (∀ i, Val i)} (hg_meas : Measurable g)
    (hg : ∀ᵐ e ∂M.exMeasure, ∀ x : ∀ i, Val i, x = g e ↔ x = M.mech x e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ∀ i, Val i} {E : Ω → ∀ j, Ex j}
    (hsol : M.IsSolution P X E) :
    ∀ᵐ x_obs ∂(P.map X), ∀ᵐ e ∂(condDistrib E X P x_obs), g e = x_obs := by
  have hsol' := (CyclicSCM.isSolution_iff M P X E).mp hsol
  have hX_ae : AEMeasurable X P := hsol'.1.aemeasurable
  have hE_ae : AEMeasurable E P := hsol'.2.1.aemeasurable
  have hS_meas : MeasurableSet {p : (∀ i, Val i) × (∀ j, Ex j) | g p.2 = p.1} :=
    measurableSet_eq_fun (hg_meas.comp measurable_snd) measurable_fst
  have h_ae : ∀ᵐ ω ∂P, g (E ω) = X ω :=
    (CyclicSCM.solution_ae_eq_solutionMap hg hsol).mono fun _ hω ↦ hω.symm
  have h_map : ∀ᵐ p ∂(P.map fun ω ↦ (X ω, E ω)), g p.2 = p.1 :=
    (ae_map_iff (hX_ae.prodMk hE_ae) hS_meas).mpr h_ae
  rw [← compProd_map_condDistrib hX_ae hE_ae] at h_map
  exact Measure.ae_ae_of_ae_compProd h_map

/-- **Abduction posterior support** for a simple cyclic SCM `M` with canonical global solution
map `solutionMap M hM`. -/
theorem abduction_ae_eq_obs [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ∀ i, Val i} {E : Ω → ∀ j, Ex j}
    (hsol : M.IsSolution P X E) :
    ∀ᵐ x_obs ∂(P.map X), ∀ᵐ e ∂(condDistrib E X P x_obs), solutionMap M hM e = x_obs :=
  abduction_ae_eq_obs_of_solutionMap (measurable_solutionMap M hM) (solutionMap_ae_iff M hM) hsol

/-- **Theorem 3 (`thm:twin_vs_pearl`, `twinDoPrimed` variant, parametric form)**: given any
measurable global solution map `g_do` for `M.doIntervene A ξ`, `condDistrib X' X P` equals
`(condDistrib E X P).map g_do` `P.map X`-almost everywhere. -/
theorem twin_vs_pearl_condDistrib_of_solutionMap
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} {A : Set ι} {ξ : ∀ i, Val i}
    {g_do : (∀ j, Ex j) → (∀ i, Val i)} (hg_do_meas : Measurable g_do)
    (hg_do : ∀ᵐ e ∂(M.doIntervene A ξ).exMeasure, ∀ x : ∀ i, Val i,
      x = g_do e ↔ x = (M.doIntervene A ξ).mech x e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoPrimed M A ξ).IsSolution P X_twin E) :
    condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)
        (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)]
      (condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P).map g_do := by
  obtain ⟨hX_sol, hX'_sol⟩ := (isSolution_twinDoPrimed_iff M A ξ).mp hsol
  have hX_sol' := (CyclicSCM.isSolution_iff M P _ E).mp hX_sol
  have hX'_ae : (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) =ᵐ[P] g_do ∘ E :=
    CyclicSCM.solution_ae_eq_solutionMap hg_do hX'_sol
  rw [condDistrib_congr_left hX'_ae]
  exact condDistrib_comp hX_sol'.1.aemeasurable hX_sol'.2.1.aemeasurable hg_do_meas

/-- **Theorem 3 (`thm:twin_vs_pearl`, `twinDoPrimed` variant)**: for a simple cyclic SCM `M`
and solution `(X_twin, E)` of `twinDoPrimed M A ξ`, `condDistrib X' X P` equals
`(condDistrib E X P).map g_do` `P.map X`-almost everywhere. -/
theorem twin_vs_pearl_condDistrib
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoPrimed M A ξ).IsSolution P X_twin E) :
    condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)
        (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)]
      (condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P).map
        (solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)) :=
  twin_vs_pearl_condDistrib_of_solutionMap
    (measurable_solutionMap _ (M.isSimple_doIntervene hM A ξ))
    (solutionMap_ae_iff _ (M.isSimple_doIntervene hM A ξ)) hsol

private lemma condDistrib_comp_eq_of_matching_posterior
    {α γ : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X X' : Ω → α} {E : Ω → γ}
    {g_do : γ → α} (hg_do_meas : Measurable g_do)
    (h_twin : condDistrib X' X P =ᵐ[P.map X] (condDistrib E X P).map g_do)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsFiniteMeasure P']
    {X_obs : Ω' → α} {E_post : Ω' → γ} {X_cf : Ω' → α}
    (hX_obs : AEMeasurable X_obs P') (hE_post : AEMeasurable E_post P')
    (hX_cf : X_cf =ᵐ[P'] g_do ∘ E_post) (hmap : P'.map X_obs = P.map X)
    (hpost : condDistrib E_post X_obs P' =ᵐ[P.map X] condDistrib E X P) :
    condDistrib X' X P =ᵐ[P.map X] condDistrib X_cf X_obs P' := by
  have h_cf1 : condDistrib X_cf X_obs P' = condDistrib (g_do ∘ E_post) X_obs P' :=
    condDistrib_congr_left hX_cf
  have h_cf2 : condDistrib (g_do ∘ E_post) X_obs P' =ᵐ[P.map X]
      (condDistrib E_post X_obs P').map g_do := by
    rw [← hmap]
    exact condDistrib_comp hX_obs hE_post hg_do_meas
  filter_upwards [h_twin, h_cf2, hpost] with x_obs h1 h2 h3
  rw [h1, h_cf1, h2, Kernel.map_apply _ hg_do_meas, Kernel.map_apply _ hg_do_meas, h3]

/-- **Theorem 3 (`thm:twin_vs_pearl`, Pearl AAP comparison)**: for any finite-measure space
`(Ω', P')` carrying Pearl AAP variables `(X_obs, E_post, X_cf)` with `X_cf =ᵐ[P'] g_do ∘ E_post`,
`P'.map X_obs = P.map X`, and `condDistrib E_post X_obs P' =ᵐ[P.map X] condDistrib E X P`, we have
`condDistrib X' X P =ᵐ[P.map X] condDistrib X_cf X_obs P'`. -/
theorem twin_vs_pearl_condDistrib_eq
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoPrimed M A ξ).IsSolution P X_twin E)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsFiniteMeasure P']
    {X_obs : Ω' → ∀ i, Val i} {E_post : Ω' → ∀ j, Ex j} {X_cf : Ω' → ∀ i, Val i}
    (hX_obs : AEMeasurable X_obs P') (hE_post : AEMeasurable E_post P')
    (hX_cf : X_cf =ᵐ[P'] solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ) ∘ E_post)
    (hmap : P'.map X_obs = P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1))
    (hpost : condDistrib E_post X_obs P' =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)]
      condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P) :
    condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)
        (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)]
      condDistrib X_cf X_obs P' :=
  condDistrib_comp_eq_of_matching_posterior
    (measurable_solutionMap _ (M.isSimple_doIntervene hM A ξ))
    (twin_vs_pearl_condDistrib hM A ξ hsol) hX_obs hE_post hX_cf hmap hpost

/-- Canonical joint AAP probability space realization: sampling `(X_obs, E_post)` from
`(P.map X) ⊗ₘ condDistrib E X P` and setting `X_cf := g_do ∘ E_post` matches the intervened twin
SCM conditional law. -/
theorem twin_vs_pearl_condDistrib_aap_joint
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoPrimed M A ξ).IsSolution P X_twin E) :
    let X : Ω → ∀ i, Val i := fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1
    let P_aap : Measure ((∀ i, Val i) × (∀ j, Ex j)) := (P.map X) ⊗ₘ condDistrib E X P
    let g_do := solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)
    condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) X P =ᵐ[P.map X]
      condDistrib (g_do ∘ Prod.snd) Prod.fst P_aap := by
  intro X P_aap g_do
  have hmap : P_aap.map Prod.fst = P.map X := by
    change P_aap.fst = P.map X
    exact Measure.fst_compProd (P.map X) (condDistrib E X P)
  have hpost_aap : condDistrib Prod.snd Prod.fst P_aap =ᵐ[P_aap.map Prod.fst]
      condDistrib E X P := by
    refine condDistrib_ae_eq_of_measure_eq_compProd
      measurable_fst.aemeasurable measurable_snd.aemeasurable ?_
    change P_aap.map id = P_aap.fst ⊗ₘ condDistrib E X P
    rw [Measure.map_id, Measure.fst_compProd]
  have hpost : condDistrib Prod.snd Prod.fst P_aap =ᵐ[P.map X] condDistrib E X P := by
    rwa [hmap] at hpost_aap
  exact twin_vs_pearl_condDistrib_eq hM A ξ hsol
    measurable_fst.aemeasurable measurable_snd.aemeasurable Filter.EventuallyEq.rfl hmap hpost

/-- **Theorem 3 (`thm:twin_vs_pearl`, `twinDoFirst` variant, `neurips_2025.tex:1992`)**: when the
intervention acts on the first (`Sum.inl`) copy of `M.twin`, the conditional law of the first
copy given the factual second copy equals `(condDistrib E X P).map g_do`. -/
theorem twin_vs_pearl_condDistrib_first
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoFirst M A ξ).IsSolution P X_twin E) :
    condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)
        (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) P =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)]
      (condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) P).map
        (solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)) := by
  obtain ⟨hX'_sol, hX_sol⟩ := (isSolution_twinDoFirst_iff M A ξ).mp hsol
  have hX_sol' := (CyclicSCM.isSolution_iff M P _ E).mp hX_sol
  let g_do := solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)
  have hg_do_meas : Measurable g_do :=
    measurable_solutionMap _ (M.isSimple_doIntervene hM A ξ)
  have hX'_ae : (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) =ᵐ[P] g_do ∘ E :=
    CyclicSCM.solution_ae_eq_solutionMap (solutionMap_ae_iff _ (M.isSimple_doIntervene hM A ξ))
      hX'_sol
  rw [condDistrib_congr_left hX'_ae]
  exact condDistrib_comp hX_sol'.1.aemeasurable hX_sol'.2.1.aemeasurable hg_do_meas

/-- **Theorem 3 (`thm:twin_vs_pearl`, `twinDoFirst` Pearl AAP comparison)**: Pearl AAP comparison
when the intervention is applied to the first (`Sum.inl`) copy of `M.twin`. -/
theorem twin_vs_pearl_condDistrib_first_eq
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple) (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoFirst M A ξ).IsSolution P X_twin E)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsFiniteMeasure P']
    {X_obs : Ω' → ∀ i, Val i} {E_post : Ω' → ∀ j, Ex j} {X_cf : Ω' → ∀ i, Val i}
    (hX_obs : AEMeasurable X_obs P') (hE_post : AEMeasurable E_post P')
    (hX_cf : X_cf =ᵐ[P'] solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ) ∘ E_post)
    (hmap : P'.map X_obs = P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2))
    (hpost : condDistrib E_post X_obs P' =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)]
      condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) P) :
    condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)
        (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2) P =ᵐ[
        P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)]
      condDistrib X_cf X_obs P' :=
  condDistrib_comp_eq_of_matching_posterior
    (measurable_solutionMap _ (M.isSimple_doIntervene hM A ξ))
    (twin_vs_pearl_condDistrib_first hM A ξ hsol) hX_obs hE_post hX_cf hmap hpost

/-- **Theorem 3 (`thm:twin_vs_pearl`, full statement with product exogenous noise)**: combines
exogenous coordinate independence (`iIndepFun`), abduction posterior support, and equality of the
twin counterfactual conditional distribution with Pearl's AAP pushforward law. -/
theorem twin_vs_pearl_of_isProductExogenous
    [Nonempty (∀ i, Val i)] [Nonempty (∀ j, Ex j)]
    {M : CyclicSCM ι J Val Ex} (hM : M.IsSimple) (hprod : M.IsProductExogenous)
    (A : Set ι) (ξ : ∀ i, Val i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X_twin : Ω → ∀ k : ι ⊕ ι, CyclicSCM.twinVal Val k} {E : Ω → ∀ j, Ex j}
    (hsol : (twinDoPrimed M A ξ).IsSolution P X_twin E) :
    iIndepFun (fun j ω ↦ E ω j) P ∧
      (∀ᵐ x_obs ∂(P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)),
        ∀ᵐ e ∂(condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P x_obs),
          solutionMap M hM e = x_obs) ∧
      condDistrib (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).2)
          (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P =ᵐ[
          P.map (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1)]
        (condDistrib E (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) P).map
          (solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)) := by
  have hX_sol : M.IsSolution P (fun ω ↦ (CyclicSCM.twinSplit Val (X_twin ω)).1) E :=
    ((isSolution_twinDoPrimed_iff M A ξ).mp hsol).1
  obtain ⟨_, _, _, hind⟩ := hX_sol.iIndepFun_exogenous_of_isProductExogenous hprod
  exact ⟨hind, abduction_ae_eq_obs hM hX_sol, twin_vs_pearl_condDistrib hM A ξ hsol⟩

end AbductionAndTwinVsPearl

/-! ### 4. Joint Non-Vacuity Witness -/

section Witness

/-- **Joint non-vacuity witness for Theorem 3 (`thm:twin_vs_pearl`)**: lifts the concrete
two-variable linear cyclic SCM `ProbabilityTheory.exists_cyclicSCM_isSimple_witness`
($X_0 = \tfrac{1}{2} X_1 + E_0$, $X_1 = \tfrac{1}{2} X_0 + E_1$) under surgical intervention
$\mathrm{do}(X_0 := 1)$ to verify joint satisfiability of `twin_vs_pearl_of_isProductExogenous`.
-/
theorem exists_twin_vs_pearl_witness :
    ∃ (M : CyclicSCM (Fin 2) (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ))
      (hM : M.IsSimple)
      (A : Set (Fin 2)) (ξ : Fin 2 → ℝ)
      (X_twin : (Fin 2 → ℝ) → ∀ k : Fin 2 ⊕ Fin 2, CyclicSCM.twinVal (fun _ ↦ ℝ) k),
      M.IsProductExogenous ∧
        (twinDoPrimed M A ξ).IsSolution M.exMeasure X_twin id ∧
        iIndepFun (fun j (e : Fin 2 → ℝ) ↦ e j) M.exMeasure ∧
        (∀ᵐ x_obs ∂(M.exMeasure.map (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).1)),
          ∀ᵐ e ∂(condDistrib id
            (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).1) M.exMeasure x_obs),
            solutionMap M hM e = x_obs) ∧
        condDistrib (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).2)
            (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).1) M.exMeasure =ᵐ[
            M.exMeasure.map (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).1)]
          (condDistrib id
            (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).1) M.exMeasure).map
            (solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)) := by
  obtain ⟨M, X, hprod, hM, hsol_M⟩ := ProbabilityTheory.exists_cyclicSCM_isSimple_witness
  let A : Set (Fin 2) := {0}
  let ξ : Fin 2 → ℝ := ![1, 0]
  let g_do := solutionMap (M.doIntervene A ξ) (M.isSimple_doIntervene hM A ξ)
  let X_twin : (Fin 2 → ℝ) → ∀ k : Fin 2 ⊕ Fin 2, CyclicSCM.twinVal (fun _ ↦ ℝ) k :=
    fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm (X e, g_do e)
  have hX_eq : (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).1) = X := by
    ext e i
    simp [X_twin]
  have hX'_eq : (fun e ↦ (CyclicSCM.twinSplit (fun _ ↦ ℝ) (X_twin e)).2) = g_do := by
    ext e i
    simp [X_twin]
  have hsol_do : (M.doIntervene A ξ).IsSolution M.exMeasure g_do id :=
    CyclicSCM.isSolution_solutionMap
      (measurable_solutionMap _ (M.isSimple_doIntervene hM A ξ))
      (solutionMap_ae_iff _ (M.isSimple_doIntervene hM A ξ))
      measurable_id ⟨aemeasurable_id, by simp⟩
  have hsol : (twinDoPrimed M A ξ).IsSolution M.exMeasure X_twin id := by
    rw [isSolution_twinDoPrimed_iff, hX_eq, hX'_eq]
    exact ⟨hsol_M, hsol_do⟩
  exact ⟨M, hM, A, ξ, X_twin, hprod, hsol,
    twin_vs_pearl_of_isProductExogenous hM hprod A ξ hsol⟩

end Witness

end Papers.arxiv_2510_25005
