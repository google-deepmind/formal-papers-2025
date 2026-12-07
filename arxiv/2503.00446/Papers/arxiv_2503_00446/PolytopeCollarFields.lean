module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.QuadricMomentAngle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Coherent Dual-Slack Vector Fields for Simple Polytopes (`arXiv:2503.00446`, Proposition 3.7)

Builds the geometric and analytic primitives used to construct the downward-induction system of
coherent $C^\infty$ dual-slack vector fields on neighborhoods of faces of a compact simple
$H$-polytope `P : GeomHPolytope F n`:
- Affine hulls `faceAffine P σ` and affine projections `projAff`;
- Compact-neighborhood inverse function theorem `exists_openPartialHomeomorph_around_compact`;
- Multi-facet and single-step local diffeomorphisms (`multiDifMap`, `exists_multiProj_data`,
  `exists_stepProj_data`);
- Compactness slack thresholds and tube neighborhoods (`CompactSlackThresholds`);
- Sequential `Real.smoothTransition` convex blending (`blendStep`, `blendList`).

## Formalization notes

None in Proposition 3.7.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff

section FaceAffineAndDual

variable {F : Type*} {n : ℕ}

/-- The affine subspace `{x | ∀ f ∈ σ, P.slack x f = 0}` cut out by the facet hyperplanes of
`σ : Finset F`. -/
def faceAffine (P : GeomHPolytope F n) (σ : Finset F) : Set (Fin n → ℝ) :=
  {x | ∀ f ∈ σ, P.slack x f = 0}

lemma faceAffine_def (P : GeomHPolytope F n) (σ : Finset F) :
    faceAffine P σ = {x | ∀ f ∈ σ, P.slack x f = 0} := by rfl

@[simp]
theorem mem_faceAffine_iff {P : GeomHPolytope F n} {σ : Finset F} {x : Fin n → ℝ} :
    x ∈ faceAffine P σ ↔ ∀ f ∈ σ, P.slack x f = 0 := by rfl

theorem faceAffine_anti (P : GeomHPolytope F n) {σ τ : Finset F} (hστ : σ ⊆ τ) :
    faceAffine P τ ⊆ faceAffine P σ :=
  fun _ hx f hf ↦ hx f (hστ hf)

theorem faceSet_subset_faceAffine (P : GeomHPolytope F n) (σ : Finset F) :
    P.faceSet σ ⊆ faceAffine P σ := by
  intro x hx f hf
  rw [GeomHPolytope.slack_apply, sub_eq_zero]
  exact ((GeomHPolytope.mem_faceSet_iff.mp hx).2 f hf).symm

theorem faceSet_eq_carrier_inter_faceAffine (P : GeomHPolytope F n) (σ : Finset F) :
    P.faceSet σ = P.carrier ∩ faceAffine P σ := by
  ext x
  simp only [GeomHPolytope.mem_faceSet_iff, mem_inter_iff, mem_faceAffine_iff,
    GeomHPolytope.slack_apply, sub_eq_zero]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun f hf ↦ (h f hf).symm⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun f hf ↦ (h f hf).symm⟩⟩

/-- For any nonempty face `σ ∈ P.geomNerve` of a compact simple $H$-polytope, `faceAffine P σ`
equals the affine span `affineSpan ℝ (P.faceSet σ)`. -/
theorem affineSpan_faceSet_eq_faceAffine [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : σ ∈ P.geomNerve) :
    (affineSpan ℝ (P.faceSet σ) : Set (Fin n → ℝ)) = faceAffine P σ := by
  classical
  have hne : (P.faceSet σ).Nonempty := GeomHPolytope.mem_geomNerve_iff.mp hσ
  let A : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := faceAffine P σ
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ f hf ↦ by
        simp only [mem_faceAffine_iff, GeomHPolytope.slack_apply, vsub_eq_sub, vadd_eq_add,
          sub_eq_zero] at hp₁ hp₂ hp₃ ⊢
        simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        rw [← hp₁ f hf, ← hp₂ f hf, ← hp₃ f hf]; ring }
  refine Subset.antisymm (show (affineSpan ℝ (P.faceSet σ) : Set (Fin n → ℝ)) ⊆ faceAffine P σ
    from (affineSpan_le (s := P.faceSet σ) (Q := A)).mpr (faceSet_subset_faceAffine P σ)) ?_
  obtain ⟨w, hwv, _, hsub⟩ := hP.exists_vertex_superset hne
  have hwP : w ∈ P.carrier := (GeomHPolytope.mem_vertices_iff.mp hwv).1
  have hact_ne : (P.faceSet (P.activeFacets w)).Nonempty :=
    ⟨w, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩
  obtain ⟨u, hu⟩ :=
    hP.exists_dual_vectors_of_card_eq hact_ne (GeomHPolytope.mem_vertices_iff.mp hwv).2
  let dir' : Fin n → ℝ := ∑ f : P.activeFacets w, if f.1 ∈ σ then 0 else u f
  have hdir_dot : ∀ g : P.activeFacets w,
      P.normal g.1 ⬝ᵥ dir' = if g.1 ∈ σ then 0 else 1 := fun g ↦ by
    simp only [dir', dotProduct_sum]
    split_ifs with hg
    · refine Finset.sum_eq_zero fun f _ ↦ ?_
      split_ifs with hf
      · exact dotProduct_zero _
      · rw [hu f g, ite_eq_right_iff.mpr fun (heq : g = f) ↦ absurd (heq ▸ hg) hf]
    · rw [Finset.sum_eq_single g]
      · simp [hg, hu g g]
      · intro f _ hfg
        split_ifs
        · exact dotProduct_zero _
        · rw [hu f g, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hfg)]
      · intro hc; exact absurd (Finset.mem_univ g) hc
  let outF := Finset.univ.filter (fun f : F ↦ f ∉ P.activeFacets w)
  let M₁ : ℝ := ∑ f : F, |P.normal f ⬝ᵥ dir'|
  have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let c₀ : ℝ := if h : outF.Nonempty then outF.inf' h (fun f ↦ P.slack w f) else 1
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun f hf ↦
        (GeomHPolytope.slack_pos_iff_notMem_activeFacets hwP).mpr (Finset.mem_filter.mp hf).2
    · exact one_pos
  let ε : ℝ := c₀ / (2 * (M₁ + 1))
  have hε_pos : 0 < ε := div_pos hc₀_pos (by linarith)
  let x₀ : Fin n → ℝ := w - ε • dir'
  have hx₀_slack_eq : ∀ f ∈ σ, P.slack x₀ f = 0 := fun f hf ↦ by
    have hfw := hsub hf
    rw [GeomHPolytope.slack_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show P.normal f ⬝ᵥ dir' = 0 from by simpa [hf] using hdir_dot ⟨f, hfw⟩,
      mul_zero, sub_zero, ← GeomHPolytope.slack_apply,
      GeomHPolytope.slack_eq_zero_iff_mem_activeFacets.mpr hfw]
  have hx₀_slack_pos : ∀ f, f ∉ σ → 0 < P.slack x₀ f := fun f hf ↦ by
    by_cases hfw : f ∈ P.activeFacets w
    · rw [GeomHPolytope.slack_apply, dotProduct_sub, dotProduct_smul,
        show P.normal f ⬝ᵥ dir' = 1 from by simpa [hf] using hdir_dot ⟨f, hfw⟩,
        smul_eq_mul, mul_one, GeomHPolytope.mem_activeFacets_iff.mp hfw, sub_sub_cancel]
      exact hε_pos
    · have hfw' : f ∈ outF := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfw⟩
      have hc₀_le : c₀ ≤ P.slack w f := by
        dsimp only [c₀]; split_ifs with h
        · exact Finset.inf'_le _ hfw'
        · exact absurd ⟨f, hfw'⟩ h
      have hM₁ : |P.normal f ⬝ᵥ dir'| ≤ M₁ :=
        Finset.single_le_sum (fun g _ ↦ abs_nonneg (P.normal g ⬝ᵥ dir')) (Finset.mem_univ f)
      have hbnd : ε * |P.normal f ⬝ᵥ dir'| < c₀ := by
        have hlt : M₁ / (2 * (M₁ + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        calc ε * |P.normal f ⬝ᵥ dir'|
            ≤ (c₀ / (2 * (M₁ + 1))) * M₁ := mul_le_mul_of_nonneg_left hM₁ hε_pos.le
          _ = c₀ * (M₁ / (2 * (M₁ + 1))) := by ring
          _ < c₀ * 1 := mul_lt_mul_of_pos_left hlt hc₀_pos
          _ = c₀ := mul_one c₀
      have hle := neg_abs_le (P.normal f ⬝ᵥ dir')
      have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hle) hε_pos.le
      rw [GeomHPolytope.slack_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [GeomHPolytope.slack_apply] at hc₀_le
      linarith
  have hx₀_mem : x₀ ∈ P.faceSet σ := by
    rw [faceSet_eq_carrier_inter_faceAffine, mem_inter_iff,
      ← GeomHPolytope.slack_nonneg_iff_mem_carrier]
    exact ⟨fun f ↦ if hf : f ∈ σ then (hx₀_slack_eq f hf).symm.le
      else (hx₀_slack_pos f hf).le, hx₀_slack_eq⟩
  intro z hz
  by_cases hzx : z = x₀
  · rw [hzx]; exact subset_affineSpan ℝ (P.faceSet σ) hx₀_mem
  · let S_out := Finset.univ.filter (fun f : F ↦ f ∉ σ)
    by_cases hS : S_out.Nonempty
    · let minS : ℝ := S_out.inf' hS (fun f ↦ P.slack x₀ f)
      have hminS_pos : 0 < minS :=
        (Finset.lt_inf'_iff _).mpr fun f hf ↦ hx₀_slack_pos f (Finset.mem_filter.mp hf).2
      let M₂ : ℝ := ∑ f ∈ S_out, |P.normal f ⬝ᵥ (z - x₀)| + 1
      have hM₂_pos : 0 < M₂ :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
      let t : ℝ := minS / (2 * M₂)
      have ht_pos : 0 < t := div_pos hminS_pos (by linarith)
      let y : Fin n → ℝ := x₀ + t • (z - x₀)
      have hy_eq : ∀ f ∈ σ, P.slack y f = 0 := fun f hf ↦ by
        have h1 := mem_faceAffine_iff.mp hz f hf
        have h2 := hx₀_slack_eq f hf
        simp only [GeomHPolytope.slack_apply, sub_eq_zero] at h1 h2
        have hdot : P.normal f ⬝ᵥ (z - x₀) = 0 := by
          rw [dotProduct_sub (P.normal f) z x₀, ← h1, ← h2, sub_self]
        rw [GeomHPolytope.slack_apply, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot,
          mul_zero, add_zero, ← GeomHPolytope.slack_apply, hx₀_slack_eq f hf]
      have hy_mem : y ∈ P.faceSet σ := by
        rw [faceSet_eq_carrier_inter_faceAffine, mem_inter_iff,
          ← GeomHPolytope.slack_nonneg_iff_mem_carrier]
        refine ⟨fun f ↦ ?_, hy_eq⟩
        by_cases hf : f ∈ σ
        · exact (hy_eq f hf).symm.le
        · have hfS : f ∈ S_out := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
          have hM_le : |P.normal f ⬝ᵥ (z - x₀)| < M₂ := by
            have := Finset.single_le_sum (fun g _ ↦ abs_nonneg (P.normal g ⬝ᵥ (z - x₀))) hfS
            dsimp only [M₂]; linarith
          have hbnd : t * (P.normal f ⬝ᵥ (z - x₀)) ≤ P.slack x₀ f := by
            calc t * (P.normal f ⬝ᵥ (z - x₀))
                ≤ t * |P.normal f ⬝ᵥ (z - x₀)| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
              _ ≤ t * M₂ := mul_le_mul_of_nonneg_left hM_le.le ht_pos.le
              _ = minS / 2 := by dsimp only [t]; field_simp
              _ ≤ P.slack x₀ f := by linarith [Finset.inf'_le (fun g ↦ P.slack x₀ g) hfS]
          rw [GeomHPolytope.slack_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [GeomHPolytope.slack_apply] at hbnd
          linarith
      have hz_eq : z = t⁻¹ • (y - x₀) + x₀ := by
        simp only [y, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul,
          sub_add_cancel]
      rw [hz_eq]
      exact (affineSpan ℝ (P.faceSet σ)).smul_vsub_vadd_mem t⁻¹
        (subset_affineSpan ℝ (P.faceSet σ) hy_mem)
        (subset_affineSpan ℝ (P.faceSet σ) hx₀_mem)
        (subset_affineSpan ℝ (P.faceSet σ) hx₀_mem)
    · have hall : ∀ f : F, f ∈ σ := fun f ↦ by
        by_contra hf; exact hS ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩
      exact subset_affineSpan ℝ (P.faceSet σ) (faceSet_eq_carrier_inter_faceAffine P σ ▸
        ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mp
          fun f ↦ (mem_faceAffine_iff.mp hz f (hall f)).symm.le, mem_faceAffine_iff.mp hz⟩)

private lemma slack_add {P : GeomHPolytope F n} (x v : Fin n → ℝ) (h : F) :
    P.slack (x + v) h = P.slack x h - P.normal h ⬝ᵥ v := by
  simp [GeomHPolytope.slack_apply, dotProduct_add]; ring

theorem slack_add_sum_dual [DecidableEq F] {P : GeomHPolytope F n} {τ A : Finset F}
    {v : F → (Fin n → ℝ)}
    (hv : ∀ h' ∈ τ, ∀ f ∈ A, P.normal h' ⬝ᵥ v f = if h' = f then -1 else 0)
    {x : Fin n → ℝ} (hx : x ∈ faceAffine P τ) (s : F → ℝ) {h : F} (hh : h ∈ τ) :
    P.slack (x + ∑ f ∈ A, s f • v f) h = if h ∈ A then s h else 0 := by
  rw [slack_add, mem_faceAffine_iff.mp hx h hh, zero_sub, dotProduct_sum]
  by_cases hhA : h ∈ A
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hhA hc), Finset.sum_eq_single h]
    · rw [dotProduct_smul, smul_eq_mul, hv h hh h hhA]; simp
    · intro f hf hfh
      have hne : h ≠ f := hfh.symm
      rw [dotProduct_smul, smul_eq_mul, hv h hh f hf,
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), mul_zero]
    · intro hc; exact absurd hhA hc
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hhA), neg_eq_zero, Finset.sum_eq_zero]
    intro f hf
    have hne : h ≠ f := fun heq ↦ hhA (heq ▸ hf)
    rw [dotProduct_smul, smul_eq_mul, hv h hh f hf,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), mul_zero]

theorem slack_add_smul_dual [DecidableEq F] {P : GeomHPolytope F n} {τ : Finset F}
    {v : F → (Fin n → ℝ)}
    (hv : ∀ h' ∈ τ, ∀ f ∈ τ, P.normal h' ⬝ᵥ v f = if h' = f then -1 else 0)
    {x : Fin n → ℝ} (hx : x ∈ faceAffine P τ) {g : F} (hg : g ∈ τ) (t : ℝ)
    {h : F} (hh : h ∈ τ) :
    P.slack (x + t • v g) h = if h = g then t else 0 := by
  simpa using slack_add_sum_dual
    (fun h' hh' f hf ↦ hv h' hh' f (Finset.mem_singleton.mp hf ▸ hg)) hx (fun _ ↦ t) hh

/-- Existence of constant dual vectors `u h` on any nonempty face `σ ∈ P.geomNerve` satisfying
`P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0` for `h', h ∈ σ`. -/
theorem exists_dual_vectors_face [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {σ : Finset F}
    (hσ : σ ∈ P.geomNerve) :
    ∃ u : F → (Fin n → ℝ), ∀ h' ∈ σ, ∀ h ∈ σ,
      P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0 := by
  obtain ⟨w, hwv, _, hsub⟩ := hP.exists_vertex_superset (GeomHPolytope.mem_geomNerve_iff.mp hσ)
  have hwP : w ∈ P.carrier := (GeomHPolytope.mem_vertices_iff.mp hwv).1
  obtain ⟨u₀, hu₀⟩ := hP.exists_dual_vectors_of_card_eq
    ⟨w, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩
    (GeomHPolytope.mem_vertices_iff.mp hwv).2
  refine ⟨fun h ↦ if hh : h ∈ σ then -(u₀ ⟨h, hsub hh⟩) else 0, fun h' hh' h hh ↦ ?_⟩
  dsimp only
  simp only [hh, ↓reduceDIte, dotProduct_neg, hu₀ ⟨h, hsub hh⟩ ⟨h', hsub hh'⟩]
  by_cases heq : h' = h
  · subst heq; simp
  · simp [heq, show (⟨h', hsub hh'⟩ : P.activeFacets w) ≠ ⟨h, hsub hh⟩ from
      fun hc ↦ heq (congrArg Subtype.val hc)]

/-- Affine projection onto `faceAffine P σ` along a dual vector family `u : F → (Fin n → ℝ)`. -/
def projAff (P : GeomHPolytope F n) (σ : Finset F) (u : F → (Fin n → ℝ))
    (z : Fin n → ℝ) : Fin n → ℝ :=
  z - ∑ f ∈ σ, P.slack z f • u f

lemma projAff_def (P : GeomHPolytope F n) (σ : Finset F) (u : F → (Fin n → ℝ)) :
    projAff P σ u = fun z ↦ z - ∑ f ∈ σ, P.slack z f • u f := by rfl

@[simp]
lemma projAff_apply (P : GeomHPolytope F n) (σ : Finset F) (u : F → (Fin n → ℝ))
    (z : Fin n → ℝ) :
    projAff P σ u z = z - ∑ f ∈ σ, P.slack z f • u f := by rfl

theorem projAff_mem_faceAffine [DecidableEq F] {P : GeomHPolytope F n} {σ : Finset F}
    {u : F → (Fin n → ℝ)}
    (hu : ∀ h' ∈ σ, ∀ h ∈ σ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0)
    (z : Fin n → ℝ) :
    projAff P σ u z ∈ faceAffine P σ := fun f hf ↦ by
  rw [projAff_apply, GeomHPolytope.slack_apply, dotProduct_sub, dotProduct_sum]
  have hsum : ∑ g ∈ σ, P.normal f ⬝ᵥ (P.slack z g • u g) = -P.slack z f := by
    rw [Finset.sum_eq_single f]
    · rw [dotProduct_smul, smul_eq_mul, hu f hf f hf]; simp
    · intro g hg hgf
      have hne : f ≠ g := hgf.symm
      rw [dotProduct_smul, smul_eq_mul, hu f hf g hg,
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), mul_zero]
    · intro hc; exact absurd hf hc
  rw [hsum, sub_neg_eq_add, GeomHPolytope.slack_apply]; ring

theorem projAff_eq_self {P : GeomHPolytope F n} {σ : Finset F} {u : F → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ faceAffine P σ) :
    projAff P σ u x = x := by
  rw [projAff_apply, Finset.sum_eq_zero fun f hf ↦ by
    rw [mem_faceAffine_iff.mp hx f hf, zero_smul], sub_zero]

theorem projAff_add_smul [DecidableEq F] {P : GeomHPolytope F n} {σ : Finset F}
    {u : F → (Fin n → ℝ)}
    (hu : ∀ h' ∈ σ, ∀ h ∈ σ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0)
    {x : Fin n → ℝ} (hx : x ∈ faceAffine P σ) {g : F} (hg : g ∈ σ) (s : ℝ) :
    projAff P σ u (x + s • u g) = x := by
  rw [projAff_apply, Finset.sum_eq_single g]
  · rw [slack_add_smul_dual hu hx hg s hg, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
      add_sub_cancel_right]
  · intro f hf hfg
    rw [slack_add_smul_dual hu hx hg s hf,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hfg), zero_smul]
  · intro hc; exact absurd hg hc

theorem contDiff_slack_coord (P : GeomHPolytope F n) (f : F) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ ↦ P.slack z f) := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun z ↦ P.normal f ⬝ᵥ z
       map_add' := fun x y ↦ dotProduct_add _ x y
       map_smul' := fun c x ↦ by simp [dotProduct_smul] } :
      (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have heq : (fun z : Fin n → ℝ ↦ P.slack z f) = fun z ↦ P.bound f - L z := by
    ext z; rw [GeomHPolytope.slack_apply]; rfl
  rw [heq]
  exact contDiff_const.sub L.contDiff

theorem hasFDerivAt_slack_coord (P : GeomHPolytope F n) (f : F) (z : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ P.slack x f)
      ({ toFun := fun v ↦ -(P.normal f ⬝ᵥ v)
         map_add' := fun u v ↦ by simp [dotProduct_add]; ring
         map_smul' := fun c v ↦ by simp [dotProduct_smul, mul_neg] } :
        (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap z := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ -(P.normal f ⬝ᵥ v)
       map_add' := fun u v ↦ by simp [dotProduct_add]; ring
       map_smul' := fun c v ↦ by simp [dotProduct_smul, mul_neg] } :
      (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  convert L.hasFDerivAt.const_add (P.bound f) using 1
  ext x
  simp [GeomHPolytope.slack_apply, L, sub_eq_add_neg]

theorem contDiff_projAff (P : GeomHPolytope F n) (σ : Finset F) (u : F → (Fin n → ℝ)) :
    ContDiff ℝ ∞ (projAff P σ u) := by
  rw [projAff_def]
  exact contDiff_id.sub (ContDiff.sum fun f _ ↦ (contDiff_slack_coord P f).smul contDiff_const)

end FaceAffineAndDual

section CompactIFT

/-- Global inverse function theorem around a compact fixed locus `K`: if `K ⊆ U` (`U` open),
`H` is `C^∞` on `U`, fixes `K` pointwise, and has invertible Fréchet derivative at every point
of `K`, then `H` restricts to an `OpenPartialHomeomorph` around `K` with `C^∞` inverse on
its target. -/
theorem exists_openPartialHomeomorph_around_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {H : E → E} (hH_diff : ContDiffOn ℝ ∞ H U)
    (hH_fix : ∀ z ∈ K, H z = z)
    (hH_inv : ∀ z ∈ K, (fderiv ℝ H z).IsInvertible) :
    ∃ ψ : OpenPartialHomeomorph E E,
      (ψ : E → E) = H ∧ K ⊆ ψ.source ∧ ψ.source ⊆ U ∧ K ⊆ ψ.target ∧
      (∀ z ∈ ψ.source, (fderiv ℝ H z).IsInvertible) ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  classical
  have hH_cont : ContinuousOn H U := hH_diff.continuousOn
  have hloc : ∀ z ∈ K, ∃ O : Set E, z ∈ O ∧ IsOpen O ∧ O ⊆ U ∧ InjOn H O ∧
      ∀ x ∈ O, (fderiv ℝ H x).IsInvertible := by
    intro z hz
    obtain ⟨L, hL⟩ := hH_inv z hz
    have hat : ContDiffAt ℝ ∞ H z := hH_diff.contDiffAt (hU.mem_nhds (hKU hz))
    have hstrict := hat.hasStrictFDerivAt (hL ▸ (hat.differentiableAt (by simp)).hasFDerivAt)
      (by simp)
    let Θ := hstrict.toOpenPartialHomeomorph H
    refine ⟨Θ.source ∩ U, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hKU hz⟩,
      Θ.open_source.inter hU, inter_subset_right, Θ.injOn.mono inter_subset_left, fun x hx ↦ ?_⟩
    exact hstrict.isInvertible_of_mem_toOpenPartialHomeomorph_source hx.1
      ((hH_diff.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp)).hasFDerivAt
  choose O hmem hOopen hOU hOinj hOinv using hloc
  let V_all : Set E := ⋃ z : K, O z.1 z.2
  have hV_open : IsOpen V_all := isOpen_iUnion fun z ↦ hOopen z.1 z.2
  have hKV : K ⊆ V_all := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hmem z hz⟩
  have hVU : V_all ⊆ U := iUnion_subset fun z ↦ hOU z.1 z.2
  have hVinv : ∀ x ∈ V_all, (fderiv ℝ H x).IsInvertible := fun x hx ↦ by
    obtain ⟨⟨z, hz⟩, hxz⟩ := mem_iUnion.mp hx; exact hOinv z hz x hxz
  have hpair : ∀ x y : K, ∃ A B : Set E,
      IsOpen A ∧ IsOpen B ∧ x.1 ∈ A ∧ y.1 ∈ B ∧ A ⊆ V_all ∧ B ⊆ V_all ∧
      ∀ a ∈ A, ∀ b ∈ B, H a = H b → a = b := fun x y ↦ by
    by_cases hxy : x.1 = y.1
    · exact ⟨O x.1 x.2, O x.1 x.2, hOopen x.1 x.2, hOopen x.1 x.2, hmem x.1 x.2,
        hxy ▸ hmem x.1 x.2, subset_iUnion (fun z : K ↦ O z.1 z.2) x,
        subset_iUnion (fun z : K ↦ O z.1 z.2) x, fun a ha b hb hab ↦ hOinj x.1 x.2 ha hb hab⟩
    · have hHxy : H x.1 ≠ H y.1 := by rw [hH_fix x.1 x.2, hH_fix y.1 y.2]; exact hxy
      obtain ⟨G₁, G₂, hG₁, hG₂, hxG₁, hyG₂, hdisj⟩ := t2_separation hHxy
      refine ⟨V_all ∩ H ⁻¹' G₁, V_all ∩ H ⁻¹' G₂,
        (hH_cont.mono hVU).isOpen_inter_preimage hV_open hG₁,
        (hH_cont.mono hVU).isOpen_inter_preimage hV_open hG₂,
        ⟨hKV x.2, by simpa [hH_fix x.1 x.2] using hxG₁⟩,
        ⟨hKV y.2, by simpa [hH_fix y.1 y.2] using hyG₂⟩,
        inter_subset_left, inter_subset_left, fun a ha b hb hab ↦
          False.elim (hdisj.le_bot ⟨hab ▸ ha.2, hb.2⟩)⟩
  have hslice : ∀ x : K, ∃ A B : Set E,
      IsOpen A ∧ IsOpen B ∧ x.1 ∈ A ∧ K ⊆ B ∧ A ⊆ V_all ∧ B ⊆ V_all ∧
      ∀ a ∈ A, ∀ b ∈ B, H a = H b → a = b := fun x ↦ by
    choose Ay By hAy_op hBy_op hxAy hyBy _ _ hsep_y using fun y : K ↦ hpair x y
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover By hBy_op fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, hyBy ⟨y, hy⟩⟩
    refine ⟨V_all ∩ ⋂ y ∈ t, Ay y, V_all ∩ ⋃ y ∈ t, By y,
      hV_open.inter (t.finite_toSet.isOpen_biInter fun y _ ↦ hAy_op y),
      hV_open.inter (isOpen_biUnion fun y _ ↦ hBy_op y),
      ⟨hKV x.2, mem_iInter₂.mpr fun y _ ↦ hxAy y⟩, subset_inter hKV ht,
      inter_subset_left, inter_subset_left, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨y, hy_t, hb_y⟩ := mem_iUnion₂.mp hb.2
    exact hsep_y y a (mem_iInter₂.mp ha.2 y hy_t) b hb_y hab
  choose Ax Bx hAx_open hBx_open hxAx hKBx _ _ hsep using hslice
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover Ax hAx_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxAx ⟨x, hx⟩⟩
  let W : Set E := (V_all ∩ ⋃ x ∈ s, Ax x) ∩ (⋂ x ∈ s, Bx x)
  have hW_open : IsOpen W :=
    (hV_open.inter (isOpen_biUnion fun x _ ↦ hAx_open x)).inter
      (s.finite_toSet.isOpen_biInter fun x _ ↦ hBx_open x)
  have hKW : K ⊆ W := subset_inter (subset_inter hKV hs) (subset_iInter₂ fun x _ ↦ hKBx x)
  have hWV : W ⊆ V_all := inter_subset_left.trans inter_subset_left
  have hWU : W ⊆ U := hWV.trans hVU
  have hW_inj : InjOn H W := fun a ha b hb hab ↦ by
    obtain ⟨x, hx_s, ha_x⟩ := mem_iUnion₂.mp ha.1.2
    exact hsep x a ha_x b (mem_iInter₂.mp hb.2 x hx_s) hab
  have hW_inv : ∀ x ∈ W, (fderiv ℝ H x).IsInvertible := fun x hx ↦ hVinv x (hWV hx)
  have hW_map : ∀ S : Set E, IsOpen S → S ⊆ W → IsOpen (H '' S) := fun S hS hSW ↦ by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxS, rfl⟩
    obtain ⟨e, he⟩ := hW_inv x (hSW hxS)
    have hx_at := hH_diff.contDiffAt (hU.mem_nhds (hWU (hSW hxS)))
    have hstrict := hx_at.hasStrictFDerivAt
      (he ▸ (hx_at.differentiableAt (by simp)).hasFDerivAt) (by simp)
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (hS.mem_nhds hxS)
  let invH : E → E := Function.invFunOn H W
  have hinv_mem : ∀ y ∈ H '' W, invH y ∈ W ∧ H (invH y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  let ψ : OpenPartialHomeomorph E E :=
    { toFun := H
      invFun := invH
      source := W
      target := H '' W
      map_source' := fun _ hx ↦ mem_image_of_mem H hx
      map_target' := fun y hy ↦ (hinv_mem y hy).1
      left_inv' := fun x hx ↦
        have hy := mem_image_of_mem H hx
        hW_inj (hinv_mem (H x) hy).1 hx (hinv_mem (H x) hy).2
      right_inv' := fun y hy ↦ (hinv_mem y hy).2
      open_source := hW_open
      open_target := hW_map W hW_open Subset.rfl
      continuousOn_toFun := hH_cont.mono hWU
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_def]
        intro U' hU'
        have hpre : (H '' W).domRestrict invH ⁻¹' U' = Subtype.val ⁻¹' (H '' (W ∩ U')) := by
          ext ⟨y, hy⟩
          simp only [mem_preimage, domRestrict_apply]
          refine ⟨fun hm ↦ ⟨invH y, ⟨(hinv_mem y hy).1, hm⟩, (hinv_mem y hy).2⟩, ?_⟩
          rintro ⟨x, ⟨hxW, hxU'⟩, hxy⟩
          rwa [hW_inj (hinv_mem y hy).1 hxW ((hinv_mem y hy).2.trans hxy.symm)]
        rw [hpre]
        exact (hW_map (W ∩ U') (hW_open.inter hU') inter_subset_left).preimage
          continuous_subtype_val }
  exact ⟨ψ, rfl, hKW, hWU, fun z hz ↦ ⟨z, hKW hz, hH_fix z hz⟩, hW_inv,
    ψ.contDiffOn_symm_of_isInvertible_fderiv (hH_diff.mono hWU) hW_inv⟩

end CompactIFT

section CompactSlackThresholds

variable {F : Type*} {n : ℕ}

/-- Compactness threshold: if `K` is compact, `W` is open, and `{x ∈ K | P.slack x g ≤ 0} ⊆ W`,
then there exists `ε > 0` such that every `x ∈ K` with `P.slack x g ≤ ε` lies in `W`. -/
theorem exists_pos_slack_le_imp_mem_open {P : GeomHPolytope F n}
    {K W : Set (Fin n → ℝ)} (hK : IsCompact K) (hW : IsOpen W)
    (g : F) (hsub : ∀ x ∈ K, P.slack x g ≤ 0 → x ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, P.slack x g ≤ ε → x ∈ W := by
  classical
  let C : Set (Fin n → ℝ) := K \ W
  rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
  · exact ⟨1, one_pos, fun x hx _ ↦ by_contra fun hxW ↦ hC_emp.subset ⟨hx, hxW⟩⟩
  · obtain ⟨x₀, hx₀C, hx₀_min⟩ := (hK.diff hW).exists_isMinOn hC_ne
      (contDiff_slack_coord P g).continuous.continuousOn
    have hx₀_pos : 0 < P.slack x₀ g :=
      by_contra fun hle ↦ hx₀C.2 (hsub x₀ hx₀C.1 (not_lt.mp hle))
    refine ⟨P.slack x₀ g / 2, half_pos hx₀_pos, fun x hx hle ↦ by_contra fun hxW ↦ ?_⟩
    have hmin : P.slack x₀ g ≤ P.slack x g := hx₀_min ⟨hx, hxW⟩
    linarith

/-- Tube-lemma neighborhood around a compact set `K ⊆ U`: if `Φ : (Fin n → ℝ) → (F → ℝ) → E`
is continuous on `U ×ˢ Set.univ` and maps `K × {0}` into an open set `T`, then there exist an
open neighborhood `O ⊆ U` of `K` and `δ > 0` such that `Φ x s ∈ T` whenever `x ∈ O` and
`∀ g, |s g| < δ`. -/
theorem exists_tube_nhds_of_compact [Finite F] {E : Type*} [TopologicalSpace E]
    {K U : Set (Fin n → ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {T : Set E} (hT : IsOpen T)
    {Φ : (Fin n → ℝ) → (F → ℝ) → E}
    (hΦ : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦ Φ p.1 p.2) (U ×ˢ Set.univ))
    (hK0 : ∀ x ∈ K, Φ x 0 ∈ T) :
    ∃ (O : Set (Fin n → ℝ)) (δ : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ 0 < δ ∧
      ∀ x ∈ O, ∀ s : F → ℝ, (∀ g : F, |s g| < δ) → Φ x s ∈ T := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hloc : ∀ x ∈ K, ∃ (A : Set (Fin n → ℝ)) (δ : ℝ),
      IsOpen A ∧ x ∈ A ∧ A ⊆ U ∧ 0 < δ ∧
      ∀ y ∈ A, ∀ s : F → ℝ, (∀ g : F, |s g| < δ) → Φ y s ∈ T := fun x hx ↦ by
    have hcont_at : ContinuousAt (fun p : (Fin n → ℝ) × (F → ℝ) ↦ Φ p.1 p.2) (x, 0) :=
      hΦ.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hKU hx, trivial⟩)
    have hpre := hcont_at.preimage_mem_nhds (hT.mem_nhds
      (show (fun p : (Fin n → ℝ) × (F → ℝ) ↦ Φ p.1 p.2) (x, 0) ∈ T from hK0 x hx))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨A₀, hA₀, B₀, hB₀, hsub⟩ := hpre
    obtain ⟨A₁, hA₁A₀, hA₁_open, hxA₁⟩ := _root_.mem_nhds_iff.mp hA₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hB₀
    refine ⟨A₁ ∩ U, r, hA₁_open.inter hU, ⟨hxA₁, hKU hx⟩, inter_subset_right, hr_pos,
      fun y hy s hs ↦ hsub (mk_mem_prod (hA₁A₀ hy.1) (hr_sub ?_))⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos]
    intro g; simpa [Real.norm_eq_abs] using hs g
  choose Ax δx hAx_open hxAx _ hδx_pos hAx_prop using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Ax x.1 x.2) (fun x ↦ hAx_open x.1 x.2)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxAx x hx⟩
  let O : Set (Fin n → ℝ) := U ∩ ⋃ x ∈ t, Ax x.1 x.2
  have hO_open : IsOpen O := hU.inter (isOpen_biUnion fun x _ ↦ hAx_open x.1 x.2)
  rcases t.eq_empty_or_nonempty with ht_emp | ht_ne
  · refine ⟨O, 1, hO_open, subset_inter hKU ht, inter_subset_left, one_pos, fun y hy _ _ ↦ ?_⟩
    simp [O, ht_emp] at hy
  · refine ⟨O, t.inf' ht_ne (fun x ↦ δx x.1 x.2), hO_open, subset_inter hKU ht,
      inter_subset_left, (Finset.lt_inf'_iff _).mpr fun x _ ↦ hδx_pos x.1 x.2, fun y hy s hs ↦ ?_⟩
    obtain ⟨x, hx_t, hy_x⟩ := mem_iUnion₂.mp hy.2
    exact hAx_prop x.1 x.2 y hy_x s fun g ↦ (hs g).trans_le (Finset.inf'_le _ hx_t)

/-- Uniform norm bound on an open neighborhood of a compact set `K ⊆ U`. -/
theorem exists_open_norm_bound_of_compact {E : Type*} [NormedAddCommGroup E]
    {K U : Set (Fin n → ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : (Fin n → ℝ) → E} (hf : ContinuousOn f U) :
    ∃ (O : Set (Fin n → ℝ)) (M : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ 0 < M ∧
      ∀ x ∈ O, ‖f x‖ ≤ M := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨∅, 1, isOpen_empty, Subset.rfl, empty_subset U, one_pos, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hx₀_max⟩ :=
      hK.exists_isMaxOn hK_ne (continuous_norm.comp_continuousOn (hf.mono hKU))
    let M : ℝ := ‖f x₀‖ + 1
    exact ⟨U ∩ (fun x ↦ ‖f x‖) ⁻¹' Set.Iio M, M,
      (continuous_norm.comp_continuousOn hf).isOpen_inter_preimage hU isOpen_Iio,
      fun x hx ↦ ⟨hKU hx, lt_of_le_of_lt (hx₀_max hx) (lt_add_one _)⟩,
      inter_subset_left, by positivity, fun _ hx ↦ hx.2.le⟩

end CompactSlackThresholds

section MultiIFTProjection

variable {F : Type*} [DecidableEq F] {n : ℕ}

/-- Multi-facet diffeomorphism sending affine normal rays along `u f` (`f ∈ τ \ σ`) to integral
rays along `e f` while preserving all `τ`-slacks. -/
def multiDifMap (P : GeomHPolytope F n) (σ τ : Finset F)
    (u : F → (Fin n → ℝ)) (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) : Fin n → ℝ :=
  projAff P τ u z +
    ∑ f ∈ τ \ σ, P.slack z f • e f (projAff P τ u z) +
    ∑ h ∈ σ, P.slack z h • u h

lemma multiDifMap_def (P : GeomHPolytope F n) (σ τ : Finset F)
    (u : F → (Fin n → ℝ)) (e : F → (Fin n → ℝ) → (Fin n → ℝ)) :
    multiDifMap P σ τ u e = fun z ↦
      projAff P τ u z +
        ∑ f ∈ τ \ σ, P.slack z f • e f (projAff P τ u z) +
        ∑ h ∈ σ, P.slack z h • u h := by rfl

@[simp]
lemma multiDifMap_apply (P : GeomHPolytope F n) (σ τ : Finset F)
    (u : F → (Fin n → ℝ)) (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) :
    multiDifMap P σ τ u e z =
      projAff P τ u z +
        ∑ f ∈ τ \ σ, P.slack z f • e f (projAff P τ u z) +
        ∑ h ∈ σ, P.slack z h • u h := by rfl

theorem multiDifMap_eq {P : GeomHPolytope F n} {σ τ : Finset F} (hστ : σ ⊆ τ)
    (u : F → (Fin n → ℝ)) (e : F → (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) :
    multiDifMap P σ τ u e z =
      z + ∑ f ∈ τ \ σ, P.slack z f • (e f (projAff P τ u z) - u f) := by
  rw [multiDifMap_apply, projAff_apply, ← Finset.sum_sdiff hστ (f := fun f ↦ P.slack z f • u f)]
  simp only [smul_sub, Finset.sum_sub_distrib]; abel

theorem multiDifMap_fix {P : GeomHPolytope F n} {σ τ : Finset F} (hστ : σ ⊆ τ)
    (u : F → (Fin n → ℝ)) (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    {z : Fin n → ℝ} (hz : z ∈ faceAffine P τ) :
    multiDifMap P σ τ u e z = z := by
  rw [multiDifMap_eq hστ, Finset.sum_eq_zero fun f hf ↦ by
    rw [mem_faceAffine_iff.mp hz f (Finset.sdiff_subset hf), zero_smul], add_zero]

theorem multiDifMap_contDiffOn {P : GeomHPolytope F n} {σ τ : Finset F}
    {V : Set (Fin n → ℝ)} (u : F → (Fin n → ℝ))
    (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (he : ∀ f ∈ τ \ σ, ContDiffOn ℝ ∞ (e f) V) :
    ContDiffOn ℝ ∞ (multiDifMap P σ τ u e) (projAff P τ u ⁻¹' V) := by
  rw [multiDifMap_def]
  have hp := (contDiff_projAff P τ u).contDiffOn (s := projAff P τ u ⁻¹' V)
  exact (hp.add (ContDiffOn.sum fun f hf ↦
      (contDiff_slack_coord P f).contDiffOn.smul ((he f hf).comp hp fun _ hz ↦ hz))).add
    (ContDiff.sum fun h _ ↦ (contDiff_slack_coord P h).smul contDiff_const).contDiffOn

private def slackDotCLM (P : GeomHPolytope F n) (f : F) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ P.normal f ⬝ᵥ v
     map_add' := fun x y ↦ dotProduct_add _ x y
     map_smul' := fun c x ↦ by simp [dotProduct_smul] } :
    (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem multiDifMap_hasFDerivAt {P : GeomHPolytope F n} {σ τ : Finset F} (hστ : σ ⊆ τ)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V)
    (u : F → (Fin n → ℝ)) (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (he : ∀ f ∈ τ \ σ, ContDiffOn ℝ ∞ (e f) V)
    {z : Fin n → ℝ} (hz : z ∈ faceAffine P τ) (hzV : z ∈ V) :
    HasFDerivAt (multiDifMap P σ τ u e)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        ∑ f ∈ τ \ σ, (slackDotCLM P f).smulRight (u f - e f z)) z := by
  rw [show multiDifMap P σ τ u e =
      fun x ↦ x + ∑ f ∈ τ \ σ, P.slack x f • (e f (projAff P τ u x) - u f) from
    funext (multiDifMap_eq hστ u e)]
  have hp_z : projAff P τ u z = z := projAff_eq_self hz
  refine (hasFDerivAt_id z).add (HasFDerivAt.fun_sum fun f hf ↦ ?_)
  have hd_diff_e : DifferentiableAt ℝ (fun x ↦ e f (projAff P τ u x) - u f) z :=
    ((((he f hf).contDiffAt (hV.mem_nhds (by rwa [hp_z]))).differentiableAt (by simp)).comp z
      ((contDiff_projAff P τ u).differentiable (by simp) z)).sub_const _
  refine ((hasFDerivAt_slack_coord P f z).smul hd_diff_e.hasFDerivAt).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.smulRight_apply, slackDotCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    mem_faceAffine_iff.mp hz f (Finset.sdiff_subset hf), zero_smul, zero_add, hp_z,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem multiDifMap_isInvertible_fderiv {P : GeomHPolytope F n} {σ τ : Finset F} (hστ : σ ⊆ τ)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V)
    (u : F → (Fin n → ℝ))
    (hu : ∀ h' ∈ τ, ∀ h ∈ τ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0)
    (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (he : ∀ f ∈ τ \ σ, ContDiffOn ℝ ∞ (e f) V)
    (he_dual : ∀ x ∈ V, ∀ h' ∈ τ, ∀ h ∈ τ,
      P.normal h' ⬝ᵥ e h x = if h' = h then -1 else 0)
    {z : Fin n → ℝ} (hz : z ∈ faceAffine P τ) (hzV : z ∈ V) :
    (fderiv ℝ (multiDifMap P σ τ u e) z).IsInvertible := by
  rw [(multiDifMap_hasFDerivAt hστ hV u e he hz hzV).fderiv]
  let d : F → (Fin n → ℝ) := fun f ↦ u f - e f z
  let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ∑ f ∈ τ \ σ, (slackDotCLM P f).smulRight (d f)
  have hS_apply : ∀ w : Fin n → ℝ, S w = ∑ f ∈ τ \ σ, (P.normal f ⬝ᵥ w) • d f := fun w ↦ by
    simp only [S, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      slackDotCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hdot_S : ∀ f' ∈ τ, ∀ v : Fin n → ℝ, P.normal f' ⬝ᵥ S v = 0 := fun f' hf' v ↦ by
    rw [hS_apply v, dotProduct_sum]
    exact Finset.sum_eq_zero fun f hf ↦ by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hu f' hf' f (Finset.sdiff_subset hf),
        he_dual z hzV f' hf' f (Finset.sdiff_subset hf), sub_self, mul_zero]
  have hS_S : ∀ v : Fin n → ℝ, S (S v) = 0 := fun v ↦ by
    rw [hS_apply (S v)]
    exact Finset.sum_eq_zero fun f hf ↦ by
      rw [hdot_S f (Finset.sdiff_subset hf) v, zero_smul]
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ _ + S) (ContinuousLinearMap.id ℝ _ - S)
    (fun v ↦ by simp [hS_S]) (fun w ↦ by simp [hS_S]), ?_⟩
  ext v i; rfl

theorem multiDifMap_slack {P : GeomHPolytope F n} {σ τ : Finset F} (hστ : σ ⊆ τ)
    {V : Set (Fin n → ℝ)} (u : F → (Fin n → ℝ))
    (hu : ∀ h' ∈ τ, ∀ h ∈ τ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0)
    (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (he_dual : ∀ x ∈ V, ∀ h' ∈ τ, ∀ h ∈ τ,
      P.normal h' ⬝ᵥ e h x = if h' = h then -1 else 0)
    {z : Fin n → ℝ} (hzV : projAff P τ u z ∈ V)
    {f' : F} (hf' : f' ∈ τ) :
    P.slack (multiDifMap P σ τ u e z) f' = P.slack z f' := by
  let p := projAff P τ u z
  have hpf' : P.normal f' ⬝ᵥ p = P.bound f' := by
    have h := mem_faceAffine_iff.mp (projAff_mem_faceAffine hu z) f' hf'
    rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at h
  rw [multiDifMap_apply, GeomHPolytope.slack_apply, dotProduct_add, dotProduct_add,
    dotProduct_sum, dotProduct_sum, hpf']
  by_cases hf'σ : f' ∈ σ
  · have h1 : ∑ f ∈ τ \ σ, P.normal f' ⬝ᵥ (P.slack z f • e f p) = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by
        rw [dotProduct_smul, smul_eq_mul, he_dual p hzV f' hf' f (Finset.sdiff_subset hf),
          ite_eq_right_iff.mpr fun (heq : f' = f) ↦
            absurd (heq ▸ hf'σ) (Finset.mem_sdiff.mp hf).2,
          mul_zero]
    have h2 : ∑ h ∈ σ, P.normal f' ⬝ᵥ (P.slack z h • u h) = -P.slack z f' := by
      rw [Finset.sum_eq_single f']
      · rw [dotProduct_smul, smul_eq_mul, hu f' hf' f' hf']; simp
      · intro h hh hhf'
        rw [dotProduct_smul, smul_eq_mul, hu f' hf' h (hστ hh),
          ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hhf', mul_zero]
      · intro hc; exact absurd hf'σ hc
    rw [h1, h2, GeomHPolytope.slack_apply]; ring
  · have h1 : ∑ f ∈ τ \ σ, P.normal f' ⬝ᵥ (P.slack z f • e f p) = -P.slack z f' := by
      rw [Finset.sum_eq_single f']
      · rw [dotProduct_smul, smul_eq_mul, he_dual p hzV f' hf' f' hf']; simp
      · intro f hf hff'
        rw [dotProduct_smul, smul_eq_mul, he_dual p hzV f' hf' f (Finset.sdiff_subset hf),
          ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hff', mul_zero]
      · intro hc; exact absurd (Finset.mem_sdiff.mpr ⟨hf', hf'σ⟩) hc
    have h2 : ∑ h ∈ σ, P.normal f' ⬝ᵥ (P.slack z h • u h) = 0 :=
      Finset.sum_eq_zero fun h hh ↦ by
        rw [dotProduct_smul, smul_eq_mul, hu f' hf' h (hστ hh),
          ite_eq_right_iff.mpr fun (heq : f' = h) ↦ absurd (heq ▸ hh) hf'σ, mul_zero]
    rw [h1, h2, GeomHPolytope.slack_apply]; ring

/-- Multi-facet local diffeomorphism and projection data around compact `P.faceSet τ` for
`σ ⊆ τ`. -/
theorem exists_multiProj_data [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {σ τ : Finset F} (hστ : σ ⊆ τ) (hτ : τ ∈ P.geomNerve)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (hKV : P.faceSet τ ⊆ V)
    (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (he_diff : ∀ f ∈ τ \ σ, ContDiffOn ℝ ∞ (e f) V)
    (he_dual : ∀ x ∈ V, ∀ h' ∈ τ, ∀ h ∈ τ,
      P.normal h' ⬝ᵥ e h x = if h' = h then -1 else 0) :
    ∃ (u : F → (Fin n → ℝ)) (Wtilde W : Set (Fin n → ℝ))
      (ψinv π : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ h' ∈ τ, ∀ h ∈ τ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0) ∧
      IsOpen Wtilde ∧ IsOpen W ∧
      P.faceSet τ ⊆ Wtilde ∧ P.faceSet τ ⊆ W ∧
      (∀ z ∈ Wtilde, projAff P τ u z ∈ V) ∧
      ContDiffOn ℝ ∞ π W ∧
      (∀ y ∈ W, π y ∈ V ∩ faceAffine P τ) ∧
      (∀ x ∈ P.faceSet τ, π x = x) ∧
      (∀ z ∈ Wtilde, multiDifMap P σ τ u e z ∈ W ∧
        π (multiDifMap P σ τ u e z) = projAff P τ u z) ∧
      (∀ x ∈ faceAffine P τ, ∀ s : F → ℝ,
        x + ∑ f ∈ τ \ σ, s f • u f ∈ Wtilde →
        x + ∑ f ∈ τ \ σ, s f • e f x ∈ W ∧
        π (x + ∑ f ∈ τ \ σ, s f • e f x) = x) ∧
      (∀ y ∈ W ∩ faceAffine P σ,
        y = π y + ∑ f ∈ τ \ σ, P.slack y f • e f (π y) ∧
        ψinv y ∈ Wtilde ∧
        multiDifMap P σ τ u e (ψinv y) = y) := by
  obtain ⟨u, hu⟩ := exists_dual_vectors_face hP hτ
  let p := projAff P τ u
  let U : Set (Fin n → ℝ) := p ⁻¹' V
  have hKU : P.faceSet τ ⊆ U := fun z hz ↦ by
    change projAff P τ u z ∈ V
    rw [projAff_eq_self (faceSet_subset_faceAffine P τ hz)]
    exact hKV hz
  have hH_fix : ∀ z ∈ P.faceSet τ, multiDifMap P σ τ u e z = z := fun z hz ↦
    multiDifMap_fix hστ u e (faceSet_subset_faceAffine P τ hz)
  obtain ⟨ψ, hψ_coe, hK_src, hsrc_U, hK_tgt, _, hψ_symm_diff⟩ :=
    exists_openPartialHomeomorph_around_compact (hP.isCompact_faceSet τ)
      (hV.preimage (contDiff_projAff P τ u).continuous) hKU
      (multiDifMap_contDiffOn u e he_diff) hH_fix
      fun z hz ↦ multiDifMap_isInvertible_fderiv hστ hV u hu e he_diff he_dual
        (faceSet_subset_faceAffine P τ hz) (hKV hz)
  let π : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ p (ψ.symm y)
  refine ⟨u, ψ.source, ψ.target, ψ.symm, π, hu, ψ.open_source, ψ.open_target,
    hK_src, hK_tgt, fun z hz ↦ hsrc_U hz, (contDiff_projAff P τ u).comp_contDiffOn hψ_symm_diff,
    fun y hy ↦ ⟨hsrc_U (ψ.map_target hy), projAff_mem_faceAffine hu _⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hinv_x : ψ.symm x = x := by
      calc ψ.symm x = ψ.symm (ψ x) := by rw [hψ_coe, hH_fix x hx]
        _ = x := ψ.left_inv (hK_src hx)
    change p (ψ.symm x) = x
    rw [hinv_x]
    exact projAff_eq_self (faceSet_subset_faceAffine P τ hx)
  · intro z hz
    refine ⟨by rw [← hψ_coe]; exact ψ.map_source hz, ?_⟩
    change p (ψ.symm (multiDifMap P σ τ u e z)) = p z
    rw [← hψ_coe, ψ.left_inv hz]
  · intro x hx s hxs
    let z := x + ∑ f ∈ τ \ σ, s f • u f
    have hslack : ∀ f' ∈ τ, P.slack z f' = if f' ∈ τ \ σ then s f' else 0 := fun f' hf' ↦
      slack_add_sum_dual
        (fun h' hh' f hf ↦ hu h' hh' f (Finset.sdiff_subset hf)) hx s hf'
    have hpz : p z = x := by
      change z - ∑ f' ∈ τ, P.slack z f' • u f' = x
      have h1 : ∑ f ∈ τ \ σ, P.slack z f • u f = ∑ f ∈ τ \ σ, s f • u f :=
        Finset.sum_congr rfl fun f hf ↦ by
          rw [hslack f (Finset.sdiff_subset hf), ite_eq_left_iff.mpr (fun hc ↦ absurd hf hc)]
      have h2 : ∑ h ∈ σ, P.slack z h • u h = 0 := Finset.sum_eq_zero fun h hh ↦ by
        rw [hslack h (hστ hh),
          ite_eq_right_iff.mpr fun hc ↦ absurd (Finset.mem_sdiff.mp hc).2 (not_not.mpr hh),
          zero_smul]
      rw [← Finset.sum_sdiff hστ (f := fun f' ↦ P.slack z f' • u f'), h1, h2, add_zero]
      simp [z]
    have hH_val : multiDifMap P σ τ u e z = x + ∑ f ∈ τ \ σ, s f • e f x := by
      rw [multiDifMap_eq hστ]
      have hsum : ∑ f ∈ τ \ σ, P.slack z f • (e f (p z) - u f) =
          ∑ f ∈ τ \ σ, s f • e f x - ∑ f ∈ τ \ σ, s f • u f := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f hf ↦ by
          rw [hslack f (Finset.sdiff_subset hf), ite_eq_left_iff.mpr (fun hc ↦ absurd hf hc),
            hpz, smul_sub]
      change z + ∑ f ∈ τ \ σ, P.slack z f • (e f (p z) - u f) = x + ∑ f ∈ τ \ σ, s f • e f x
      rw [hsum]; dsimp only [z]; abel
    refine ⟨by rw [← hH_val, ← hψ_coe]; exact ψ.map_source hxs, ?_⟩
    change p (ψ.symm (x + ∑ f ∈ τ \ σ, s f • e f x)) = x
    rw [← hH_val, ← hψ_coe, ψ.left_inv hxs, hpz]
  · intro y hy
    have hzW : ψ.symm y ∈ ψ.source := ψ.map_target hy.1
    have hzU : p (ψ.symm y) ∈ V := hsrc_U hzW
    have hH_eq : multiDifMap P σ τ u e (ψ.symm y) = y := by
      rw [← hψ_coe]; exact ψ.right_inv hy.1
    have hsum0 : ∑ h ∈ σ, P.slack (ψ.symm y) h • u h = 0 :=
      Finset.sum_eq_zero fun h hh ↦ by
        rw [← multiDifMap_slack hστ u hu e he_dual hzU (hστ hh), hH_eq,
          mem_faceAffine_iff.mp hy.2 h hh, zero_smul]
    refine ⟨?_, hzW, hH_eq⟩
    conv_lhs => rw [← hH_eq, multiDifMap_apply]
    change π y + ∑ f ∈ τ \ σ, P.slack (ψ.symm y) f • e f (π y) +
        ∑ h ∈ σ, P.slack (ψ.symm y) h • u h =
      π y + ∑ f ∈ τ \ σ, P.slack y f • e f (π y)
    rw [hsum0, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun f hf ↦ by
      rw [← multiDifMap_slack hστ u hu e he_dual hzU (Finset.sdiff_subset hf), hH_eq]

/-- Single-facet special case of `exists_multiProj_data` for `τ = insert g σ` (`g ∉ σ`). -/
theorem exists_stepProj_data [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {σ : Finset F} {g : F} (hg : g ∉ σ) (hσg : insert g σ ∈ P.geomNerve)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (hKV : P.faceSet (insert g σ) ⊆ V)
    (e : F → (Fin n → ℝ) → (Fin n → ℝ))
    (he_diff : ContDiffOn ℝ ∞ (e g) V)
    (he_dual : ∀ x ∈ V, ∀ h' ∈ insert g σ, ∀ h ∈ insert g σ,
      P.normal h' ⬝ᵥ e h x = if h' = h then -1 else 0) :
    ∃ (u : F → (Fin n → ℝ)) (Wtilde W : Set (Fin n → ℝ))
      (ψinv π : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ h' ∈ insert g σ, ∀ h ∈ insert g σ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0) ∧
      IsOpen Wtilde ∧ IsOpen W ∧
      P.faceSet (insert g σ) ⊆ Wtilde ∧ P.faceSet (insert g σ) ⊆ W ∧
      (∀ z ∈ Wtilde, projAff P (insert g σ) u z ∈ V) ∧
      ContDiffOn ℝ ∞ π W ∧
      (∀ y ∈ W, π y ∈ V ∩ faceAffine P (insert g σ)) ∧
      (∀ x ∈ P.faceSet (insert g σ), π x = x) ∧
      (∀ z ∈ Wtilde, multiDifMap P σ (insert g σ) u e z ∈ W ∧
        π (multiDifMap P σ (insert g σ) u e z) = projAff P (insert g σ) u z) ∧
      (∀ x ∈ faceAffine P (insert g σ), ∀ s : ℝ,
        x + s • u g ∈ Wtilde →
        x + s • e g x ∈ W ∧ π (x + s • e g x) = x) ∧
      (∀ y ∈ W ∩ faceAffine P σ,
        y = π y + P.slack y g • e g (π y) ∧
        ψinv y ∈ Wtilde ∧
        multiDifMap P σ (insert g σ) u e (ψinv y) = y) := by
  have hsdiff : (insert g σ) \ σ = {g} := Finset.insert_sdiff_cancel hg
  have he' : ∀ f ∈ (insert g σ) \ σ, ContDiffOn ℝ ∞ (e f) V := fun f hf ↦ by
    rw [hsdiff, Finset.mem_singleton] at hf; subst hf; exact he_diff
  obtain ⟨u, Wtilde, W, ψinv, π, hu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_multiProj_data hP (Finset.subset_insert g σ) hσg hV hKV e he' he_dual
  refine ⟨u, Wtilde, W, ψinv, π, hu, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_⟩
  · intro x hx s hs; simpa [hsdiff] using h10 x hx (fun _ ↦ s) (by simpa [hsdiff] using hs)
  · intro y hy; simpa [hsdiff] using h11 y hy

end MultiIFTProjection

section SmoothBlending

variable {F : Type*} {n : ℕ}

/-- Smooth transition blending step replacing `cur h y` with `loc h y` where
`P.slack y g ≤ ε` (using `Real.smoothTransition (2 - P.slack y g / ε)`). -/
def blendStep (P : GeomHPolytope F n) (g : F) (ε : ℝ)
    (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) (h : F) (y : Fin n → ℝ) : Fin n → ℝ :=
  (1 - Real.smoothTransition (2 - P.slack y g / ε)) • cur h y +
    Real.smoothTransition (2 - P.slack y g / ε) • loc h y

lemma blendStep_def (P : GeomHPolytope F n) (g : F) (ε : ℝ)
    (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) :
    blendStep P g ε loc cur = fun h y ↦
      (1 - Real.smoothTransition (2 - P.slack y g / ε)) • cur h y +
        Real.smoothTransition (2 - P.slack y g / ε) • loc h y := by rfl

@[simp]
lemma blendStep_apply (P : GeomHPolytope F n) (g : F) (ε : ℝ)
    (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) (h : F) (y : Fin n → ℝ) :
    blendStep P g ε loc cur h y =
      (1 - Real.smoothTransition (2 - P.slack y g / ε)) • cur h y +
        Real.smoothTransition (2 - P.slack y g / ε) • loc h y := by rfl

theorem blendStep_of_le {P : GeomHPolytope F n} {g : F} {ε : ℝ}
    (hε : 0 < ε) (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) (h : F)
    {y : Fin n → ℝ} (hle : P.slack y g ≤ ε) :
    blendStep P g ε loc cur h y = loc h y := by
  rw [blendStep_apply,
    Real.smoothTransition.one_of_one_le (by linarith [(div_le_one hε).mpr hle])]
  simp

theorem blendStep_of_two_mul_le {P : GeomHPolytope F n} {g : F} {ε : ℝ}
    (hε : 0 < ε) (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) (h : F)
    {y : Fin n → ℝ} (hge : 2 * ε ≤ P.slack y g) :
    blendStep P g ε loc cur h y = cur h y := by
  rw [blendStep_apply,
    Real.smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀ hε).mpr hge])]
  simp

theorem blendStep_contDiffOn {P : GeomHPolytope F n} {g : F} {V W : Set (Fin n → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hV : IsOpen V) (hW : IsOpen W)
    (hcov : V ⊆ W ∪ {y | 2 * ε < P.slack y g})
    {loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)} {h : F}
    (hcur : ContDiffOn ℝ ∞ (cur h) V) (hloc : ContDiffOn ℝ ∞ (loc h) W) :
    ContDiffOn ℝ ∞ (blendStep P g ε loc cur h) V := by
  have hχ : ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦ Real.smoothTransition (2 - P.slack y g / ε)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const (c := (2 : ℝ))).sub ((contDiff_slack_coord P g).div_const ε))
  have hA := ((((contDiff_const (c := (1 : ℝ))).sub hχ).contDiffOn.smul
    (hcur.mono inter_subset_left)).add (hχ.contDiffOn.smul (hloc.mono inter_subset_right))).congr
    fun _ _ ↦ rfl
  have hB := (hcur.mono (inter_subset_left (s := V) (t := {y | 2 * ε < P.slack y g}))).congr
    fun y hy ↦ blendStep_of_two_mul_le hε loc cur h hy.2.le
  refine (hA.union_of_isOpen hB (hV.inter hW)
    (hV.inter (isOpen_lt continuous_const (contDiff_slack_coord P g).continuous))).mono
    fun y hy ↦ ?_
  exact (hcov hy).elim (fun h1 ↦ Or.inl ⟨hy, h1⟩) (fun h2 ↦ Or.inr ⟨hy, h2⟩)

theorem blendStep_dot_eq {P : GeomHPolytope F n} {g : F} {ε : ℝ}
    (hε : 0 < ε) (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) {h : F} {y v : Fin n → ℝ} {c : ℝ}
    (hcur : v ⬝ᵥ cur h y = c)
    (hloc : P.slack y g < 2 * ε → v ⬝ᵥ loc h y = c) :
    v ⬝ᵥ blendStep P g ε loc cur h y = c := by
  by_cases hge : 2 * ε ≤ P.slack y g
  · rw [blendStep_of_two_mul_le hε loc cur h hge, hcur]
  · rw [blendStep_apply, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hcur, hloc (lt_of_not_ge hge)]
    ring

theorem blendStep_eq_const {P : GeomHPolytope F n} {g : F} {ε : ℝ}
    (hε : 0 < ε) (loc cur : F → (Fin n → ℝ) → (Fin n → ℝ)) {h : F} {y c : Fin n → ℝ}
    (hcur : cur h y = c)
    (hloc : P.slack y g < 2 * ε → loc h y = c) :
    blendStep P g ε loc cur h y = c := by
  by_cases hge : 2 * ε ≤ P.slack y g
  · rw [blendStep_of_two_mul_le hε loc cur h hge, hcur]
  · rw [blendStep_apply, hcur, hloc (lt_of_not_ge hge), ← add_smul, sub_add_cancel, one_smul]

/-- Sequential convex blending over a list of neighbor facets `g ∈ L`. -/
def blendList (P : GeomHPolytope F n) (ε : F → ℝ)
    (loc : F → F → (Fin n → ℝ) → (Fin n → ℝ)) (base : F → (Fin n → ℝ) → (Fin n → ℝ)) :
    List F → F → (Fin n → ℝ) → (Fin n → ℝ)
  | [], h, y => base h y
  | g :: gs, h, y => blendStep P g (ε g) (loc g) (blendList P ε loc base gs) h y

theorem blendList_contDiffOn {P : GeomHPolytope F n} {W : F → Set (Fin n → ℝ)} {ε : F → ℝ}
    {loc : F → F → (Fin n → ℝ) → (Fin n → ℝ)} {base : F → (Fin n → ℝ) → (Fin n → ℝ)}
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) {L : List F} {h : F}
    (hbase : ContDiffOn ℝ ∞ (base h) V)
    (hL : ∀ g ∈ L, 0 < ε g ∧ IsOpen (W g) ∧ V ⊆ W g ∪ {y | 2 * ε g < P.slack y g} ∧
      ContDiffOn ℝ ∞ (loc g h) (W g)) :
    ContDiffOn ℝ ∞ (blendList P ε loc base L h) V := by
  induction L with
  | nil => exact hbase
  | cons g gs ih =>
    have hg := hL g List.mem_cons_self
    exact blendStep_contDiffOn hg.1 hV hg.2.1 hg.2.2.1
      (ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem g hg')) hg.2.2.2

theorem blendList_dot_eq {P : GeomHPolytope F n} {ε : F → ℝ}
    {loc : F → F → (Fin n → ℝ) → (Fin n → ℝ)} {base : F → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : List F} {h : F} {y v : Fin n → ℝ} {c : ℝ}
    (hbase : v ⬝ᵥ base h y = c)
    (hL : ∀ g ∈ L, 0 < ε g ∧ (P.slack y g < 2 * ε g → v ⬝ᵥ loc g h y = c)) :
    v ⬝ᵥ blendList P ε loc base L h y = c := by
  induction L with
  | nil => exact hbase
  | cons g gs ih =>
    have hg := hL g List.mem_cons_self
    exact blendStep_dot_eq hg.1 (loc g) _
      (ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem g hg')) hg.2

theorem blendList_dot_eq_zero_of_mem {P : GeomHPolytope F n} {ε : F → ℝ}
    {loc : F → F → (Fin n → ℝ) → (Fin n → ℝ)} {base : F → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : List F} {g₀ h : F} {y v : Fin n → ℝ}
    (hg₀ : g₀ ∈ L) (hε₀ : 0 < ε g₀) (hle₀ : P.slack y g₀ ≤ ε g₀)
    (hdot₀ : v ⬝ᵥ loc g₀ h y = 0)
    (hL : ∀ g ∈ L, 0 < ε g ∧ (P.slack y g < 2 * ε g → v ⬝ᵥ loc g h y = 0)) :
    v ⬝ᵥ blendList P ε loc base L h y = 0 := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hg₀)
  | cons g gs ih =>
    rcases List.mem_cons.mp hg₀ with rfl | hgs
    · change v ⬝ᵥ blendStep P g₀ (ε g₀) (loc g₀) (blendList P ε loc base gs) h y = 0
      rw [blendStep_of_le hε₀ (loc g₀) _ h hle₀, hdot₀]
    · have hg := hL g List.mem_cons_self
      exact blendStep_dot_eq hg.1 (loc g) _
        (ih hgs fun g' hg' ↦ hL g' (List.mem_cons_of_mem g hg')) hg.2

theorem blendList_eq_of_mem {P : GeomHPolytope F n} {ε : F → ℝ}
    {loc : F → F → (Fin n → ℝ) → (Fin n → ℝ)} {base : F → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : List F} {g₀ h : F} {y c : Fin n → ℝ}
    (hg₀ : g₀ ∈ L) (hε₀ : 0 < ε g₀) (hle₀ : P.slack y g₀ ≤ ε g₀)
    (hloc₀ : loc g₀ h y = c)
    (hL : ∀ g ∈ L, 0 < ε g ∧ (P.slack y g < 2 * ε g → loc g h y = c)) :
    blendList P ε loc base L h y = c := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hg₀)
  | cons g gs ih =>
    rcases List.mem_cons.mp hg₀ with rfl | hgs
    · change blendStep P g₀ (ε g₀) (loc g₀) (blendList P ε loc base gs) h y = c
      rw [blendStep_of_le hε₀ (loc g₀) _ h hle₀, hloc₀]
    · have hg := hL g List.mem_cons_self
      exact blendStep_eq_const hg.1 (loc g) _
        (ih hgs fun g' hg' ↦ hL g' (List.mem_cons_of_mem g hg')) hg.2

end SmoothBlending

section DownwardInductionBase

theorem mem_thickening_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {r₁ r₂ : ℝ} {a b : E}
    (ha : a ∈ Metric.thickening r₁ K) (hba : ‖b - a‖ < r₂) :
    b ∈ Metric.thickening (r₁ + r₂) K := by
  obtain ⟨z, hz, had⟩ := Metric.mem_thickening_iff.mp ha
  exact Metric.mem_thickening_iff.mpr ⟨z, hz,
    (dist_triangle b a z).trans_lt (by rw [dist_eq_norm]; linarith)⟩

theorem continuousOn_finset_sum' {X M ι : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {S : Finset ι} {f : ι → X → M} {A : Set X}
    (hf : ∀ i ∈ S, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem exists_tube_nhds_on_finset {F : Type*} [Finite F] {n : ℕ}
    {E : Type*} [TopologicalSpace E] (S : Finset F)
    {K U : Set (Fin n → ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {T : Set E} (hT : IsOpen T)
    {Φ : (Fin n → ℝ) → (F → ℝ) → E}
    (hΦ : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦ Φ p.1 p.2) (U ×ˢ Set.univ))
    (hK0 : ∀ x ∈ K, Φ x 0 ∈ T)
    (hdep : ∀ x ∈ U, ∀ s₁ s₂ : F → ℝ, (∀ f ∈ S, s₁ f = s₂ f) → Φ x s₁ = Φ x s₂) :
    ∃ (O : Set (Fin n → ℝ)) (δ : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ 0 < δ ∧
      ∀ x ∈ O, ∀ s : F → ℝ, (∀ f ∈ S, |s f| < δ) → Φ x s ∈ T := by
  classical
  obtain ⟨O, δ, hO, hKO, hOU, hδ, hprop⟩ :=
    exists_tube_nhds_of_compact hK hU hKU hT hΦ hK0
  refine ⟨O, δ, hO, hKO, hOU, hδ, fun x hx s hs ↦ ?_⟩
  let s' : F → ℝ := fun f ↦ if f ∈ S then s f else 0
  rw [← hdep x (hOU hx) s' s fun f hf ↦ by simp [s', hf]]
  exact hprop x hx s' fun f ↦ by dsimp only [s']; split_ifs with hf; exacts [hs f hf, by simpa]

theorem exists_pos_slack_inf_of_not_geomNerve {F : Type*} {n : ℕ} [Fintype F]
    [DecidableEq F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {τ : Finset F} (hτ : τ ∈ P.geomNerve) {g : F} (hnot : insert g τ ∉ P.geomNerve) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.faceSet τ, c ≤ P.slack x g := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := (hP.isCompact_faceSet τ).exists_isMinOn
    (GeomHPolytope.mem_geomNerve_iff.mp hτ) (contDiff_slack_coord P g).continuous.continuousOn
  have hx₀_mem := GeomHPolytope.mem_faceSet_iff.mp hx₀
  have hx₀_pos : 0 < P.slack x₀ g := lt_of_le_of_ne
    (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hx₀_mem.1 g) fun heq ↦
      hnot (GeomHPolytope.mem_geomNerve_iff.mpr ⟨x₀, GeomHPolytope.mem_faceSet_iff.mpr
        ⟨hx₀_mem.1, fun f hf ↦ (Finset.mem_insert.mp hf).elim
          (fun h ↦ h ▸ by have h' := heq.symm; rwa [GeomHPolytope.slack_apply, sub_eq_zero,
            eq_comm] at h')
          (hx₀_mem.2 f)⟩⟩)
  exact ⟨P.slack x₀ g, hx₀_pos, fun x hx ↦ hx₀_min hx⟩

/-- Coherent downward-induction system of $C^\infty$ dual-slack vector fields `e σ h` (`h ∈ σ`)
on open neighborhoods `V σ` of every nonempty face `P.faceSet σ` with `k ≤ σ.card`. -/
structure IsCoherentDualSlackSystem {F : Type*} {n : ℕ} (P : GeomHPolytope F n) [Fintype F]
    [DecidableEq F] (k : ℕ) (V : Finset F → Set (Fin n → ℝ))
    (e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ))
    (η : Finset F → ℝ) : Prop where
  open_nhd : ∀ σ ∈ P.geomNerve, k ≤ σ.card → IsOpen (V σ)
  face_subset : ∀ σ ∈ P.geomNerve, k ≤ σ.card → P.faceSet σ ⊆ V σ
  contDiff : ∀ σ ∈ P.geomNerve, k ≤ σ.card → ∀ h ∈ σ, ContDiffOn ℝ ∞ (e σ h) (V σ)
  dual : ∀ σ ∈ P.geomNerve, k ≤ σ.card → ∀ x ∈ V σ, ∀ h' ∈ σ, ∀ h ∈ σ,
    P.normal h' ⬝ᵥ e σ h x = if h' = h then -1 else 0
  eta_pos : ∀ σ ∈ P.geomNerve, k ≤ σ.card → 0 < η σ
  small_slack_orth : ∀ σ ∈ P.geomNerve, k ≤ σ.card → ∀ y ∈ V σ, ∀ g ∉ σ,
    insert g σ ∈ P.geomNerve → P.slack y g < η σ →
    ∀ h ∈ σ, P.normal g ⬝ᵥ e σ h y = 0
  coherence : ∀ σ ∈ P.geomNerve, k ≤ σ.card → ∀ τ ∈ P.geomNerve, σ ⊆ τ →
    ∃ (O : Set (Fin n → ℝ)) (δ : ℝ),
      IsOpen O ∧ P.faceSet τ ⊆ O ∧ O ⊆ V τ ∧ 0 < δ ∧
      ∀ x ∈ O ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ g ∈ τ \ σ, |s g| < δ) →
        x + ∑ g ∈ τ \ σ, s g • e τ g x ∈ V σ ∧
        ∀ h ∈ σ, e σ h (x + ∑ g ∈ τ \ σ, s g • e τ g x) = e τ h x

/-- Base case `k = n` of the downward induction: vertex faces (`σ.card = n`) admit constant
dual vector fields on `Set.univ`. -/
theorem isCoherentDualSlackSystem_base {F : Type*} {n : ℕ} [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    ∃ (V : Finset F → Set (Fin n → ℝ)) (e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ))
      (η : Finset F → ℝ), IsCoherentDualSlackSystem P n V e η := by
  have hchoose : ∀ σ : Finset F, ∃ u : F → (Fin n → ℝ), σ ∈ P.geomNerve →
      ∀ h' ∈ σ, ∀ h ∈ σ, P.normal h' ⬝ᵥ u h = if h' = h then -1 else 0 := fun σ ↦ by
    by_cases hσ : σ ∈ P.geomNerve
    · obtain ⟨u, hu⟩ := exists_dual_vectors_face hP hσ; exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun h ↦ absurd h hσ⟩
  choose u hu using hchoose
  refine ⟨fun _ ↦ Set.univ, fun σ h _ ↦ u σ h, fun _ ↦ 1,
    fun _ _ _ ↦ isOpen_univ, fun _ _ _ ↦ subset_univ _, fun _ _ _ _ _ ↦ contDiffOn_const,
    fun σ hσ _ _ _ h' hh' h hh ↦ hu σ hσ h' hh' h hh, fun _ _ _ ↦ one_pos, ?_, ?_⟩
  · intro σ _ hcard _ _ g hg hins
    have := hP.card_le_of_nonempty_faceSet (GeomHPolytope.mem_geomNerve_iff.mp hins)
    rw [Finset.card_insert_of_notMem hg] at this; omega
  · intro σ _ hcard τ hτ hστ
    have heq : σ = τ := Finset.eq_of_subset_of_card_le hστ
      ((hP.card_le_of_nonempty_faceSet (GeomHPolytope.mem_geomNerve_iff.mp hτ)).trans hcard)
    subst heq
    exact ⟨Set.univ, 1, isOpen_univ, subset_univ _, subset_univ _, one_pos, fun _ _ _ _ ↦ by simp⟩

/-- Auxiliary cutoff bound lemma for `g ∉ τ` when `insert g τ ∈ P.geomNerve`: for any
`ε ≤ b`, `P.slack y g < 2 * ε` forces `y ∈ Wg'` and `e (insert g σ) h (π_g y) = e τ h x` near
`P.faceSet τ`. -/
theorem exists_coherence_loc_eq_of_small_slack {F : Type*} {n : ℕ} [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {k : ℕ} {V : Finset F → Set (Fin n → ℝ)}
    {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)} {η : Finset F → ℝ}
    (hIH : IsCoherentDualSlackSystem P (k + 1) V e η)
    {σ τ : Finset F} (hστ : σ ⊂ τ) (hk : σ.card = k) (hτ : τ ∈ P.geomNerve)
    {g : F} (hg_not_τ : g ∉ τ) (hτg : insert g τ ∈ P.geomNerve)
    {Wg' Wtilde_g W_g : Set (Fin n → ℝ)} {u_g : F → Fin n → ℝ} {π_g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hWg'_open : IsOpen Wg') (_hWg'_sub : Wg' ⊆ W_g) (hWg'_face : P.faceSet (insert g σ) ⊆ Wg')
    (hWtilde_open : IsOpen Wtilde_g) (hWtilde_face : P.faceSet (insert g σ) ⊆ Wtilde_g)
    (hπ_g : ∀ x ∈ faceAffine P (insert g σ), ∀ s : ℝ, x + s • u_g g ∈ Wtilde_g →
      x + s • e (insert g σ) g x ∈ W_g ∧ π_g (x + s • e (insert g σ) g x) = x) :
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ b →
      ∃ (O : Set (Fin n → ℝ)) (δ : ℝ),
        IsOpen O ∧ P.faceSet τ ⊆ O ∧ O ⊆ V τ ∧ 0 < δ ∧
        ∀ x ∈ O ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ f ∈ τ \ σ, |s f| < δ) →
          P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g < 2 * ε →
          x + ∑ f ∈ τ \ σ, s f • e τ f x ∈ Wg' ∧
          ∀ h ∈ σ, e (insert g σ) h (π_g (x + ∑ f ∈ τ \ σ, s f • e τ f x)) = e τ h x := by
  let τ' : Finset F := insert g τ
  have hg_not_σ : g ∉ σ := fun hc ↦ hg_not_τ (hστ.subset hc)
  have hσg_sub_τ' : insert g σ ⊆ τ' := Finset.insert_subset_insert g hστ.subset
  have hσg_nerve : insert g σ ∈ P.geomNerve := GeomHPolytope.mem_geomNerve_iff.mpr
    ((GeomHPolytope.mem_geomNerve_iff.mp hτg).mono (P.faceSet_anti hσg_sub_τ'))
  have hσg_card : k + 1 ≤ (insert g σ).card := by rw [Finset.card_insert_of_notMem hg_not_σ, hk]
  have hτ_card : k + 1 ≤ τ.card := by have := Finset.card_lt_card hστ; omega
  have hτ'_card : k + 1 ≤ τ'.card :=
    hτ_card.trans (Finset.card_le_card (Finset.subset_insert g τ))
  obtain ⟨O₁, δ₁, hO₁_open, hO₁_face, _, hδ₁_pos, hcoh₁⟩ :=
    hIH.coherence (insert g σ) hσg_nerve hσg_card τ' hτg hσg_sub_τ'
  obtain ⟨O₂, δ₂, hO₂_open, hO₂_face, _, hδ₂_pos, hcoh₂⟩ :=
    hIH.coherence τ hτ hτ_card τ' hτg (Finset.subset_insert g τ)
  obtain ⟨u₁, Wtilde₁, _, _, π₁, _, hWtilde₁_open, _, hWtilde₁_face, _, _, _, _, _, _,
      hπ₁_inj, _⟩ :=
    exists_multiProj_data hP hστ.subset hτ (hIH.open_nhd τ hτ hτ_card)
      (hIH.face_subset τ hτ hτ_card) (e τ)
      (fun f hf ↦ hIH.contDiff τ hτ hτ_card f (Finset.sdiff_subset hf)) (hIH.dual τ hτ hτ_card)
  obtain ⟨_, _, W₂, _, π₂, _, _, hW₂_open, _, hW₂_face, _, hπ₂_cont, hπ₂_range,
      hπ₂_fix, _, _, hπ₂_decomp⟩ :=
    exists_multiProj_data hP (hστ.subset.trans (Finset.subset_insert g τ)) hτg
      (hIH.open_nhd τ' hτg hτ'_card) (hIH.face_subset τ' hτg hτ'_card) (e τ')
      (fun f hf ↦ hIH.contDiff τ' hτg hτ'_card f (Finset.sdiff_subset hf))
      (hIH.dual τ' hτg hτ'_card)
  obtain ⟨O_m, M', hO_m_open, hO_m_face, _, hM'_pos, hM'_bnd⟩ :=
    exists_open_norm_bound_of_compact (hP.isCompact_faceSet τ')
      (hIH.open_nhd τ' hτg hτ'_card) (hIH.face_subset τ' hτg hτ'_card)
      (hIH.contDiff τ' hτg hτ'_card g (Finset.mem_insert_self g τ)).continuousOn
  let G_tgt : Set (Fin n → ℝ) := O₁ ∩ O₂ ∩ O_m
  let U₀ : Set (Fin n → ℝ) := Wg' ∩ Wtilde_g ∩ Wtilde₁ ∩ (W₂ ∩ π₂ ⁻¹' G_tgt)
  have hU₀_open : IsOpen U₀ := ((hWg'_open.inter hWtilde_open).inter hWtilde₁_open).inter
    (hπ₂_cont.continuousOn.isOpen_inter_preimage hW₂_open
      ((hO₁_open.inter hO₂_open).inter hO_m_open))
  have hU₀_face : P.faceSet τ' ⊆ U₀ := fun x hx ↦
    ⟨⟨⟨hWg'_face (P.faceSet_anti hσg_sub_τ' hx), hWtilde_face (P.faceSet_anti hσg_sub_τ' hx)⟩,
      hWtilde₁_face (P.faceSet_anti (Finset.subset_insert g τ) hx)⟩, hW₂_face hx,
      by rw [Set.mem_preimage, hπ₂_fix x hx]; exact ⟨⟨hO₁_face hx, hO₂_face hx⟩, hO_m_face hx⟩⟩
  obtain ⟨r₀', hr₀'_pos, hr₀'⟩ :=
    (hP.isCompact_faceSet τ').exists_thickening_subset_open hU₀_open hU₀_face
  let r₀ : ℝ := r₀' / 4
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sub : Metric.thickening (4 * r₀) (P.faceSet τ') ⊆ U₀ := by
    rwa [show 4 * r₀ = r₀' by dsimp only [r₀]; ring]
  let U₁ : Set (Fin n → ℝ) := W₂ ∩ π₂ ⁻¹' (Metric.thickening r₀ (P.faceSet τ'))
  have hU₁_open : IsOpen U₁ :=
    hπ₂_cont.continuousOn.isOpen_inter_preimage hW₂_open Metric.isOpen_thickening
  obtain ⟨r₁', hr₁'_pos, hr₁'⟩ := (hP.isCompact_faceSet τ').exists_thickening_subset_open
    hU₁_open fun x hx ↦ ⟨hW₂_face hx, by
      rw [Set.mem_preimage, hπ₂_fix x hx]
      exact Metric.self_subset_thickening hr₀_pos (P.faceSet τ') hx⟩
  let r₁ : ℝ := min r₀ (r₁' / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_sub : Metric.thickening (2 * r₁) (P.faceSet τ') ⊆ U₁ :=
    (Metric.thickening_mono (by linarith [min_le_right r₀ (r₁' / 2)]) _).trans hr₁'
  obtain ⟨b_sl, hb_sl_pos, hb_sl⟩ := exists_pos_slack_le_imp_mem_open
    (hP.isCompact_faceSet τ) Metric.isOpen_thickening g fun x hx hle ↦ by
      have hxm := GeomHPolytope.mem_faceSet_iff.mp hx
      have heq := le_antisymm hle (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hxm.1 g)
      exact Metric.self_subset_thickening (half_pos hr₁_pos) (P.faceSet τ')
        (GeomHPolytope.mem_faceSet_iff.mpr ⟨hxm.1, fun f hf ↦ (Finset.mem_insert.mp hf).elim
          (fun h ↦ h ▸ by rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at heq)
          (hxm.2 f)⟩)
  let N_u : ℝ := ‖u_g g‖ + 1
  have hNu_pos : 0 < N_u := by positivity
  let b : ℝ :=
    min (b_sl / 4) (min (δ₂ / 3) (min (r₁ / 3) (min (r₀ / (3 * N_u)) (r₀ / (3 * M')))))
  refine ⟨b, lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))), fun ε hε_pos hε_le ↦ ?_⟩
  have h4ε_le : 4 * ε ≤ b_sl := by linarith [hε_le.trans (min_le_left _ _)]
  have h2ε_lt_δ₂ : 2 * ε < δ₂ := by
    linarith [hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have h2ε_Nu : 2 * ε * N_u < r₀ := by
    nlinarith [(le_div_iff₀ (show 0 < 3 * N_u by positivity)).mp (hε_le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))))]
  have h2ε_M' : 2 * ε * M' < r₀ := by
    nlinarith [(le_div_iff₀ (show 0 < 3 * M' by positivity)).mp (hε_le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))))]
  let U_O : Set (Fin n → ℝ) :=
    V τ ∩ (Metric.thickening (r₁ / 2) (P.faceSet τ') ∪ {x | 3 * ε < P.slack x g}) ∩
      {x | -(ε / 2) < P.slack x g}
  have hU_O_open : IsOpen U_O :=
    ((hIH.open_nhd τ hτ hτ_card).inter (Metric.isOpen_thickening.union
      (isOpen_lt continuous_const (contDiff_slack_coord P g).continuous))).inter
      (isOpen_lt continuous_const (contDiff_slack_coord P g).continuous)
  have hU_O_face : P.faceSet τ ⊆ U_O := fun x hx ↦
    ⟨⟨hIH.face_subset τ hτ hτ_card hx,
      if hle : P.slack x g ≤ 3 * ε then Or.inl (hb_sl x hx (hle.trans (by linarith)))
      else Or.inr (lt_of_not_ge hle)⟩,
     by change -(ε / 2) < P.slack x g
        linarith [GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr
          (GeomHPolytope.mem_faceSet_iff.mp hx).1 g]⟩
  have hcont_diff : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦
      ∑ f ∈ τ \ σ, p.2 f • e τ f p.1) (U_O ×ˢ Set.univ) :=
    continuousOn_finset_sum' fun f hf ↦
      ((continuous_apply f).comp continuous_snd).continuousOn.smul
        (((hIH.contDiff τ hτ hτ_card f (Finset.sdiff_subset hf)).continuousOn.mono
          (inter_subset_left.trans inter_subset_left)).comp continuousOn_fst fun _ hp ↦ hp.1)
  obtain ⟨O, δ_tube, hO_open, hO_face, hO_sub, hδ_tube_pos, hO_prop⟩ :=
    exists_tube_nhds_on_finset (τ \ σ)
      (Φ := fun x s ↦ (x + ∑ f ∈ τ \ σ, s f • u₁ f, ∑ f ∈ τ \ σ, s f • e τ f x,
        P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g - P.slack x g))
      (hP.isCompact_faceSet τ) hU_O_open hU_O_face
      (hWtilde₁_open.prod
        ((Metric.isOpen_ball : IsOpen (Metric.ball (0 : Fin n → ℝ) (r₁ / 2))).prod
         (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℝ) (ε / 2)))))
      ((continuousOn_fst.add (continuousOn_finset_sum' fun f _ ↦
        ((continuous_apply f).comp continuous_snd).continuousOn.smul continuousOn_const)).prodMk
        (hcont_diff.prodMk (((contDiff_slack_coord P g).continuous.comp_continuousOn
          (continuousOn_fst.add hcont_diff)).sub
          ((contDiff_slack_coord P g).continuous.comp_continuousOn continuousOn_fst))))
      (fun x hx ↦ ⟨by simpa using hWtilde₁_face hx,
        ⟨by simpa using Metric.mem_ball_self (x := (0 : Fin n → ℝ)) (half_pos hr₁_pos),
         by simpa using Metric.mem_ball_self (x := (0 : ℝ)) (half_pos hε_pos)⟩⟩)
      fun x _ s₁ s₂ h ↦ by
        have hsu : ∑ f ∈ τ \ σ, s₁ f • u₁ f = ∑ f ∈ τ \ σ, s₂ f • u₁ f :=
          Finset.sum_congr rfl fun f hf ↦ by rw [h f hf]
        have hse : ∑ f ∈ τ \ σ, s₁ f • e τ f x = ∑ f ∈ τ \ σ, s₂ f • e τ f x :=
          Finset.sum_congr rfl fun f hf ↦ by rw [h f hf]
        rw [hsu, hse]
  let N_sum : ℝ := ∑ f ∈ τ \ σ, ‖u₁ f‖ + 1
  have hNsum_pos : 0 < N_sum := by positivity
  let δ : ℝ := min δ_tube (min δ₁ (r₀ / N_sum))
  have hδ_pos : 0 < δ := lt_min hδ_tube_pos (lt_min hδ₁_pos (by positivity))
  refine ⟨O, δ, hO_open, hO_face, fun _ hx ↦ (hO_sub hx).1.1, hδ_pos,
    fun x hx s hs hslack_y ↦ ?_⟩
  have hxUO : x ∈ U_O := hO_sub hx.1
  have htube := hO_prop x hx.1 s fun f hf ↦ (hs f hf).trans_le (min_le_left _ _)
  let y : Fin n → ℝ := x + ∑ f ∈ τ \ σ, s f • e τ f x
  have hdiff_sl : |P.slack y g - P.slack x g| < ε / 2 := by
    have hbnd := htube.2.2; rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hbnd
  have hy_abs_g : |P.slack y g| < 2 * ε :=
    abs_lt.mpr ⟨by linarith [show -(ε / 2) < P.slack x g from hxUO.2, (abs_lt.mp hdiff_sl).1],
      hslack_y⟩
  have hx_thick : x ∈ Metric.thickening (r₁ / 2) (P.faceSet τ') :=
    hxUO.1.2.elim id fun hgt ↦ by
      have hgt' : 3 * ε < P.slack x g := hgt
      exact False.elim (by linarith [(abs_lt.mp hdiff_sl).1, (abs_lt.mp hy_abs_g).2])
  have hyx_norm : ‖y - x‖ < r₁ / 2 := by
    have hbnd := htube.2.1; rw [Metric.mem_ball, dist_zero_right] at hbnd
    simpa [y, add_sub_cancel_left] using hbnd
  have hy_thick_r₁ : y ∈ Metric.thickening r₁ (P.faceSet τ') := by
    simpa [add_halves] using mem_thickening_of_norm_sub_lt hx_thick hyx_norm
  have hyU₀ : y ∈ U₀ :=
    hr₀_sub (Metric.thickening_mono (by linarith [hr₁_le_r₀]) _ hy_thick_r₁)
  have hyU₁ : y ∈ U₁ := hr₁_sub (Metric.thickening_mono (by linarith) _ hy_thick_r₁)
  refine ⟨hyU₀.1.1.1, ?_⟩
  have hy_sl : ∀ h ∈ τ, P.slack y h = if h ∈ τ \ σ then s h else 0 := fun h hh ↦
    slack_add_sum_dual
      (fun h' hh' f hf ↦ hIH.dual τ hτ hτ_card x hxUO.1.1 h' hh' f (Finset.sdiff_subset hf))
      hx.2 s hh
  have hy_aff_σ : y ∈ faceAffine P σ := fun h hh ↦ by
    rw [hy_sl h (hστ.subset hh),
      ite_eq_right_iff.mpr fun hc ↦ absurd hh (Finset.mem_sdiff.mp hc).2]
  obtain ⟨hy_decomp, _, _⟩ := hπ₂_decomp y ⟨hyU₁.1, hy_aff_σ⟩
  let w₁ : Fin n → ℝ := π₂ y
  have hw₁_range : w₁ ∈ V τ' ∩ faceAffine P τ' := hπ₂_range y hyU₁.1
  have hw₁_G : w₁ ∈ G_tgt := hyU₀.2.2
  have hsdiff_eq : τ' \ σ = insert g (τ \ σ) := by
    ext f; simp only [τ', Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun hτ ↦ Or.inr ⟨hτ, h2⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hg_not_σ⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
  have hg_not_sdiff : g ∉ τ \ σ := fun hc ↦ hg_not_τ (Finset.sdiff_subset hc)
  have hy_split : y = (w₁ + ∑ f ∈ τ \ σ, s f • e τ' f w₁) + P.slack y g • e τ' g w₁ := by
    conv_lhs => rw [hy_decomp]
    rw [hsdiff_eq, Finset.sum_insert hg_not_sdiff,
      Finset.sum_congr rfl fun f hf ↦ by
        rw [hy_sl f (Finset.sdiff_subset hf), ite_eq_left_iff.mpr (fun hc ↦ absurd hf hc)]]
    abel
  let y' : Fin n → ℝ := w₁ + ∑ f ∈ τ \ σ, s f • e τ' f w₁
  have hy'_aff : y' ∈ faceAffine P (insert g σ) := fun h hh ↦ by
    have hnot : h ∉ τ \ σ := fun hc ↦ (Finset.mem_insert.mp hh).elim
      (fun hhg ↦ hg_not_sdiff (hhg ▸ hc)) (Finset.mem_sdiff.mp hc).2
    rw [slack_add_sum_dual
      (fun h' hh' f hf ↦ hIH.dual τ' hτg hτ'_card w₁ hw₁_range.1 h' hh' f
        (Finset.mem_insert_of_mem (Finset.sdiff_subset hf))) hw₁_range.2 s (hσg_sub_τ' hh),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
  have hsdiff_σg : τ' \ insert g σ = τ \ σ := by
    ext f; simp only [τ', Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun heq ↦ h2 (Or.inl heq)), fun hc ↦ h2 (Or.inr hc)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun hc ↦ hc.elim (fun heq ↦ hg_not_τ (heq ▸ h1)) h2⟩⟩
  have hcoh₁_app : ∀ h ∈ insert g σ, e (insert g σ) h y' = e τ' h w₁ := fun h hh ↦ by
    simpa [y', hsdiff_σg] using (hcoh₁ w₁ ⟨hw₁_G.1.1, hw₁_range.2⟩ s fun f hf ↦ by
      rw [hsdiff_σg] at hf
      exact (hs f hf).trans_le ((min_le_right _ _).trans (min_le_left _ _))).2 h hh
  have hy'_Wtilde : y' + P.slack y g • u_g g ∈ Wtilde_g := by
    have hn1 : ‖P.slack y g • u_g g‖ < r₀ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |P.slack y g| * ‖u_g g‖ ≤ |P.slack y g| * N_u :=
          mul_le_mul_of_nonneg_left (by dsimp only [N_u]; linarith) (abs_nonneg _)
        _ < (2 * ε) * N_u := mul_lt_mul_of_pos_right hy_abs_g hNu_pos
        _ < r₀ := h2ε_Nu
    have hn2 : ‖P.slack y g • e τ' g w₁‖ < r₀ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |P.slack y g| * ‖e τ' g w₁‖ ≤ |P.slack y g| * M' :=
          mul_le_mul_of_nonneg_left (hM'_bnd w₁ hw₁_G.2) (abs_nonneg _)
        _ < (2 * ε) * M' := mul_lt_mul_of_pos_right hy_abs_g hM'_pos
        _ < r₀ := h2ε_M'
    have h1 : ‖(y' + P.slack y g • u_g g) - y‖ < 2 * r₀ := by
      have heq : (y' + P.slack y g • u_g g) - y =
          P.slack y g • u_g g - P.slack y g • e τ' g w₁ := by
        conv_lhs => rhs; rw [hy_split]
        dsimp only [y']; abel
      rw [heq]; exact (norm_sub_le _ _).trans_lt (by linarith)
    exact (hr₀_sub (Metric.thickening_mono (by linarith [hr₁_le_r₀]) (P.faceSet τ')
      (mem_thickening_of_norm_sub_lt hy_thick_r₁ h1))).1.1.2
  have hπg_y : π_g y = y' := by
    rw [show y = y' + P.slack y g • e (insert g σ) g y' by
      conv_lhs => rw [hy_split, ← hcoh₁_app g (Finset.mem_insert_self g σ)]]
    exact (hπ_g y' hy'_aff (P.slack y g) hy'_Wtilde).2
  let x' : Fin n → ℝ := w₁ + P.slack y g • e τ' g w₁
  have hx'_aff : x' ∈ faceAffine P τ := fun h hh ↦ by
    have hne : h ≠ g := fun heq ↦ hg_not_τ (heq ▸ hh)
    rw [slack_add_smul_dual (hIH.dual τ' hτg hτ'_card w₁ hw₁_range.1) hw₁_range.2
      (Finset.mem_insert_self g τ) (P.slack y g) (Finset.mem_insert_of_mem hh),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]
  have hsdiff_τ' : τ' \ τ = {g} := Finset.insert_sdiff_cancel hg_not_τ
  have hcoh₂_app : ∀ h ∈ τ, e τ h x' = e τ' h w₁ := fun h hh ↦ by
    simpa [x', hsdiff_τ'] using (hcoh₂ w₁ ⟨hw₁_G.1.2, hw₁_range.2⟩
      (fun f ↦ if f = g then P.slack y g else 0) fun f hf ↦ by
        rw [hsdiff_τ', Finset.mem_singleton] at hf; subst hf
        simpa using hy_abs_g.trans h2ε_lt_δ₂).2 h hh
  have hy_from_x' : y = x' + ∑ f ∈ τ \ σ, s f • e τ f x' := by
    rw [hy_split,
      Finset.sum_congr rfl fun f hf ↦ by rw [← hcoh₂_app f (Finset.sdiff_subset hf)]]
    dsimp only [x']; abel
  have hx'_in_Wtilde₁ : x' + ∑ f ∈ τ \ σ, s f • u₁ f ∈ Wtilde₁ := by
    have hn : ‖x' - w₁‖ < r₀ := by
      rw [show x' - w₁ = P.slack y g • e τ' g w₁ from by dsimp only [x']; abel,
        norm_smul, Real.norm_eq_abs]
      calc |P.slack y g| * ‖e τ' g w₁‖ ≤ |P.slack y g| * M' :=
          mul_le_mul_of_nonneg_left (hM'_bnd w₁ hw₁_G.2) (abs_nonneg _)
        _ < (2 * ε) * M' := mul_lt_mul_of_pos_right hy_abs_g hM'_pos
        _ < r₀ := h2ε_M'
    have hx'_thick : x' ∈ Metric.thickening (2 * r₀) (P.faceSet τ') := by
      simpa [show r₀ + r₀ = 2 * r₀ by ring] using mem_thickening_of_norm_sub_lt hyU₁.2 hn
    have hu_sum : ‖(x' + ∑ f ∈ τ \ σ, s f • u₁ f) - x'‖ < r₀ := by
      rw [add_sub_cancel_left]
      have h1 : ‖∑ f ∈ τ \ σ, s f • u₁ f‖ ≤ δ * ∑ f ∈ τ \ σ, ‖u₁ f‖ :=
        (norm_sum_le _ _).trans (by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f hf ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hs f hf).le (norm_nonneg _))
      calc ‖∑ f ∈ τ \ σ, s f • u₁ f‖ ≤ δ * ∑ f ∈ τ \ σ, ‖u₁ f‖ := h1
        _ < δ * N_sum := mul_lt_mul_of_pos_left (by dsimp only [N_sum]; linarith) hδ_pos
        _ ≤ (r₀ / N_sum) * N_sum :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hNsum_pos.le
        _ = r₀ := div_mul_cancel₀ _ hNsum_pos.ne'
    have hth := mem_thickening_of_norm_sub_lt hx'_thick hu_sum
    rw [show 2 * r₀ + r₀ = 3 * r₀ by ring] at hth
    exact (hr₀_sub (Metric.thickening_mono (by linarith) (P.faceSet τ') hth)).1.2
  have hx_eq_x' : x = x' := by
    rw [← (hπ₁_inj x hx.2 s htube.1).2, ← (hπ₁_inj x' hx'_aff s hx'_in_Wtilde₁).2, ← hy_from_x']
  intro h hh
  rw [hπg_y, hcoh₁_app h (Finset.mem_insert_of_mem hh), ← hcoh₂_app h (hστ.subset hh), ← hx_eq_x']

end DownwardInductionBase

end Papers.arxiv_2503_00446
