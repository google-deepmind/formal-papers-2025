module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.NonseparableGeometry

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Geometric Lemmas on Nonseparable Pairs (Section 3.1)

Core geometric lemmas on nonseparable pairs from Section 3.1, formalized under standard Lean
axioms (`arXiv:2512.07373v3`, `main.tex:1270-1417`). Concrete examples and counterexamples
(Example 3.3, Figures 3.1–3.3, and the $d = 3$ Lemma 3.6 counterexample) live in
`Papers.arxiv_2512_07373.PentagonExamples`, `Papers.arxiv_2512_07373.PentagonSubfigures`,
`Papers.arxiv_2512_07373.NonseparableExamples`, `Papers.arxiv_2512_07373.OctahedronExample`,
and `Papers.arxiv_2512_07373.Lemma36Counterexample`.

## Main declarations

- **Full-dimensional chamber characterization**: `topRegularCell_of_simplex_set`.
- **Lemma 3.4**: `exists_facet_of_cell_superset_iff_exists_simplex_facet`.
- **Lemma 3.5**: `existsUnique_facet_cone_mem_containingSimplices`, `simplexCorrespondenceFacet`,
  `simplexCorrespondence`, `simplexCorrespondence_spec`, `isFacet_simplexCorrespondenceFacet`,
  `polytopeVertices_simplexCorrespondence_subset`, `injective_simplexCorrespondence`,
  `card_containingSimplices_ge`.
- **Lemma 3.6 (repaired and interior joint-span forms)**:
  `affineDim_convexHull_biUnion_minimalFace_eq`,
  `affineDim_convexHull_biUnion_minimalFace_eq_of_mem_intrinsicInterior`,
  `affineDim_convexHull_biUnion_minimalFace_eq_of_le_two`,
  `mem_minimalFace_of_pos_convex_combo`, `subset_biUnion_minimalFace_of_pos_barycentric`,
  `span_minimalFace_sub_eq_vectorSpan`, `finrank_span_minimalFace_sub_eq_supportDim`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Lemma 3.4 (`main.tex:1270-1295`):
  `exists_facet_of_cell_superset_iff_exists_simplex_facet`.
- Lemma 3.5 (`main.tex:1299-1337`):
  `existsUnique_facet_cone_mem_containingSimplices`, `simplexCorrespondenceFacet`,
  `simplexCorrespondence`, `simplexCorrespondence_spec`, `injective_simplexCorrespondence`,
  `card_containingSimplices_ge`.
- Lemma 3.6 (`main.tex:1396-1417`):
  `affineDim_convexHull_biUnion_minimalFace_eq`,
  `affineDim_convexHull_biUnion_minimalFace_eq_of_mem_intrinsicInterior`,
  `affineDim_convexHull_biUnion_minimalFace_eq_of_le_two`,
  `subset_biUnion_minimalFace_of_pos_barycentric`, `finrank_span_minimalFace_sub_eq_supportDim`.

## Formalization notes

- In Lemma 3.6 (`main.tex:1396-1417`, `arXiv:2512.07373v3`), the single-$b$
  full-dimension conclusion fails in dimension `d ≥ 3` when `dim Γ_{b,Δ} ≤ d - 2` (witnessed
  by `exists_counterexample_lemma_dimensionality_fin_three` in `Lemma36Counterexample`), and holds
  for any $b \in \mathcal{A}_- \cap \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ under the
  codimension hypothesis `d ≤ dim Γ_{b,Δ} + 1` (`affineDim_convexHull_biUnion_minimalFace_eq`),
  when `b ∈ relint(D)` (`affineDim_convexHull_biUnion_minimalFace_eq_of_mem_intrinsicInterior`),
  or when `d ≤ 2` (`affineDim_convexHull_biUnion_minimalFace_eq_of_le_two`), while the joint span
  over `b ∈ Aneg` with positive barycentric coverage holds in all dimensions whenever
  $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$
  (`span_minimalFace_sub_eq_vectorSpan`, `finrank_span_minimalFace_sub_eq_supportDim`).
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Polyhedral, barycentric, and dimension-reduction helpers -/

section Helpers

private lemma supportHull_mono_local {n : ℕ} {A B : Finset (Fin n → ℝ)} (h : A ⊆ B) :
    supportHull A ⊆ supportHull B := by
  rw [supportHull_def, supportHull_def]; exact convexHull_mono (Finset.coe_subset.mpr h)

private lemma affineSpan_eq_of_le_of_affineDim_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hAne : A.Nonempty)
    (hle : affineSpan ℝ A ≤ affineSpan ℝ B) (hdim : Convex.affineDim A = Convex.affineDim B) :
    affineSpan ℝ A = affineSpan ℝ B := by
  obtain ⟨x, hxA⟩ := hAne
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨x, subset_affineSpan ℝ A hxA, hle (subset_affineSpan ℝ A hxA)⟩
  have hdir := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at hdir ⊢
  exact Submodule.eq_of_le_of_finrank_eq hdir hdim

private lemma affineDim_le_of_affineSpan_le_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hle : affineSpan ℝ A ≤ affineSpan ℝ B) :
    Convex.affineDim A ≤ Convex.affineDim B := by
  have h := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at h; exact Submodule.finrank_mono h

private lemma affineSpan_eq_top_of_affineDim_eq {n : ℕ} {P : Set (Fin n → ℝ)} (hPne : P.Nonempty)
    (hdim : Convex.affineDim P = n) : affineSpan ℝ P = ⊤ := by
  obtain ⟨x, hx⟩ := hPne
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨x, subset_affineSpan ℝ P hx, trivial⟩
  rw [direction_affineSpan, AffineSubspace.direction_top]
  exact Submodule.eq_top_of_finrank_eq
    (by rw [← Convex.affineDim_def, Module.finrank_fin_fun]; exact hdim)

private lemma interior_eq_intrinsicInterior_of_affineDim_eq {n : ℕ} {P : Set (Fin n → ℝ)}
    (hPne : P.Nonempty) (hdim : Convex.affineDim P = n) :
    interior P = intrinsicInterior ℝ P := by
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_eventually,
    affineSpan_eq_top_of_affineDim_eq hPne hdim, mem_interior_iff_mem_nhds]
  exact ⟨fun hx ↦ ⟨trivial, Filter.Eventually.mono hx fun y hy _ ↦ hy⟩,
    fun ⟨_, hev⟩ ↦ Filter.Eventually.mono hev fun y hy ↦ hy trivial⟩

private lemma exists_linearMap_ker_of_notMem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) {u : E} (hu : u ∉ W) :
    ∃ φ : E →ₗ[ℝ] ℝ, W ≤ LinearMap.ker φ ∧ φ u = 1 := by
  obtain ⟨g, hgu, hgW⟩ := Submodule.exists_le_ker_of_notMem hu
  refine ⟨(g u)⁻¹ • g, fun w hw ↦ ?_, by simp [hgu]⟩
  rw [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul, LinearMap.mem_ker.mp (hgW hw), mul_zero]

private lemma subset_affineHyperplane_of_affineSpan_le {n : ℕ} {S T : Set (Fin n → ℝ)}
    {v : Fin n → ℝ} {w : ℝ} {y₀ : Fin n → ℝ} (hy₀T : y₀ ∈ T)
    (hTH : T ⊆ affineHyperplane v w) (hST : affineSpan ℝ S ≤ affineSpan ℝ T) :
    S ⊆ affineHyperplane v w := fun x hxS ↦ by
  have hvsub : x - y₀ ∈ vectorSpan ℝ T := by
    rw [← direction_affineSpan ℝ T]
    exact AffineSubspace.vsub_mem_direction (hST (subset_affineSpan ℝ S hxS))
      (subset_affineSpan ℝ T hy₀T)
  have h0 : ∑ i : Fin n, (x - y₀) i * v i = 0 := by
    rw [vectorSpan_def] at hvsub
    refine Submodule.span_induction (p := fun z _ ↦ ∑ i, z i * v i = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; linarith)
      (fun _ _ _ ha ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]) hvsub
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simp only [vsub_eq_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linarith [mem_affineHyperplane_iff.mp (hTH hp), mem_affineHyperplane_iff.mp (hTH hq)]
  rw [mem_affineHyperplane_iff]
  have hy₀H := mem_affineHyperplane_iff.mp (hTH hy₀T)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h0; linarith

private lemma exists_barycentric_coords_local {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) :
    ∃ f : ↥V → (Fin n → ℝ) →ᴬ[ℝ] ℝ, (∀ u : ↥V, f u u.1 = 1) ∧
      (∀ u w : ↥V, u ≠ w → f u w.1 = 0) ∧
      (∀ z ∈ affineSpan ℝ (V : Set (Fin n → ℝ)),
        ∑ u : ↥V, f u z = 1 ∧ ∑ u : ↥V, f u z • u.1 = z) ∧
      (∀ z, z ∈ supportHull V ↔ z ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) ∧ ∀ u : ↥V, 0 ≤ f u z) ∧
      (∀ z, z ∈ intrinsicInterior ℝ (supportHull V) ↔
        z ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) ∧ ∀ u : ↥V, 0 < f u z) := by
  obtain ⟨f, hf, hfi, hfj⟩ := hV.exists_continuousAffineMap_apply_affineCombination
  have hrng : Set.range (Subtype.val : ↥V → (Fin n → ℝ)) = (V : Set _) := Subtype.range_coe
  have hsp {z : Fin n → ℝ} (hz : z ∈ affineSpan ℝ (V : Set (Fin n → ℝ))) :
      ∑ u : ↥V, f u z = 1 ∧ ∑ u : ↥V, f u z • u.1 = z := by
    rw [← hrng] at hz
    obtain ⟨w, hw1, hweq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz
    subst hweq; simp_rw [hf w hw1]
    exact ⟨hw1, (Finset.univ.affineCombination_eq_linear_combination _ _ hw1).symm⟩
  have hnn {u : ↥V} {z : Fin n → ℝ} (hz : z ∈ supportHull V) : 0 ≤ f u z := by
    rw [supportHull_def] at hz
    refine convexHull_min (fun a ha ↦ ?_) ((convex_Ici 0).affine_preimage (f u).toAffineMap) hz
    by_cases hau : (⟨a, ha⟩ : ↥V) = u
    · subst hau; simp [hfi]
    · simp [hfj u ⟨a, ha⟩ (Ne.symm hau)]
  refine ⟨f, hfi, hfj, fun z hz ↦ hsp hz, fun z ↦ ⟨fun hz ↦
      ⟨by rw [← affineSpan_convexHull, ← supportHull_def]; exact subset_affineSpan ℝ _ hz,
       fun u ↦ hnn hz⟩, fun ⟨hz, h0⟩ ↦ ?_⟩, fun z ↦ ?_⟩
  · obtain ⟨hsum, hlin⟩ := hsp hz
    rw [supportHull_def, ← hrng, ← hlin,
      ← Finset.univ.affineCombination_eq_linear_combination Subtype.val _ hsum]
    exact affineCombination_mem_convexHull (fun u _ ↦ h0 u) hsum
  · conv_lhs => rw [supportHull_def, ← hrng, hV.mem_intrinsicInterior_convexHull_iff]
    exact ⟨fun ⟨w, hw0, hw1, hweq⟩ ↦ by
        subst hweq; exact ⟨by rw [← hrng]; exact affineCombination_mem_affineSpan hw1 Subtype.val,
          fun u ↦ by rw [hf w hw1 u]; exact hw0 u⟩,
      fun ⟨hz, hpos⟩ ↦ ⟨fun u ↦ f u z, hpos, (hsp hz).1,
        (Finset.univ.affineCombination_eq_linear_combination _ _ (hsp hz).1).trans (hsp hz).2⟩⟩

private lemma disjoint_interior_of_dot_sep {n : ℕ} {D Δ : Set (Fin n → ℝ)}
    {v : Fin n → ℝ} {α : ℝ} (hv : v ≠ 0)
    (hD : ∀ x ∈ D, ∑ i, x i * v i ≤ α) (hΔ : ∀ y ∈ Δ, α ≤ ∑ i, y i * v i) :
    Disjoint (interior D) (interior Δ) := Set.disjoint_left.mpr fun x hxD hxΔ ↦ by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hi₀ : v i₀ ≠ 0 := by simpa using hi₀
  have ho := (isOpen_interior.inter isOpen_interior).mem_nhds ⟨hxD, hxΔ⟩
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp ho
  let δ : ℝ := (r / 2) * (if 0 < v i₀ then 1 else -1)
  have hδn : ‖δ • Pi.single i₀ (1 : ℝ)‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
    have habs : |δ| = r / 2 := by
      dsimp [δ]; split_ifs <;> simp [abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have hmem : x + δ • Pi.single i₀ 1 ∈ interior D ∩ interior Δ :=
    hr (by simpa [Metric.mem_ball, dist_eq_norm] using hδn)
  have hle₁ := hΔ _ (interior_subset hmem.2)
  have hle₂ := hD _ (interior_subset hmem.1)
  have hdot_eq : ∑ i : Fin n, (x + δ • (Pi.single i₀ (1 : ℝ) : Fin n → ℝ)) i * v i =
      (∑ i : Fin n, x i * v i) + δ * v i₀ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have h1 : α ≤ ∑ i, x i * v i := hΔ x (interior_subset hxΔ)
  have h2 : ∑ i, x i * v i ≤ α := hD x (interior_subset hxD)
  rw [hdot_eq, le_antisymm h2 h1] at hle₁ hle₂
  have hpos : 0 < δ * v i₀ := by
    dsimp [δ]; split_ifs with hp
    · nlinarith
    · have hn : v i₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) hi₀
      nlinarith
  linarith

/-- A full-dimensional simplex chamber `⋂ Δ ∈ S, Δ` containing an interior witness `p_star` and
strictly hyperplane-separated from every `Δ ∈ dSimplices Apos \ S` belongs to
`topRegularCells Apos` with `containingSimplices Apos (⋂ Δ ∈ S, Δ) = S`, under standard Lean
axioms. -/
theorem topRegularCell_of_simplex_set {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {S : Finset (Set (Fin n → ℝ))} (hSne : S.Nonempty) (hSsub : S ⊆ dSimplices Apos)
    (hfull : supportDim Apos = n) {p_star : Fin n → ℝ} (hp : p_star ∈ ⋂ Δ ∈ S, interior Δ)
    (hsep : ∀ Δ ∈ dSimplices Apos, Δ ∉ S →
      ∃ (v : Fin n → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ ⋂ Γ ∈ S, Γ, ∑ i, x i * v i ≤ α) ∧ (∀ y ∈ Δ, α ≤ ∑ i, y i * v i)) :
    (⋂ Δ ∈ S, Δ) ∈ topRegularCells Apos ∧ containingSimplices Apos (⋂ Δ ∈ S, Δ) = S := by
  classical
  set D := ⋂ Δ ∈ S, Δ
  have hpD : p_star ∈ D := mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hp Δ hΔ)
  have hDconv : Convex ℝ D :=
    convex_iInter₂ fun Δ hΔ ↦ (isPolytope_of_mem_dSimplices (hSsub hΔ)).convex
  obtain ⟨Δ₀, hΔ₀⟩ := hSne
  have hDsub : D ⊆ supportHull Apos :=
    (biInter_subset_of_mem hΔ₀).trans (subset_supportHull_of_mem_dSimplices (hSsub hΔ₀))
  have hp_intD : p_star ∈ interior D := by
    have hsub : (⋂ Δ ∈ S, interior Δ) ⊆ D := fun y hy ↦
      mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hy Δ hΔ)
    exact interior_maximal hsub (isOpen_biInter_finset fun _ _ ↦ isOpen_interior) hp
  have hDdim : Convex.affineDim D = supportDim Apos := by
    refine le_antisymm (supportDim_def Apos ▸ Convex.affineDim_mono hDsub) ?_
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp_intD)
    have hdir : AffineSubspace.direction (affineSpan ℝ D) = ⊤ := by
      rw [direction_affineSpan, eq_top_iff]; intro v _
      rcases eq_or_ne v 0 with rfl | hv
      · exact zero_mem _
      · let s : ℝ := (r / 2) / ‖v‖
        have hs0 : s ≠ 0 := div_ne_zero (half_pos hr0).ne' (norm_ne_zero_iff.mpr hv)
        have hmem : p_star + s • v ∈ D := interior_subset <| hr <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (half_pos hr0) (norm_pos_iff.mpr hv)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
          linarith
        have hvsub : s • v ∈ vectorSpan ℝ D := by
          simpa only [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem hpD
        simpa [hs0] using (vectorSpan ℝ D).smul_mem s⁻¹ hvsub
    rw [Convex.affineDim_def, ← direction_affineSpan, hdir, finrank_top,
      Module.finrank_fin_fun, hfull]
  have hint_eq := interior_eq_intrinsicInterior_of_affineDim_eq ⟨p_star, hpD⟩ (hDdim.trans hfull)
  have hp_int : p_star ∈ intrinsicInterior ℝ D := hint_eq ▸ hp_intD
  have hcont : containingSimplices Apos D = S := by
    ext Δ; rw [mem_containingSimplices_iff]; refine ⟨fun ⟨hΔs, hsub⟩ ↦ ?_, fun hΔ ↦ ⟨hSsub hΔ, ?_⟩⟩
    · by_contra hnot; obtain ⟨v, α, hv, hDv, hΔv⟩ := hsep Δ hΔs hnot
      have hΔint := interior_eq_intrinsicInterior_of_affineDim_eq (nonempty_of_mem_dSimplices hΔs)
        ((affineDim_of_mem_dSimplices hΔs).trans hfull)
      exact Set.disjoint_left.mp (disjoint_interior_of_dot_sep hv hDv hΔv)
        (hint_eq ▸ hp_int) (hΔint ▸ hsub hp_int)
    · have hΔs := hSsub hΔ
      rw [← interior_eq_intrinsicInterior_of_affineDim_eq (nonempty_of_mem_dSimplices hΔs)
        ((affineDim_of_mem_dSimplices hΔs).trans hfull), ← hint_eq]
      exact interior_mono (biInter_subset_of_mem hΔ)
  have hdich : ∀ Δ ∈ dSimplices Apos, intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ ∨
      Disjoint (intrinsicInterior ℝ D) (intrinsicInterior ℝ Δ) := fun Δ hΔ ↦ by
    by_cases hΔS : Δ ∈ S
    · exact Or.inl (mem_containingSimplices_iff.mp (hcont ▸ hΔS)).2
    · obtain ⟨v, α, hv, hDv, hΔv⟩ := hsep Δ hΔ hΔS
      have hΔint := interior_eq_intrinsicInterior_of_affineDim_eq (nonempty_of_mem_dSimplices hΔ)
        ((affineDim_of_mem_dSimplices hΔ).trans hfull)
      rw [← hint_eq, ← hΔint]; exact Or.inr (disjoint_interior_of_dot_sep hv hDv hΔv)
  exact ⟨mem_topRegularCells_iff_simplex_chamber.mpr
    ⟨hDconv, ⟨p_star, hpD⟩, hDsub, hDdim, hdich, by rw [hcont]⟩, hcont⟩

end Helpers

/-! ### 2. Lemma 3.4: Facet containment equivalence for nonseparable pairs -/

section Lemma34

private lemma exists_isFacet_of_affineDim_pos {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Convex.IsPolytope P) (hPne : P.Nonempty) (hdim : 1 ≤ Convex.affineDim P) :
    ∃ Γ : Set (Fin n → ℝ), Convex.IsFacet P Γ := by
  have hext : (P.extremePoints ℝ).Nonempty := by_contra fun hemp ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc := hP.convexHull_extremePoints; rw [hemp, convexHull_empty] at hc
    exact hPne.ne_empty hc
  obtain ⟨v, hv⟩ := hext
  exact (Convex.exists_isFacet_superset hP
    ((hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv))
    (singleton_nonempty v) fun heq ↦ by
      have := congrArg Convex.affineDim heq; rw [Convex.affineDim_singleton] at this; omega).imp
    fun _ h ↦ h.1

private lemma exists_facet_of_cell_superset_iff_exists_simplex_facet_fullDim {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim Apos)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D) :
    (∃ Γ_D : Set (Fin n → ℝ), Convex.IsFacet D Γ_D ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_D) ↔
      ∃ Δ ∈ containingSimplices Apos D, ∃ Γ_Δ : Set (Fin n → ℝ),
        Convex.IsFacet Δ Γ_Δ ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_Δ := by
  classical
  have hfull' : supportDim Apos = n := isFullDim_iff.mp hfull
  obtain ⟨_, hDne, _, hDdim, _, hDeq⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hDpoly := (isPolyhedralSubdivision_commonRegularRefinement Apos).isPolytope_of_mem
    (mem_topRegularCells_iff.mp hD).1
  have hDn : Convex.affineDim D = n := hDdim.trans hfull'
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨fun ⟨_, h, _⟩ ↦ by have := h.2.2.2; rw [hDn] at this; omega,
      fun ⟨Δ, hΔ, _, h, _⟩ ↦ by
        have := h.2.2.2
        have hΔd := affineDim_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1
        rw [hΔd.trans hfull'] at this; omega⟩
  rcases Aneg.eq_empty_or_nonempty with rfl | hAne
  · obtain ⟨Γ_D, hΓD⟩ := exists_isFacet_of_affineDim_pos hDpoly hDne (by omega)
    obtain ⟨Δ, hΔ⟩ := containingSimplices_nonempty hD
    have hΔs := (mem_containingSimplices_iff.mp hΔ).1
    obtain ⟨Γ_Δ, hΓΔ⟩ := exists_isFacet_of_affineDim_pos (isPolytope_of_mem_dSimplices hΔs)
      (nonempty_of_mem_dSimplices hΔs) (by rw [affineDim_of_mem_dSimplices hΔs, hfull']; omega)
    exact ⟨fun _ ↦ ⟨Δ, hΔ, Γ_Δ, hΓΔ, by simp⟩, fun _ ↦ ⟨Γ_D, hΓD, by simp⟩⟩
  refine ⟨fun ⟨Γ_D, hΓD, hAnegΓ⟩ ↦ ?_, fun ⟨Δ, hΔ, Γ_Δ, hΓΔ, hAnegΓ⟩ ↦ ?_⟩
  · have hD_int_eq := interior_eq_intrinsicInterior_of_affineDim_eq hDne hDn
    have hpt : ∀ z ∈ Γ_D, ∃ Δ ∈ containingSimplices Apos D, ∃ F : Set (Fin n → ℝ),
        Convex.IsFacet Δ F ∧ z ∈ F := fun z hz ↦ by
      have hz_noint : z ∉ interior D := fun h ↦
        hΓD.2.2.1 (IsExposed.eq_of_mem_intrinsicInterior hΓD.1 hz (hD_int_eq ▸ h))
      have hex_not : ∃ Δ ∈ containingSimplices Apos D, z ∉ interior Δ := by_contra fun hall ↦ by
        push Not at hall
        exact hz_noint (interior_maximal (fun w hw ↦ by
          rw [hDeq, mem_iInter₂]; exact fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hw Δ hΔ))
          (isOpen_biInter_finset fun _ _ ↦ isOpen_interior) (mem_iInter₂.mpr hall))
      obtain ⟨Δ, hΔ, hz_nointΔ⟩ := hex_not
      have hΔs := (mem_containingSimplices_iff.mp hΔ).1
      have hΔpoly := isPolytope_of_mem_dSimplices hΔs
      have hzΔ : z ∈ Δ := subset_of_mem_containingSimplices hDpoly hΔ (hΓD.1.subset hz)
      rw [interior_eq_intrinsicInterior_of_affineDim_eq (nonempty_of_mem_dSimplices hΔs)
        ((affineDim_of_mem_dSimplices hΔs).trans hfull')] at hz_nointΔ
      obtain ⟨F, hF, hMF⟩ := Convex.exists_isFacet_superset hΔpoly
        (Convex.isFace_minimalFace hΔpoly hzΔ) (Convex.minimalFace_nonempty Δ z)
        fun heq ↦ hz_nointΔ (heq ▸ Convex.mem_intrinsicInterior_minimalFace hΔpoly hzΔ)
      exact ⟨Δ, hΔ, F, hF, hMF (Convex.mem_minimalFace Δ z)⟩
    let 𝒜 : Finset (AffineSubspace ℝ (Fin n → ℝ)) :=
      (containingSimplices Apos D).attach.biUnion fun Δ ↦
        ((isPolytope_of_mem_dSimplices
          (mem_containingSimplices_iff.mp Δ.2).1).nonemptyFacesFinset.filter
          (Convex.IsFacet Δ.1 ·)).image fun F ↦ affineSpan ℝ (Γ_D ∩ F)
    have hcov : Γ_D ⊆ ⋃ A ∈ 𝒜, (A : Set (Fin n → ℝ)) := fun z hz ↦ by
      obtain ⟨Δ, hΔ, F, hF, hzF⟩ := hpt z hz
      have hΔpoly := isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1
      exact mem_iUnion₂.mpr ⟨affineSpan ℝ (Γ_D ∩ F), Finset.mem_biUnion.mpr ⟨⟨Δ, hΔ⟩,
        Finset.mem_attach _ _, Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr
          ⟨hΔpoly.mem_nonemptyFacesFinset_iff.mpr ⟨hF.1, hF.2.1⟩, hF⟩, rfl⟩⟩,
        subset_affineSpan ℝ _ ⟨hz, hzF⟩⟩
    have hnot_all : ¬ ∀ A ∈ 𝒜, ¬ affineSpan ℝ Γ_D ≤ A := fun hall ↦
      Convex.not_subset_biUnion_proper_affineSubspace
        hΓD.2.1 (hΓD.1.convex hDpoly.convex) 𝒜 hall hcov
    push Not at hnot_all
    obtain ⟨A, hA, hle⟩ := hnot_all
    obtain ⟨⟨Δ, hΔ⟩, _, hFA⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨F, hFmem, rfl⟩ := Finset.mem_image.mp hFA
    have hF : Convex.IsFacet Δ F := (Finset.mem_filter.mp hFmem).2
    have hΔn : Convex.affineDim Δ = n :=
      (affineDim_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1).trans hfull'
    have hspan_eq := affineSpan_eq_of_le_of_affineDim_eq hΓD.2.1
      (hle.trans (affineSpan_mono ℝ inter_subset_right))
      (by have := hΓD.2.2.2; have := hF.2.2.2; rw [hDn] at *; rw [hΔn] at *; omega)
    obtain ⟨v, w, hsuppF⟩ := exists_isSupportingHyperplane_of_isFace_ne hF.1 hF.2.1 hF.2.2.1
    obtain ⟨_, _, hF_inter, _⟩ := isSupportingHyperplane_iff.mp hsuppF
    obtain ⟨y₀, hy₀F⟩ := hF.2.1
    have hΓH := subset_affineHyperplane_of_affineSpan_le
      hy₀F (fun _ hx ↦ (hF_inter ▸ hx).2) hspan_eq.le
    exact ⟨Δ, hΔ, F, hF, hAnegΓ.trans fun x hx ↦
      hF_inter ▸ ⟨subset_of_mem_containingSimplices hDpoly hΔ (hΓD.1.subset hx), hΓH hx⟩⟩
  · obtain ⟨v, w, hsuppΓ⟩ :=
      exists_isSupportingHyperplane_of_isFace_ne hΓΔ.1 hΓΔ.2.1 hΓΔ.2.2.1
    obtain ⟨_, _, hΓ_inter, hΔpos⟩ := isSupportingHyperplane_iff.mp hsuppΓ
    have hDΔ := subset_of_mem_containingSimplices hDpoly hΔ
    let F : Set (Fin n → ℝ) := D ∩ affineHyperplane v w
    have hAnegF : (Aneg : Set (Fin n → ℝ)) ⊆ F := fun b hb ↦ ⟨hAnegD hb, (hΓ_inter ▸ hAnegΓ hb).2⟩
    obtain ⟨b₀, hb₀⟩ := hAne
    have hFD : F ≠ D := fun heq ↦ by
      obtain ⟨x₀, hx₀D⟩ := hDne.intrinsicInterior hDpoly.convex
      have hx₀F : x₀ ∈ F := heq ▸ intrinsicInterior_subset hx₀D
      exact hΓΔ.2.2.1 (IsExposed.eq_of_mem_intrinsicInterior hΓΔ.1
        (hΓ_inter ▸ ⟨hDΔ hx₀F.1, hx₀F.2⟩) ((mem_containingSimplices_iff.mp hΔ).2 hx₀D))
    obtain ⟨Γ_D, hΓD, hFΓ⟩ := Convex.exists_isFacet_superset hDpoly
      (isFace_inter_affineHyperplane (hDΔ.trans hΔpos)) ⟨b₀, hAnegF hb₀⟩ hFD
    exact ⟨Γ_D, hΓD, hAnegF.trans hFΓ⟩

private lemma facet_superset_project_iff {d n : ℕ} (hd : d ≤ n)
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {Aneg : Finset (Fin n → ℝ)}
    {Aneg' : Finset (Fin d → ℝ)} (hAneg' : Aneg' = (Aneg.image ψ).image (projFinLE hd))
    (hneg0 : ∀ y ∈ Aneg.image ψ, ∀ i : Fin n, d ≤ i.1 → y i = 0)
    {P : Set (Fin n → ℝ)} {P' : Set (Fin d → ℝ)} (hP : ψ '' P = embedFinLE hd '' P') :
    (∃ Γ : Set (Fin n → ℝ), Convex.IsFacet P Γ ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ) ↔
      ∃ Γ' : Set (Fin d → ℝ), Convex.IsFacet P' Γ' ∧ (Aneg' : Set (Fin d → ℝ)) ⊆ Γ' := by
  subst hAneg'
  refine ⟨fun ⟨Γ, hΓ, hAnegΓ⟩ ↦ ⟨projFinLE hd '' (ψ '' Γ), ?_, fun y hy ↦ ?_⟩,
      fun ⟨Γ', hΓ', hAnegΓ'⟩ ↦ ⟨ψ.symm '' (embedFinLE hd '' Γ'), ?_, fun b hb ↦ ?_⟩⟩
  · have hΓ_emb : embedFinLE hd '' (projFinLE hd '' (ψ '' Γ)) = ψ '' Γ := Subset.antisymm
      (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          obtain ⟨u, _, rfl⟩ := hP ▸ (hΓ.1.image_affineEquiv ψ).subset hy
          rwa [projFinLE_embedFinLE])
      (fun x hx ↦ by
        obtain ⟨u, _, rfl⟩ := hP ▸ (hΓ.1.image_affineEquiv ψ).subset hx
        exact ⟨projFinLE hd (embedFinLE hd u), ⟨embedFinLE hd u, hx, rfl⟩,
          by rw [projFinLE_embedFinLE]⟩)
    have hfac := hΓ.image_affineEquiv ψ
    rwa [← isFacet_image_embedFinLE_iff hd, ← hP, hΓ_emb]
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨ψ b, ⟨b, hAnegΓ hb, rfl⟩, rfl⟩
  · have h2 := (by rw [hP, isFacet_image_embedFinLE_iff hd]; exact hΓ' :
      Convex.IsFacet (ψ '' P) (embedFinLE hd '' Γ')).image_affineEquiv ψ.symm
    rwa [← Set.image_comp,
      show (ψ.symm ∘ ψ : (Fin n → ℝ) → (Fin n → ℝ)) = id from funext ψ.symm_apply_apply,
      Set.image_id] at h2
  · refine ⟨embedFinLE hd (projFinLE hd (ψ b)), ⟨_, hAnegΓ'
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb)), rfl⟩, ?_⟩
    rw [embedFinLE_projFinLE_of_coord_zero hd (hneg0 (ψ b) (Finset.mem_image_of_mem _ hb))]
    exact ψ.symm_apply_apply b

/-- **Lemma 3.4** (`main.tex:1270-1295`): for a
nonseparable pair $(\mathcal{A}_+, \mathcal{A}_-)$ with $\mathcal{A}_- \subseteq D \in
\mathcal{F}_d(\mathcal{A}_+)$, $\mathcal{A}_-$ is contained in a facet of $D$ if and only if
$\mathcal{A}_-$ is contained in a facet of some simplex $\Delta \in \Lambda(\mathcal{A}_+, D)$,
under standard Lean axioms. -/
theorem exists_facet_of_cell_superset_iff_exists_simplex_facet {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D) :
    (∃ Γ_D : Set (Fin n → ℝ), Convex.IsFacet D Γ_D ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_D) ↔
      ∃ Δ ∈ containingSimplices Apos D, ∃ Γ_Δ : Set (Fin n → ℝ),
        Convex.IsFacet Δ Γ_Δ ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_Δ := by
  classical
  set d := supportDim Apos
  have hd : d ≤ n := supportDim_le n Apos
  obtain ⟨ψ, hψ0, hfull_raw⟩ := exists_affineEquiv_coord_zero_of_supportDim Apos
  have hpos_img0 : ∀ x ∈ Apos.image ψ, ∀ i : Fin n, d ≤ i.1 → x i = 0 := fun x hx i hi ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact hψ0 a ha i hi
  have hneg_img0 : ∀ y ∈ Aneg.image ψ, ∀ i : Fin n, d ≤ i.1 → y i = 0 := fun y hy i hi ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hb_hull : b ∈ supportHull Apos := (isNonseparable_iff.mp hns).2.1 hb
    have hψb : ψ b ∈ convexHull ℝ ((Apos.image ψ : Finset _) : Set (Fin n → ℝ)) := by
      rw [Finset.coe_image]
      change ψ.toAffineMap b ∈ convexHull ℝ (ψ.toAffineMap '' (Apos : Set (Fin n → ℝ)))
      rw [← ψ.toAffineMap.image_convexHull]; exact ⟨b, supportHull_def Apos ▸ hb_hull, rfl⟩
    exact convexHull_min (fun z hz ↦ hpos_img0 z hz i hi)
      ((convex_singleton 0).linear_preimage (LinearMap.proj i)) hψb
  let Apos' : Finset (Fin d → ℝ) := (Apos.image ψ).image (projFinLE hd)
  let Aneg' : Finset (Fin d → ℝ) := (Aneg.image ψ).image (projFinLE hd)
  have hfull : IsFullDim Apos' := by
    rwa [show Apos' = Apos.image (fun a ↦ projFinLE hd (ψ a)) by ext y; simp [Apos']]
  have hD_img : ψ '' D ∈ topRegularCells (Apos.image ψ) :=
    topRegularCells_image_affineEquiv ψ Apos ▸ Finset.mem_image_of_mem _ hD
  rw [topRegularCells_project hd hpos_img0] at hD_img
  obtain ⟨D', hD', hD'_eq⟩ := Finset.mem_image.mp hD_img
  have hD_eq : ψ '' D = embedFinLE hd '' D' := hD'_eq.symm
  have hAnegD' : (Aneg' : Set (Fin d → ℝ)) ⊆ D' := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    have hψb : ψ b ∈ embedFinLE hd '' D' := hD_eq ▸ ⟨b, hAnegD hb, rfl⟩
    obtain ⟨y', hy'D, hy'eq⟩ := hψb
    rwa [← hy'eq, projFinLE_embedFinLE]
  have hcont_eq : containingSimplices (Apos.image ψ) (ψ '' D) =
      (containingSimplices Apos' D').image (Set.image (embedFinLE hd)) :=
    hD_eq ▸ containingSimplices_project hd hpos_img0 D'
  have hrhs : (∃ Δ ∈ containingSimplices Apos D, ∃ Γ_Δ : Set (Fin n → ℝ),
        Convex.IsFacet Δ Γ_Δ ∧ (Aneg : Set (Fin n → ℝ)) ⊆ Γ_Δ) ↔
      ∃ Δ' ∈ containingSimplices Apos' D', ∃ Γ_Δ' : Set (Fin d → ℝ),
        Convex.IsFacet Δ' Γ_Δ' ∧ (Aneg' : Set (Fin d → ℝ)) ⊆ Γ_Δ' := by
    refine ⟨fun ⟨Δ, hΔ, hΓΔ⟩ ↦ ?_, fun ⟨Δ', hΔ', hΓΔ'⟩ ↦ ?_⟩
    · have hΔimg : ψ '' Δ ∈ containingSimplices (Apos.image ψ) (ψ '' D) :=
        containingSimplices_image_affineEquiv ψ Apos D ▸ Finset.mem_image_of_mem _ hΔ
      obtain ⟨Δ', hΔ', hΔ'_eq⟩ := Finset.mem_image.mp (hcont_eq ▸ hΔimg)
      exact ⟨Δ', hΔ', (facet_superset_project_iff hd ψ rfl hneg_img0 hΔ'_eq.symm).mp hΓΔ⟩
    · have hΔimg : embedFinLE hd '' Δ' ∈ containingSimplices (Apos.image ψ) (ψ '' D) :=
        hcont_eq ▸ Finset.mem_image_of_mem _ hΔ'
      rw [containingSimplices_image_affineEquiv] at hΔimg
      obtain ⟨Δ, hΔ, hΔ_eq⟩ := Finset.mem_image.mp hΔimg
      exact ⟨Δ, hΔ, (facet_superset_project_iff hd ψ rfl hneg_img0 hΔ_eq).mpr hΓΔ'⟩
  exact (facet_superset_project_iff hd ψ rfl hneg_img0 hD_eq).trans
    ((exists_facet_of_cell_superset_iff_exists_simplex_facet_fullDim hfull hD' hAnegD').trans
      hrhs.symm)

end Lemma34

/-! ### 3. Lemma 3.5: Simplex correspondence for nonseparable pairs -/

section Lemma35

private lemma affineIndependent_of_card_eq_affineDim_add_one {n d : ℕ}
    {W : Finset (Fin n → ℝ)} (hcard : W.card = d + 1)
    (hdim : Convex.affineDim (supportHull W) = d) :
    AffineIndependent ℝ (Subtype.val : ↥W → (Fin n → ℝ)) := by
  have h1 : Fintype.card ↥W = d + 1 := by simpa using hcard
  have hrng : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : ↥W → (Fin n → ℝ)))) = d := by
    have hset : Set.range (Subtype.val : ↥W → (Fin n → ℝ)) = (W : Set (Fin n → ℝ)) :=
      Subtype.range_coe
    rw [hset, ← Convex.affineDim_def, ← supportDim_eq_affineDim_coe, supportDim_def]; exact hdim
  exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ _ h1).mpr hrng

private lemma supportHull_insert_erase_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (V : Finset (Fin n → ℝ)) (a u : Fin n → ℝ) :
    convexHull ℝ (supportHull (V.erase u) ∪ {a}) = supportHull (insert a (V.erase u)) := by
  rw [supportHull_def, supportHull_def, Finset.coe_insert]
  exact Subset.antisymm
    (convexHull_min (union_subset (convexHull_mono (subset_insert a _))
      (singleton_subset_iff.mpr (subset_convexHull ℝ _ (mem_insert a _)))) (convex_convexHull ℝ _))
    (convexHull_mono (insert_subset (mem_union_right _ (mem_singleton a))
      ((subset_convexHull ℝ _).trans subset_union_left)))

private lemma sum_erase_two_eq_sum_coe {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {V : Finset (Fin n → ℝ)} {M : Type} [AddCommMonoid M]
    (u₀ u : ↥V) (F : ↥V → M) (hu₀ : F u₀ = 0) (hu : F u = 0) :
    ∑ z ∈ (V.erase u₀.1).erase u.1, (if hz : z ∈ V then F ⟨z, hz⟩ else 0) = ∑ w : ↥V, F w := by
  let G : (Fin n → ℝ) → M := fun z ↦ if hz : z ∈ V then F ⟨z, hz⟩ else 0
  rw [show ∑ w : ↥V, F w = ∑ z ∈ V, G z by
    rw [← Finset.sum_attach V G]; exact Finset.sum_congr rfl fun w _ ↦ by simp [G, w.2]]
  refine Finset.sum_subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    fun z hzV hnot ↦ ?_
  simp only [Finset.mem_erase, not_and_or, Decidable.not_not] at hnot
  rcases hnot with rfl | rfl | hfalse
  · dsimp [G]; simp [u.2, hu]
  · dsimp [G]; simp [u₀.2, hu₀]
  · exact absurd hzV hfalse

/-- **Lemma 3.5 (Unique facet cone)** (`main.tex:1299-1337`):
given $D \in \mathcal{F}_d(\mathcal{A}_+)$, a simplex $\Delta \in \Lambda(\mathcal{A}_+, D)$,
and a vector $a \in \mathcal{A}_+ \setminus \mathrm{vert}(\Delta)$, there exists a unique facet
$\Gamma$ of $\Delta$ such that $\mathrm{conv}(\Gamma \cup \{a\}) \in \Lambda(\mathcal{A}_+, D)$,
under standard Lean axioms. -/
theorem existsUnique_facet_cone_mem_containingSimplices {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    {a : Fin n → ℝ} (ha : a ∈ Apos) (ha_not : a ∉ polytopeVertices Δ) :
    ∃! Γ : Set (Fin n → ℝ), Convex.IsFacet Δ Γ ∧
      convexHull ℝ (Γ ∪ {a}) ∈ containingSimplices Apos D := by
  classical
  obtain ⟨hΔs, hDΔ_int⟩ := mem_containingSimplices_iff.mp hΔ
  obtain ⟨V, hVA, hVaff, hVcard, hV_eq⟩ := mem_dSimplices_iff.mp hΔs
  have haV : a ∉ V := fun ha_in ↦ ha_not
    (by rw [← hV_eq, polytopeVertices_supportHull_of_affineIndependent hVaff]; exact ha_in)
  have hdim_pos : 1 ≤ supportDim Apos := by_contra fun h0 ↦ by
    have hd0 : supportDim Apos = 0 := by omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (show V.card = 1 by omega)
    have hsub := Convex.affineDim_eq_zero_iff_subsingleton.mp (by rwa [← supportDim_def])
    exact haV ((hsub (subset_supportHull Apos ha) (subset_supportHull Apos
      (hVA (hv₀ ▸ Finset.mem_singleton_self _)))) ▸ hv₀ ▸ Finset.mem_singleton_self _)
  have hVcard2 : 2 ≤ V.card := by omega
  obtain ⟨hDconv, hDne, _, hDdim, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hVspan : affineSpan ℝ (V : Set (Fin n → ℝ)) = affineSpan ℝ (supportHull Apos) := by
    rw [← affineSpan_convexHull, ← supportHull_def]
    exact affineSpan_eq_of_le_of_affineDim_eq
      (hV_eq ▸ nonempty_of_mem_dSimplices hΔs) (affineSpan_mono ℝ (supportHull_mono_local hVA))
      (by rw [hV_eq, affineDim_of_mem_dSimplices hΔs, supportDim_def])
  have ha_span : a ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) :=
    hVspan ▸ subset_affineSpan ℝ _ (subset_supportHull Apos ha)
  obtain ⟨f, hfi, hfj, hsp, _, hint_V⟩ := exists_barycentric_coords_local hVaff
  let badSpans : Finset (AffineSubspace ℝ (Fin n → ℝ)) :=
    ((V ×ˢ V).filter fun p ↦ p.1 ≠ p.2).image
      fun p ↦ affineSpan ℝ ((insert a ((V.erase p.1).erase p.2) : Finset _) : Set _)
  have hbad : ∀ A ∈ badSpans, ¬ affineSpan ℝ D ≤ A := fun A hA hle ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hp12, hpne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
    let W : Finset (Fin n → ℝ) := insert a ((V.erase p.1).erase p.2)
    have hWcard : W.card ≤ supportDim Apos := by
      have hc1 : ((V.erase p.1).erase p.2).card = V.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩),
          Finset.card_erase_of_mem hp1]; omega
      exact (Finset.card_insert_le a _).trans (by omega)
    have hWdim : Convex.affineDim (W : Set (Fin n → ℝ)) < supportDim Apos := by
      rcases W.eq_empty_or_nonempty with hemp | hWne
      · rw [hemp, Finset.coe_empty, Convex.affineDim_empty]; exact hdim_pos
      · have hcpos : 1 ≤ W.card := Finset.card_pos.mpr hWne
        rw [Convex.affineDim_def, ← Subtype.range_coe (s := (W : Set (Fin n → ℝ)))]
        have := finrank_vectorSpan_range_le ℝ (Subtype.val : ↥W → (Fin n → ℝ))
          (n := W.card - 1) (by rw [Fintype.card_coe]; omega)
        omega
    have hDle := affineDim_le_of_affineSpan_le_local hle
    dsimp [W] at hWdim; rw [hDdim] at hDle; omega
  obtain ⟨x_star, hx_starD, hx_avoid⟩ :=
    Convex.exists_mem_intrinsicInterior_not_mem_biUnion hDne hDconv badSpans hbad
  obtain ⟨hx_span, hx_pos⟩ := (hint_V x_star).mp (hV_eq ▸ hDΔ_int hx_starD)
  have hx_ne_a : x_star ≠ a := fun heq ↦
    notMem_intrinsicInterior_of_mem_topRegularCells hD hdim_pos ha (heq ▸ hx_starD)
  let S : Finset ↥V := Finset.univ.filter fun u : ↥V ↦ f u x_star < f u a
  have hSne : S.Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle_all : ∀ u : ↥V, f u a ≤ f u x_star := fun u ↦ by_contra fun hlt ↦ by
      push Not at hlt
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩
      rw [hemp] at huS; exact Finset.notMem_empty u huS
    have heq_all : ∀ u : ↥V, f u a = f u x_star := fun u ↦
      (Finset.sum_eq_sum_iff_of_le fun w _ ↦ hle_all w).mp
        ((hsp a ha_span).1.trans (hsp x_star hx_span).1.symm) u (Finset.mem_univ u)
    apply hx_ne_a; rw [← (hsp x_star hx_span).2, ← (hsp a ha_span).2]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [heq_all u]
  let ratio (u : ↥V) : ℝ := f u x_star / (f u a - f u x_star)
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := Finset.exists_min_image S ratio hSne
  have hu₀_lt : f u₀ x_star < f u₀ a := (Finset.mem_filter.mp hu₀S).2
  have hu₀_pos_a : 0 < f u₀ a := lt_trans (hx_pos u₀) hu₀_lt
  have hratio_pos : 0 < ratio u₀ := div_pos (hx_pos u₀) (sub_pos.mpr hu₀_lt)
  have hstrict : ∀ u : ↥V, u ≠ u₀ → 0 < f u x_star - ratio u₀ * (f u a - f u x_star) := by
    intro u hne
    rcases le_or_gt (f u a) (f u x_star) with hle | hgt
    · linarith [hx_pos u, mul_nonpos_of_nonneg_of_nonpos hratio_pos.le (sub_nonpos.mpr hle)]
    · have hle_r : ratio u₀ ≤ ratio u := hu₀_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt⟩)
      have hne_r : ratio u₀ ≠ ratio u := fun heq_r ↦ by
        let r := ratio u₀; have hr1_pos : 0 < 1 + r := by linarith [hratio_pos]
        have hfu₀ : (1 + r) * f u₀ x_star = r * f u₀ a := by
          dsimp [r, ratio]; field_simp [(sub_pos.mpr hu₀_lt).ne']; ring
        have hfu : (1 + r) * f u x_star = r * f u a := by
          have : r = f u x_star / (f u a - f u x_star) := heq_r
          field_simp [(sub_pos.mpr hgt).ne'] at this; linarith
        let c_a : ℝ := r / (1 + r)
        let c_w (w : ↥V) : ℝ := ((1 + r) * f w x_star - r * f w a) / (1 + r)
        have hcw_u₀ : c_w u₀ = 0 := by simp [c_w, hfu₀]
        have hcw_u : c_w u = 0 := by simp [c_w, hfu]
        let W : Finset (Fin n → ℝ) := insert a ((V.erase u₀.1).erase u.1)
        let gw : (Fin n → ℝ) → ℝ := fun z ↦
          if z = a then c_a else if hz : z ∈ V then c_w ⟨z, hz⟩ else 0
        have ha_not_er : a ∉ (V.erase u₀.1).erase u.1 :=
          fun h ↦ haV (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hwt_sum : ∑ z ∈ W, gw z = 1 := by
          dsimp [W]; rw [Finset.sum_insert ha_not_er, show gw a = c_a from by simp [gw]]
          have hger : ∑ z ∈ (V.erase u₀.1).erase u.1, gw z = ∑ w : ↥V, c_w w := by
            rw [← sum_erase_two_eq_sum_coe u₀ u c_w hcw_u₀ hcw_u]
            exact Finset.sum_congr rfl fun z hz ↦ by
              simp [gw, show z ≠ a from fun h ↦ ha_not_er (h ▸ hz)]
          have hcw_sum : ∑ w : ↥V, c_w w = 1 - c_a := by
            simp only [c_w, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
              ← Finset.mul_sum, (hsp x_star hx_span).1, (hsp a ha_span).1, c_a]
            field_simp [hr1_pos.ne']
          linarith
        have hwt_lin : ∑ z ∈ W, gw z • z = x_star := by
          dsimp [W]; rw [Finset.sum_insert ha_not_er, show gw a • a = c_a • a from by simp [gw]]
          have hger : ∑ z ∈ (V.erase u₀.1).erase u.1, gw z • z = ∑ w : ↥V, c_w w • w.1 := by
            rw [← sum_erase_two_eq_sum_coe u₀ u (fun w ↦ c_w w • w.1)
              (by simp [hcw_u₀]) (by simp [hcw_u])]
            exact Finset.sum_congr rfl fun z hz ↦ by
              simp [gw, show z ≠ a from fun h ↦ ha_not_er (h ▸ hz)]
          have hs1 : ∑ w : ↥V, c_w w • w.1 = x_star - c_a • a := by
            have hsub : ∀ w : ↥V, c_w w • w.1 =
                f w x_star • w.1 - (r / (1 + r)) • (f w a • w.1) := fun w ↦ by
              simp only [c_w, smul_smul]; rw [← sub_smul]; congr 1; field_simp [hr1_pos.ne']
            simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.smul_sum,
              (hsp x_star hx_span).2, (hsp a ha_span).2]; rfl
          rw [hger, hs1, add_sub_cancel]
        have hx_in_W : x_star ∈ affineSpan ℝ (W : Set (Fin n → ℝ)) := by
          have hw_sum : ∑ z : ↥W, gw z.1 = 1 := (Finset.sum_attach W gw).trans hwt_sum
          have hw_lin : Finset.univ.affineCombination ℝ (Subtype.val : ↥W → _) (fun z ↦ gw z.1) =
              x_star := (Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum).trans
                ((Finset.sum_attach W fun z ↦ gw z • z).trans hwt_lin)
          rw [← hw_lin, ← Subtype.range_coe (s := (W : Set (Fin n → ℝ)))]
          exact affineCombination_mem_affineSpan hw_sum _
        exact hx_avoid _ (Finset.mem_image.mpr ⟨(u₀.1, u.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨u₀.2, u.2⟩, fun h ↦ hne (Subtype.ext h.symm)⟩, rfl⟩)
          (by simpa [W] using hx_in_W)
      have hlt_r : ratio u₀ < ratio u := lt_of_le_of_ne hle_r hne_r
      rw [show ratio u = f u x_star / (f u a - f u x_star) from rfl,
        lt_div_iff₀ (sub_pos.mpr hgt)] at hlt_r
      linarith
  have hu₀_cone_mem : supportHull (insert a (V.erase u₀.1)) ∈ containingSimplices Apos D := by
    let W₀ : Finset (Fin n → ℝ) := insert a (V.erase u₀.1)
    have ha_not_er : a ∉ V.erase u₀.1 := fun h ↦ haV (Finset.mem_of_mem_erase h)
    have ha_not_aff : a ∉ affineSpan ℝ ((V.erase u₀.1 : Finset _) : Set (Fin n → ℝ)) := fun h ↦ by
      have hfa0 : f u₀ a = 0 := AffineMap.eqOn_affineSpan (f := (f u₀).toAffineMap) (g := 0)
        (fun y hy ↦ by
          obtain ⟨hyu₀, hyV⟩ := Finset.mem_erase.mp hy
          exact hfj u₀ ⟨y, hyV⟩ (fun h' ↦ hyu₀ (congrArg Subtype.val h'.symm))) h
      linarith [hu₀_pos_a]
    have hW₀_aff : AffineIndependent ℝ (Subtype.val : ↥W₀ → (Fin n → ℝ)) := by
      have hi := AffineIndepOn.insert (p := id)
        (AffineIndepOn.mono (p := id) hVaff (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
        (by simpa using ha_not_aff)
      rwa [← Finset.coe_insert] at hi
    have hW₀_simp : supportHull W₀ ∈ dSimplices Apos := mem_dSimplices_iff.mpr
      ⟨W₀, Finset.insert_subset ha ((Finset.erase_subset _ _).trans hVA), hW₀_aff, by
          rw [Finset.card_insert_of_notMem ha_not_er, Finset.card_erase_of_mem u₀.2, hVcard]
          omega, rfl⟩
    let c₀ : ℝ := f u₀ x_star / f u₀ a; let r := ratio u₀
    have hr1_pos : 0 < 1 + r := by linarith [hratio_pos]
    have hcoeff_eq : c₀ = r / (1 + r) := by
      dsimp [c₀, r, ratio]; field_simp [hu₀_pos_a.ne', (sub_pos.mpr hu₀_lt).ne', hr1_pos.ne']; ring
    let gW : (Fin n → ℝ) → ℝ := fun z ↦
      if z = a then c₀ else if hz : z ∈ V then f ⟨z, hz⟩ x_star - c₀ * f ⟨z, hz⟩ a else 0
    let w₀ : ↥W₀ → ℝ := fun z ↦ gW z.1
    have hw₀_pos : ∀ z : ↥W₀, 0 < w₀ z := fun z ↦ by
      by_cases hza : z.1 = a
      · simp only [w₀, gW, hza, ↓reduceIte, c₀]; exact div_pos (hx_pos u₀) hu₀_pos_a
      · obtain ⟨hzu₀, hzV⟩ := Finset.mem_erase.mp ((Finset.mem_insert.mp z.2).resolve_left hza)
        simp only [w₀, gW, hza, ↓reduceIte, hzV, ↓reduceDIte, hcoeff_eq]
        rw [show f ⟨z.1, hzV⟩ x_star - r / (1 + r) * f ⟨z.1, hzV⟩ a =
            (f ⟨z.1, hzV⟩ x_star - r * (f ⟨z.1, hzV⟩ a - f ⟨z.1, hzV⟩ x_star)) / (1 + r) by
          field_simp [hr1_pos.ne']; ring]
        exact div_pos (hstrict ⟨z.1, hzV⟩ (fun h ↦ hzu₀ (congrArg Subtype.val h))) hr1_pos
    have hu₀_zero : f u₀ x_star - c₀ * f u₀ a = 0 := by
      dsimp [c₀]; rw [div_mul_cancel₀ _ hu₀_pos_a.ne', sub_self]
    have hsum_er : ∑ z ∈ V.erase u₀.1, gW z = ∑ w : ↥V, (f w x_star - c₀ * f w a) := by
      rw [← sum_erase_two_eq_sum_coe u₀ u₀ (fun w ↦ f w x_star - c₀ * f w a) hu₀_zero hu₀_zero,
        Finset.erase_idem]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [gW, show z ≠ a from fun h ↦ ha_not_er (h ▸ hz)]
    have hlin_er : ∑ z ∈ V.erase u₀.1, gW z • z =
        ∑ w : ↥V, (f w x_star - c₀ * f w a) • w.1 := by
      rw [← sum_erase_two_eq_sum_coe u₀ u₀ (fun w ↦ (f w x_star - c₀ * f w a) • w.1)
        (by simp [hu₀_zero]) (by simp [hu₀_zero]), Finset.erase_idem]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [gW, show z ≠ a from fun h ↦ ha_not_er (h ▸ hz)]
    have hw₀_sum : ∑ z : ↥W₀, w₀ z = 1 := by
      rw [show ∑ z : ↥W₀, w₀ z = ∑ z ∈ W₀, gW z from Finset.sum_attach W₀ gW,
        Finset.sum_insert ha_not_er, show gW a = c₀ from by simp [gW], hsum_er,
        Finset.sum_sub_distrib, ← Finset.mul_sum, (hsp x_star hx_span).1, (hsp a ha_span).1,
        mul_one]; ring
    have hw₀_lin : ∑ z : ↥W₀, w₀ z • z.1 = x_star := by
      rw [show ∑ z : ↥W₀, w₀ z • z.1 = ∑ z ∈ W₀, gW z • z from
          Finset.sum_attach W₀ (fun z ↦ gW z • z), Finset.sum_insert ha_not_er,
        show gW a • a = c₀ • a from by simp [gW], hlin_er]
      simp_rw [sub_smul, mul_smul]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, (hsp x_star hx_span).2,
        (hsp a ha_span).2, add_sub_cancel]
    have hx_in_intW₀ : x_star ∈ intrinsicInterior ℝ (supportHull W₀) := by
      rw [supportHull_def, show (W₀ : Set (Fin n → ℝ)) = Set.range (Subtype.val : ↥W₀ → _) from
        Subtype.range_coe.symm, hW₀_aff.mem_intrinsicInterior_convexHull_iff]
      exact ⟨w₀, hw₀_pos, hw₀_sum,
        (Finset.univ.affineCombination_eq_linear_combination Subtype.val w₀ hw₀_sum).trans hw₀_lin⟩
    exact mem_containingSimplices_iff.mpr ⟨hW₀_simp,
      (intrinsicInterior_subset_or_disjoint_of_mem_topRegularCells hD hW₀_simp).resolve_right
        fun hdisj ↦ Set.disjoint_left.mp hdisj hx_starD hx_in_intW₀⟩
  refine ⟨supportHull (V.erase u₀.1),
    ⟨hV_eq ▸ isFacet_supportHull_erase hVaff hVcard2 u₀.2,
     by rwa [supportHull_insert_erase_eq]⟩, fun Γ ⟨hΓfac, hΓcont⟩ ↦ ?_⟩
  rw [← hV_eq, isFacet_supportHull_iff_existsUnique_erase hVaff hVcard2] at hΓfac
  obtain ⟨v₁, ⟨hv₁V, rfl⟩, _⟩ := hΓfac
  rw [supportHull_insert_erase_eq] at hΓcont
  by_contra hne_Γ
  let u₁ : ↥V := ⟨v₁, hv₁V⟩
  have hu₁_ne : u₁ ≠ u₀ := fun heq ↦ hne_Γ (by rw [show v₁ = u₁.1 from rfl, heq])
  obtain ⟨hW₁_simp, hW₁_int⟩ := mem_containingSimplices_iff.mp hΓcont
  have hx_intW₁ := hW₁_int hx_starD
  obtain ⟨W₁', _, hW₁'_aff, hW₁'_card, hW₁'_eq⟩ := mem_dSimplices_iff.mp hW₁_simp
  have hcard_ins : (insert a (V.erase u₁.1)).card = supportDim Apos + 1 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ haV (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem u₁.2, hVcard]; omega
  have hW₁_aff : AffineIndependent ℝ (Subtype.val : ↥(insert a (V.erase u₁.1)) → (Fin n → ℝ)) :=
    affineIndependent_of_card_eq_affineDim_add_one hcard_ins
      (by rw [← hW₁'_eq]; exact affineDim_supportHull_of_affineIndependent hW₁'_aff hW₁'_card)
  rw [supportHull_def, show ((insert a (V.erase u₁.1) : Finset _) : Set _) =
      Set.range (Subtype.val : ↥(insert a (V.erase u₁.1)) → _) from Subtype.range_coe.symm,
    hW₁_aff.mem_intrinsicInterior_convexHull_iff] at hx_intW₁
  obtain ⟨μ, hμ_pos, hμ_sum, hμ_comb⟩ := hx_intW₁
  let a₁ : ↥(insert a (V.erase u₁.1)) := ⟨a, Finset.mem_insert_self _ _⟩
  let u₀₁ : ↥(insert a (V.erase u₁.1)) := ⟨u₀.1,
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hu₁_ne (Subtype.ext h.symm), u₀.2⟩)⟩
  have happly_f (w : ↥V) : f w x_star = ∑ z : ↥(insert a (V.erase u₁.1)), μ z * f w z.1 := by
    have h1 := Finset.map_affineCombination (s := Finset.univ)
      (Subtype.val : ↥(insert a (V.erase u₁.1)) → _) μ hμ_sum (f w).toAffineMap
    rw [hμ_comb, Finset.univ.affineCombination_eq_linear_combination _ _ hμ_sum] at h1
    simpa [Function.comp_apply, smul_eq_mul] using h1
  have hfu₁ : f u₁ x_star = μ a₁ * f u₁ a := by
    rw [happly_f u₁]
    refine Finset.sum_eq_single a₁ (fun z _ hza ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    obtain ⟨hzu₁, hzV⟩ := Finset.mem_erase.mp
      ((Finset.mem_insert.mp z.2).resolve_left (fun h ↦ hza (Subtype.ext h)))
    rw [hfj u₁ ⟨z.1, hzV⟩ (fun h ↦ hzu₁ (congrArg Subtype.val h.symm)), mul_zero]
  have hfu₀' : f u₀ x_star = μ a₁ * f u₀ a + μ u₀₁ := by
    rw [happly_f u₀]
    have hne_au₀ : a₁ ≠ u₀₁ := fun h ↦
      haV ((show a = u₀.1 from congrArg (Subtype.val : ↥(insert a (V.erase u₁.1)) → _) h) ▸ u₀.2)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_au₀.symm, Finset.mem_univ u₀₁⟩)]
    have hrest : ∑ z ∈ (Finset.univ.erase a₁).erase u₀₁, μ z * f u₀ z.1 = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        obtain ⟨hzu₀, hz1⟩ := Finset.mem_erase.mp hz
        obtain ⟨hza, _⟩ := Finset.mem_erase.mp hz1
        have hzV := Finset.mem_of_mem_erase
          ((Finset.mem_insert.mp z.2).resolve_left (fun h ↦ hza (Subtype.ext h)))
        have hne_z : u₀ ≠ ⟨z.1, hzV⟩ := fun h ↦
          hzu₀ (Subtype.ext (show z.1 = u₀.1 from congrArg (Subtype.val : ↥V → _) h.symm))
        rw [hfj u₀ ⟨z.1, hzV⟩ hne_z, mul_zero]
    rw [hrest, add_zero, hfi u₀, mul_one]
  have hfu₁_a_pos : 0 < f u₁ a := by_contra fun hle ↦ by
    push Not at hle; linarith [hx_pos u₁, hfu₁ ▸ mul_nonpos_of_nonneg_of_nonpos (hμ_pos a₁).le hle]
  have hμa_lt : μ a₁ < f u₀ x_star / f u₀ a := by
    rw [lt_div_iff₀ hu₀_pos_a]; linarith [hfu₀', hμ_pos u₀₁]
  have hpos₁ : 0 < f u₁ x_star - (f u₀ x_star / f u₀ a) * f u₁ a := by
    have hr1 : 0 < 1 + f u₀ x_star / (f u₀ a - f u₀ x_star) := by linarith [hratio_pos]
    rw [show f u₀ x_star / f u₀ a = ratio u₀ / (1 + ratio u₀) by
        dsimp [ratio]; field_simp [hu₀_pos_a.ne', (sub_pos.mpr hu₀_lt).ne', hr1.ne']; ring,
      show f u₁ x_star - ratio u₀ / (1 + ratio u₀) * f u₁ a =
          (f u₁ x_star - ratio u₀ * (f u₁ a - f u₁ x_star)) / (1 + ratio u₀) by
        field_simp [(by linarith [hratio_pos] : (1 + ratio u₀) ≠ 0)]; ring]
    exact div_pos (hstrict u₁ hu₁_ne) (by linarith [hratio_pos])
  have := mul_lt_mul_of_pos_right hμa_lt hfu₁_a_pos; linarith [hfu₁]

/-- The unique facet $\Gamma_a$ of $\Delta$ from Lemma 3.5 such that
$\mathrm{conv}(\Gamma_a \cup \{a\}) \in \Lambda(\mathcal{A}_+, D)$. -/
noncomputable def simplexCorrespondenceFacet {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    {a : Fin n → ℝ} (ha : a ∈ Apos) (ha_not : a ∉ polytopeVertices Δ) : Set (Fin n → ℝ) :=
  (existsUnique_facet_cone_mem_containingSimplices hD hΔ ha ha_not).choose

theorem isFacet_simplexCorrespondenceFacet {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    {a : Fin n → ℝ} (ha : a ∈ Apos) (ha_not : a ∉ polytopeVertices Δ) :
    Convex.IsFacet Δ (simplexCorrespondenceFacet hD hΔ ha ha_not) :=
  (existsUnique_facet_cone_mem_containingSimplices hD hΔ ha ha_not).choose_spec.1.1

theorem convexHull_simplexCorrespondenceFacet_mem_containingSimplices {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    {a : Fin n → ℝ} (ha : a ∈ Apos) (ha_not : a ∉ polytopeVertices Δ) :
    convexHull ℝ (simplexCorrespondenceFacet hD hΔ ha ha_not ∪ {a}) ∈
      containingSimplices Apos D :=
  (existsUnique_facet_cone_mem_containingSimplices hD hΔ ha ha_not).choose_spec.1.2

private lemma mem_polytopeVertices_cone_simplexCorrespondenceFacet {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    {a : Fin n → ℝ} (ha : a ∈ Apos) (ha_not : a ∉ polytopeVertices Δ) :
    a ∈ polytopeVertices
      (convexHull ℝ (simplexCorrespondenceFacet hD hΔ ha ha_not ∪ {a})) ∧
    polytopeVertices
      (convexHull ℝ (simplexCorrespondenceFacet hD hΔ ha ha_not ∪ {a})) ⊆
        insert a (polytopeVertices Δ) := by
  classical
  set Γ := simplexCorrespondenceFacet hD hΔ ha ha_not
  have hΓfac := isFacet_simplexCorrespondenceFacet hD hΔ ha ha_not
  have hcone := convexHull_simplexCorrespondenceFacet_mem_containingSimplices hD hΔ ha ha_not
  obtain ⟨V, _, hVaff, hVcard, hV_eq⟩ := mem_dSimplices_iff.mp (mem_containingSimplices_iff.mp hΔ).1
  have haV : a ∉ V := fun h ↦ ha_not
    (by rw [← hV_eq, polytopeVertices_supportHull_of_affineIndependent hVaff]; exact h)
  have hVcard2 : 2 ≤ V.card := by
    by_contra hlt
    have hV1 : V.card = 1 := by omega
    have hΓdim := hΓfac.2.2.2
    rw [affineDim_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1,
      show supportDim Apos = 0 by omega] at hΓdim
    omega
  obtain ⟨v₀, ⟨hv₀V, hΓ_eq⟩, _⟩ := (isFacet_supportHull_iff_existsUnique_erase hVaff hVcard2).mp
    (by simpa [hV_eq] using hΓfac : Convex.IsFacet (supportHull V) Γ)
  have hcone_eq : convexHull ℝ (Γ ∪ {a}) = supportHull (insert a (V.erase v₀)) := by
    rw [hΓ_eq, supportHull_insert_erase_eq]
  obtain ⟨W, _, hWaff, hWcard, hW_eq⟩ :=
    mem_dSimplices_iff.mp (mem_containingSimplices_iff.mp hcone).1
  have hins_aff : AffineIndependent ℝ (Subtype.val : ↥(insert a (V.erase v₀)) → (Fin n → ℝ)) :=
    affineIndependent_of_card_eq_affineDim_add_one
      (by rw [Finset.card_insert_of_notMem (fun h ↦ haV (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hv₀V, hVcard])
      (by rw [← hcone_eq, ← hW_eq]; exact affineDim_supportHull_of_affineIndependent hWaff hWcard)
  rw [hcone_eq, polytopeVertices_supportHull_of_affineIndependent hins_aff,
    ← hV_eq, polytopeVertices_supportHull_of_affineIndependent hVaff]
  exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self a _), by
    rw [Finset.coe_insert]
    exact insert_subset_insert (Finset.coe_subset.mpr (Finset.erase_subset _ _))⟩

/-- **Lemma 3.5 (Simplex correspondence map $\varphi_\Delta$)**
(Eq. (3.3), `main.tex:1307-1310`): maps each
$a \in \mathcal{A}_+ \setminus \mathrm{vert}(\Delta)$ to
$\mathrm{conv}(\Gamma_a \cup \{a\}) \in \Lambda(\mathcal{A}_+, D) \setminus \{\Delta\}$. -/
noncomputable def simplexCorrespondence {n : ℕ}
    [DecidableEq (Fin n → ℝ)] [DecidableEq (Set (Fin n → ℝ))]
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    (a : ↥(Apos \ polytopeVerticesFinset Δ)) :
    ↥((containingSimplices Apos D).erase Δ) :=
  let hΔpoly := isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1
  have ha_mem : a.1 ∈ Apos := (Finset.mem_sdiff.mp a.2).1
  have ha_not : a.1 ∉ polytopeVertices Δ := fun h ↦
    (Finset.mem_sdiff.mp a.2).2 ((mem_polytopeVerticesFinset_iff_of_isPolytope hΔpoly).mpr h)
  ⟨convexHull ℝ (simplexCorrespondenceFacet hD hΔ ha_mem ha_not ∪ {a.1}),
    Finset.mem_erase.mpr ⟨fun heq ↦ by
      have ha_vert := (mem_polytopeVertices_cone_simplexCorrespondenceFacet hD hΔ ha_mem ha_not).1
      rw [heq] at ha_vert; exact ha_not ha_vert,
      convexHull_simplexCorrespondenceFacet_mem_containingSimplices hD hΔ ha_mem ha_not⟩⟩

/-- Defining specification of `simplexCorrespondence`, under standard Lean axioms. -/
theorem simplexCorrespondence_spec {n : ℕ}
    [DecidableEq (Fin n → ℝ)] [DecidableEq (Set (Fin n → ℝ))]
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    (a : ↥(Apos \ polytopeVerticesFinset Δ)) :
    ((simplexCorrespondence hD hΔ a : Set (Fin n → ℝ)) =
      convexHull ℝ (simplexCorrespondenceFacet hD hΔ
        (Finset.mem_sdiff.mp a.2).1
        (fun h ↦ (Finset.mem_sdiff.mp a.2).2
          ((mem_polytopeVerticesFinset_iff_of_isPolytope
            (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1)).mpr h)) ∪
        {a.1})) ∧
      a.1 ∈ polytopeVertices (simplexCorrespondence hD hΔ a : Set (Fin n → ℝ)) :=
  ⟨rfl, (mem_polytopeVertices_cone_simplexCorrespondenceFacet hD hΔ _ _).1⟩

/-- Every vertex of $\varphi_\Delta(a)$ other than $a$ is already a vertex of $\Delta$, under
standard Lean axioms. -/
theorem polytopeVertices_simplexCorrespondence_subset {n : ℕ}
    [DecidableEq (Fin n → ℝ)] [DecidableEq (Set (Fin n → ℝ))]
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D)
    (a : ↥(Apos \ polytopeVerticesFinset Δ)) :
    polytopeVertices (simplexCorrespondence hD hΔ a : Set (Fin n → ℝ)) ⊆
      insert a.1 (polytopeVertices Δ) :=
  (mem_polytopeVertices_cone_simplexCorrespondenceFacet hD hΔ _ _).2

/-- **Lemma 3.5 (Injectivity of $\varphi_\Delta$)** (
`main.tex:1306-1310`): `simplexCorrespondence` is injective, under standard Lean axioms. -/
theorem injective_simplexCorrespondence {n : ℕ}
    [DecidableEq (Fin n → ℝ)] [DecidableEq (Set (Fin n → ℝ))]
    {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ containingSimplices Apos D) :
    Function.Injective (simplexCorrespondence hD hΔ) := by
  intro a₁ a₂ heq
  apply Subtype.ext
  have ha₁_vert : a₁.1 ∈ polytopeVertices
      (simplexCorrespondence hD hΔ a₂ : Set (Fin n → ℝ)) :=
    congrArg Subtype.val heq ▸ (simplexCorrespondence_spec hD hΔ a₁).2
  rcases mem_insert_iff.mp
      (polytopeVertices_simplexCorrespondence_subset hD hΔ a₂ ha₁_vert) with h | h
  · exact h
  · exact absurd ((mem_polytopeVerticesFinset_iff_of_isPolytope
      (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ).1)).mpr h)
      (Finset.mem_sdiff.mp a₁.2).2

/-- **Lemma 3.5 (Cardinality lower bound)** (`main.tex:1311`):
for any nonseparable pair $(\mathcal{A}_+, \mathcal{A}_-)$ with
$D \in \mathcal{F}_d(\mathcal{A}_+)$, $\#\Lambda(\mathcal{A}_+, D) \ge \#\mathcal{A}_+ - d$,
under standard Lean axioms. -/
theorem card_containingSimplices_ge {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) :
    Apos.card - supportDim (Apos ∪ Aneg) ≤ (containingSimplices Apos D).card := by
  rw [supportDim_union_eq_left (isNonseparable_iff.mp hns).2.1]
  classical
  obtain ⟨Δ, hΔ⟩ := containingSimplices_nonempty hD
  have hΔs := (mem_containingSimplices_iff.mp hΔ).1
  have hΔpoly := isPolytope_of_mem_dSimplices hΔs
  obtain ⟨V, hVA, hVaff, hVcard, hV_eq⟩ := mem_dSimplices_iff.mp hΔs
  have hPV : polytopeVerticesFinset Δ = V := Finset.coe_inj.mp (by
    rw [coe_polytopeVerticesFinset_of_isPolytope hΔpoly, ← hV_eq,
      polytopeVertices_supportHull_of_affineIndependent hVaff])
  have hle : (Apos \ polytopeVerticesFinset Δ).card ≤
      ((containingSimplices Apos D).erase Δ).card := by
    have h := Fintype.card_le_of_injective _ (injective_simplexCorrespondence hD hΔ)
    rwa [Fintype.card_coe, Fintype.card_coe] at h
  rw [Finset.card_erase_of_mem hΔ, hPV, Finset.card_sdiff_of_subset hVA, hVcard] at hle
  have hcard_le : supportDim Apos + 1 ≤ Apos.card := hVcard ▸ Finset.card_le_card hVA
  have hcard_pos : 0 < (containingSimplices Apos D).card := Finset.card_pos.mpr ⟨Δ, hΔ⟩
  omega

end Lemma35

/-! ### 4. Lemma 3.6: Counterexample, repaired dimensionality, and positive-barycentric span -/

section Lemma36

private lemma dotOfLinearMap_eq {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    φ x = ∑ i : Fin n, x i * φ (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
    ext j; by_cases hij : j = i <;> simp [hij]
  rw [hpi, map_smul, smul_eq_mul]

private lemma halfspace_convex {n : ℕ} (v : Fin n → ℝ) (w : ℝ) :
    Convex ℝ (posHalfspace v w) ∧ Convex ℝ (negHalfspace v w) := by
  have hexp (x y : Fin n → ℝ) (c₁ c₂ : ℝ) (hsum : c₁ + c₂ = 1) :
      (∑ i : Fin n, (c₁ • x + c₂ • y) i * v i) + w =
        c₁ * ((∑ i : Fin n, x i * v i) + w) + c₂ * ((∑ i : Fin n, y i * v i) + w) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -w * hsum
  exact ⟨fun x hx y hy c₁ c₂ _ _ hsum ↦ by
      simp only [mem_posHalfspace_iff] at hx hy ⊢; rw [hexp x y c₁ c₂ hsum]; nlinarith,
    fun x hx y hy c₁ c₂ _ _ hsum ↦ by
      simp only [mem_negHalfspace_iff] at hx hy ⊢; rw [hexp x y c₁ c₂ hsum]; nlinarith⟩

private lemma mem_posHalfspace_negHalfspace_of_mem_interior {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {b : Fin n → ℝ} (hb : b ∈ intrinsicInterior ℝ (supportHull Apos))
    {v : Fin n → ℝ} {w : ℝ} (hbH : b ∈ affineHyperplane v w)
    (hsupp : ∃ u ∈ vectorSpan ℝ (supportHull Apos), (∑ i : Fin n, u i * v i) ≠ 0) :
    (∃ a₁ ∈ Apos, a₁ ∉ posHalfspace v w) ∧ (∃ a₂ ∈ Apos, a₂ ∉ negHalfspace v w) := by
  obtain ⟨u, hu_span, hu_ne⟩ := hsupp
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hb
  have hmem_aff (s : ℝ) : b + s • u ∈ affineSpan ℝ (supportHull Apos) := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ s (direction_affineSpan ℝ (supportHull Apos) ▸ hu_span)) hb.1
  have htend : Filter.Tendsto (fun s : ℝ ↦ b + s • u) (𝓝 (0 : ℝ)) (𝓝 b) := by
    have hc : ContinuousAt (fun s : ℝ ↦ b + s • u) (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rwa [ContinuousAt, zero_smul, add_zero] at hc
  have hev_pos : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), b + s • u ∈ supportHull Apos :=
    (htend.eventually hb.2).mono fun s hs ↦ hs (hmem_aff s)
  have hev_neg : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), b + (-s) • u ∈ supportHull Apos :=
    (show Filter.Tendsto (fun s : ℝ ↦ -s) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) from by
      have hc0 : ContinuousAt (fun s : ℝ ↦ -s) (0 : ℝ) := continuous_neg.continuousAt
      rwa [ContinuousAt, neg_zero] at hc0).eventually hev_pos
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp (hev_pos.and hev_neg)
  obtain ⟨hb_plus, hb_minus⟩ := hε_ball (y := ε / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hbL : (∑ i : Fin n, b i * v i) + w = 0 := mem_affineHyperplane_iff.mp hbH
  have hdot (s : ℝ) : (∑ i : Fin n, (b + s • u) i * v i) + w = s * ∑ i : Fin n, u i * v i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  refine ⟨by_contra fun hall ↦ ?_, by_contra fun hall ↦ ?_⟩
  · push Not at hall
    have hsub : supportHull Apos ⊆ posHalfspace v w :=
      supportHull_def Apos ▸ convexHull_min hall (halfspace_convex v w).1
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · have := mem_posHalfspace_iff.mp (hsub hb_plus); rw [hdot (ε / 2)] at this; nlinarith
    · have := mem_posHalfspace_iff.mp (hsub hb_minus); rw [hdot (-(ε / 2))] at this; nlinarith
  · push Not at hall
    have hsub : supportHull Apos ⊆ negHalfspace v w :=
      supportHull_def Apos ▸ convexHull_min hall (halfspace_convex v w).2
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · have := mem_negHalfspace_iff.mp (hsub hb_minus); rw [hdot (-(ε / 2))] at this; nlinarith
    · have := mem_negHalfspace_iff.mp (hsub hb_plus); rw [hdot (ε / 2)] at this; nlinarith

/-- If $b \in P$ is a convex combination of points $v_i \in P$ with $w_j > 0$, then
$v_j \in \mathrm{minimalFace}\,P\,b$, under standard Lean axioms. -/
theorem mem_minimalFace_of_pos_convex_combo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    {b : E} (hb : b ∈ P) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → E)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hv : ∀ i ∈ s, v i ∈ P)
    (hcomb : ∑ i ∈ s, w i • v i = b) {j : ι} (hj : j ∈ s) (hwj : 0 < w j) :
    v j ∈ Convex.minimalFace P b := by
  obtain ⟨l, hl⟩ := Convex.isFace_minimalFace hP hb (Convex.minimalFace_nonempty P b)
  have hb_pair : b ∈ P ∧ ∀ y ∈ P, l y ≤ l b := by
    have hm := Convex.mem_minimalFace P b; rwa [hl] at hm
  rw [hl]; refine ⟨hv j hj, fun z hzP ↦ ?_⟩
  have hdiff : ∑ i ∈ s, w i * (l b - l (v i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have hl_sum : ∑ i ∈ s, w i * l (v i) = l b := by
      rw [← hcomb, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    linarith
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (hw_nn i hi) (sub_nonneg.mpr (hb_pair.2 (v i) (hv i hi)))).mp hdiff j hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hwj.ne') ▸ hb_pair.2 z hzP

private lemma minimalFace_subset_pos_or_neg_halfspace {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)} (hΔs : Δ ∈ dSimplices Apos)
    {b : Fin n → ℝ} (hbΔ : b ∈ Δ) {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {v : Fin n → ℝ} {w : ℝ}
    (hφ_eq : ∀ x : Fin n → ℝ, φ x = ∑ i : Fin n, x i * v i) (hbH : b ∈ affineHyperplane v w)
    (hMsub : Convex.minimalFace Δ b ⊆ affineHyperplane v w)
    (hcodim : supportDim Apos ≤ Convex.affineDim (Convex.minimalFace Δ b) + 1)
    {u : Fin n → ℝ} (hu_span : u ∈ vectorSpan ℝ (supportHull Apos)) (hφu : φ u = 1) :
    Δ ⊆ posHalfspace v w ∨ Δ ⊆ negHalfspace v w := by
  have hΔpoly := isPolytope_of_mem_dSimplices hΔs
  have hΔdim : Convex.affineDim Δ = supportDim Apos := affineDim_of_mem_dSimplices hΔs
  rcases eq_or_ne (Convex.minimalFace Δ b) Δ with hMeq | hMne
  · refine Or.inl fun x hx ↦ mem_posHalfspace_iff.mpr ?_
    have hxM : x ∈ Convex.minimalFace Δ b := by rw [hMeq]; exact hx
    exact le_of_eq (mem_affineHyperplane_iff.mp (hMsub hxM)).symm
  obtain ⟨vF, wF, hsuppF⟩ := exists_isSupportingHyperplane_of_isFace_ne
    (Convex.isFace_minimalFace hΔpoly hbΔ) (Convex.minimalFace_nonempty Δ b) hMne
  obtain ⟨_, _, hMF_inter, hΔposF⟩ := isSupportingHyperplane_iff.mp hsuppF
  let φF : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin n, x i * vF i
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  let L := φ.domRestrict (vectorSpan ℝ Δ); let LF := φF.domRestrict (vectorSpan ℝ Δ)
  have hVeq : vectorSpan ℝ Δ = vectorSpan ℝ (supportHull Apos) :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (subset_supportHull_of_mem_dSimplices hΔs))
      (by rw [← Convex.affineDim_def, ← Convex.affineDim_def, ← supportDim_def, hΔdim])
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 ⟨u, hVeq ▸ hu_span⟩
    simp only [L, LinearMap.domRestrict_apply, LinearMap.zero_apply] at h1; linarith [hφu]
  have hker_of {ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {v' : Fin n → ℝ} {w' : ℝ}
      (hψ_eq : ∀ x, ψ x = ∑ i : Fin n, x i * v' i)
      (hsubH : Convex.minimalFace Δ b ⊆ affineHyperplane v' w') :
      (vectorSpan ℝ (Convex.minimalFace Δ b)).comap (vectorSpan ℝ Δ).subtype ≤
        LinearMap.ker (ψ.domRestrict (vectorSpan ℝ Δ)) := fun ⟨z, _⟩ hzM ↦ by
    rw [LinearMap.mem_ker]; change ψ z = 0
    have hzM' := Submodule.mem_comap.mp hzM
    rw [vectorSpan_def] at hzM'
    refine Submodule.span_induction (p := fun y _ ↦ ψ y = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hzM'
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change ψ (x - y) = 0; rw [map_sub, hψ_eq x, hψ_eq y]
    linarith [mem_affineHyperplane_iff.mp (hsubH hx), mem_affineHyperplane_iff.mp (hsubH hy)]
  have hsub_M : (vectorSpan ℝ (Convex.minimalFace Δ b)).comap (vectorSpan ℝ Δ).subtype ≤
      LinearMap.ker L := hker_of hφ_eq hMsub
  have hfr_ker : Module.finrank ℝ (LinearMap.ker L) + 1 = supportDim Apos := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
    rwa [← Convex.affineDim_def, hΔdim] at h
  have hfr_M : Module.finrank ℝ
      ((vectorSpan ℝ (Convex.minimalFace Δ b)).comap (vectorSpan ℝ Δ).subtype) =
      Convex.affineDim (Convex.minimalFace Δ b) := by
    have h1 := Submodule.finrank_map_subtype_eq (vectorSpan ℝ Δ)
      ((vectorSpan ℝ (Convex.minimalFace Δ b)).comap (vectorSpan ℝ Δ).subtype)
    rw [Submodule.map_comap_eq_self (by
      simpa [Submodule.range_subtype] using
        vectorSpan_mono ℝ (Convex.minimalFace_subset_self hbΔ))] at h1
    rw [Convex.affineDim_def, h1]
  have hfr_mono := Submodule.finrank_mono hsub_M
  have hker_eq := Submodule.eq_of_le_of_finrank_eq hsub_M (by omega)
  have hker_le : LinearMap.ker L ≤ LinearMap.ker LF :=
    hker_eq ▸ hker_of (fun _ ↦ rfl) fun x hx ↦ (hMF_inter ▸ hx).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, LF = c • L := by
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : vectorSpan ℝ Δ, L z₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hL_ne (LinearMap.ext hall)
    refine ⟨LF z₀ / L z₀, LinearMap.ext fun z ↦ ?_⟩
    have h0 : LF (z - (L z / L z₀) • z₀) = 0 := LinearMap.mem_ker.mp <| hker_le <| by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz₀, sub_self]
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    simp only [LinearMap.smul_apply, smul_eq_mul]; rw [h0]; ring
  have hbF : (∑ i : Fin n, b i * vF i) + wF = 0 :=
    mem_affineHyperplane_iff.mp (hMF_inter ▸ Convex.mem_minimalFace Δ b).2
  have heval_F (y : Fin n → ℝ) (hy : y ∈ Δ) :
      (∑ i : Fin n, y i * vF i) + wF = c * ((∑ i : Fin n, y i * v i) + w) := by
    have h1 := LinearMap.congr_fun hc ⟨y - b, vsub_mem_vectorSpan ℝ hy hbΔ⟩
    simp only [LF, L, LinearMap.smul_apply, LinearMap.domRestrict_apply,
      smul_eq_mul, map_sub, φF] at h1
    change (∑ i, y i * vF i) - (∑ i, b i * vF i) = c * (φ y - φ b) at h1
    have hφy := hφ_eq y; have hφb := hφ_eq b
    have hbL0 := mem_affineHyperplane_iff.mp hbH
    rw [hφy, hφb] at h1; linear_combination h1 + hbF - c * hbL0
  have hMF_eq_of_c0 (hc0 : c = 0) : False := hMne <| Subset.antisymm
    (Convex.minimalFace_subset_self hbΔ) fun z hz ↦ hMF_inter ▸ ⟨hz, mem_affineHyperplane_iff.mpr <|
      by simpa [hc0, zero_mul] using heval_F z hz⟩
  rcases le_total 0 c with hc_nn | hc_np
  · refine Or.inl fun y hy ↦ mem_posHalfspace_iff.mpr ?_
    rcases eq_or_lt_of_le hc_nn with rfl | _
    · exact absurd rfl hMF_eq_of_c0
    · have hyF := mem_posHalfspace_iff.mp (hΔposF hy); rw [heval_F y hy] at hyF; nlinarith
  · refine Or.inr fun y hy ↦ mem_negHalfspace_iff.mpr ?_
    rcases lt_or_eq_of_le hc_np with _ | rfl
    · have hyF := mem_posHalfspace_iff.mp (hΔposF hy); rw [heval_F y hy] at hyF; nlinarith
    · exact absurd rfl hMF_eq_of_c0

/-- **Lemma 3.6 (Repaired single-$b$ dimensionality theorem)** (
`main.tex:1396-1417`): for $b \in \mathcal{A}_- \cap \mathrm{relint}(\mathrm{conv}(
\mathcal{A}_+))$, if every $\Gamma_{b,\Delta}$ ($\Delta \in \mathcal{D}'$) has codimension at
most $1$ in $\Delta$, then $\dim(\mathrm{conv}(\bigcup_{\Delta \in \mathcal{D}'}
\Gamma_{b,\Delta})) = d$, under standard Lean axioms. -/
theorem affineDim_convexHull_biUnion_minimalFace_eq {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {𝒟' : Finset (Set (Fin n → ℝ))} (h𝒟' : 𝒟' ⊆ containingSimplices Apos D)
    (hcov : ∀ a ∈ Apos, ∃ Δ ∈ 𝒟', a ∈ polytopeVertices Δ)
    {b : Fin n → ℝ} (hb : b ∈ Aneg) (hb_int : b ∈ intrinsicInterior ℝ (supportHull Apos))
    (hcodim : ∀ Δ ∈ 𝒟',
      supportDim (Apos ∪ Aneg) ≤ Convex.affineDim (Convex.minimalFace Δ b) + 1) :
    Convex.affineDim (convexHull ℝ (⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b)) =
      supportDim (Apos ∪ Aneg) := by
  classical
  have hsub_pos : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos := (isNonseparable_iff.mp hns).2.1
  rw [supportDim_union_eq_left hsub_pos] at hcodim ⊢
  set d := supportDim Apos
  let U : Set (Fin n → ℝ) := ⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b
  have hconv_sub : convexHull ℝ U ⊆ supportHull Apos := convexHull_min (iUnion₂_subset fun Δ hΔ ↦
    (Convex.minimalFace_subset_self
      (hns.subset_of_mem_containingSimplices hD hAnegD (h𝒟' hΔ) hb)).trans
      (subset_supportHull_of_mem_dSimplices (mem_containingSimplices_iff.mp (h𝒟' hΔ)).1))
    (isPolytope_supportHull Apos).convex
  have hle : Convex.affineDim (convexHull ℝ U) ≤ d := by
    rw [show d = Convex.affineDim (supportHull Apos) from supportDim_def Apos]
    exact Convex.affineDim_mono hconv_sub
  refine le_antisymm hle (by_contra fun hlt ↦ ?_)
  have hlt' : Convex.affineDim (convexHull ℝ U) < d := lt_of_not_ge hlt
  have hVsub := vectorSpan_mono ℝ hconv_sub
  obtain ⟨u, hu_span, hu_not⟩ :
      ∃ u ∈ vectorSpan ℝ (supportHull Apos), u ∉ vectorSpan ℝ (convexHull ℝ U) := by
    by_contra h; push Not at h
    have heq := Submodule.eq_of_le_of_finrank_eq hVsub
      (le_antisymm (Submodule.finrank_mono hVsub) (Submodule.finrank_mono h))
    have hdim_eq : Convex.affineDim (convexHull ℝ U) = d := by
      rw [Convex.affineDim_def, heq, ← Convex.affineDim_def, ← supportDim_def]
    omega
  obtain ⟨φ, hker, hφu⟩ := exists_linearMap_ker_of_notMem (vectorSpan ℝ (convexHull ℝ U)) hu_not
  let v : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq := dotOfLinearMap_eq φ
  let w : ℝ := -φ b
  have hb_all : ∀ Δ ∈ 𝒟', b ∈ Δ := fun Δ hΔ ↦
    hns.subset_of_mem_containingSimplices hD hAnegD (h𝒟' hΔ) hb
  obtain ⟨a₀, ha₀⟩ := hns.apos_nonempty
  obtain ⟨Δ₀, hΔ₀, _⟩ := hcov a₀ ha₀
  have hbU : b ∈ convexHull ℝ U := subset_convexHull ℝ U
    (mem_iUnion₂.mpr ⟨Δ₀, hΔ₀, Convex.mem_minimalFace Δ₀ b⟩)
  have hU_H : convexHull ℝ U ⊆ affineHyperplane v w := fun x hx ↦ by
    rw [mem_affineHyperplane_iff, ← hφ_eq x]
    have h0 : φ (x - b) = 0 := LinearMap.mem_ker.mp (hker (vsub_mem_vectorSpan ℝ hx hbU))
    rw [map_sub] at h0; dsimp [w]; linarith
  have hbH : b ∈ affineHyperplane v w := hU_H hbU
  have hu_dot : (∑ i : Fin n, u i * v i) ≠ 0 := by rw [← hφ_eq u, hφu]; exact one_ne_zero
  obtain ⟨⟨a₁, ha₁, ha₁_not⟩, ⟨a₂, ha₂, ha₂_not⟩⟩ :=
    mem_posHalfspace_negHalfspace_of_mem_interior hb_int hbH ⟨u, hu_span, hu_dot⟩
  have honeside (Δ : Set (Fin n → ℝ)) (hΔ : Δ ∈ 𝒟') :
      Δ ⊆ posHalfspace v w ∨ Δ ⊆ negHalfspace v w :=
    minimalFace_subset_pos_or_neg_halfspace (mem_containingSimplices_iff.mp (h𝒟' hΔ)).1
      (hb_all Δ hΔ) hφ_eq hbH
      (fun _ hx ↦ hU_H (subset_convexHull ℝ U (mem_iUnion₂.mpr ⟨Δ, hΔ, hx⟩)))
      (hcodim Δ hΔ) hu_span hφu
  obtain ⟨Δ₁, hΔ₁, ha₁_vert⟩ := hcov a₁ ha₁; obtain ⟨Δ₂, hΔ₂, ha₂_vert⟩ := hcov a₂ ha₂
  have hΔ₁_neg : Δ₁ ⊆ negHalfspace v w := (honeside Δ₁ hΔ₁).resolve_left fun h ↦
    ha₁_not (h ((mem_polytopeVertices_iff.mp ha₁_vert).1))
  have hΔ₂_pos : Δ₂ ⊆ posHalfspace v w := (honeside Δ₂ hΔ₂).resolve_right fun h ↦
    ha₂_not (h ((mem_polytopeVertices_iff.mp ha₂_vert).1))
  have hDpoly := (isPolyhedralSubdivision_commonRegularRefinement Apos).isPolytope_of_mem
    (mem_topRegularCells_iff.mp hD).1
  have hD_subH : D ⊆ affineHyperplane v w := fun x hx ↦ mem_affineHyperplane_iff.mpr (le_antisymm
    (mem_negHalfspace_iff.mp (hΔ₁_neg (subset_of_mem_containingSimplices hDpoly (h𝒟' hΔ₁) hx)))
    (mem_posHalfspace_iff.mp (hΔ₂_pos (subset_of_mem_containingSimplices hDpoly (h𝒟' hΔ₂) hx))))
  obtain ⟨_, _, _, hDdim, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hV_D : vectorSpan ℝ D = vectorSpan ℝ (supportHull Apos) :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ
      ((isPolyhedralSubdivision_commonRegularRefinement Apos).subset_of_mem
        (mem_topRegularCells_iff.mp hD).1))
      (by rw [← Convex.affineDim_def, ← Convex.affineDim_def, ← supportDim_def, hDdim])
  have hD_span_le : vectorSpan ℝ D ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change φ (x - y) = 0; rw [map_sub, hφ_eq x, hφ_eq y]
    linarith [mem_affineHyperplane_iff.mp (hD_subH hx), mem_affineHyperplane_iff.mp (hD_subH hy)]
  have h0 := LinearMap.mem_ker.mp (hD_span_le (hV_D.symm ▸ hu_span))
  rw [hφu] at h0; exact one_ne_zero h0

/-- **Lemma 3.6 (Interior-point corollary)**: if $b \in \mathcal{A}_- \cap \mathrm{relint}(D)$,
then $b \in \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ and $\Gamma_{b,\Delta} = \Delta$
for all $\Delta \in \mathcal{D}'$, so the full-dimension conclusion holds in all dimensions, under
standard Lean axioms. -/
theorem affineDim_convexHull_biUnion_minimalFace_eq_of_mem_intrinsicInterior {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {𝒟' : Finset (Set (Fin n → ℝ))} (h𝒟' : 𝒟' ⊆ containingSimplices Apos D)
    (hcov : ∀ a ∈ Apos, ∃ Δ ∈ 𝒟', a ∈ polytopeVertices Δ)
    {b : Fin n → ℝ} (hb : b ∈ Aneg) (hb_int : b ∈ intrinsicInterior ℝ D) :
    Convex.affineDim (convexHull ℝ (⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b)) =
      supportDim (Apos ∪ Aneg) := by
  obtain ⟨_, hDne, hDsub, hDdim, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hb_hull_int : b ∈ intrinsicInterior ℝ (supportHull Apos) :=
    TauCeti.intrinsicInterior_mono_of_affineSpan_eq hDsub
      (affineSpan_eq_of_le_of_affineDim_eq hDne (affineSpan_mono ℝ hDsub)
        (hDdim.trans (supportDim_def Apos))) hb_int
  refine affineDim_convexHull_biUnion_minimalFace_eq hns hD hAnegD h𝒟' hcov hb hb_hull_int
    fun Δ hΔ ↦ ?_
  have hΔs := (mem_containingSimplices_iff.mp (h𝒟' hΔ)).1
  have hbΔ_int := (mem_containingSimplices_iff.mp (h𝒟' hΔ)).2 hb_int
  have hM_eq : Convex.minimalFace Δ b = Δ :=
    ((Convex.eq_minimalFace_iff_mem_intrinsicInterior (isPolytope_of_mem_dSimplices hΔs)
      (Convex.isFace_self Δ) (intrinsicInterior_subset hbΔ_int)).mpr hbΔ_int).symm
  rw [hM_eq, affineDim_of_mem_dSimplices hΔs,
    supportDim_union_eq_left (isNonseparable_iff.mp hns).2.1]
  omega

/-- **Lemma 3.6 (Low-dimensional corollary, $d \le 2$)**: for $b \in \mathcal{A}_- \cap
\mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, since $\mathcal{A}_+ \cap \mathcal{A}_- =
\varnothing$ implies $b \notin \mathrm{vert}(\Delta)$, every $\Gamma_{b,\Delta}$ has dimension
at least $1$, so the full-dimension conclusion holds for $d \le 2$, under standard Lean axioms. -/
theorem affineDim_convexHull_biUnion_minimalFace_eq_of_le_two {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {𝒟' : Finset (Set (Fin n → ℝ))} (h𝒟' : 𝒟' ⊆ containingSimplices Apos D)
    (hcov : ∀ a ∈ Apos, ∃ Δ ∈ 𝒟', a ∈ polytopeVertices Δ)
    {b : Fin n → ℝ} (hb : b ∈ Aneg) (hb_int : b ∈ intrinsicInterior ℝ (supportHull Apos))
    (hd2 : supportDim (Apos ∪ Aneg) ≤ 2) :
    Convex.affineDim (convexHull ℝ (⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b)) =
      supportDim (Apos ∪ Aneg) := by
  have hdisj := (isNonseparable_iff.mp hns).1
  refine affineDim_convexHull_biUnion_minimalFace_eq hns hD hAnegD h𝒟' hcov hb hb_int
    fun Δ hΔ ↦ ?_
  have hΔs := (mem_containingSimplices_iff.mp (h𝒟' hΔ)).1
  have hb_not_ext : b ∉ Δ.extremePoints ℝ := fun hext ↦ Finset.disjoint_left.mp hdisj
    (polytopeVertices_subset_of_mem_dSimplices hΔs (mem_polytopeVertices_iff.mpr hext)) hb
  have hMpos : 1 ≤ Convex.affineDim (Convex.minimalFace Δ b) := Nat.pos_of_ne_zero fun h0 ↦
    hb_not_ext ((Convex.affineDim_minimalFace_eq_zero_iff (isPolytope_of_mem_dSimplices hΔs)
      (hns.subset_of_mem_containingSimplices hD hAnegD (h𝒟' hΔ) hb)).mp h0)
  omega

/-- **Positive-barycentric joint minimal-face coverage**: if for every $a \in \mathcal{A}_+$ there
exist $b \in \mathcal{A}_-$ and $\Delta \in \mathcal{D}'$ such that $b$ uses $a$ with strictly
positive barycentric weight in $\Delta$, then $\mathcal{A}_+ \subseteq \bigcup_{b \in \mathcal{A}_-}
\bigcup_{\Delta \in \mathcal{D}'} \Gamma_{b,\Delta}$, under standard Lean axioms. -/
theorem subset_biUnion_minimalFace_of_pos_barycentric {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {𝒟' : Finset (Set (Fin n → ℝ))} (h𝒟' : 𝒟' ⊆ containingSimplices Apos D)
    (hpos_wt : ∀ a ∈ Apos, ∃ b ∈ Aneg, ∃ Δ ∈ 𝒟',
      ∃ (V : Finset (Fin n → ℝ)) (w : ↥V → ℝ), supportHull V = Δ ∧
        (∀ v : ↥V, 0 ≤ w v) ∧ (∑ v : ↥V, w v = 1) ∧ (∑ v : ↥V, w v • v.1 = b) ∧
        ∃ haV : a ∈ V, 0 < w ⟨a, haV⟩) :
    (Apos : Set (Fin n → ℝ)) ⊆ ⋃ b ∈ Aneg, ⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b := by
  intro a ha
  obtain ⟨b, hb, Δ, hΔ, V, w, hV_eq, hw_nn, hw_sum, hw_comb, haV, hw_pos⟩ := hpos_wt a ha
  refine mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr ⟨Δ, hΔ, ?_⟩⟩
  exact mem_minimalFace_of_pos_convex_combo
    (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp (h𝒟' hΔ)).1)
    (hns.subset_of_mem_containingSimplices hD hAnegD (h𝒟' hΔ) hb)
    Finset.univ w (fun v : ↥V ↦ v.1) (fun v _ ↦ hw_nn v) hw_sum
    (fun v _ ↦ hV_eq ▸ subset_supportHull V v.2) hw_comb (Finset.mem_univ ⟨a, haV⟩) hw_pos

/-- **Interior joint-span equality**: whenever $\mathcal{A}_- \subseteq
\mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ and $\mathcal{A}_+ \subseteq \bigcup_{b \in
\mathcal{A}_-} \bigcup_{\Delta \in \mathcal{D}'} \Gamma_{b,\Delta}$, the joint difference span
of $\{x - b \mid b \in \mathcal{A}_-,\, \Delta \in \mathcal{D}',\, x \in \Gamma_{b,\Delta}\}$
equals `vectorSpan ℝ (Apos ∪ Aneg)`, under standard Lean axioms. -/
theorem span_minimalFace_sub_eq_vectorSpan {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hAneg_int : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {𝒟' : Finset (Set (Fin n → ℝ))} (h𝒟' : 𝒟' ⊆ containingSimplices Apos D)
    (hcov_face : (Apos : Set (Fin n → ℝ)) ⊆ ⋃ b ∈ Aneg, ⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b) :
    Submodule.span ℝ {u : Fin n → ℝ |
        ∃ b ∈ Aneg, ∃ Δ ∈ 𝒟', ∃ x ∈ Convex.minimalFace Δ b, u = x - b} =
      vectorSpan ℝ ((Apos ∪ Aneg : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  classical
  let W := Submodule.span ℝ {u : Fin n → ℝ |
    ∃ b ∈ Aneg, ∃ Δ ∈ 𝒟', ∃ x ∈ Convex.minimalFace Δ b, u = x - b}
  have hsub_pos : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos := (isNonseparable_iff.mp hns).2.1
  rw [show vectorSpan ℝ ((Apos ∪ Aneg : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      vectorSpan ℝ (supportHull Apos) from by
    rw [← supportHull_union_eq_left hsub_pos, supportHull_def,
      ← direction_affineSpan ℝ, ← direction_affineSpan ℝ, affineSpan_convexHull]]
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨b, hb, Δ, hΔ, x, hx, hux⟩ ↦ hux ▸
    vsub_mem_vectorSpan ℝ (subset_supportHull_of_mem_dSimplices
      (mem_containingSimplices_iff.mp (h𝒟' hΔ)).1 (Convex.minimalFace_subset_self
        (hns.subset_of_mem_containingSimplices hD hAnegD (h𝒟' hΔ) hb) hx)) (hsub_pos hb))
    (by_contra fun hnot ↦ ?_)
  obtain ⟨u, hu_span, hu_not⟩ :
      ∃ u ∈ vectorSpan ℝ (supportHull Apos), u ∉ W := by_contra fun h ↦ by
    push Not at h; exact hnot h
  obtain ⟨φ, hker, hφu⟩ := exists_linearMap_ker_of_notMem W hu_not
  let v : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq := dotOfLinearMap_eq φ
  obtain ⟨a_max, ha_max, hmax⟩ := Finset.exists_max_image Apos φ hns.apos_nonempty
  obtain ⟨b₁, hb₁, Δ₁, hΔ₁, ha_face⟩ := by
    simpa only [Set.mem_iUnion, exists_prop] using hcov_face ha_max
  have hb₁_eq : φ b₁ = φ a_max := by
    have h0 := LinearMap.mem_ker.mp
      (hker (Submodule.subset_span ⟨b₁, hb₁, Δ₁, hΔ₁, a_max, ha_face, rfl⟩))
    rw [map_sub] at h0; linarith
  have hb₁H : b₁ ∈ affineHyperplane v (-φ b₁) := by
    rw [mem_affineHyperplane_iff, ← hφ_eq b₁]; ring
  have hu_dot : (∑ i : Fin n, u i * v i) ≠ 0 := by rw [← hφ_eq u, hφu]; exact one_ne_zero
  obtain ⟨_, ⟨a_bad, ha_bad, ha_bad_not⟩⟩ :=
    mem_posHalfspace_negHalfspace_of_mem_interior (hAneg_int hb₁) hb₁H ⟨u, hu_span, hu_dot⟩
  rw [mem_negHalfspace_iff, ← hφ_eq a_bad, not_le] at ha_bad_not
  linarith [hmax a_bad ha_bad]

/-- **Interior joint-span rank**: under the hypotheses of `span_minimalFace_sub_eq_vectorSpan`,
the joint difference span has rank equal to `supportDim (Apos ∪ Aneg)`, under standard Lean axioms.
-/
theorem finrank_span_minimalFace_sub_eq_supportDim {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hns : IsNonseparable Apos Aneg)
    (hAneg_int : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D)
    {𝒟' : Finset (Set (Fin n → ℝ))} (h𝒟' : 𝒟' ⊆ containingSimplices Apos D)
    (hcov_face : (Apos : Set (Fin n → ℝ)) ⊆ ⋃ b ∈ Aneg, ⋃ Δ ∈ 𝒟', Convex.minimalFace Δ b) :
    Module.finrank ℝ (Submodule.span ℝ {u : Fin n → ℝ |
        ∃ b ∈ Aneg, ∃ Δ ∈ 𝒟', ∃ x ∈ Convex.minimalFace Δ b, u = x - b}) =
      supportDim (Apos ∪ Aneg) := by
  rw [span_minimalFace_sub_eq_vectorSpan hns hAneg_int hD hAnegD h𝒟' hcov_face,
    ← Convex.affineDim_def, ← supportDim_eq_affineDim_coe]

end Lemma36

end Papers.arxiv_2512_07373
