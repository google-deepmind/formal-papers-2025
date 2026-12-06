module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CriticalSystems

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Geometry of Nonseparable Signed Supports

Polyhedral and regular subdivisions, common refinements, simplex chambers, nonseparable and
separable signed supports, equivalence between regular-subdivision and all-subdivision formulations,
and affine and coordinate-projection invariance, formalized under standard Lean axioms
(`arXiv:2512.07373v3`, `main.tex:863-896, 1252-1257, 1281, 1406`).

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Regular subdivisions & common refinements (`main.tex:863-885`): `regularSubdivision`,
  `IsPointSubdivision`, `IsRegularSubdivision`, `isPointSubdivision_regularSubdivision`,
  `commonRegularRefinement`, `topRegularCells`, `commonAllRefinement`, `topAllCells`.
- Definition 3.1 (`main.tex:874-885`): `IsNonseparable`, `IsSeparable`.
- Remark 3.2 & simplex chambers (`main.tex:891-896, 1252-1257`): `containingSimplices`,
  `mem_topRegularCells_iff_simplex_chamber`, `topAllCells_eq_topRegularCells`,
  `isNonseparable_iff_allSubdivisions`, `isSeparable_iff_allSubdivisions`.
- Affine and coordinate-projection invariance (`main.tex:888`;
  Remark 2.8 at `main.tex:655-658, 1281, 1406`):
  `isNonseparable_image_affineEquiv_iff`, `isSeparable_image_affineEquiv_iff`,
  `isNonseparable_project_iff`, `isSeparable_project_iff`.

## Formalization notes

None.
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Hyperplanes, half-spaces, supporting hyperplanes, and support-hull helpers -/

section HyperplanesAndSupportHull

/-- Affine hyperplane $\mathcal{H}_{v,w} = \{x \mid \langle x, v \rangle + w = 0\}$. -/
def affineHyperplane {n : ℕ} (v : Fin n → ℝ) (w : ℝ) : Set (Fin n → ℝ) :=
  {x | (∑ i : Fin n, x i * v i) + w = 0}
theorem affineHyperplane_def {n : ℕ} (v : Fin n → ℝ) (w : ℝ) :
    affineHyperplane v w = {x | (∑ i : Fin n, x i * v i) + w = 0} := by rfl
@[simp, grind =] theorem mem_affineHyperplane_iff {n : ℕ} {v : Fin n → ℝ} {w : ℝ} {x : Fin n → ℝ} :
    x ∈ affineHyperplane v w ↔ (∑ i : Fin n, x i * v i) + w = 0 := by rfl
/-- Closed positive half-space $\mathcal{H}_{v,w}^+ = \{x \mid 0 \le \langle x, v \rangle + w\}$. -/
def posHalfspace {n : ℕ} (v : Fin n → ℝ) (w : ℝ) : Set (Fin n → ℝ) :=
  {x | 0 ≤ (∑ i : Fin n, x i * v i) + w}
theorem posHalfspace_def {n : ℕ} (v : Fin n → ℝ) (w : ℝ) :
    posHalfspace v w = {x | 0 ≤ (∑ i : Fin n, x i * v i) + w} := by rfl
@[simp, grind =] theorem mem_posHalfspace_iff {n : ℕ} {v : Fin n → ℝ} {w : ℝ} {x : Fin n → ℝ} :
    x ∈ posHalfspace v w ↔ 0 ≤ (∑ i : Fin n, x i * v i) + w := by rfl
/-- Closed negative half-space $\mathcal{H}_{v,w}^- = \{x \mid \langle x, v \rangle + w \le 0\}$. -/
def negHalfspace {n : ℕ} (v : Fin n → ℝ) (w : ℝ) : Set (Fin n → ℝ) :=
  {x | (∑ i : Fin n, x i * v i) + w ≤ 0}
theorem negHalfspace_def {n : ℕ} (v : Fin n → ℝ) (w : ℝ) :
    negHalfspace v w = {x | (∑ i : Fin n, x i * v i) + w ≤ 0} := by rfl
@[simp, grind =] theorem mem_negHalfspace_iff {n : ℕ} {v : Fin n → ℝ} {w : ℝ} {x : Fin n → ℝ} :
    x ∈ negHalfspace v w ↔ (∑ i : Fin n, x i * v i) + w ≤ 0 := by rfl
/-- $\mathcal{H}_{v,w}$ ($v \neq 0$) is a **supporting hyperplane** of a face $\Gamma$ of $P$. -/
def IsSupportingHyperplane {n : ℕ} (P Γ : Set (Fin n → ℝ)) (v : Fin n → ℝ) (w : ℝ) : Prop :=
  v ≠ 0 ∧ Convex.IsFace P Γ ∧ P ∩ affineHyperplane v w = Γ ∧ P ⊆ posHalfspace v w
theorem isSupportingHyperplane_def {n : ℕ} (P Γ : Set (Fin n → ℝ)) (v : Fin n → ℝ) (w : ℝ) :
    IsSupportingHyperplane P Γ v w =
      (v ≠ 0 ∧ Convex.IsFace P Γ ∧ P ∩ affineHyperplane v w = Γ ∧ P ⊆ posHalfspace v w) := by rfl
@[simp, grind =] theorem isSupportingHyperplane_iff {n : ℕ} {P Γ : Set (Fin n → ℝ)}
    {v : Fin n → ℝ} {w : ℝ} : IsSupportingHyperplane P Γ v w ↔
      v ≠ 0 ∧ Convex.IsFace P Γ ∧ P ∩ affineHyperplane v w = Γ ∧ P ⊆ posHalfspace v w := by rfl
private noncomputable def dotStrongDual {n : ℕ} (v : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : Fin n, x i * v i
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
private lemma dotStrongDual_apply {n : ℕ} (v x : Fin n → ℝ) :
    dotStrongDual v x = ∑ i : Fin n, x i * v i := rfl
private lemma dotStrongDual_comm {n : ℕ} (u x : Fin n → ℝ) :
    ∑ i : Fin n, u i * x i = dotStrongDual u x := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Intersecting $P \subseteq \mathcal{H}_{v,w}^+$ with $\mathcal{H}_{v,w}$ cuts out a face. -/
theorem isFace_inter_affineHyperplane {n : ℕ} {P : Set (Fin n → ℝ)} {v : Fin n → ℝ} {w : ℝ}
    (hP : P ⊆ posHalfspace v w) : Convex.IsFace P (P ∩ affineHyperplane v w) := by
  rintro ⟨x₀, hx₀P, hx₀H⟩; refine ⟨-dotStrongDual v, ?_⟩
  ext x; simp only [mem_inter_iff, mem_affineHyperplane_iff, mem_ofPred_eq, neg_apply,
    dotStrongDual_apply] at hx₀H ⊢
  exact ⟨fun ⟨hxP, hxH⟩ ↦ ⟨hxP, fun y hyP ↦ by linarith [mem_posHalfspace_iff.mp (hP hyP)]⟩,
    fun ⟨hxP, hmax⟩ ↦ ⟨hxP, by linarith [mem_posHalfspace_iff.mp (hP hxP), hmax x₀ hx₀P]⟩⟩
/-- Every nonempty proper face $\Gamma \subsetneq P$ admits a supporting hyperplane. -/
theorem exists_isSupportingHyperplane_of_isFace_ne {n : ℕ} {P Γ : Set (Fin n → ℝ)}
    (hΓ : Convex.IsFace P Γ) (hΓne : Γ.Nonempty) (hΓP : Γ ≠ P) :
    ∃ (v : Fin n → ℝ) (w : ℝ), IsSupportingHyperplane P Γ v w := by
  obtain ⟨l, hl⟩ := hΓ hΓne; obtain ⟨x₀, hx₀⟩ := hΓne
  have hx₀_pair : x₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l x₀ := by rwa [hl] at hx₀
  let v : Fin n → ℝ := fun i ↦ -l (Pi.single i 1)
  have hl_eq (x : Fin n → ℝ) : l x = -∑ i : Fin n, x i * v i := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) by
      ext j; by_cases hij : j = i <;> simp [hij], map_smul, smul_eq_mul]; simp [v]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hΓP <| Subset.antisymm hΓ.subset fun y hyP ↦ by
    rw [hl]; exact ⟨hyP, fun z _ ↦ by rw [hl_eq z, hl_eq y, hv0]; simp⟩
  refine ⟨v, l x₀, hv_ne, hΓ, ?_, fun y hyP ↦ by
    rw [mem_posHalfspace_iff]; have := hx₀_pair.2 y hyP; rw [hl_eq y] at this; linarith⟩
  ext x; rw [mem_inter_iff, mem_affineHyperplane_iff, hl]
  exact ⟨fun ⟨hxP, hxH⟩ ↦ ⟨hxP, fun y hyP ↦ by
      have := hx₀_pair.2 y hyP; rw [hl_eq x] at *; linarith⟩,
    fun ⟨hxP, hmax⟩ ↦ ⟨hxP, by
      have h1 := hx₀_pair.2 x hxP; have h2 := hmax x₀ hx₀_pair.1; rw [hl_eq x] at h1 h2; linarith⟩⟩
/-- If $\mathcal{A}_- \subseteq \mathrm{conv}(\mathcal{A}_+)$, then
$\mathrm{conv}(\mathcal{A}_+ \cup \mathcal{A}_-) = \mathrm{conv}(\mathcal{A}_+)$. -/
theorem supportHull_union_eq_left {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hsub : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos) :
    supportHull (Apos ∪ Aneg) = supportHull Apos := by
  rw [supportHull_def, supportHull_def, Finset.coe_union]; rw [supportHull_def] at hsub
  exact Subset.antisymm
    (convexHull_min (Set.union_subset (subset_convexHull ℝ _) hsub) (convex_convexHull ℝ _))
    (convexHull_mono subset_union_left)
/-- If $\mathcal{A}_- \subseteq \mathrm{conv}(\mathcal{A}_+)$, then
$\dim(\mathrm{conv}(\mathcal{A}_+ \cup \mathcal{A}_-)) = \dim(\mathrm{conv}(\mathcal{A}_+))$. -/
theorem supportDim_union_eq_left {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hsub : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos) :
    supportDim (Apos ∪ Aneg) = supportDim Apos := by
  rw [supportDim_def, supportDim_def, supportHull_union_eq_left hsub]
private lemma supportHull_mono {n : ℕ} {A B : Finset (Fin n → ℝ)} (h : A ⊆ B) :
    supportHull A ⊆ supportHull B := by
  rw [supportHull_def, supportHull_def]; exact convexHull_mono (Finset.coe_subset.mpr h)
private lemma supportHull_nonempty {n : ℕ} {A : Finset (Fin n → ℝ)} (h : A.Nonempty) :
    (supportHull A).Nonempty := by
  rw [supportHull_def]; exact (Finset.coe_nonempty.mpr h).convexHull
private lemma affineSpan_eq_of_subset_of_affineDim_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {C Q : Set E} (hCne : C.Nonempty) (hCQ : C ⊆ Q)
    (hdim : Convex.affineDim C = Convex.affineDim Q) : affineSpan ℝ C = affineSpan ℝ Q := by
  obtain ⟨x, hxC⟩ := hCne
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨x, subset_affineSpan ℝ C hxC, subset_affineSpan ℝ Q (hCQ hxC)⟩
  rw [direction_affineSpan, direction_affineSpan]
  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hCQ) hdim
private lemma intrinsicInterior_mono_of_affineDim_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D C : Set E} (hDne : D.Nonempty) (hDC : D ⊆ C)
    (hdim : Convex.affineDim D = Convex.affineDim C) :
    intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ C :=
  TauCeti.intrinsicInterior_mono_of_affineSpan_eq hDC
    (affineSpan_eq_of_subset_of_affineDim_eq hDne hDC hdim)
private lemma affineDim_le_of_affineSpan_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hle : affineSpan ℝ A ≤ affineSpan ℝ B) :
    Convex.affineDim A ≤ Convex.affineDim B := by
  have h := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at h; exact Submodule.finrank_mono h

end HyperplanesAndSupportHull

/-! ### 2. $d$-simplices, facets of simplices, and Carathéodory simplex covers -/

section SimplicesAndBarycentric

/-- The finite family $\Lambda(\mathcal{A}_+)$ of $d$-simplices with vertices in $\mathcal{A}_+$. -/
noncomputable def dSimplices {n : ℕ} (Apos : Finset (Fin n → ℝ)) : Finset (Set (Fin n → ℝ)) := by
  classical
  exact (Apos.powerset.filter fun V : Finset (Fin n → ℝ) ↦
    AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)) ∧
      V.card = supportDim Apos + 1).image supportHull
theorem dSimplices_def {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    dSimplices Apos = (by
      classical
      exact (Apos.powerset.filter fun V : Finset (Fin n → ℝ) ↦
        AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)) ∧
          V.card = supportDim Apos + 1).image supportHull) := by rfl
theorem mem_dSimplices_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)} :
    Δ ∈ dSimplices Apos ↔ ∃ V : Finset (Fin n → ℝ), V ⊆ Apos ∧
      AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)) ∧
        V.card = supportDim Apos + 1 ∧ supportHull V = Δ := by
  classical
  rw [dSimplices_def, Finset.mem_image]; simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨V, ⟨h1, h2, h3⟩, h4⟩ ↦ ⟨V, h1, h2, h3, h4⟩,
    fun ⟨V, h1, h2, h3, h4⟩ ↦ ⟨V, ⟨h1, h2, h3⟩, h4⟩⟩
@[simp] theorem dSimplices_empty (n : ℕ) : dSimplices (∅ : Finset (Fin n → ℝ)) = ∅ := by
  ext Δ; simp [mem_dSimplices_iff]
/-- Affine dimension of $\mathrm{conv}(V)$ for affinely independent $V$ of size $k + 1$ is $k$. -/
theorem affineDim_supportHull_of_affineIndependent {n k : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) (hcard : V.card = k + 1) :
    Convex.affineDim (supportHull V) = k := by
  rw [← supportDim_def, supportDim_eq_affineDim_coe, Convex.affineDim_def,
    ← Subtype.range_coe (s := (V : Set (Fin n → ℝ)))]
  exact hV.finrank_vectorSpan (n := k) (by simpa using hcard)
theorem isPolytope_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)}
    (hΔ : Δ ∈ dSimplices Apos) : Convex.IsPolytope Δ := by
  obtain ⟨V, _, _, _, rfl⟩ := mem_dSimplices_iff.mp hΔ; exact isPolytope_supportHull V
theorem nonempty_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)}
    (hΔ : Δ ∈ dSimplices Apos) : Δ.Nonempty := by
  obtain ⟨V, _, _, hcard, rfl⟩ := mem_dSimplices_iff.mp hΔ
  exact supportHull_nonempty (Finset.card_pos.mp (by omega))
theorem subset_supportHull_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) : Δ ⊆ supportHull Apos := by
  obtain ⟨V, hsub, _, _, rfl⟩ := mem_dSimplices_iff.mp hΔ; exact supportHull_mono hsub
theorem affineDim_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)}
    (hΔ : Δ ∈ dSimplices Apos) : Convex.affineDim Δ = supportDim Apos := by
  obtain ⟨V, _, hV, hcard, rfl⟩ := mem_dSimplices_iff.mp hΔ
  exact affineDim_supportHull_of_affineIndependent hV hcard
private lemma exists_barycentric_coords_of_affineIndependent {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) :
    ∃ f : ↥V → (Fin n → ℝ) →ᴬ[ℝ] ℝ, (∀ u : ↥V, f u u.1 = 1) ∧ (∀ u w : ↥V, u ≠ w → f u w.1 = 0) ∧
      (∀ z ∈ affineSpan ℝ (V : Set (Fin n → ℝ)), ∑ u : ↥V, f u z = 1 ∧ ∑ u : ↥V, f u z • u.1 = z) ∧
      (∀ z, z ∈ supportHull V ↔ z ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) ∧ ∀ u : ↥V, 0 ≤ f u z) ∧
      (∀ z, z ∈ intrinsicInterior ℝ (supportHull V) ↔
        z ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) ∧ ∀ u : ↥V, 0 < f u z) := by
  obtain ⟨f, hf, hfi, hfj⟩ := hV.exists_continuousAffineMap_apply_affineCombination
  have hrng : Set.range (Subtype.val : ↥V → (Fin n → ℝ)) = (V : Set _) := Subtype.range_coe
  have hsp {z : Fin n → ℝ} (hz : z ∈ affineSpan ℝ (V : Set (Fin n → ℝ))) :
      ∑ u : ↥V, f u z = 1 ∧ ∑ u : ↥V, f u z • u.1 = z := by
    rw [← hrng] at hz; obtain ⟨w, hw1, hweq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz
    subst hweq; simp_rw [hf w hw1]
    exact ⟨hw1, (Finset.univ.affineCombination_eq_linear_combination _ _ hw1).symm⟩
  have hnn {u : ↥V} {z : Fin n → ℝ} (hz : z ∈ supportHull V) : 0 ≤ f u z := by
    rw [supportHull_def] at hz
    refine convexHull_min (fun a ha ↦ ?_) ((convex_Ici 0).affine_preimage (f u).toAffineMap) hz
    by_cases hau : (⟨a, ha⟩ : ↥V) = u
    · subst hau; simp [hfi]
    · simp [hfj u ⟨a, ha⟩ (Ne.symm hau)]
  refine ⟨f, hfi, hfj, fun z hz ↦ hsp hz,
    fun z ↦ ⟨fun hz ↦ ⟨?_, fun u ↦ hnn hz⟩, fun ⟨hz, h0⟩ ↦ ?_⟩, fun z ↦ ?_⟩
  · rw [← affineSpan_convexHull, ← supportHull_def]; exact subset_affineSpan ℝ _ hz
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
/-- For affinely independent $V \subseteq \mathbb{R}^n$, $\mathrm{vert}(\mathrm{conv}(V)) = V$. -/
theorem polytopeVertices_supportHull_of_affineIndependent {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) :
    polytopeVertices (supportHull V) = (V : Set (Fin n → ℝ)) := by
  obtain ⟨f, hfi, _, hsp, hmem, _⟩ := exists_barycentric_coords_of_affineIndependent hV
  refine Subset.antisymm (polytopeVertices_supportHull_subset V) fun v hv ↦ ?_
  rw [mem_polytopeVertices_iff, mem_extremePoints]
  refine ⟨subset_supportHull V hv, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  let v₀ : ↥V := ⟨v, hv⟩
  have hle1 {z} (hz : z ∈ supportHull V) : f v₀ z ≤ 1 := by
    obtain ⟨hzA, hnn⟩ := (hmem z).mp hz; rw [← (hsp z hzA).1]
    exact Finset.single_le_sum (fun u _ ↦ hnn u) (Finset.mem_univ v₀)
  have heq1 {z} (hz : z ∈ supportHull V) (h1 : f v₀ z = 1) : z = v := by
    obtain ⟨hzA, hnn⟩ := (hmem z).mp hz; obtain ⟨hsum, hlin⟩ := hsp z hzA
    have h0 : ∀ u : ↥V, u ≠ v₀ → f u z = 0 := fun u hu ↦ by
      have := Finset.add_sum_erase Finset.univ (fun w ↦ f w z) (Finset.mem_univ v₀)
      have := Finset.single_le_sum (fun w _ ↦ hnn w) (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
      have := hnn u; linarith
    rw [← hlin, Fintype.sum_eq_single v₀ (fun u hu ↦ by rw [h0 u hu, zero_smul]), h1, one_smul]
  have hfv : a * f v₀ x + b * f v₀ y = 1 := by
    have := congrArg (f v₀) hcomb
    rw [show a • x + b • y = AffineMap.lineMap y x a by
      simp [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm],
      ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      smul_eq_mul, smul_eq_mul, show 1 - a = b by linarith] at this
    linarith [hfi v₀]
  have := hle1 hx; have := hle1 hy; exact ⟨heq1 hx (by nlinarith), heq1 hy (by nlinarith)⟩
theorem polytopeVertices_subset_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    polytopeVertices Δ ⊆ (Apos : Set (Fin n → ℝ)) := by
  obtain ⟨V, hsub, hV, _, rfl⟩ := mem_dSimplices_iff.mp hΔ
  rw [polytopeVertices_supportHull_of_affineIndependent hV]; exact Finset.coe_subset.mpr hsub
private lemma supportHull_insert_eq_pyramid {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (T : Finset (Fin n → ℝ)) (s : Fin n → ℝ) :
    supportHull (insert s T) = Convex.pyramid (supportHull T) s := by
  rw [supportHull_def, supportHull_def, Convex.pyramid_def, Finset.coe_insert]
  exact Subset.antisymm
    (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ (T : Set (Fin n → ℝ)))))
    (convexHull_min (Set.insert_subset
      (subset_convexHull ℝ (insert s (T : Set (Fin n → ℝ))) (mem_insert s _))
      (convexHull_mono (subset_insert s _))) (convex_convexHull ℝ _))
/-- Removing one vertex $v$ from affinely independent $V$ ($\#V \ge 2$) yields a facet. -/
theorem isFacet_supportHull_erase {n : ℕ} [DecidableEq (Fin n → ℝ)] {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) (hcard : 2 ≤ V.card)
    {v : Fin n → ℝ} (hv : v ∈ V) :
    Convex.IsFacet (supportHull V) (supportHull (V.erase v)) := by
  have hpyr : supportHull V = Convex.pyramid (supportHull (V.erase v)) v := by
    conv_lhs => rw [← Finset.insert_erase hv]; exact supportHull_insert_eq_pyramid (V.erase v) v
  have hbase_ne : (supportHull (V.erase v)).Nonempty :=
    supportHull_nonempty (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega))
  have hv_not_aff : v ∉ affineSpan ℝ (supportHull (V.erase v)) := by
    rw [supportHull_def, affineSpan_convexHull]
    have hnot := hV.notMem_affineSpan_sdiff ⟨v, hv⟩ Set.univ
    rwa [show (Subtype.val : ↥V → (Fin n → ℝ)) '' (Set.univ \ {⟨v, hv⟩}) = (V.erase v : Set _) by
      ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Finset.mem_coe, Finset.mem_erase, Subtype.exists]
      exact ⟨fun ⟨y, hy, hne, heq⟩ ↦ ⟨heq ▸ fun h ↦ hne (Subtype.ext h), heq ▸ hy⟩,
        fun ⟨hne, hx⟩ ↦ ⟨x, hx, fun h ↦ hne (congrArg Subtype.val h), rfl⟩⟩] at hnot
  rw [hpyr, Convex.isFacet_iff]
  have hdim := Convex.affineDim_pyramid hbase_ne hv_not_aff
  exact ⟨Convex.isFace_base_pyramid (isPolytope_supportHull _).convex hbase_ne hv_not_aff,
    hbase_ne, fun heq ↦ by rw [← heq] at hdim; omega, hdim.symm⟩
/-- Every facet of $\mathrm{conv}(V)$ ($V$ affinely independent, $\#V \ge 2$) is
$\mathrm{conv}(V \setminus \{v\})$ for a unique $v \in V$. -/
theorem isFacet_supportHull_iff_existsUnique_erase {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {V : Finset (Fin n → ℝ)} (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)))
    (hcard : 2 ≤ V.card) {Γ : Set (Fin n → ℝ)} :
    Convex.IsFacet (supportHull V) Γ ↔ ∃! v : Fin n → ℝ, v ∈ V ∧ Γ = supportHull (V.erase v) := by
  classical
  have hmono {U : Finset (Fin n → ℝ)} (hUV : U ⊆ V) :
      AffineIndependent ℝ (Subtype.val : ↥U → (Fin n → ℝ)) :=
    AffineIndepOn.mono (p := id) hV (Finset.coe_subset.mpr hUV)
  refine ⟨fun hΓ ↦ ?_, fun ⟨v, ⟨hvV, hΓeq⟩, _⟩ ↦ hΓeq ▸ isFacet_supportHull_erase hV hcard hvV⟩
  obtain ⟨hface, hΓne, _, hdim⟩ := Convex.isFacet_iff.mp hΓ
  have hΓeq := hface.eq_convexHull_extremePoints (isPolytope_supportHull V)
  rw [← polytopeVertices_def, polytopeVertices_supportHull_of_affineIndependent hV] at hΓeq
  let W : Finset (Fin n → ℝ) := V.filter (· ∈ Γ)
  rw [show (V : Set _) ∩ Γ = (W : Set _) by ext x; simp [W], ← supportHull_def] at hΓeq
  have hWsub : W ⊆ V := Finset.filter_subset _ V
  have hWne : W.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, supportHull_def, Finset.coe_empty, convexHull_empty] at hΓeq; exact hΓne.ne_empty hΓeq
  have hWdim := affineDim_supportHull_of_affineIndependent (hmono hWsub)
    (Nat.sub_add_cancel (Finset.card_pos.mpr hWne)).symm
  have hVdim := affineDim_supportHull_of_affineIndependent hV
    (show V.card = (V.card - 1) + 1 by omega)
  rw [← hΓeq] at hWdim
  have hc1 : (V \ W).card = 1 := by
    have := Finset.card_pos.mpr hWne
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWsub]; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
  have hvV : v ∈ V := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1
  have hW_erase : W = V.erase v := by
    ext x; have hx_sdiff : x ∈ V \ W ↔ x = v := by rw [hv, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hx_sdiff; rw [Finset.mem_erase]
    exact ⟨fun hxW ↦ ⟨fun hxv ↦ (hx_sdiff.mpr hxv).2 hxW, hWsub hxW⟩,
      fun ⟨hxv, hxV⟩ ↦ by_contra fun hxW ↦ hxv (hx_sdiff.mp ⟨hxV, hxW⟩)⟩
  refine ⟨v, ⟨hvV, hW_erase ▸ hΓeq⟩, fun u ⟨huV, huΓ⟩ ↦ by_contra fun huv ↦ ?_⟩
  have hverts := congrArg polytopeVertices (huΓ.symm.trans (hW_erase ▸ hΓeq))
  rw [polytopeVertices_supportHull_of_affineIndependent (hmono (Finset.erase_subset u V)),
    polytopeVertices_supportHull_of_affineIndependent (hmono (Finset.erase_subset v V)),
    Finset.coe_inj] at hverts
  have hv_mem : v ∈ V.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvV⟩
  rw [hverts] at hv_mem; exact (Finset.mem_erase.mp hv_mem).1 rfl
/-- **Carathéodory $d$-simplex cover**: if $S \subseteq \mathcal{A}_+$ has
$\dim(\mathrm{conv}(S)) = \dim(\mathrm{conv}(\mathcal{A}_+))$, then $\mathrm{conv}(S)$ is the union
of all $d$-simplices $\Delta \in \Lambda(\mathcal{A}_+)$ contained in $\mathrm{conv}(S)$. -/
theorem supportHull_eq_biUnion_dSimplices {n : ℕ} {Apos S : Finset (Fin n → ℝ)}
    (hSA : S ⊆ Apos) (hdim : supportDim S = supportDim Apos) :
    supportHull S = ⋃ Δ ∈ dSimplices Apos, ⋃ (_ : Δ ⊆ supportHull S), Δ := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ _ ↦ iUnion_subset fun h ↦ h)
  rw [supportHull_def, convexHull_eq_union] at hx
  obtain ⟨T, hxT⟩ := mem_iUnion.mp hx; obtain ⟨hTS_coe, hxT⟩ := mem_iUnion.mp hxT
  obtain ⟨hTaff, hxT⟩ := mem_iUnion.mp hxT
  let 𝒜 := S.powerset.filter fun U : Finset (Fin n → ℝ) ↦
    T ⊆ U ∧ AffineIndependent ℝ (Subtype.val : ↥U → (Fin n → ℝ))
  obtain ⟨V, hV𝒜, hVmax⟩ := Finset.exists_max_image 𝒜 Finset.card
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.coe_subset.mp hTS_coe),
      Finset.Subset.refl _, hTaff⟩⟩
  obtain ⟨hVS_pow, hTV, hVaff⟩ := Finset.mem_filter.mp hV𝒜
  have hVS : V ⊆ S := Finset.mem_powerset.mp hVS_pow
  have hsp : affineSpan ℝ (V : Set (Fin n → ℝ)) = affineSpan ℝ (S : Set (Fin n → ℝ)) := by
    refine le_antisymm (affineSpan_mono ℝ (Finset.coe_subset.mpr hVS)) (affineSpan_le.mpr ?_)
    intro s hsS; by_contra hsnot
    have hsV : s ∉ V := fun h ↦ hsnot (subset_affineSpan ℝ _ h)
    have hins : AffineIndependent ℝ (Subtype.val : ↥(insert s V) → (Fin n → ℝ)) := by
      have hi : AffineIndepOn ℝ id (insert s (V : Set (Fin n → ℝ))) :=
        AffineIndepOn.insert (p := id) hVaff (by simpa using hsnot)
      rwa [← Finset.coe_insert] at hi
    have hle := hVmax (insert s V) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hsS hVS),
        hTV.trans (Finset.subset_insert s V), hins⟩)
    rw [Finset.card_insert_of_notMem hsV] at hle; omega
  have hVne : V.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    rw [Finset.subset_empty.mp hTV, Finset.coe_empty, convexHull_empty] at hxT; exact hxT
  have hVc : 1 ≤ V.card := Finset.card_pos.mpr hVne
  have hVdim : Convex.affineDim (supportHull V) = supportDim Apos := by
    rw [← supportDim_def, supportDim_eq_affineDim_coe,
      Convex.affineDim_eq_finrank_direction_affineSpan, hsp,
      ← Convex.affineDim_eq_finrank_direction_affineSpan, ← supportDim_eq_affineDim_coe, hdim]
  have := affineDim_supportHull_of_affineIndependent hVaff (Nat.sub_add_cancel hVc).symm
  exact mem_iUnion₂.mpr ⟨supportHull V,
    mem_dSimplices_iff.mpr ⟨V, hVS.trans hSA, hVaff, by omega, rfl⟩,
    mem_iUnion.mpr ⟨supportHull_mono hVS,
      by rw [supportHull_def]; exact convexHull_mono (Finset.coe_subset.mpr hTV) hxT⟩⟩

end SimplicesAndBarycentric

/-! ### 3. Regular and point subdivisions, $\mathcal{F}(\mathcal{A}_+)$, Def. 3.1, Remark 3.2 -/

section RegularSubdivisionsAndNonseparable

private noncomputable def lowerPoints {n : ℕ} (Apos : Finset (Fin n → ℝ)) (ω : ↥Apos → ℝ)
    (u : Fin n → ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact (Apos.attach.filter fun a ↦
    ∀ b : ↥Apos, (∑ i : Fin n, u i * a.1 i) + ω a ≤ (∑ i : Fin n, u i * b.1 i) + ω b).image
    Subtype.val
private lemma mem_lowerPoints_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)} {ω : ↥Apos → ℝ}
    {u a : Fin n → ℝ} : a ∈ lowerPoints Apos ω u ↔ ∃ ha : a ∈ Apos, ∀ b : ↥Apos,
      (∑ i : Fin n, u i * a i) + ω ⟨a, ha⟩ ≤ (∑ i : Fin n, u i * b.1 i) + ω b := by
  classical
  rw [lowerPoints, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨x, hx, hmin, heq⟩ ↦ ⟨heq ▸ hx, heq ▸ hmin⟩, fun ⟨ha, hmin⟩ ↦ ⟨a, ha, hmin, rfl⟩⟩
private lemma lowerPoints_subset {n : ℕ} (Apos : Finset (Fin n → ℝ)) (ω : ↥Apos → ℝ)
    (u : Fin n → ℝ) : lowerPoints Apos ω u ⊆ Apos := fun _ ha ↦ (mem_lowerPoints_iff.mp ha).1
private lemma lowerPoints_nonempty {n : ℕ} {Apos : Finset (Fin n → ℝ)} (hA : Apos.Nonempty)
    (ω : ↥Apos → ℝ) (u : Fin n → ℝ) : (lowerPoints Apos ω u).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun b : ↥Apos ↦ (∑ i : Fin n, u i * b.1 i) + ω b) ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
  exact ⟨a.1, mem_lowerPoints_iff.mpr ⟨a.2, fun b ↦ hmin b (Finset.mem_univ b)⟩⟩
/-- Projected lower-hull cell $\mathrm{conv}(\mathrm{lowerPoints}(\mathcal{A}_+, \omega, u))$. -/
noncomputable def lowerCell {n : ℕ} (Apos : Finset (Fin n → ℝ)) (ω : ↥Apos → ℝ)
    (u : Fin n → ℝ) : Set (Fin n → ℝ) := supportHull (lowerPoints Apos ω u)
/-- The **regular polyhedral subdivision** of $\mathcal{A}_+$ induced by $\omega$. -/
noncomputable def regularSubdivision {n : ℕ} (Apos : Finset (Fin n → ℝ)) (ω : ↥Apos → ℝ) :
    Finset (Set (Fin n → ℝ)) := by
  classical
  exact if Apos.Nonempty then
    (Apos.powerset.image supportHull).filter fun C ↦ ∃ u : Fin n → ℝ, lowerCell Apos ω u = C
  else ∅
theorem regularSubdivision_def {n : ℕ} (Apos : Finset (Fin n → ℝ)) (ω : ↥Apos → ℝ) :
    regularSubdivision Apos ω = (by
      classical
      exact if Apos.Nonempty then
        (Apos.powerset.image supportHull).filter fun C ↦ ∃ u : Fin n → ℝ, lowerCell Apos ω u = C
      else ∅) := by rfl
theorem mem_regularSubdivision_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)} (hA : Apos.Nonempty)
    {ω : ↥Apos → ℝ} {C : Set (Fin n → ℝ)} :
    C ∈ regularSubdivision Apos ω ↔ ∃ u : Fin n → ℝ, lowerCell Apos ω u = C := by
  classical
  simp only [regularSubdivision_def, hA, ↓reduceIte, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨u, hu⟩ ↦ ⟨Finset.mem_image.mpr
    ⟨lowerPoints Apos ω u, Finset.mem_powerset.mpr (lowerPoints_subset Apos ω u), hu⟩, u, hu⟩⟩
@[simp] theorem regularSubdivision_empty {n : ℕ} (ω : ↥(∅ : Finset (Fin n → ℝ)) → ℝ) :
    regularSubdivision (∅ : Finset (Fin n → ℝ)) ω = ∅ := by simp [regularSubdivision_def]
/-- Polyhedral subdivision of $\mathrm{conv}(\mathcal{A}_+)$ with vertices in $\mathcal{A}_+$. -/
def IsPointSubdivision {n : ℕ} (Apos : Finset (Fin n → ℝ)) (𝒴 : Finset (Set (Fin n → ℝ))) : Prop :=
  Convex.IsPolyhedralSubdivision (supportHull Apos) 𝒴 ∧
    ∀ C ∈ 𝒴, polytopeVertices C ⊆ (Apos : Set (Fin n → ℝ))
@[simp, grind =] theorem isPointSubdivision_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {𝒴 : Finset (Set (Fin n → ℝ))} : IsPointSubdivision Apos 𝒴 ↔
      Convex.IsPolyhedralSubdivision (supportHull Apos) 𝒴 ∧
        ∀ C ∈ 𝒴, polytopeVertices C ⊆ (Apos : Set (Fin n → ℝ)) := by rfl
/-- Regular polyhedral subdivision of $\mathcal{A}_+$ induced by some height vector $\omega$. -/
def IsRegularSubdivision {n : ℕ} (Apos : Finset (Fin n → ℝ))
    (𝒴 : Finset (Set (Fin n → ℝ))) : Prop := ∃ ω : ↥Apos → ℝ, 𝒴 = regularSubdivision Apos ω
@[simp, grind =] theorem isRegularSubdivision_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {𝒴 : Finset (Set (Fin n → ℝ))} :
    IsRegularSubdivision Apos 𝒴 ↔ ∃ ω : ↥Apos → ℝ, 𝒴 = regularSubdivision Apos ω := by rfl
private lemma minimizer_supportHull_eq {n : ℕ} {S : Finset (Fin n → ℝ)} {v : Fin n → ℝ} {m : ℝ}
    [DecidablePred fun a : Fin n → ℝ ↦ dotStrongDual v a ≤ m]
    (hle : ∀ a ∈ S, m ≤ dotStrongDual v a) :
    {x ∈ supportHull S | dotStrongDual v x ≤ m} =
      supportHull (S.filter fun a ↦ dotStrongDual v a ≤ m) ∧
    Convex.IsFace (supportHull S)
      (supportHull (S.filter fun a ↦ dotStrongDual v a ≤ m)) := by
  let S' := S.filter fun a ↦ dotStrongDual v a ≤ m
  have hpos : supportHull S ⊆ posHalfspace v (-m) := by
    rw [supportHull_def]; refine convexHull_min (fun a ha ↦ ?_) (fun x hx y hy a b ha hb hab ↦ ?_)
    · rw [mem_posHalfspace_iff, ← dotStrongDual_apply]; linarith [hle a ha]
    · simp only [mem_posHalfspace_iff, ← dotStrongDual_apply, map_add, map_smul,
        smul_eq_mul] at hx hy ⊢
      have : a * dotStrongDual v x + b * dotStrongDual v y + -m =
          a * (dotStrongDual v x + -m) + b * (dotStrongDual v y + -m) := by
        linear_combination m * hab
      nlinarith
  have hF_inter : {x ∈ supportHull S | dotStrongDual v x ≤ m} =
      supportHull S ∩ affineHyperplane v (-m) := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_affineHyperplane_iff, dotStrongDual_apply]
    exact and_congr_right fun hxS ↦ ⟨fun h ↦ by linarith [mem_posHalfspace_iff.mp (hpos hxS)],
      fun h ↦ by linarith⟩
  have hface : Convex.IsFace (supportHull S) {x ∈ supportHull S | dotStrongDual v x ≤ m} :=
    hF_inter ▸ isFace_inter_affineHyperplane hpos
  have heq : {x ∈ supportHull S | dotStrongDual v x ≤ m} = supportHull S' := Subset.antisymm
    (by rw [hface.eq_convexHull_extremePoints (isPolytope_supportHull S), supportHull_def S']
        refine convexHull_mono (fun a ha ↦ ?_)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨polytopeVertices_supportHull_subset S (mem_polytopeVertices_iff.mpr ha.1), ha.2.2⟩))
    (by rw [supportHull_def]
        exact convexHull_min (fun a ha ↦ ⟨subset_supportHull S (Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2⟩) (hface.convex (isPolytope_supportHull S).convex))
  exact ⟨heq, heq ▸ hface⟩
/-- Every regular subdivision of $\mathcal{A}_+$ is a point polyhedral subdivision. -/
theorem isPointSubdivision_regularSubdivision {n : ℕ} (Apos : Finset (Fin n → ℝ))
    (ω : ↥Apos → ℝ) : IsPointSubdivision Apos (regularSubdivision Apos ω) := by
  classical
  rcases Apos.eq_empty_or_nonempty with rfl | hA
  · rw [regularSubdivision_empty]
    exact ⟨⟨by simp, by simp [supportHull_def], by simp, by simp⟩, by simp⟩
  · have hm (u : Fin n → ℝ) : ∃ m : ℝ, (∀ b : ↥Apos, m ≤ dotStrongDual u b.1 + ω b) ∧
        ∀ b : ↥Apos, b.1 ∈ lowerPoints Apos ω u ↔ dotStrongDual u b.1 + ω b = m := by
      obtain ⟨a₀, ha₀LP⟩ := lowerPoints_nonempty hA ω u
      obtain ⟨ha₀A, ha₀_min⟩ := mem_lowerPoints_iff.mp ha₀LP
      simp_rw [dotStrongDual_comm] at ha₀_min
      refine ⟨dotStrongDual u a₀ + ω ⟨a₀, ha₀A⟩, ha₀_min, fun b ↦ ?_⟩
      rw [mem_lowerPoints_iff]; simp_rw [dotStrongDual_comm]
      exact ⟨fun ⟨_, hmin⟩ ↦ le_antisymm (hmin ⟨a₀, ha₀A⟩) (ha₀_min b),
        fun heq ↦ ⟨b.2, fun c ↦ heq.le.trans (ha₀_min c)⟩⟩
    refine ⟨⟨fun C hC ↦ ?_, ?_, fun C hC F hF hFne ↦ ?_, fun C₁ h₁ C₂ h₂ ↦ ?_⟩, fun C hC ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := (mem_regularSubdivision_iff hA).mp hC
      exact ⟨isPolytope_supportHull _, supportHull_nonempty (lowerPoints_nonempty hA ω u)⟩
    · refine Subset.antisymm (iUnion₂_subset fun C hC ↦ ?_) fun x hxA ↦ ?_
      · obtain ⟨u, rfl⟩ := (mem_regularSubdivision_iff hA).mp hC
        exact supportHull_mono (lowerPoints_subset Apos ω u)
      · let S_lift : Finset ((Fin n → ℝ) × ℝ) := Apos.attach.image fun a ↦ (a.1, ω a)
        let P_lift : Set ((Fin n → ℝ) × ℝ) := convexHull ℝ (S_lift : Set ((Fin n → ℝ) × ℝ))
        have hP_poly : Convex.IsPolytope P_lift := ⟨S_lift, rfl⟩
        rw [supportHull_def] at hxA
        obtain ⟨w, hw_nn, hw_sum, hxeq⟩ := Finset.mem_convexHull'.mp hxA
        let z_init : ℝ := ∑ a ∈ Apos.attach, w a.1 * ω a
        have hp_init : (x, z_init) ∈ P_lift := by
          rw [show (x, z_init) = ∑ a ∈ Apos.attach, w a.1 • (a.1, ω a) from
            Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst]; rw [← hxeq,
              Finset.sum_attach Apos (fun a ↦ w a • a)]) (by simp [z_init, Prod.snd_sum])]
          exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hw_nn a.1 a.2)
            (by rw [Finset.sum_attach Apos w]; exact hw_sum) fun a _ ↦ subset_convexHull ℝ _
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ a)))
        obtain ⟨z₀, ⟨⟨p₀, ⟨hp₀P, hp₀1⟩, hp₀2⟩, hz₀_min⟩⟩ :=
          ((hP_poly.isCompact.inter_right
            (isClosed_eq continuous_fst continuous_const)).image continuous_snd).exists_isLeast
            ⟨z_init, (x, z_init), ⟨hp_init, rfl⟩, rfl⟩
        have hp₀ : (x, z₀) ∈ P_lift := by rwa [← (Prod.ext hp₀1 hp₀2 : p₀ = (x, z₀))]
        obtain ⟨m, g, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp
          (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
            ⟨⟨(x, z₀), hp₀⟩, hP_poly⟩).isConvexPolyhedron
        have hg_le (p) (hp : p ∈ P_lift) (j : Fin m) : g j p ≤ 0 := by rw [hP_eq] at hp; exact hp j
        have ⟨j, hgj0, hgj_neg⟩ : ∃ j : Fin m, g j (x, z₀) = 0 ∧ (g j).linear (0, 1) < 0 := by
          by_contra hall; push Not at hall
          have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin m, g j (x, z₀ - t) ≤ 0 := by
            refine Filter.eventually_all.mpr fun j ↦ ?_
            rcases lt_or_eq_of_le (hg_le (x, z₀) hp₀ j) with hlt | heq0
            · have hcont : Continuous fun t : ℝ ↦ g j (x, z₀ - t) :=
                (g j).continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
              filter_upwards [nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
                ((isOpen_lt hcont continuous_const).mem_nhds (by simpa using hlt))] with _ ht
              exact le_of_lt ht
            · filter_upwards [self_mem_nhdsWithin] with t ht
              have hv := (g j).toAffineMap.linear_apply_vsub (x, z₀ - t) (x, z₀)
              rw [ContinuousAffineMap.coe_toAffineMap,
                show (x, z₀ - t) -ᵥ (x, z₀) = (-t) • ((0 : Fin n → ℝ), (1 : ℝ)) from
                  Prod.ext (by simp [vsub_eq_sub]) (by simp [vsub_eq_sub]),
                map_smul, smul_eq_mul, vsub_eq_sub, heq0] at hv
              linarith [mul_nonneg (le_of_lt ht) (hall j heq0)]
          obtain ⟨t, ht_pos, ht_le⟩ :=
            (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hev).exists
          have hmem_t : (x, z₀ - t) ∈ P_lift := by rw [hP_eq]; exact ht_le
          linarith [hz₀_min ⟨(x, z₀ - t), ⟨hmem_t, rfl⟩, rfl⟩, mem_Ioi.mp ht_pos]
        set γ : ℝ := -(g j).linear (0, 1); have hγ_pos : 0 < γ := neg_pos.mpr hgj_neg
        let u : Fin n → ℝ := fun i ↦ -γ⁻¹ * (g j).linear (Pi.single i 1, 0)
        have hg_decomp (y : Fin n → ℝ) (z : ℝ) :
            -γ⁻¹ * g j (y, z) = dotStrongDual u y + z - γ⁻¹ * g j (0, 0) := by
          have hv := (g j).toAffineMap.linear_apply_vsub (y, z) (0, 0)
          rw [ContinuousAffineMap.coe_toAffineMap,
            show (y, z) -ᵥ ((0 : Fin n → ℝ), (0 : ℝ)) =
              (∑ i : Fin n, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
                z • ((0 : Fin n → ℝ), (1 : ℝ)) from
              Prod.ext (by ext i; simp [vsub_eq_sub, Prod.fst_sum, Finset.sum_apply,
                Pi.single_apply]) (by simp [vsub_eq_sub, Prod.snd_sum]),
            map_add, map_sum, map_smul, smul_eq_mul, vsub_eq_sub] at hv
          have hu_sum : -γ⁻¹ * ∑ i : Fin n, (g j).linear (y i • (Pi.single i 1, 0)) =
              dotStrongDual u y := by
            rw [dotStrongDual_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; dsimp [u]; ring
          have hzz : -γ⁻¹ * (z * (g j).linear (0, 1)) = z := by
            rw [show (g j).linear (0, 1) = -γ by dsimp [γ]; ring]; field_simp [hγ_pos.ne']
          have hmul := congrArg (-γ⁻¹ * ·) hv; rw [mul_add, mul_sub] at hmul
          linarith [hmul, hu_sum, hzz]
        have hmin_all (b : ↥Apos) : γ⁻¹ * g j (0, 0) ≤ dotStrongDual u b.1 + ω b := by
          have hle0 := hg_le (b.1, ω b) (subset_convexHull ℝ _
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ b)))) j
          linarith [hg_decomp b.1 (ω b),
            mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ_pos.le) hle0]
        have hx0_eq : dotStrongDual u x + z₀ = γ⁻¹ * g j (0, 0) := by
          have h := hg_decomp x z₀; rw [hgj0, mul_zero] at h; linarith
        obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := Finset.mem_convexHull'.mp hp₀
        have hdiff0 :
            ∑ q ∈ S_lift, α q * ((dotStrongDual u q.1 + q.2) - γ⁻¹ * g j (0, 0)) = 0 := by
          have h1 := congrArg Prod.fst hα_eq; have h2 := congrArg Prod.snd hα_eq
          simp only [Prod.fst_sum, Prod.smul_fst, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h1 h2
          have hexp : ∑ q ∈ S_lift, α q * ((dotStrongDual u q.1 + q.2) - γ⁻¹ * g j (0, 0)) =
              (dotStrongDual u x + z₀) - γ⁻¹ * g j (0, 0) := by
            rw [← h1, ← h2, map_sum]; simp only [map_smul, smul_eq_mul, mul_sub, mul_add,
              Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hα_sum, one_mul]
          linarith
        have hactive (q) (hq : q ∈ S_lift) (hαpos : α q ≠ 0) : q.1 ∈ lowerPoints Apos ω u := by
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
          have ht := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ by
            obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hr
            exact mul_nonneg (hα_nn _ hr) (sub_nonneg.mpr (hmin_all b'))).mp hdiff0 _ hq
          have heq_b : dotStrongDual u b.1 + ω b = γ⁻¹ * g j (0, 0) :=
            (mul_eq_zero.mp ht).elim (fun h0 ↦ absurd h0 hαpos) fun h0 ↦ by linarith
          exact mem_lowerPoints_iff.mpr ⟨b.2, fun b' ↦ by
            simp_rw [dotStrongDual_comm]; exact heq_b.le.trans (hmin_all b')⟩
        refine mem_iUnion₂.mpr ⟨lowerCell Apos ω u,
          (mem_regularSubdivision_iff hA).mpr ⟨u, rfl⟩, ?_⟩
        rw [lowerCell, supportHull_def]
        have hx_fst : x = ∑ q ∈ S_lift.filter (fun q ↦ α q ≠ 0), α q • q.1 := by
          have h1 := congrArg Prod.fst hα_eq; simp only [Prod.fst_sum, Prod.smul_fst] at h1
          rw [← h1]; exact (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ by
            have : α q = 0 := not_ne_iff.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
            rw [this, zero_smul]).symm
        rw [hx_fst]; exact (convex_convexHull ℝ _).sum_mem
          (fun q hq ↦ hα_nn q (Finset.filter_subset _ _ hq))
          (by rw [Finset.sum_filter_ne_zero, hα_sum]) fun q hq ↦ subset_convexHull ℝ _
            (Finset.mem_coe.mpr (hactive q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2))
    · rcases eq_or_ne F C with rfl | hFC
      · exact hC
      obtain ⟨u, rfl⟩ := (mem_regularSubdivision_iff hA).mp hC
      obtain ⟨v, w, _, _, hF_inter, hC_pos⟩ :=
        exists_isSupportingHyperplane_of_isFace_ne hF hFne hFC
      let m₂ : ℝ := -w
      have hle_S : ∀ a ∈ lowerPoints Apos ω u, m₂ ≤ dotStrongDual v a := fun a ha ↦ by
        have := mem_posHalfspace_iff.mp (hC_pos (subset_supportHull _ ha))
        rw [← dotStrongDual_apply] at this; dsimp [m₂]; linarith
      let S_F := (lowerPoints Apos ω u).filter fun a ↦ dotStrongDual v a ≤ m₂
      have hFeq : F = supportHull S_F := by
        rw [← (minimizer_supportHull_eq hle_S).1, ← hF_inter, lowerCell]
        ext y; simp only [mem_inter_iff, mem_affineHyperplane_iff, mem_ofPred_eq,
          dotStrongDual_apply, m₂]
        exact and_congr_right fun hy ↦ ⟨fun h ↦ by linarith,
          fun h ↦ by linarith [mem_posHalfspace_iff.mp (hC_pos hy)]⟩
      have hSF_ne : S_F.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; obtain ⟨x₀, hx₀F⟩ := hFne
        rw [hFeq, hemp, supportHull_def, Finset.coe_empty, convexHull_empty] at hx₀F; exact hx₀F
      obtain ⟨a₀, ha₀SF⟩ := hSF_ne; have ha₀LP := (Finset.mem_filter.mp ha₀SF).1
      obtain ⟨m₁, hm₁_min, hm₁_iff⟩ := hm u; have ha₀A := lowerPoints_subset Apos ω u ha₀LP
      have ha₀_m₁ : dotStrongDual u a₀ + ω ⟨a₀, ha₀A⟩ = m₁ := (hm₁_iff ⟨a₀, ha₀A⟩).mp ha₀LP
      have ha₀_v : dotStrongDual v a₀ = m₂ :=
        le_antisymm (Finset.mem_filter.mp ha₀SF).2 (hle_S a₀ ha₀LP)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b : ↥Apos, b.1 ∉ lowerPoints Apos ω u →
          m₁ + t * m₂ < dotStrongDual u b.1 + ω b + t * dotStrongDual v b.1 := by
        refine Filter.eventually_all.mpr fun b ↦ ?_
        by_cases hb : b.1 ∈ lowerPoints Apos ω u
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hb h
        · have hgt : m₁ < dotStrongDual u b.1 + ω b :=
            lt_of_le_of_ne (hm₁_min b) fun h ↦ hb ((hm₁_iff b).mpr h.symm)
          have hopen : IsOpen {t : ℝ | m₁ + t * m₂ <
              dotStrongDual u b.1 + ω b + t * dotStrongDual v b.1} :=
            isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
              (continuous_const.add (continuous_id.mul continuous_const))
          filter_upwards [nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
            (hopen.mem_nhds (x := (0 : ℝ)) (by simpa using hgt))] with _ ht _ using ht
      obtain ⟨ε, hε_pos, hε_lt⟩ :=
        (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hev).exists
      have hε0 : 0 < ε := mem_Ioi.mp hε_pos
      have hu'_eval (y : Fin n → ℝ) :
          dotStrongDual (u + ε • v) y = dotStrongDual u y + ε * dotStrongDual v y := by
        simp only [dotStrongDual_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine (mem_regularSubdivision_iff hA).mpr ⟨u + ε • v, ?_⟩
      rw [lowerCell, hFeq]; congr 1; ext x; rw [mem_lowerPoints_iff]; simp_rw [dotStrongDual_comm]
      refine ⟨fun ⟨hxA, hmin'⟩ ↦ ?_, fun hxSF ↦ ?_⟩
      · have hcmp := hmin' ⟨a₀, ha₀A⟩; rw [hu'_eval x, hu'_eval a₀, ha₀_v] at hcmp
        by_cases hxLP : x ∈ lowerPoints Apos ω u
        · have := (hm₁_iff ⟨x, hxA⟩).mp hxLP; exact Finset.mem_filter.mpr ⟨hxLP, by nlinarith⟩
        · exfalso; linarith [hε_lt ⟨x, hxA⟩ hxLP, ha₀_m₁]
      · obtain ⟨hxLP, hxv_le⟩ := Finset.mem_filter.mp hxSF
        have hxA := lowerPoints_subset Apos ω u hxLP; have heq_u := (hm₁_iff ⟨x, hxA⟩).mp hxLP
        have hxv_eq := le_antisymm hxv_le (hle_S x hxLP)
        refine ⟨hxA, fun b ↦ ?_⟩; rw [hu'_eval x, hu'_eval b.1, hxv_eq]
        by_cases hbLP : b.1 ∈ lowerPoints Apos ω u
        · nlinarith [hle_S b.1 hbLP, hm₁_min b, heq_u]
        · linarith [hε_lt b hbLP, heq_u]
    · have hinter (u₁ u₂ : Fin n → ℝ) :
          lowerCell Apos ω u₁ ∩ lowerCell Apos ω u₂ =
            supportHull (lowerPoints Apos ω u₁ ∩ lowerPoints Apos ω u₂) ∧
          Convex.IsFace (lowerCell Apos ω u₁)
            (supportHull (lowerPoints Apos ω u₁ ∩ lowerPoints Apos ω u₂)) := by
        obtain ⟨m₁, hm₁_min, hm₁_iff⟩ := hm u₁; obtain ⟨m₂, hm₂_min, hm₂_iff⟩ := hm u₂
        set S₁ := lowerPoints Apos ω u₁; set S₂ := lowerPoints Apos ω u₂
        have hdiff_dual (a : Fin n → ℝ) :
            dotStrongDual (u₂ - u₁) a = dotStrongDual u₂ a - dotStrongDual u₁ a := by
          simp only [dotStrongDual_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        have hflt : S₁ ∩ S₂ = S₁.filter fun a ↦ dotStrongDual (u₂ - u₁) a ≤ m₂ - m₁ := by
          ext a; rw [Finset.mem_inter, Finset.mem_filter]; refine and_congr_right fun ha₁S ↦ ?_
          have haA := lowerPoints_subset Apos ω u₁ ha₁S; rw [hdiff_dual, hm₂_iff ⟨a, haA⟩]
          exact ⟨fun h2 ↦ by linarith [(hm₁_iff ⟨a, haA⟩).mp ha₁S],
            fun hle ↦ by linarith [(hm₁_iff ⟨a, haA⟩).mp ha₁S, hm₂_min ⟨a, haA⟩]⟩
        have hle_diff : ∀ a ∈ S₁, m₂ - m₁ ≤ dotStrongDual (u₂ - u₁) a := fun a ha₁S ↦ by
          have haA := lowerPoints_subset Apos ω u₁ ha₁S
          rw [hdiff_dual]; linarith [(hm₁_iff ⟨a, haA⟩).mp ha₁S, hm₂_min ⟨a, haA⟩]
        have hge_S₂ {x : Fin n → ℝ} (hx₂ : x ∈ lowerCell Apos ω u₂) :
            dotStrongDual (u₂ - u₁) x ≤ m₂ - m₁ := by
          rw [lowerCell, supportHull_def] at hx₂
          exact convexHull_min (fun b hb₂ ↦ by
              have hbA := lowerPoints_subset Apos ω u₂ hb₂
              change dotStrongDual (u₂ - u₁) b ≤ m₂ - m₁
              rw [hdiff_dual]; linarith [(hm₂_iff ⟨b, hbA⟩).mp hb₂, hm₁_min ⟨b, hbA⟩])
            ((convex_Iic (m₂ - m₁)).affine_preimage
              (dotStrongDual (u₂ - u₁)).toLinearMap.toAffineMap) hx₂
        exact ⟨Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ by
              rw [hflt, ← (minimizer_supportHull_eq hle_diff).1]; exact ⟨hx₁, hge_S₂ hx₂⟩)
            (subset_inter (supportHull_mono Finset.inter_subset_left)
              (supportHull_mono Finset.inter_subset_right)),
          by rw [lowerCell, hflt]; exact (minimizer_supportHull_eq hle_diff).2⟩
      obtain ⟨u₁, rfl⟩ := (mem_regularSubdivision_iff hA).mp h₁
      obtain ⟨u₂, rfl⟩ := (mem_regularSubdivision_iff hA).mp h₂
      exact ⟨(hinter u₁ u₂).1 ▸ (hinter u₁ u₂).2,
        by rw [inter_comm, (hinter u₂ u₁).1]; exact (hinter u₂ u₁).2⟩
    · obtain ⟨u, rfl⟩ := (mem_regularSubdivision_iff hA).mp hC
      exact (polytopeVertices_supportHull_subset _).trans
        (Finset.coe_subset.mpr (lowerPoints_subset Apos ω u))
theorem isPolyhedralSubdivision_regularSubdivision {n : ℕ} (Apos : Finset (Fin n → ℝ))
    (ω : ↥Apos → ℝ) :
    Convex.IsPolyhedralSubdivision (supportHull Apos) (regularSubdivision Apos ω) :=
  (isPointSubdivision_regularSubdivision Apos ω).1
theorem IsRegularSubdivision.isPointSubdivision {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {𝒴 : Finset (Set (Fin n → ℝ))} (h𝒴 : IsRegularSubdivision Apos 𝒴) :
    IsPointSubdivision Apos 𝒴 := by
  obtain ⟨ω, rfl⟩ := h𝒴; exact isPointSubdivision_regularSubdivision Apos ω
/-- Every $d$-simplex $\Delta \in \Lambda(\mathcal{A}_+)$ occurs in some regular subdivision. -/
theorem exists_regularSubdivision_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    ∃ ω : ↥Apos → ℝ, Δ ∈ regularSubdivision Apos ω := by
  classical
  obtain ⟨V, hVA, _, hcard, rfl⟩ := mem_dSimplices_iff.mp hΔ
  obtain ⟨v₀, hv₀⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
  let ω : ↥Apos → ℝ := fun a ↦ if a.1 ∈ V then 0 else 1
  refine ⟨ω, (mem_regularSubdivision_iff ⟨v₀, hVA hv₀⟩).mpr ⟨0, ?_⟩⟩
  rw [lowerCell]; congr 1; ext a; rw [mem_lowerPoints_iff]
  exact ⟨fun ⟨_, hmin⟩ ↦ by
      have h := hmin ⟨v₀, hVA hv₀⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, ω, hv₀, ite_true] at h
      by_contra haV; simp [haV] at h; norm_num at h,
    fun haV ↦ ⟨hVA haV, fun _ ↦ by simp [ω, haV]; split_ifs <;> norm_num⟩⟩
/-- Every singleton $\{a\}$ ($a \in \mathcal{A}_+$) occurs in some regular subdivision. -/
theorem exists_regularSubdivision_singleton {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {a : Fin n → ℝ} (ha : a ∈ Apos) :
    ∃ ω : ↥Apos → ℝ, ({a} : Set (Fin n → ℝ)) ∈ regularSubdivision Apos ω := by
  classical
  let ω : ↥Apos → ℝ := fun b ↦ if b.1 = a then -1 else 0
  refine ⟨ω, (mem_regularSubdivision_iff ⟨a, ha⟩).mpr ⟨0, ?_⟩⟩
  rw [lowerCell, show lowerPoints Apos ω 0 = {a} by
    ext x; rw [mem_lowerPoints_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hmin⟩ ↦ by
        have h := hmin ⟨a, ha⟩
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, ω, ite_true] at h
        by_contra hxa; simp [hxa] at h; linarith,
      fun hxa ↦ by subst hxa; exact ⟨ha, fun _ ↦ by simp [ω]; split_ifs <;> norm_num⟩⟩]
  simp [supportHull_def]
private noncomputable def allPointSubdivisions {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Finset (Finset (Set (Fin n → ℝ))) := by
  classical
  exact ((Apos.powerset.image supportHull).powerset).filter (IsPointSubdivision Apos)
private lemma mem_allPointSubdivisions_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {𝒴 : Finset (Set (Fin n → ℝ))} :
    𝒴 ∈ allPointSubdivisions Apos ↔ IsPointSubdivision Apos 𝒴 := by
  classical
  rw [allPointSubdivisions, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h𝒴 ↦ ⟨Finset.mem_powerset.mpr fun C hC ↦ ?_, h𝒴⟩⟩
  let S := Apos.filter (· ∈ polytopeVertices C)
  exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), by
    rw [supportHull_def, show (S : Set _) = polytopeVertices C by
      ext x; simp only [S, Finset.mem_coe]; rw [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨h𝒴.2 C hC hx, hx⟩⟩,
      polytopeVertices_def, ← (h𝒴.1.isPolytope_of_mem hC).convexHull_extremePoints]⟩
private noncomputable def allRegularSubdivisions {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Finset (Finset (Set (Fin n → ℝ))) := by
  classical
  exact (allPointSubdivisions Apos).filter (IsRegularSubdivision Apos)
private lemma mem_allRegularSubdivisions_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {𝒴 : Finset (Set (Fin n → ℝ))} :
    𝒴 ∈ allRegularSubdivisions Apos ↔ IsRegularSubdivision Apos 𝒴 := by
  classical
  rw [allRegularSubdivisions, Finset.mem_filter, mem_allPointSubdivisions_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isPointSubdivision, h⟩⟩
private lemma allRegularSubdivisions_nonempty {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    (allRegularSubdivisions Apos).Nonempty :=
  ⟨regularSubdivision Apos (fun _ ↦ 0), mem_allRegularSubdivisions_iff.mpr ⟨fun _ ↦ 0, rfl⟩⟩
private lemma allPointSubdivisions_nonempty {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    (allPointSubdivisions Apos).Nonempty :=
  ⟨regularSubdivision Apos (fun _ ↦ 0),
    mem_allPointSubdivisions_iff.mpr (isPointSubdivision_regularSubdivision Apos _)⟩
private noncomputable def familyRefinement {n : ℕ}
    (ℱ : Finset (Finset (Set (Fin n → ℝ)))) : Finset (Set (Fin n → ℝ)) := by
  classical
  exact if ℱ.Nonempty then
    ((Finset.univ : Finset (∀ 𝒴 : ↥ℱ, ↥(Subtype.val 𝒴))).image
      fun c ↦ ⋂ 𝒴 : ↥ℱ, Subtype.val (c 𝒴)).filter Set.Nonempty else ∅
private lemma mem_familyRefinement_iff {n : ℕ} {ℱ : Finset (Finset (Set (Fin n → ℝ)))}
    (hℱ : ℱ.Nonempty) {D : Set (Fin n → ℝ)} : D ∈ familyRefinement ℱ ↔ D.Nonempty ∧
      ∃ c : Finset (Set (Fin n → ℝ)) → Set (Fin n → ℝ),
        (∀ 𝒴 ∈ ℱ, c 𝒴 ∈ 𝒴) ∧ (⋂ 𝒴 ∈ ℱ, c 𝒴) = D := by
  classical
  simp only [familyRefinement, hℱ, ↓reduceIte, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨c₀, hc₀⟩, hne⟩ ↦ ?_, fun ⟨hne, c, hc, hcD⟩ ↦ ?_⟩
  · subst hc₀; refine ⟨hne, fun 𝒴 ↦ if h : 𝒴 ∈ ℱ then Subtype.val (c₀ ⟨𝒴, h⟩) else ∅,
      fun 𝒴 h𝒴 ↦ by simp [h𝒴, (c₀ ⟨𝒴, h𝒴⟩).2], ?_⟩
    ext x; refine ⟨fun hx ↦ mem_iInter.mpr fun ⟨𝒴, h𝒴⟩ ↦ ?_, fun hx ↦ mem_iInter₂.mpr fun 𝒴 h𝒴 ↦ ?_⟩
    · simpa [h𝒴] using mem_iInter₂.mp hx 𝒴 h𝒴
    · simpa [h𝒴] using mem_iInter.mp hx ⟨𝒴, h𝒴⟩
  · subst hcD; refine ⟨⟨fun 𝒴 ↦ ⟨c (Subtype.val 𝒴), hc (Subtype.val 𝒴) 𝒴.2⟩, ?_⟩, hne⟩
    ext x; exact ⟨fun hx ↦ mem_iInter₂.mpr fun 𝒴 h𝒴 ↦ mem_iInter.mp hx ⟨𝒴, h𝒴⟩,
      fun hx ↦ mem_iInter.mpr fun ⟨𝒴, h𝒴⟩ ↦ mem_iInter₂.mp hx 𝒴 h𝒴⟩
private lemma isPolyhedralSubdivision_familyRefinement {n : ℕ} {Q : Set (Fin n → ℝ)}
    {ℱ : Finset (Finset (Set (Fin n → ℝ)))} (hℱ : ℱ.Nonempty)
    (hsub : ∀ 𝒴 ∈ ℱ, Convex.IsPolyhedralSubdivision Q 𝒴) :
    Convex.IsPolyhedralSubdivision Q (familyRefinement ℱ) := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => exact absurd hℱ Finset.not_nonempty_empty
  | insert 𝒴₀ ℱ' hnot ih =>
    rcases ℱ'.eq_empty_or_nonempty with rfl | hℱ'ne
    · rw [Finset.insert_empty, show familyRefinement {𝒴₀} = 𝒴₀ by
        ext D; rw [mem_familyRefinement_iff (Finset.singleton_nonempty 𝒴₀)]
        refine ⟨fun ⟨_, c, hc, hD⟩ ↦ ?_,
          fun hD ↦ ⟨(hsub 𝒴₀ (Finset.mem_singleton_self _)).nonempty_of_mem hD,
            fun _ ↦ D, fun 𝒴 h𝒴 ↦ by rwa [Finset.mem_singleton.mp h𝒴], by simp⟩⟩
        rw [← hD, Finset.set_biInter_singleton]; exact hc 𝒴₀ (Finset.mem_singleton_self _)]
      exact hsub 𝒴₀ (Finset.mem_singleton_self _)
    · rw [show familyRefinement (insert 𝒴₀ ℱ') =
          Convex.subdivisionRefinement 𝒴₀ (familyRefinement ℱ') by
        ext D; rw [mem_familyRefinement_iff (Finset.insert_nonempty _ _),
          Convex.mem_subdivisionRefinement_iff]
        refine ⟨fun ⟨hne, c, hc, hD⟩ ↦ ?_, fun ⟨⟨S, hS, T, hT, hST⟩, hne⟩ ↦ ?_⟩
        · rw [Finset.set_biInter_insert] at hD
          exact ⟨⟨c 𝒴₀, hc 𝒴₀ (Finset.mem_insert_self _ _), ⋂ 𝒴 ∈ ℱ', c 𝒴,
            (mem_familyRefinement_iff hℱ'ne).mpr ⟨hne.mono (hD ▸ inter_subset_right), c,
              fun 𝒴 h𝒴 ↦ hc 𝒴 (Finset.mem_insert_of_mem h𝒴), rfl⟩, hD⟩, hne⟩
        · obtain ⟨_, c', hc', hc'eq⟩ := (mem_familyRefinement_iff hℱ'ne).mp hT
          refine ⟨hne, Function.update c' 𝒴₀ S, fun 𝒴 h𝒴 ↦ ?_, ?_⟩
          · rcases Finset.mem_insert.mp h𝒴 with rfl | h𝒴'
            · simpa using hS
            · rw [Function.update_of_ne (fun h : 𝒴 = 𝒴₀ ↦ hnot (h ▸ h𝒴'))]; exact hc' 𝒴 h𝒴'
          · rw [Finset.set_biInter_insert, Function.update_self, ← hST, ← hc'eq]
            congr 1; exact iInter₂_congr fun 𝒴 h𝒴 ↦
              Function.update_of_ne (fun h : 𝒴 = 𝒴₀ ↦ hnot (h ▸ h𝒴)) S c']
      exact (hsub 𝒴₀ (Finset.mem_insert_self _ _)).refinement
        (ih hℱ'ne fun 𝒴 h𝒴 ↦ hsub 𝒴 (Finset.mem_insert_of_mem h𝒴))
/-- Common refinement $\mathcal{F}(\mathcal{A}_+)$ of all regular subdivisions. -/
noncomputable def commonRegularRefinement {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Finset (Set (Fin n → ℝ)) := familyRefinement (allRegularSubdivisions Apos)
theorem isPolyhedralSubdivision_commonRegularRefinement {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Convex.IsPolyhedralSubdivision (supportHull Apos) (commonRegularRefinement Apos) :=
  isPolyhedralSubdivision_familyRefinement (allRegularSubdivisions_nonempty Apos) fun _ h𝒴 ↦
    (mem_allRegularSubdivisions_iff.mp h𝒴).isPointSubdivision.1
/-- The set $\mathcal{F}_d(\mathcal{A}_+)$ of $d$-cells of $\mathcal{F}(\mathcal{A}_+)$. -/
noncomputable def topRegularCells {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Finset (Set (Fin n → ℝ)) := by
  classical
  exact (commonRegularRefinement Apos).filter
    fun D ↦ Convex.affineDim D = supportDim Apos
theorem topRegularCells_def {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    topRegularCells Apos = (by
      classical
      exact (commonRegularRefinement Apos).filter
        fun D ↦ Convex.affineDim D = supportDim Apos) := by rfl
theorem mem_topRegularCells_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} :
    D ∈ topRegularCells Apos ↔
      D ∈ commonRegularRefinement Apos ∧ Convex.affineDim D = supportDim Apos := by
  classical
  rw [topRegularCells_def, Finset.mem_filter]
@[simp] theorem topRegularCells_empty (n : ℕ) :
    topRegularCells (∅ : Finset (Fin n → ℝ)) = ∅ := by
  ext D; rw [mem_topRegularCells_iff]; simp only [Finset.notMem_empty, iff_false, not_and]
  intro hD _; have hsub := isPolyhedralSubdivision_commonRegularRefinement (∅ : Finset (Fin n → ℝ))
  have hsub0 := hsub.subset_of_mem hD
  rw [supportHull_def, Finset.coe_empty, convexHull_empty] at hsub0
  exact (hsub.nonempty_of_mem hD).ne_empty (subset_empty_iff.mp hsub0)
/-- Common refinement $\mathcal{F}'(\mathcal{A}_+)$ of all point subdivisions. -/
noncomputable def commonAllRefinement {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Finset (Set (Fin n → ℝ)) := familyRefinement (allPointSubdivisions Apos)
theorem isPolyhedralSubdivision_commonAllRefinement {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    Convex.IsPolyhedralSubdivision (supportHull Apos) (commonAllRefinement Apos) :=
  isPolyhedralSubdivision_familyRefinement (allPointSubdivisions_nonempty Apos) fun _ h𝒴 ↦
    (mem_allPointSubdivisions_iff.mp h𝒴).1
/-- The set of $d$-cells of $\mathcal{F}'(\mathcal{A}_+)$. -/
noncomputable def topAllCells {n : ℕ} (Apos : Finset (Fin n → ℝ)) : Finset (Set (Fin n → ℝ)) := by
  classical
  exact (commonAllRefinement Apos).filter fun D ↦ Convex.affineDim D = supportDim Apos
theorem mem_topAllCells_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)} :
    D ∈ topAllCells Apos ↔
      D ∈ commonAllRefinement Apos ∧ Convex.affineDim D = supportDim Apos := by
  classical
  rw [topAllCells, Finset.mem_filter]
/-- The family $\Lambda(\mathcal{A}_+, D) = \{\Delta \in \Lambda(\mathcal{A}_+) \mid
\mathrm{relint}(D) \subseteq \mathrm{relint}(\Delta)\}$. -/
noncomputable def containingSimplices {n : ℕ} (Apos : Finset (Fin n → ℝ))
    (D : Set (Fin n → ℝ)) : Finset (Set (Fin n → ℝ)) := by
  classical
  exact (dSimplices Apos).filter fun Δ ↦ intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ
theorem containingSimplices_def {n : ℕ} (Apos : Finset (Fin n → ℝ)) (D : Set (Fin n → ℝ)) :
    containingSimplices Apos D = (by
      classical
      exact (dSimplices Apos).filter
        fun Δ ↦ intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ) := by rfl
@[simp, grind =] theorem mem_containingSimplices_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {D Δ : Set (Fin n → ℝ)} : Δ ∈ containingSimplices Apos D ↔
      Δ ∈ dSimplices Apos ∧ intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ := by
  classical
  rw [containingSimplices_def, Finset.mem_filter]
/-- If $D$ is a convex polytope and $\Delta \in \Lambda(\mathcal{A}_+, D)$, then
$D \subseteq \Delta$. -/
theorem subset_of_mem_containingSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {D Δ : Set (Fin n → ℝ)} (hD : Convex.IsPolytope D) (hΔ : Δ ∈ containingSimplices Apos D) :
    D ⊆ Δ := by
  obtain ⟨hΔs, hint⟩ := mem_containingSimplices_iff.mp hΔ
  have hΔpoly := isPolytope_of_mem_dSimplices hΔs
  rw [← Convex.closure_intrinsicInterior_eq_of_isClosed hD.convex hD.isCompact.isClosed,
    ← Convex.closure_intrinsicInterior_eq_of_isClosed hΔpoly.convex hΔpoly.isCompact.isClosed]
  exact closure_mono hint
private lemma minimalFace_superset_of_mem_intrinsicInterior {n : ℕ} {D S : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hS : Convex.IsPolytope S) (hDS : D ⊆ S) (hxD : x ∈ intrinsicInterior ℝ D) :
    D ⊆ Convex.minimalFace S x := by
  have hxS : x ∈ S := hDS (intrinsicInterior_subset hxD)
  obtain ⟨l, hl⟩ := Convex.isFace_minimalFace hS hxS (Convex.minimalFace_nonempty S x)
  have hx_pair : x ∈ S ∧ ∀ w ∈ S, l w ≤ l x := by
    have hm := Convex.mem_minimalFace S x; rwa [hl] at hm
  intro y hyD; rw [hl]; refine ⟨hDS hyD, fun z hzS ↦ ?_⟩
  have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
    (g := AffineMap.const ℝ (Fin n → ℝ) (l x) - l.toLinearMap.toAffineMap)
    (fun w hwD ↦ by simpa [sub_nonneg] using hx_pair.2 w (hDS hwD)) hxD (by simp) hyD
  simp only [FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply, sub_eq_zero] at h0
  exact h0 ▸ hx_pair.2 z hzS
private lemma familyRefinement_cell_subset {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {ℱ : Finset (Finset (Set (Fin n → ℝ)))} (hℱ : ℱ.Nonempty)
    (hsub : ∀ 𝒴 ∈ ℱ, Convex.IsPolyhedralSubdivision (supportHull Apos) 𝒴)
    {D : Set (Fin n → ℝ)} (hD : D ∈ familyRefinement ℱ)
    {x : Fin n → ℝ} (hxD : x ∈ intrinsicInterior ℝ D) {𝒴 : Finset (Set (Fin n → ℝ))}
    (h𝒴 : 𝒴 ∈ ℱ) : ∃ C ∈ 𝒴, x ∈ intrinsicInterior ℝ C ∧ D ⊆ C := by
  obtain ⟨_, c, hc, rfl⟩ := (mem_familyRefinement_iff hℱ).mp hD
  have hS𝒴 : c 𝒴 ∈ 𝒴 := hc 𝒴 h𝒴; have hDS : (⋂ Z ∈ ℱ, c Z) ⊆ c 𝒴 := biInter_subset_of_mem h𝒴
  have hxS : x ∈ c 𝒴 := hDS (intrinsicInterior_subset hxD)
  have hSpoly := (hsub 𝒴 h𝒴).isPolytope_of_mem hS𝒴
  exact ⟨Convex.minimalFace (c 𝒴) x,
    (hsub 𝒴 h𝒴).face_mem hS𝒴 (Convex.isFace_minimalFace hSpoly hxS)
      (Convex.minimalFace_nonempty (c 𝒴) x), Convex.mem_intrinsicInterior_minimalFace hSpoly hxS,
    minimalFace_superset_of_mem_intrinsicInterior hSpoly hDS hxD⟩
private lemma familyRefinement_simplex_intersection {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {ℱ : Finset (Finset (Set (Fin n → ℝ)))} (hℱ : ℱ.Nonempty)
    (hpt : ∀ 𝒴 ∈ ℱ, IsPointSubdivision Apos 𝒴)
    (hreg : ∀ ω : ↥Apos → ℝ, regularSubdivision Apos ω ∈ ℱ)
    {D : Set (Fin n → ℝ)} (hD : D ∈ familyRefinement ℱ)
    (hdim : Convex.affineDim D = supportDim Apos) :
    (∀ Δ ∈ dSimplices Apos, intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ ∨
        Disjoint (intrinsicInterior ℝ D) (intrinsicInterior ℝ Δ)) ∧
      (containingSimplices Apos D).Nonempty ∧ D = ⋂ Δ ∈ containingSimplices Apos D, Δ := by
  classical
  have hsub : ∀ 𝒴 ∈ ℱ, Convex.IsPolyhedralSubdivision (supportHull Apos) 𝒴 :=
    fun 𝒴 h𝒴 ↦ (hpt 𝒴 h𝒴).1
  have hℛ := isPolyhedralSubdivision_familyRefinement hℱ hsub
  have hDpoly := hℛ.isPolytope_of_mem hD; have hDne := hℛ.nonempty_of_mem hD
  have hdichot : ∀ Δ ∈ dSimplices Apos, intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ ∨
      Disjoint (intrinsicInterior ℝ D) (intrinsicInterior ℝ Δ) := fun Δ hΔ ↦ by
    obtain ⟨ω, hΔω⟩ := exists_regularSubdivision_of_mem_dSimplices hΔ
    obtain ⟨x₀, hx₀D⟩ := hDne.intrinsicInterior hDpoly.convex
    obtain ⟨C, hCω, _, hDC⟩ := familyRefinement_cell_subset hℱ hsub hD hx₀D (hreg ω)
    have h𝒴ω := isPolyhedralSubdivision_regularSubdivision Apos ω
    have hCdim : Convex.affineDim C = supportDim Apos :=
      le_antisymm (supportDim_def Apos ▸ Convex.affineDim_mono (h𝒴ω.subset_of_mem hCω))
        (hdim ▸ Convex.affineDim_mono hDC)
    have hintDC := intrinsicInterior_mono_of_affineDim_eq hDne hDC (hdim.trans hCdim.symm)
    exact (eq_or_ne C Δ).elim (fun hCΔ ↦ Or.inl (hCΔ ▸ hintDC))
      fun hCΔ ↦ Or.inr ((h𝒴ω.disjoint_intrinsicInterior hCω hΔω hCΔ).mono_left hintDC)
  let properSpans : Finset (AffineSubspace ℝ (Fin n → ℝ)) :=
    ((dSimplices Apos).attach.biUnion fun Δ ↦
      ((isPolytope_of_mem_dSimplices Δ.2).nonemptyFacesFinset.filter
        fun F ↦ Convex.affineDim F < supportDim Apos)).image (affineSpan ℝ)
  obtain ⟨x_star, hx_starD, hx_avoid⟩ :=
    Convex.exists_mem_intrinsicInterior_not_mem_biUnion hDne hDpoly.convex properSpans
      fun A hA hle ↦ by
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨Δ, _, hFflt⟩ := Finset.mem_biUnion.mp hF
        have hFlt := (Finset.mem_filter.mp hFflt).2; have hle' := affineDim_le_of_affineSpan_le hle
        omega
  have hmem_cont {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hxΔ : x_star ∈ Δ) :
      Δ ∈ containingSimplices Apos D := by
    have hΔpoly := isPolytope_of_mem_dSimplices hΔ; set M := Convex.minimalFace Δ x_star
    have hMface := Convex.isFace_minimalFace hΔpoly hxΔ
    have hMne := Convex.minimalFace_nonempty Δ x_star
    have hMdim : Convex.affineDim M = supportDim Apos := by_contra fun hne ↦
      hx_avoid (affineSpan ℝ M) (Finset.mem_image.mpr ⟨M, Finset.mem_biUnion.mpr
        ⟨⟨Δ, hΔ⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr
          ⟨hΔpoly.mem_nonemptyFacesFinset_iff.mpr ⟨hMface, hMne⟩,
            lt_of_le_of_ne (affineDim_of_mem_dSimplices hΔ ▸ Convex.affineDim_mono hMface.subset)
              hne⟩⟩, rfl⟩) (subset_affineSpan ℝ M (Convex.mem_minimalFace Δ x_star))
    have hM_eq : M = Δ := by_contra fun hne ↦ by
      have h1 := Convex.affineDim_lt_of_isFace_ne hΔpoly.convex hMface hMne hne
      rw [hMdim, affineDim_of_mem_dSimplices hΔ] at h1; exact lt_irrefl _ h1
    have hx_intΔ : x_star ∈ intrinsicInterior ℝ Δ :=
      hM_eq ▸ Convex.mem_intrinsicInterior_minimalFace hΔpoly hxΔ
    exact (hdichot Δ hΔ).elim (fun h ↦ mem_containingSimplices_iff.mpr ⟨hΔ, h⟩)
      fun hdisj ↦ False.elim (Set.disjoint_left.mp hdisj hx_starD hx_intΔ)
  obtain ⟨_, c, hc, hceq⟩ := (mem_familyRefinement_iff hℱ).mp hD
  have hex_sub {Z : Finset (Set (Fin n → ℝ))} (hZ : Z ∈ ℱ) :
      ∃ Δ ∈ containingSimplices Apos D, Δ ⊆ c Z := by
    have hS₀Z : c Z ∈ Z := hc Z hZ; have hDS₀ : D ⊆ c Z := hceq ▸ biInter_subset_of_mem hZ
    have hxS₀ : x_star ∈ c Z := hDS₀ (intrinsicInterior_subset hx_starD)
    have hS₀poly := (hsub Z hZ).isPolytope_of_mem hS₀Z; let C := Convex.minimalFace (c Z) x_star
    have hCZ : C ∈ Z := (hsub Z hZ).face_mem hS₀Z
      (Convex.isFace_minimalFace hS₀poly hxS₀) (Convex.minimalFace_nonempty (c Z) x_star)
    have hDC : D ⊆ C := minimalFace_superset_of_mem_intrinsicInterior hS₀poly hDS₀ hx_starD
    have hCS₀ : C ⊆ c Z := Convex.minimalFace_subset_self hxS₀
    have hCpoly := (hsub Z hZ).isPolytope_of_mem hCZ; let S := Apos.filter (· ∈ polytopeVertices C)
    have hS_eq : supportHull S = C := by
      rw [supportHull_def, show (S : Set _) = polytopeVertices C by
        ext y; simp only [S, Finset.mem_coe, Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun hy ↦ ⟨(hpt Z hZ).2 C hCZ hy, hy⟩⟩,
        polytopeVertices_def, ← hCpoly.convexHull_extremePoints]
    have hSdim : supportDim S = supportDim Apos := by
      rw [supportDim_def, hS_eq]
      exact le_antisymm
        (supportDim_def Apos ▸ Convex.affineDim_mono ((hsub Z hZ).subset_of_mem hCZ))
        (hdim ▸ Convex.affineDim_mono hDC)
    have hx_cov : x_star ∈ supportHull S := hS_eq.symm ▸ Convex.mem_minimalFace (c Z) x_star
    rw [supportHull_eq_biUnion_dSimplices (Finset.filter_subset _ Apos) hSdim] at hx_cov
    obtain ⟨Δ, hΔs, hx_cov'⟩ := mem_iUnion₂.mp hx_cov; obtain ⟨hΔS, hxΔ⟩ := mem_iUnion.mp hx_cov'
    exact ⟨Δ, hmem_cont hΔs hxΔ, (hS_eq ▸ hΔS).trans hCS₀⟩
  obtain ⟨Δ₀, hΔ₀, _⟩ := hex_sub (hreg (fun _ ↦ 0))
  refine ⟨hdichot, ⟨Δ₀, hΔ₀⟩, Subset.antisymm
    (subset_iInter₂ fun Δ hΔ ↦ subset_of_mem_containingSimplices hDpoly hΔ) fun y hy ↦ ?_⟩
  rw [← hceq, mem_iInter₂]; intro Z hZ
  obtain ⟨Δ, hΔcont, hΔZ⟩ := hex_sub hZ; exact hΔZ (mem_iInter₂.mp hy Δ hΔcont)
/-- Relative-interior dichotomy for $D \in \mathcal{F}_d(\mathcal{A}_+)$ and
$\Delta \in \Lambda(\mathcal{A}_+)$. -/
theorem intrinsicInterior_subset_or_disjoint_of_mem_topRegularCells {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {D Δ : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    (hΔ : Δ ∈ dSimplices Apos) : intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ ∨
      Disjoint (intrinsicInterior ℝ D) (intrinsicInterior ℝ Δ) :=
  (familyRefinement_simplex_intersection (allRegularSubdivisions_nonempty Apos)
    (fun _ h𝒴 ↦ (mem_allRegularSubdivisions_iff.mp h𝒴).isPointSubdivision)
    (fun ω ↦ mem_allRegularSubdivisions_iff.mpr ⟨ω, rfl⟩)
    (mem_topRegularCells_iff.mp hD).1 (mem_topRegularCells_iff.mp hD).2).1 Δ hΔ
/-- For every $D \in \mathcal{F}_d(\mathcal{A}_+)$, $\Lambda(\mathcal{A}_+, D) \neq \varnothing$. -/
theorem containingSimplices_nonempty {n : ℕ} {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)}
    (hD : D ∈ topRegularCells Apos) : (containingSimplices Apos D).Nonempty :=
  (familyRefinement_simplex_intersection (allRegularSubdivisions_nonempty Apos)
    (fun _ h𝒴 ↦ (mem_allRegularSubdivisions_iff.mp h𝒴).isPointSubdivision)
    (fun ω ↦ mem_allRegularSubdivisions_iff.mpr ⟨ω, rfl⟩)
    (mem_topRegularCells_iff.mp hD).1 (mem_topRegularCells_iff.mp hD).2).2.1
/-- Every $d$-cell $D \in \mathcal{F}_d(\mathcal{A}_+)$ satisfies
$D = \bigcap_{\Delta \in \Lambda(\mathcal{A}_+, D)} \Delta$. -/
theorem eq_biInter_containingSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)} {D : Set (Fin n → ℝ)}
    (hD : D ∈ topRegularCells Apos) : D = ⋂ Δ ∈ containingSimplices Apos D, Δ :=
  (familyRefinement_simplex_intersection (allRegularSubdivisions_nonempty Apos)
    (fun _ h𝒴 ↦ (mem_allRegularSubdivisions_iff.mp h𝒴).isPointSubdivision)
    (fun ω ↦ mem_allRegularSubdivisions_iff.mpr ⟨ω, rfl⟩)
    (mem_topRegularCells_iff.mp hD).1 (mem_topRegularCells_iff.mp hD).2).2.2
/-- Intrinsic simplex-chamber characterization of $D \in \mathcal{F}_d(\mathcal{A}_+)$. -/
theorem mem_topRegularCells_iff_simplex_chamber {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} : D ∈ topRegularCells Apos ↔
      Convex ℝ D ∧ D.Nonempty ∧ D ⊆ supportHull Apos ∧ Convex.affineDim D = supportDim Apos ∧
        (∀ Δ ∈ dSimplices Apos, intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ Δ ∨
          Disjoint (intrinsicInterior ℝ D) (intrinsicInterior ℝ Δ)) ∧
        D = ⋂ Δ ∈ containingSimplices Apos D, Δ := by
  classical
  have hℛ := isPolyhedralSubdivision_commonRegularRefinement Apos
  refine ⟨fun hD ↦ ?_, fun ⟨hDconv, hDne, hDsub, hdim, hdichot, hDeq⟩ ↦ ?_⟩
  · obtain ⟨hDℛ, hdim⟩ := mem_topRegularCells_iff.mp hD
    exact ⟨(hℛ.isPolytope_of_mem hDℛ).convex, hℛ.nonempty_of_mem hDℛ, hℛ.subset_of_mem hDℛ,
      hdim, fun Δ hΔ ↦ intrinsicInterior_subset_or_disjoint_of_mem_topRegularCells hD hΔ,
      eq_biInter_containingSimplices hD⟩
  · obtain ⟨x₀, hx₀D, hx₀_av⟩ := Convex.exists_mem_intrinsicInterior_not_mem_biUnion hDne hDconv
      (((commonRegularRefinement Apos).filter
        fun C ↦ Convex.affineDim C < supportDim Apos).image (affineSpan ℝ))
      fun A hA hle ↦ by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
        have hlt := (Finset.mem_filter.mp hC).2; have hle' := affineDim_le_of_affineSpan_le hle
        omega
    obtain ⟨D', ⟨hD'ℛ, hx₀D'⟩, _⟩ := hℛ.existsUnique_mem_intrinsicInterior
      (hDsub (intrinsicInterior_subset hx₀D))
    have hdim' : Convex.affineDim D' = supportDim Apos := by_contra fun hne ↦
      hx₀_av (affineSpan ℝ D') (Finset.mem_image.mpr ⟨D', Finset.mem_filter.mpr
        ⟨hD'ℛ, lt_of_le_of_ne (supportDim_def Apos ▸ Convex.affineDim_mono (hℛ.subset_of_mem hD'ℛ))
          hne⟩, rfl⟩) (subset_affineSpan ℝ D' (intrinsicInterior_subset hx₀D'))
    have hD'top : D' ∈ topRegularCells Apos := mem_topRegularCells_iff.mpr ⟨hD'ℛ, hdim'⟩
    have hcont : containingSimplices Apos D = containingSimplices Apos D' := by
      ext Δ; simp only [mem_containingSimplices_iff]
      refine and_congr_right fun hΔ ↦ ⟨fun hs ↦
          (intrinsicInterior_subset_or_disjoint_of_mem_topRegularCells hD'top hΔ).resolve_right
            fun hd ↦ Set.disjoint_left.mp hd hx₀D' (hs hx₀D),
        fun hs ↦ (hdichot Δ hΔ).resolve_right fun hd ↦ Set.disjoint_left.mp hd hx₀D (hs hx₀D')⟩
    have hDD' : D = D' := by rw [hDeq, hcont, ← eq_biInter_containingSimplices hD'top]
    exact hDD' ▸ hD'top
/-- When $\dim(\mathrm{conv}(\mathcal{A}_+)) \ge 1$, no $a \in \mathcal{A}_+$ lies in
$\mathrm{relint}(D)$ for $D \in \mathcal{F}_d(\mathcal{A}_+)$. -/
theorem notMem_intrinsicInterior_of_mem_topRegularCells {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {D : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos) (hdim : 1 ≤ supportDim Apos)
    {a : Fin n → ℝ} (ha : a ∈ Apos) : a ∉ intrinsicInterior ℝ D := fun haD ↦ by
  obtain ⟨ω, haω⟩ := exists_regularSubdivision_singleton ha
  obtain ⟨C, hCω, haC, hDC⟩ := familyRefinement_cell_subset (allRegularSubdivisions_nonempty Apos)
    (fun _ h𝒴 ↦ (mem_allRegularSubdivisions_iff.mp h𝒴).isPointSubdivision.1)
    (mem_topRegularCells_iff.mp hD).1 haD (mem_allRegularSubdivisions_iff.mpr ⟨ω, rfl⟩)
  have hCa : C = {a} := by_contra fun hne ↦ Set.disjoint_left.mp
    ((isPolyhedralSubdivision_regularSubdivision Apos ω).disjoint_intrinsicInterior hCω haω hne)
    haC (by simp)
  have hle := Convex.affineDim_mono (hCa ▸ hDC)
  rw [(mem_topRegularCells_iff.mp hD).2, Convex.affineDim_singleton] at hle; omega
/-- **Remark 3.2 (Cell equality)**: `topAllCells Apos = topRegularCells Apos`. -/
theorem topAllCells_eq_topRegularCells {n : ℕ} (Apos : Finset (Fin n → ℝ)) :
    topAllCells Apos = topRegularCells Apos := by
  classical
  have h𝒜 := isPolyhedralSubdivision_commonAllRefinement Apos
  have hfwd {D : Set (Fin n → ℝ)} (hD : D ∈ topAllCells Apos) : D ∈ topRegularCells Apos := by
    obtain ⟨hD𝒜, hd⟩ := mem_topAllCells_iff.mp hD
    have hI := familyRefinement_simplex_intersection (allPointSubdivisions_nonempty Apos)
      (fun _ h𝒴 ↦ mem_allPointSubdivisions_iff.mp h𝒴)
      (fun ω ↦ mem_allPointSubdivisions_iff.mpr (isPointSubdivision_regularSubdivision Apos ω))
      hD𝒜 hd
    exact mem_topRegularCells_iff_simplex_chamber.mpr ⟨(h𝒜.isPolytope_of_mem hD𝒜).convex,
      h𝒜.nonempty_of_mem hD𝒜, h𝒜.subset_of_mem hD𝒜, hd, hI.1, hI.2.2⟩
  ext D'; refine ⟨hfwd, fun hD' ↦ ?_⟩
  obtain ⟨hconv, hne, hsub, _, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD'
  obtain ⟨x₀, hx₀', hx₀_av⟩ := Convex.exists_mem_intrinsicInterior_not_mem_biUnion hne hconv
    (((commonAllRefinement Apos).filter
      fun C ↦ Convex.affineDim C < supportDim Apos).image (affineSpan ℝ))
    fun A hA hle ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      have hlt := (Finset.mem_filter.mp hC).2; have hle' := affineDim_le_of_affineSpan_le hle; omega
  obtain ⟨D, ⟨hD𝒜, hx₀D⟩, _⟩ := h𝒜.existsUnique_mem_intrinsicInterior
    (hsub (intrinsicInterior_subset hx₀'))
  have hd : Convex.affineDim D = supportDim Apos := by_contra fun hne' ↦
    hx₀_av (affineSpan ℝ D) (Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr
      ⟨hD𝒜, lt_of_le_of_ne (supportDim_def Apos ▸ Convex.affineDim_mono (h𝒜.subset_of_mem hD𝒜))
        hne'⟩, rfl⟩) (subset_affineSpan ℝ D (intrinsicInterior_subset hx₀D))
  have hDtop : D ∈ topAllCells Apos := mem_topAllCells_iff.mpr ⟨hD𝒜, hd⟩
  have hDD' : D = D' := by_contra fun hne' ↦ Set.disjoint_left.mp
    ((isPolyhedralSubdivision_commonRegularRefinement Apos).disjoint_intrinsicInterior
      (mem_topRegularCells_iff.mp (hfwd hDtop)).1 (mem_topRegularCells_iff.mp hD').1 hne')
    hx₀D hx₀'
  exact hDD' ▸ hDtop
/-- **Definition 3.1 (Nonseparable pair)** (`main.tex:874-885`). -/
def IsNonseparable {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) : Prop :=
  Disjoint Apos Aneg ∧ (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
    ∃ D ∈ topRegularCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D
theorem isNonseparable_def {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) :
    IsNonseparable Apos Aneg = (Disjoint Apos Aneg ∧
      (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
      ∃ D ∈ topRegularCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D) := by rfl
@[simp, grind =] theorem isNonseparable_iff {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)} :
    IsNonseparable Apos Aneg ↔ Disjoint Apos Aneg ∧
      (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
      ∃ D ∈ topRegularCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D := by rfl
/-- **Definition 3.1 (Separable pair)** (`main.tex:874-885`). -/
def IsSeparable {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) : Prop :=
  Disjoint Apos Aneg ∧ (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
    ¬ ∃ D ∈ topRegularCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D
theorem isSeparable_def {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) :
    IsSeparable Apos Aneg = (Disjoint Apos Aneg ∧
      (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
      ¬ ∃ D ∈ topRegularCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D) := by rfl
@[simp, grind =] theorem isSeparable_iff {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)} :
    IsSeparable Apos Aneg ↔ Disjoint Apos Aneg ∧
      (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
      ¬ ∃ D ∈ topRegularCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D := by rfl
theorem IsNonseparable.apos_nonempty {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)}
    (h : IsNonseparable Apos Aneg) : Apos.Nonempty := by
  obtain ⟨_, _, D, hD, _⟩ := h
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, topRegularCells_empty] at hD; exact Finset.notMem_empty D hD
theorem IsNonseparable.not_isSeparable {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)}
    (h : IsNonseparable Apos Aneg) : ¬ IsSeparable Apos Aneg := fun hs ↦ hs.2.2 h.2.2
theorem IsSeparable.not_isNonseparable {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)}
    (h : IsSeparable Apos Aneg) : ¬ IsNonseparable Apos Aneg := fun hns ↦ h.2.2 hns.2.2
/-- If $(\mathcal{A}_+, \mathcal{A}_-)$ is nonseparable with $\mathcal{A}_- \subseteq D$ for
$D \in \mathcal{F}_d(\mathcal{A}_+)$, then $\mathcal{A}_- \subseteq \Delta$ for all
$\Delta \in \Lambda(\mathcal{A}_+, D)$. -/
theorem IsNonseparable.subset_of_mem_containingSimplices {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)}
    (_hns : IsNonseparable Apos Aneg) {D Δ : Set (Fin n → ℝ)} (hD : D ∈ topRegularCells Apos)
    (hAnegD : (Aneg : Set (Fin n → ℝ)) ⊆ D) (hΔ : Δ ∈ containingSimplices Apos D) :
    (Aneg : Set (Fin n → ℝ)) ⊆ Δ :=
  hAnegD.trans (Papers.arxiv_2512_07373.subset_of_mem_containingSimplices
    ((isPolyhedralSubdivision_commonRegularRefinement Apos).isPolytope_of_mem
      (mem_topRegularCells_iff.mp hD).1) hΔ)
/-- **Remark 3.2**: replacing $\mathcal{F}(\mathcal{A}_+)$ with $\mathcal{F}'(\mathcal{A}_+)$ gives
an equivalent definition of `IsNonseparable`. -/
theorem isNonseparable_iff_allSubdivisions {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)} :
    IsNonseparable Apos Aneg ↔ Disjoint Apos Aneg ∧
      (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
      ∃ D ∈ topAllCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D := by
  rw [isNonseparable_iff, topAllCells_eq_topRegularCells]
/-- **Remark 3.2**: replacing $\mathcal{F}(\mathcal{A}_+)$ with $\mathcal{F}'(\mathcal{A}_+)$ gives
an equivalent definition of `IsSeparable`. -/
theorem isSeparable_iff_allSubdivisions {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)} :
    IsSeparable Apos Aneg ↔ Disjoint Apos Aneg ∧
      (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos ∧
      ¬ ∃ D ∈ topAllCells Apos, (Aneg : Set (Fin n → ℝ)) ⊆ D := by
  rw [isSeparable_iff, topAllCells_eq_topRegularCells]

end RegularSubdivisionsAndNonseparable

/-! ### 4. Affine-equivalence and coordinate-projection invariance -/

section AffineAndProjectionInvariance

private lemma retract_invariance {d n : ℕ} (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (p : (Fin n → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hpe : ∀ y, p (e y) = y)
    (hint : ∀ s : Set (Fin d → ℝ), intrinsicInterior ℝ (e '' s) = e '' intrinsicInterior ℝ s)
    (Apos Aneg : Finset (Fin d → ℝ)) [DecidableEq (Fin n → ℝ)] :
    (∀ A : Finset (Fin d → ℝ), supportHull (A.image e) = e '' supportHull A) ∧
    (∀ s : Set (Fin d → ℝ), Convex.affineDim (e '' s) = Convex.affineDim s) ∧
    (∀ A : Finset (Fin d → ℝ), supportDim (A.image e) = supportDim A) ∧
    dSimplices (Apos.image e) = (dSimplices Apos).image (Set.image e) ∧
    topRegularCells (Apos.image e) = (topRegularCells Apos).image (Set.image e) ∧
    (∀ D : Set (Fin d → ℝ), containingSimplices (Apos.image e) (e '' D) =
        (containingSimplices Apos D).image (Set.image e)) ∧
    (IsNonseparable (Apos.image e) (Aneg.image e) ↔ IsNonseparable Apos Aneg) ∧
    (IsSeparable (Apos.image e) (Aneg.image e) ↔ IsSeparable Apos Aneg) := by
  classical
  have hinj : Function.Injective e := Function.LeftInverse.injective hpe
  have hlin_inj : Function.Injective e.linear := fun u v huv ↦ by
    have := hinj (show e (u +ᵥ (0 : Fin d → ℝ)) = e (v +ᵥ (0 : Fin d → ℝ)) by
      rw [e.map_vadd, e.map_vadd, huv])
    simpa [vadd_eq_add] using this
  have hhull (A : Finset (Fin d → ℝ)) : supportHull (A.image e) = e '' supportHull A := by
    rw [supportHull_def, supportHull_def, Finset.coe_image, e.image_convexHull]
  have hdim (s : Set (Fin d → ℝ)) : Convex.affineDim (e '' s) = Convex.affineDim s := by
    rw [Convex.affineDim_def, Convex.affineDim_def,
      show vectorSpan ℝ (e '' s) = (vectorSpan ℝ s).map e.linear by
        rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext w
        simp only [Set.mem_image, Set.mem_vsub]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩ ↦
            ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, (e.linear_apply_vsub x y).trans hw⟩,
          fun ⟨_, ⟨x, hx, y, hy, rfl⟩, hw⟩ ↦
            ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.linear_apply_vsub x y).symm.trans hw⟩⟩]
    exact (Submodule.equivMapOfInjective e.linear hlin_inj (vectorSpan ℝ s)).finrank_eq.symm
  have hsdim (A : Finset (Fin d → ℝ)) : supportDim (A.image e) = supportDim A := by
    rw [supportDim_def, supportDim_def, hhull, hdim]
  have haff_iff {V : Finset (Fin d → ℝ)} :
      AffineIndependent ℝ (Subtype.val : ↥(V.image e) → (Fin n → ℝ)) ↔
        AffineIndependent ℝ (Subtype.val : ↥V → (Fin d → ℝ)) := by
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · simp [affineIndependent_of_subsingleton]
    · have hVc : 1 ≤ V.card := Finset.card_pos.mpr hVne
      have hc1 : Fintype.card ↥V = (V.card - 1) + 1 := by simp; omega
      have hc2 : Fintype.card ↥(V.image e) = (V.card - 1) + 1 := by
        simp [Finset.card_image_of_injective V hinj]; omega
      rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ hc2,
        affineIndependent_iff_finrank_vectorSpan_eq ℝ _ hc1,
        ← Convex.affineDim_def, ← Convex.affineDim_def,
        Subtype.range_coe, Subtype.range_coe, Finset.coe_image, hdim]
  have hdSimp : dSimplices (Apos.image e) = (dSimplices Apos).image (Set.image e) := by
    ext Δ'; rw [mem_dSimplices_iff, Finset.mem_image]
    refine ⟨fun ⟨W, hWA, hWaff, hWc, hWh⟩ ↦ ?_, fun ⟨Δ, hΔ, hΔeq⟩ ↦ ?_⟩
    · let V := Apos.filter fun x ↦ e x ∈ W
      have hWV : W = V.image e := by
        ext y; simp only [V, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hyW ↦ by
            obtain ⟨x, hxA, heq⟩ := Finset.mem_image.mp (hWA hyW)
            exact ⟨x, ⟨hxA, heq ▸ hyW⟩, heq⟩,
          fun ⟨x, ⟨_, hxW⟩, heq⟩ ↦ heq ▸ hxW⟩
      have hVaff : AffineIndependent ℝ (Subtype.val : ↥V → (Fin d → ℝ)) :=
        haff_iff.mp (hWV ▸ hWaff)
      rw [hWV, Finset.card_image_of_injective V hinj, hsdim] at hWc
      exact ⟨supportHull V, mem_dSimplices_iff.mpr ⟨V, Finset.filter_subset _ _,
        hVaff, hWc, rfl⟩, by rw [← hWh, hWV, hhull]⟩
    · obtain ⟨V, hVA, hVaff, hVc, rfl⟩ := mem_dSimplices_iff.mp hΔ
      exact ⟨V.image e, Finset.image_subset_image hVA, haff_iff.mpr hVaff,
        by rw [Finset.card_image_of_injective V hinj, hsdim, hVc], by rw [← hΔeq, hhull]⟩
  have hcont (D : Set (Fin d → ℝ)) : containingSimplices (Apos.image e) (e '' D) =
      (containingSimplices Apos D).image (Set.image e) := by
    ext Δ'; rw [mem_containingSimplices_iff, hdSimp, Finset.mem_image]
    simp only [Finset.mem_image, mem_containingSimplices_iff]
    refine ⟨fun ⟨⟨Δ, hΔ, hΔeq⟩, hsub⟩ ↦ ?_, fun ⟨Δ, ⟨hΔ, hsub⟩, hΔeq⟩ ↦ ?_⟩
    · subst hΔeq; rw [hint, hint, Set.image_subset_image_iff hinj] at hsub
      exact ⟨Δ, ⟨hΔ, hsub⟩, rfl⟩
    · subst hΔeq; exact ⟨⟨Δ, hΔ, rfl⟩, by rw [hint, hint]; exact image_mono hsub⟩
  have hbiInter_img {𝒮 : Finset (Set (Fin d → ℝ))} (h𝒮 : 𝒮.Nonempty) :
      e '' (⋂ Δ ∈ 𝒮, Δ) = ⋂ Δ' ∈ 𝒮.image (Set.image e), Δ' := by
    rw [Finset.set_biInter_finset_image]
    refine Subset.antisymm (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ mem_iInter₂.mpr fun Δ hΔ ↦
      ⟨x, mem_iInter₂.mp hx Δ hΔ, rfl⟩) fun z hz ↦ ?_
    obtain ⟨Δ₀, hΔ₀⟩ := h𝒮; obtain ⟨x, _, heq⟩ := mem_iInter₂.mp hz Δ₀ hΔ₀; subst heq
    refine ⟨x, mem_iInter₂.mpr fun Δ hΔ ↦ ?_, rfl⟩
    obtain ⟨x', hx', hxx'⟩ := mem_iInter₂.mp hz Δ hΔ; exact hinj hxx' ▸ hx'
  have htopReg : topRegularCells (Apos.image e) = (topRegularCells Apos).image (Set.image e) := by
    ext D'; rw [mem_topRegularCells_iff_simplex_chamber, Finset.mem_image]
    refine ⟨fun hch' ↦ ?_, fun ⟨D, hD, hDeq⟩ ↦ ?_⟩
    · have hmem' : D' ∈ topRegularCells (Apos.image e) :=
        mem_topRegularCells_iff_simplex_chamber.mpr hch'
      obtain ⟨hconv', hne', hsub', hd', hdich', heq'⟩ := hch'
      have hD'_eq : D' = e '' (p '' D') := by
        refine Subset.antisymm (fun z hz ↦ ?_) fun w ⟨_, ⟨z, hz, hpz⟩, hw⟩ ↦ ?_
        · obtain ⟨x, _, rfl⟩ : z ∈ e '' supportHull Apos := hhull Apos ▸ hsub' hz
          exact ⟨x, ⟨e x, hz, hpe x⟩, rfl⟩
        · obtain ⟨x, _, rfl⟩ : z ∈ e '' supportHull Apos := hhull Apos ▸ hsub' hz
          rw [← hw, ← hpz, hpe x]; exact hz
      let D := p '' D'
      have hSne : (containingSimplices Apos D).Nonempty := by
        have hSne' := containingSimplices_nonempty hmem'
        rw [hD'_eq, hcont] at hSne'; exact Finset.Nonempty.of_image hSne'
      have hsubD : D ⊆ supportHull Apos := by
        have := hsub'; rwa [hD'_eq, hhull, Set.image_subset_image_iff hinj] at this
      have hdD : Convex.affineDim D = supportDim Apos := by
        have := hd'; rwa [hD'_eq, hdim, hsdim] at this
      refine ⟨D, mem_topRegularCells_iff_simplex_chamber.mpr ⟨hconv'.affine_image p,
        hne'.image p, hsubD, hdD, fun Δ hΔ ↦ ?_, ?_⟩, hD'_eq.symm⟩
      · have hd'Δ := hdich' (e '' Δ) (hdSimp ▸ Finset.mem_image_of_mem _ hΔ)
        rwa [hD'_eq, hint, hint, Set.image_subset_image_iff hinj,
          Set.disjoint_image_iff hinj] at hd'Δ
      · apply Set.image_injective.mpr hinj
        rw [← hD'_eq, hbiInter_img hSne, ← hcont, ← hD'_eq, ← heq']
    · subst hDeq
      obtain ⟨hconv, hne, hsub, hd, hdich, heq⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
      refine ⟨hconv.affine_image e, hne.image e, hhull Apos ▸ image_mono hsub,
        by rw [hdim, hsdim, hd], fun Δ' hΔ' ↦ ?_, ?_⟩
      · rw [hdSimp] at hΔ'; obtain ⟨Δ, hΔ, rfl⟩ := Finset.mem_image.mp hΔ'
        rw [hint, hint, Set.image_subset_image_iff hinj, Set.disjoint_image_iff hinj]
        exact hdich Δ hΔ
      · rw [hcont, ← hbiInter_img (containingSimplices_nonempty hD), ← heq]
  have hdisj_iff : Disjoint (Apos.image e) (Aneg.image e) ↔ Disjoint Apos Aneg :=
    Finset.disjoint_image hinj
  have hhull_iff : ((Aneg.image e : Finset _) : Set _) ⊆ supportHull (Apos.image e) ↔
      (Aneg : Set _) ⊆ supportHull Apos := by
    rw [Finset.coe_image, hhull, Set.image_subset_image_iff hinj]
  have hex_cell_iff : (∃ D' ∈ topRegularCells (Apos.image e),
      ((Aneg.image e : Finset _) : Set _) ⊆ D') ↔
        ∃ D ∈ topRegularCells Apos, (Aneg : Set _) ⊆ D := by
    simp only [htopReg, Finset.mem_image, Finset.coe_image]
    exact ⟨fun ⟨_, ⟨D, hD, rfl⟩, hsub⟩ ↦ ⟨D, hD, (Set.image_subset_image_iff hinj).mp hsub⟩,
      fun ⟨D, hD, hsub⟩ ↦ ⟨e '' D, ⟨D, hD, rfl⟩, image_mono hsub⟩⟩
  exact ⟨hhull, hdim, hsdim, hdSimp, htopReg, hcont,
    by rw [isNonseparable_iff, isNonseparable_iff, hdisj_iff, hhull_iff, hex_cell_iff],
    by rw [isSeparable_iff, isSeparable_iff, hdisj_iff, hhull_iff, hex_cell_iff]⟩
private def embedFinLELinearIsometry {d n : ℕ} (hd : d ≤ n) :
    (Fin d → ℝ) →ₗᵢ[ℝ] (Fin n → ℝ) where
  toLinearMap := embedFinLE hd
  norm_map' y := le_antisymm
    (pi_norm_le_iff_of_nonneg (norm_nonneg y) |>.mpr fun i ↦ by
      by_cases hi : i.1 < d
      · rw [embedFinLE_apply_lt hd y hi]; exact norm_le_pi_norm y ⟨i.1, hi⟩
      · rw [embedFinLE_apply_ge hd y (not_lt.mp hi), norm_zero]; exact norm_nonneg y)
    (pi_norm_le_iff_of_nonneg (norm_nonneg (embedFinLE hd y)) |>.mpr fun j ↦ by
      have hj : (⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩ : Fin n).1 < d := j.2
      simpa [embedFinLE_apply_lt hd y hj] using
        norm_le_pi_norm (embedFinLE hd y) ⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩)
private lemma intrinsicInterior_image_embedFinLE {d n : ℕ} (hd : d ≤ n) (s : Set (Fin d → ℝ)) :
    intrinsicInterior ℝ (embedFinLE hd '' s) = embedFinLE hd '' intrinsicInterior ℝ s :=
  (embedFinLELinearIsometry hd).toAffineIsometry.intrinsicInterior_image s
/-- Image of $d$-simplices under $\psi \colon \mathbb{R}^n \simeq^{\mathrm{a}} \mathbb{R}^n$. -/
theorem dSimplices_image_affineEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos : Finset (Fin n → ℝ)) :
    dSimplices (Apos.image ψ) = (dSimplices Apos).image (Set.image ψ) :=
  (retract_invariance ψ.toAffineMap ψ.symm.toAffineMap ψ.symm_apply_apply
    ψ.intrinsicInterior_image Apos ∅).2.2.2.1
/-- Image of $\mathcal{F}_d(\mathcal{A}_+)$ under $\psi \colon \mathbb{R}^n \simeq^{\mathrm{a}}
\mathbb{R}^n$. -/
theorem topRegularCells_image_affineEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos : Finset (Fin n → ℝ)) :
    topRegularCells (Apos.image ψ) = (topRegularCells Apos).image (Set.image ψ) :=
  (retract_invariance ψ.toAffineMap ψ.symm.toAffineMap ψ.symm_apply_apply
    ψ.intrinsicInterior_image Apos ∅).2.2.2.2.1
/-- Image of $\Lambda(\mathcal{A}_+, D)$ under $\psi \colon \mathbb{R}^n \simeq^{\mathrm{a}}
\mathbb{R}^n$. -/
theorem containingSimplices_image_affineEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos : Finset (Fin n → ℝ)) (D : Set (Fin n → ℝ)) :
    containingSimplices (Apos.image ψ) (ψ '' D) =
      (containingSimplices Apos D).image (Set.image ψ) :=
  (retract_invariance ψ.toAffineMap ψ.symm.toAffineMap ψ.symm_apply_apply
    ψ.intrinsicInterior_image Apos ∅).2.2.2.2.2.1 D
/-- **Affine invariance of `IsNonseparable`**. -/
theorem isNonseparable_image_affineEquiv_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {Apos Aneg : Finset (Fin n → ℝ)} :
    IsNonseparable (Apos.image ψ) (Aneg.image ψ) ↔ IsNonseparable Apos Aneg :=
  (retract_invariance ψ.toAffineMap ψ.symm.toAffineMap ψ.symm_apply_apply
    ψ.intrinsicInterior_image Apos Aneg).2.2.2.2.2.2.1
/-- **Affine invariance of `IsSeparable`**. -/
theorem isSeparable_image_affineEquiv_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {Apos Aneg : Finset (Fin n → ℝ)} :
    IsSeparable (Apos.image ψ) (Aneg.image ψ) ↔ IsSeparable Apos Aneg :=
  (retract_invariance ψ.toAffineMap ψ.symm.toAffineMap ψ.symm_apply_apply
    ψ.intrinsicInterior_image Apos Aneg).2.2.2.2.2.2.2
/-- Faces under `embedFinLE hd`. -/
theorem isFace_image_embedFinLE_iff {d n : ℕ} (hd : d ≤ n) {P F : Set (Fin d → ℝ)} :
    Convex.IsFace (embedFinLE hd '' P) (embedFinLE hd '' F) ↔ Convex.IsFace P F := by
  have hinj := embedFinLE_injective hd
  refine ⟨fun h ⟨x₀, hx₀⟩ ↦ ?_, fun h hne ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h ⟨embedFinLE hd x₀, x₀, hx₀, rfl⟩
    refine ⟨l.comp (embedFinLE hd).toContinuousLinearMap, ?_⟩
    ext x; rw [← hinj.mem_set_image (s := F), hl]
    simp only [mem_ofPred_eq, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      hinj.mem_set_image, Set.forall_mem_image]
  · obtain ⟨_, x₀, hx₀, rfl⟩ := hne; obtain ⟨l, hl⟩ := h ⟨x₀, hx₀⟩
    refine ⟨l.comp (projFinLE hd).toContinuousLinearMap, ?_⟩
    ext z; simp only [mem_ofPred_eq, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    refine ⟨fun ⟨x, hxF, hzx⟩ ↦ ?_, fun ⟨⟨x, hxP, hzx⟩, hmax⟩ ↦ ?_⟩
    · subst hzx; refine ⟨⟨x, h.subset hxF, rfl⟩, ?_⟩
      rintro _ ⟨y, hyP, rfl⟩; simp only [projFinLE_embedFinLE]
      have hx_pair : x ∈ P ∧ ∀ w ∈ P, l w ≤ l x := by rwa [hl] at hxF
      exact hx_pair.2 y hyP
    · subst hzx; refine ⟨x, ?_, rfl⟩; rw [hl]; refine ⟨hxP, fun y hyP ↦ ?_⟩
      simpa [projFinLE_embedFinLE] using hmax (embedFinLE hd y) ⟨y, hyP, rfl⟩
/-- Facets under `embedFinLE hd`. -/
theorem isFacet_image_embedFinLE_iff {d n : ℕ} (hd : d ≤ n) {P F : Set (Fin d → ℝ)} :
    Convex.IsFacet (embedFinLE hd '' P) (embedFinLE hd '' F) ↔ Convex.IsFacet P F := by
  classical
  have hdim (s : Set (Fin d → ℝ)) : Convex.affineDim (embedFinLE hd '' s) = Convex.affineDim s :=
    (retract_invariance (embedFinLE hd).toAffineMap (projFinLE hd).toAffineMap
      (projFinLE_embedFinLE hd) (intrinsicInterior_image_embedFinLE hd) ∅ ∅).2.1 s
  rw [Convex.isFacet_iff, Convex.isFacet_iff, isFace_image_embedFinLE_iff hd, Set.image_nonempty,
    (Set.image_injective.mpr (embedFinLE_injective hd)).ne_iff, hdim P, hdim F]
/-- Minimal faces under `embedFinLE hd`. -/
theorem minimalFace_image_embedFinLE {d n : ℕ} (hd : d ≤ n) {P : Set (Fin d → ℝ)}
    (hP : Convex.IsPolytope P) {x : Fin d → ℝ} (hx : x ∈ P) :
    Convex.minimalFace (embedFinLE hd '' P) (embedFinLE hd x) =
      embedFinLE hd '' Convex.minimalFace P x := by
  classical
  have hPe : Convex.IsPolytope (embedFinLE hd '' P) := by
    obtain ⟨S, rfl⟩ := hP
    exact ⟨S.image (embedFinLE hd), by rw [Finset.coe_image, ← LinearMap.image_convexHull]⟩
  refine ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hPe
    ((isFace_image_embedFinLE_iff hd).mpr (Convex.isFace_minimalFace hP hx))
    ⟨x, hx, rfl⟩).mpr ?_).symm
  rw [intrinsicInterior_image_embedFinLE]
  exact ⟨x, Convex.mem_intrinsicInterior_minimalFace hP hx, rfl⟩
private lemma image_embedFinLE_projFinLE_eq {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {A : Finset (Fin n → ℝ)}
    (h0 : ∀ a ∈ A, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    (A.image (projFinLE hd)).image (embedFinLE hd) = A := by
  ext x; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, heq⟩ ↦ by
      rw [← heq, embedFinLE_projFinLE_of_coord_zero hd (h0 a ha)]; exact ha,
    fun hx ↦ ⟨projFinLE hd x, ⟨x, hx, rfl⟩, embedFinLE_projFinLE_of_coord_zero hd (h0 x hx)⟩⟩
/-- Projecting $\mathcal{A}_+$ onto $\mathbb{R}^d$ when coordinates $\ge d$ vanish commutes with
`topRegularCells`. -/
theorem topRegularCells_project {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : d ≤ n) {Apos : Finset (Fin n → ℝ)}
    (h0 : ∀ a ∈ Apos, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    topRegularCells Apos =
      (topRegularCells (Apos.image (projFinLE hd))).image (Set.image (embedFinLE hd)) := by
  classical
  conv_lhs => rw [← image_embedFinLE_projFinLE_eq hd h0]
  exact (retract_invariance (embedFinLE hd).toAffineMap (projFinLE hd).toAffineMap
    (projFinLE_embedFinLE hd) (intrinsicInterior_image_embedFinLE hd)
    (Apos.image (projFinLE hd)) ∅).2.2.2.2.1
/-- Projecting $\mathcal{A}_+$ onto $\mathbb{R}^d$ commutes with `containingSimplices`. -/
theorem containingSimplices_project {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : d ≤ n) {Apos : Finset (Fin n → ℝ)}
    (h0 : ∀ a ∈ Apos, ∀ i : Fin n, d ≤ i.1 → a i = 0) (D : Set (Fin d → ℝ)) :
    containingSimplices Apos (embedFinLE hd '' D) =
      (containingSimplices (Apos.image (projFinLE hd)) D).image (Set.image (embedFinLE hd)) := by
  classical
  conv_lhs => rw [← image_embedFinLE_projFinLE_eq hd h0]
  exact (retract_invariance (embedFinLE hd).toAffineMap (projFinLE hd).toAffineMap
    (projFinLE_embedFinLE hd) (intrinsicInterior_image_embedFinLE hd)
    (Apos.image (projFinLE hd)) ∅).2.2.2.2.2.1 D
/-- **Coordinate-projection invariance of `IsNonseparable`** when coordinates $\ge d$ vanish. -/
theorem isNonseparable_project_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : d ≤ n) {Apos Aneg : Finset (Fin n → ℝ)}
    (hpos0 : ∀ a ∈ Apos, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    (hneg0 : ∀ b ∈ Aneg, ∀ i : Fin n, d ≤ i.1 → b i = 0) :
    IsNonseparable (Apos.image (projFinLE hd)) (Aneg.image (projFinLE hd)) ↔
      IsNonseparable Apos Aneg := by
  classical
  conv_rhs =>
    rw [← image_embedFinLE_projFinLE_eq hd hpos0, ← image_embedFinLE_projFinLE_eq hd hneg0]
  exact (retract_invariance (embedFinLE hd).toAffineMap (projFinLE hd).toAffineMap
    (projFinLE_embedFinLE hd) (intrinsicInterior_image_embedFinLE hd)
    (Apos.image (projFinLE hd)) (Aneg.image (projFinLE hd))).2.2.2.2.2.2.1.symm
/-- **Coordinate-projection invariance of `IsSeparable`** when coordinates $\ge d$ vanish. -/
theorem isSeparable_project_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : d ≤ n) {Apos Aneg : Finset (Fin n → ℝ)}
    (hpos0 : ∀ a ∈ Apos, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    (hneg0 : ∀ b ∈ Aneg, ∀ i : Fin n, d ≤ i.1 → b i = 0) :
    IsSeparable (Apos.image (projFinLE hd)) (Aneg.image (projFinLE hd)) ↔
      IsSeparable Apos Aneg := by
  classical
  conv_rhs =>
    rw [← image_embedFinLE_projFinLE_eq hd hpos0, ← image_embedFinLE_projFinLE_eq hd hneg0]
  exact (retract_invariance (embedFinLE hd).toAffineMap (projFinLE hd).toAffineMap
    (projFinLE_embedFinLE hd) (intrinsicInterior_image_embedFinLE hd)
    (Apos.image (projFinLE hd)) (Aneg.image (projFinLE hd))).2.2.2.2.2.2.2.symm

end AffineAndProjectionInvariance

end Papers.arxiv_2512_07373
