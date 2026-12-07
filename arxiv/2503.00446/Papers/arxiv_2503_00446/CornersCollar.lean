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

public import PaperLib.AlgebraicTopology.ToricTopology.PolytopeCorners
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2503_00446.GaifullinRescaling

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Vertex Chart Transitions and Gaifullin's Smooth Corners Equivalence (`arXiv:2503.00446`, §3)

Formalizes Section 3 of `arXiv:2503.00446`:
- Example 3.2 (`main.tex:369–381`): explicit transition formula
  `quadraticVertexChart_transition_eq` and strict radicand positivity
  `quadraticVertexChart_transition_radicand_pos` between quadratic vertex charts on `P_v ∩ P_w`;
- Example 3.3 (`main.tex:382–392`): explicit affine transition formula
  `linearVertexChart_transition_eq` between linear vertex charts on `P_v ∩ P_w`;
- Proposition 3.5 (`main.tex:398–479`): global Gaifullin collar-rescaling
  bijection (`gaifullinForward`, `gaifullinInverse`) on `P.carrier`, list-invariance on valid
  collar covers, exact facet and vertex-open preservation, ambient $C^\infty$ chart extensions,
  and the stratum-preserving $C^\infty$ diffeomorphism `linearToQuadraticDiffeomorph` between
  `P.LinearPolytopeCorners` and `P.QuadraticPolytopeCorners`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

section VertexChartTransitions

variable {F : Type*} [Fintype F] {n : ℕ}

/-- Explicit transition formula between quadratic vertex charts at vertices `v` and `w` of a
compact simple $H$-polytope `P`. -/
theorem quadraticVertexChart_transition_eq [DecidableEq F] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v w : Fin n → ℝ}
    (hv : v ∈ P.vertices) (hw : w ∈ P.vertices)
    (x : P.QuadraticPolytopeCorners) (s : Fin n) :
    let js := (P.vertexActiveEquiv hw s).1
    (P.quadraticVertexChart hP.out hw x).1 s =
      if hmem : js ∈ P.activeFacets v then
        (P.quadraticVertexChart hP.out hv x).1 ((P.vertexActiveEquiv hv).symm ⟨js, hmem⟩)
      else
        Real.sqrt (P.vertexSlackExpr hP.out hv js fun t ↦
          ((P.quadraticVertexChart hP.out hv x).1 t) ^ 2) := by
  dsimp only
  split_ifs with hmem
  · rw [GeomHPolytope.quadraticVertexChart_apply, GeomHPolytope.quadraticVertexChart_apply]
    simp
  · have hsq : (fun t ↦ ((P.quadraticVertexChart hP.out hv x).1 t) ^ 2) =
        fun t ↦ P.slack x.toCarrier.1 (P.vertexActiveEquiv hv t).1 := funext fun t ↦ by
      rw [GeomHPolytope.quadraticVertexChart_apply,
        Real.sq_sqrt (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr x.toCarrier.2 _)]
    rw [hsq, GeomHPolytope.vertexSlackExpr_slack, GeomHPolytope.quadraticVertexChart_apply]

/-- On `P.vertexOpen v`, the radicand in the quadratic vertex chart transition at `w` is strictly
positive for every facet inactive at `v`. -/
theorem quadraticVertexChart_transition_radicand_pos (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v w : Fin n → ℝ}
    (hv : v ∈ P.vertices) (hw : w ∈ P.vertices)
    (x : P.QuadraticPolytopeCorners) (hxv : x.toCarrier ∈ P.vertexOpen v) (s : Fin n)
    (hmem : (P.vertexActiveEquiv hw s).1 ∉ P.activeFacets v) :
    0 < P.vertexSlackExpr hP.out hv (P.vertexActiveEquiv hw s).1 fun t ↦
      ((P.quadraticVertexChart hP.out hv x).1 t) ^ 2 := by
  have hsq : (fun t ↦ ((P.quadraticVertexChart hP.out hv x).1 t) ^ 2) =
      fun t ↦ P.slack x.toCarrier.1 (P.vertexActiveEquiv hv t).1 := funext fun t ↦ by
    rw [GeomHPolytope.quadraticVertexChart_apply,
      Real.sq_sqrt (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr x.toCarrier.2 _)]
  rw [hsq, GeomHPolytope.vertexSlackExpr_slack]
  exact GeomHPolytope.mem_vertexOpen_iff.mp hxv _ hmem

/-- Explicit affine transition formula between linear vertex charts at vertices `v` and `w` of a
compact simple $H$-polytope `P`. -/
theorem linearVertexChart_transition_eq [DecidableEq F] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v w : Fin n → ℝ}
    (hv : v ∈ P.vertices) (hw : w ∈ P.vertices)
    (x : P.LinearPolytopeCorners) (s : Fin n) :
    let js := (P.vertexActiveEquiv hw s).1
    (P.linearVertexChart hP.out hw x).1 s =
      if hmem : js ∈ P.activeFacets v then
        (P.linearVertexChart hP.out hv x).1 ((P.vertexActiveEquiv hv).symm ⟨js, hmem⟩)
      else
        P.vertexSlackExpr hP.out hv js fun t ↦ (P.linearVertexChart hP.out hv x).1 t := by
  dsimp only
  split_ifs with hmem
  · rw [GeomHPolytope.linearVertexChart_apply, GeomHPolytope.linearVertexChart_apply]
    simp
  · simp only [GeomHPolytope.linearVertexChart_apply, GeomHPolytope.vertexSlackExpr_slack]

end VertexChartTransitions

section ListCollarHelpers

variable {F : Type*} {n : ℕ}

private lemma peelCollar_append (ψ : F → (Fin n → ℝ) → (Fin n → ℝ) × ℝ)
    (L₁ L₂ : List F) (y : Fin n → ℝ) :
    peelCollar ψ (L₁ ++ L₂) y = peelCollar ψ L₂ (peelCollar ψ L₁ y) := by
  induction L₁ generalizing y with
  | nil => simp
  | cons f rest ih => simp [ih]

private lemma multiCollarList_append (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) (l₁ l₂ : List (F × ℝ)) :
    multiCollarList φ x (l₁ ++ l₂) = multiCollarList φ (multiCollarList φ x l₂) l₁ := by
  induction l₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨f, t⟩
    simp [ih]

private lemma contDiff_slack_coord' (P : GeomHPolytope F n) (f : F) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦ P.slack y f) := by
  simp_rw [GeomHPolytope.slack_apply, dotProduct]
  exact contDiff_const.sub (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j))

end ListCollarHelpers

section GaifullinGlobalMap

variable {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}

/-- Local multi-collar rescaling map along a facet list `L` with 1D profile `ρ`. -/
def gaifullinMapWithList (G : GaifullinCollarData P) (ρ : ℝ → ℝ) (L : List F)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  multiCollarList G.φ (peelCollar G.ψ L y) (L.map fun f ↦ (f, ρ (P.slack y f)))

lemma gaifullinMapWithList_def (G : GaifullinCollarData P) (ρ : ℝ → ℝ) (L : List F) :
    gaifullinMapWithList G ρ L =
      fun y ↦ multiCollarList G.φ (peelCollar G.ψ L y) (L.map fun f ↦ (f, ρ (P.slack y f))) := by
  rfl

@[simp]
lemma gaifullinMapWithList_apply (G : GaifullinCollarData P) (ρ : ℝ → ℝ) (L : List F)
    (y : Fin n → ℝ) :
    gaifullinMapWithList G ρ L y =
      multiCollarList G.φ (peelCollar G.ψ L y) (L.map fun f ↦ (f, ρ (P.slack y f))) := by
  rfl

private def slackLtList (P : GeomHPolytope F n) (t : ℝ) (y : Fin n → ℝ) : List F := by
  classical
  exact (Finset.univ.filter fun f ↦ P.slack y f < t).toList

private lemma slackLtList_nodup (P : GeomHPolytope F n) (t : ℝ) (y : Fin n → ℝ) :
    (slackLtList P t y).Nodup := by
  classical
  exact Finset.nodup_toList _

private lemma mem_slackLtList_iff {P : GeomHPolytope F n} {t : ℝ} {y : Fin n → ℝ} {f : F} :
    f ∈ slackLtList P t y ↔ P.slack y f < t := by
  classical
  simp [slackLtList]

/-- Global forward Gaifullin collar-rescaling map `P_lin → P_quad` on `P.carrier`. -/
def gaifullinForward (G : GaifullinCollarData P) (y : Fin n → ℝ) : Fin n → ℝ :=
  gaifullinMapWithList G (collarSquareMap G.δstar) (slackLtList P (G.δ₀ / 2) y) y

private lemma gaifullinForward_def (G : GaifullinCollarData P) (y : Fin n → ℝ) :
    gaifullinForward G y =
      gaifullinMapWithList G (collarSquareMap G.δstar) (slackLtList P (G.δ₀ / 2) y) y := by
  rfl

/-- Global inverse Gaifullin collar-rescaling map `P_quad → P_lin` on `P.carrier`. -/
def gaifullinInverse (G : GaifullinCollarData P) (z : Fin n → ℝ) : Fin n → ℝ :=
  gaifullinMapWithList G (fun s ↦ collarSqrtInv G.δstar (Real.sqrt s))
    (slackLtList P (G.δ₀ / 2) z) z

private lemma gaifullinInverse_def (G : GaifullinCollarData P) (z : Fin n → ℝ) :
    gaifullinInverse G z =
      gaifullinMapWithList G (fun s ↦ collarSqrtInv G.δstar (Real.sqrt s))
        (slackLtList P (G.δ₀ / 2) z) z := by
  rfl

private structure IsRescalingProfile (G : GaifullinCollarData P) (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → 0 ≤ ρ t
  lt_δ₀ : ∀ t, 0 ≤ t → t < G.δ₀ → ρ t < G.δ₀
  eq_self : ∀ t, G.δstar / 2 ≤ t → ρ t = t
  abs_sub_le : ∀ t, 0 ≤ t → |ρ t - t| ≤ G.δstar / 2
  eq_zero_iff : ∀ t, 0 ≤ t → (ρ t = 0 ↔ t = 0)

private lemma isRescalingProfile_forward (G : GaifullinCollarData P) :
    IsRescalingProfile G (collarSquareMap G.δstar) where
  nonneg _ _ := by rw [collarSquareMap_apply]; exact sq_nonneg _
  lt_δ₀ t ht0 htlt := by
    rcases le_or_gt t (G.δstar / 2) with hle | hgt
    · exact (collarSquareMap_le_of_nonneg G.δstar_pos G.δstar_le_half ht0 hle).trans_lt htlt
    · rw [collarSquareMap_eq_self_of_ge G.δstar_pos hgt.le]; exact htlt
  eq_self t ht := collarSquareMap_eq_self_of_ge G.δstar_pos ht
  abs_sub_le t ht0 := by
    rcases le_or_gt t (G.δstar / 2) with hle | hgt
    · have h0 : 0 ≤ collarSquareMap G.δstar t := by rw [collarSquareMap_apply]; exact sq_nonneg _
      have h1 := collarSquareMap_le_of_nonneg G.δstar_pos G.δstar_le_half ht0 hle
      rw [abs_le]; constructor <;> linarith
    · rw [collarSquareMap_eq_self_of_ge G.δstar_pos hgt.le, sub_self, abs_zero]
      linarith [G.δstar_pos]
  eq_zero_iff t _ := by
    rw [collarSquareMap_apply, sq_eq_zero_iff]
    constructor
    · intro h
      have h0 := collarSqrtMap_zero G.δstar_pos
      exact (strictMono_collarSqrtMap G.δstar_pos G.δstar_le_half).injective (h.trans h0.symm)
    · rintro rfl; exact collarSqrtMap_zero G.δstar_pos

private lemma isRescalingProfile_inverse (G : GaifullinCollarData P) :
    IsRescalingProfile G (fun s ↦ collarSqrtInv G.δstar (Real.sqrt s)) where
  nonneg _ _ := collarSqrtInv_nonneg G.δstar_pos G.δstar_le_half (Real.sqrt_nonneg _)
  lt_δ₀ s hs0 hslt := by
    rcases le_or_gt s (G.δstar / 2) with hle | hgt
    · have hmon : collarSqrtInv G.δstar (Real.sqrt s) ≤
          collarSqrtInv G.δstar (Real.sqrt (G.δstar / 2)) :=
        (strictMono_collarSqrtInv G.δstar_pos G.δstar_le_half).monotone (Real.sqrt_le_sqrt hle)
      have heq : collarSqrtInv G.δstar (Real.sqrt (G.δstar / 2)) = G.δstar / 2 := by
        rw [collarSqrtInv_eq_sq_of_ge G.δstar_pos G.δstar_le_half le_rfl,
          Real.sq_sqrt (by linarith [G.δstar_pos])]
      linarith [G.δstar_lt, G.δ₀_pos]
    · rw [collarSqrtInv_eq_sq_of_ge G.δstar_pos G.δstar_le_half (Real.sqrt_le_sqrt hgt.le),
        Real.sq_sqrt hs0]
      exact hslt
  eq_self s hs := by
    rw [collarSqrtInv_eq_sq_of_ge G.δstar_pos G.δstar_le_half (Real.sqrt_le_sqrt hs),
      Real.sq_sqrt (by linarith [G.δstar_pos])]
  abs_sub_le s hs0 := by
    rcases le_or_gt s (G.δstar / 2) with hle | hgt
    · have h0 := collarSqrtInv_nonneg G.δstar_pos G.δstar_le_half (Real.sqrt_nonneg s)
      have h1 : collarSqrtInv G.δstar (Real.sqrt s) ≤ G.δstar / 2 := by
        calc collarSqrtInv G.δstar (Real.sqrt s)
            ≤ collarSqrtInv G.δstar (Real.sqrt (G.δstar / 2)) :=
              (strictMono_collarSqrtInv G.δstar_pos G.δstar_le_half).monotone
                (Real.sqrt_le_sqrt hle)
          _ = G.δstar / 2 := by
              rw [collarSqrtInv_eq_sq_of_ge G.δstar_pos G.δstar_le_half le_rfl,
                Real.sq_sqrt (by linarith [G.δstar_pos])]
      rw [abs_le]; constructor <;> linarith
    · rw [collarSqrtInv_eq_sq_of_ge G.δstar_pos G.δstar_le_half (Real.sqrt_le_sqrt hgt.le),
        Real.sq_sqrt hs0, sub_self, abs_zero]
      linarith [G.δstar_pos]
  eq_zero_iff s hs0 := by
    constructor
    · intro h
      have hmap := congr_arg (collarSqrtMap G.δstar) h
      rw [collarSqrtMap_collarSqrtInv G.δstar_pos G.δstar_le_half,
        collarSqrtMap_zero G.δstar_pos] at hmap
      have hsq := congr_arg (fun a : ℝ ↦ a ^ 2) hmap
      simpa [Real.sq_sqrt hs0] using hsq
    · rintro rfl
      rw [Real.sqrt_zero, collarSqrtInv_zero G.δstar_pos G.δstar_le_half]

private lemma multiCollarList_eq_linear [DecidableEq F] (G : GaifullinCollarData P)
    {L : List F} (hnd : L.Nodup) {x : Fin n → ℝ} (hx : x ∈ P.faceSet L.toFinset)
    (r : F → ℝ) (hr : ∀ f ∈ L, r f ∈ Ico 0 G.δ) :
    multiCollarList G.φ x (L.map fun f ↦ (f, r f)) =
      x + ∑ f ∈ L.toFinset, r f • G.e L.toFinset f x := by
  have hnerve : L.toFinset ∈ P.geomNerve := GeomHPolytope.mem_geomNerve_iff.mpr ⟨x, hx⟩
  let ι : Fin L.length ↪ F := ⟨fun i ↦ L.get i, List.nodup_iff_injective_get.mp hnd⟩
  have hlist : L.map (fun f ↦ (f, r f)) = List.ofFn fun i : Fin L.length ↦ (ι i, r (ι i)) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [ι]
  have hmulti := G.multiCollar_eq ι L.toFinset hnerve
    (fun i ↦ List.mem_toFinset.mpr (List.get_mem L i)) x hx (fun i ↦ r (ι i))
    (fun i ↦ hr _ (List.get_mem L i))
  rw [multiCollar_apply] at hmulti
  rw [hlist, hmulti]
  congr 1
  have hsum : ∑ i : Fin L.length, r (ι i) • G.e L.toFinset (ι i) x =
      ∑ f ∈ Finset.univ.map ι, r f • G.e L.toFinset f x :=
    (Finset.sum_map Finset.univ ι (fun f ↦ r f • G.e L.toFinset f x)).symm
  rw [hsum]
  congr 1
  ext f
  simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, rfl⟩; exact List.get_mem L i
  · intro hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨⟨i, hi⟩, rfl⟩

private lemma gaifullinMapWithList_eq_linear [DecidableEq F] (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀) :
    gaifullinMapWithList G ρ L y =
      peelCollar G.ψ L y + ∑ f ∈ L.toFinset, ρ (P.slack y f) •
        G.e L.toFinset f (peelCollar G.ψ L y) := by
  have hx := peelCollar_mem_faceSet G hy hnd hL
  refine multiCollarList_eq_linear G hnd hx (fun f ↦ ρ (P.slack y f)) fun f hf ↦ ?_
  have hnn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f
  exact ⟨hρ.nonneg _ hnn, (hρ.lt_δ₀ _ hnn (hL f hf)).trans_le G.δ₀_lt_δ⟩

private lemma gaifullinMapWithList_sub_self [DecidableEq F] (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀) :
    gaifullinMapWithList G ρ L y =
      y + ∑ f ∈ L.toFinset, (ρ (P.slack y f) - P.slack y f) •
        G.e L.toFinset f (peelCollar G.ψ L y) := by
  have hx := peelCollar_mem_faceSet G hy hnd hL
  have hy_lin : y = peelCollar G.ψ L y +
      ∑ f ∈ L.toFinset, P.slack y f • G.e L.toFinset f (peelCollar G.ψ L y) := by
    conv_lhs => rw [← multiCollarList_peelCollar_slack G hy hnd hL]
    exact multiCollarList_eq_linear G hnd hx (fun f ↦ P.slack y f) fun f hf ↦
      ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f, (hL f hf).trans_le G.δ₀_lt_δ⟩
  calc gaifullinMapWithList G ρ L y
      = peelCollar G.ψ L y + ∑ f ∈ L.toFinset, ρ (P.slack y f) •
          G.e L.toFinset f (peelCollar G.ψ L y) :=
        gaifullinMapWithList_eq_linear G hρ hy hnd hL
    _ = peelCollar G.ψ L y + ∑ f ∈ L.toFinset,
          (P.slack y f • G.e L.toFinset f (peelCollar G.ψ L y) +
            (ρ (P.slack y f) - P.slack y f) • G.e L.toFinset f (peelCollar G.ψ L y)) := by
        congr 1
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [← add_smul, add_sub_cancel]
    _ = (peelCollar G.ψ L y +
          ∑ f ∈ L.toFinset, P.slack y f • G.e L.toFinset f (peelCollar G.ψ L y)) +
        ∑ f ∈ L.toFinset, (ρ (P.slack y f) - P.slack y f) •
          G.e L.toFinset f (peelCollar G.ψ L y) := by
        rw [Finset.sum_add_distrib, add_assoc]
    _ = y + ∑ f ∈ L.toFinset, (ρ (P.slack y f) - P.slack y f) •
          G.e L.toFinset f (peelCollar G.ψ L y) := by
        rw [← hy_lin]

private lemma slack_gaifullinMapWithList_mem (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀) {f : F} (hf : f ∈ L) :
    P.slack (gaifullinMapWithList G ρ L y) f = ρ (P.slack y f) := by
  classical
  have hx := peelCollar_mem_faceSet G hy hnd hL
  have hnerve : L.toFinset ∈ P.geomNerve := GeomHPolytope.mem_geomNerve_iff.mpr ⟨_, hx⟩
  rw [gaifullinMapWithList_eq_linear G hρ hy hnd hL]
  refine G.slack_multiCollar_mem L.toFinset hnerve _ hx (fun g ↦ ρ (P.slack y g))
    (fun g hg ↦ ?_) f (List.mem_toFinset.mpr hf)
  have hnn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy g
  exact ⟨hρ.nonneg _ hnn, (hρ.lt_δ₀ _ hnn (hL g (List.mem_toFinset.mp hg))).trans_le G.δ₀_lt_δ⟩

private lemma abs_dotProduct_le_pi (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ (n : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : Fin n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private lemma abs_slack_gaifullinMapWithList_sub_lt (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀) (g : F) :
    |P.slack (gaifullinMapWithList G ρ L y) g - P.slack y g| < G.δ₀ / 8 := by
  classical
  have hx := peelCollar_mem_faceSet G hy hnd hL
  have hnerve : L.toFinset ∈ P.geomNerve := GeomHPolytope.mem_geomNerve_iff.mpr ⟨_, hx⟩
  rw [gaifullinMapWithList_sub_self G hρ hy hnd hL, GeomHPolytope.slack_apply, dotProduct_add,
    ← sub_sub, ← GeomHPolytope.slack_apply, sub_sub_cancel_left, abs_neg, dotProduct_sum]
  calc |∑ f ∈ L.toFinset, P.normal g ⬝ᵥ
          ((ρ (P.slack y f) - P.slack y f) • G.e L.toFinset f (peelCollar G.ψ L y))|
      ≤ ∑ f ∈ L.toFinset, |P.normal g ⬝ᵥ
          ((ρ (P.slack y f) - P.slack y f) • G.e L.toFinset f (peelCollar G.ψ L y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ L.toFinset, (G.δstar / 2) * ((n : ℝ) * G.N_max * G.M_e) := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        rw [dotProduct_smul, smul_eq_mul, abs_mul]
        have h1 := hρ.abs_sub_le (P.slack y f)
          (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f)
        have h2 : |P.normal g ⬝ᵥ G.e L.toFinset f (peelCollar G.ψ L y)| ≤
            (n : ℝ) * G.N_max * G.M_e := by
          calc |P.normal g ⬝ᵥ G.e L.toFinset f (peelCollar G.ψ L y)|
              ≤ (n : ℝ) * ‖P.normal g‖ * ‖G.e L.toFinset f (peelCollar G.ψ L y)‖ :=
                abs_dotProduct_le_pi _ _
            _ ≤ (n : ℝ) * G.N_max * G.M_e :=
                mul_le_mul (mul_le_mul_of_nonneg_left (G.normal_norm_le g) (Nat.cast_nonneg n))
                  (G.e_norm_le L.toFinset hnerve f hf _ hx) (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg n) G.N_max_pos.le)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [G.δstar_pos])
    _ = (L.toFinset.card : ℝ) * ((G.δstar / 2) * ((n : ℝ) * G.N_max * G.M_e)) := by simp
    _ ≤ (Fintype.card F : ℝ) * ((G.δstar / 2) * ((n : ℝ) * G.N_max * G.M_e)) := by
        refine mul_le_mul_of_nonneg_right ?_ ?_
        · exact_mod_cast Finset.card_le_univ L.toFinset
        · exact mul_nonneg (by linarith [G.δstar_pos])
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) G.N_max_pos.le) G.M_e_pos.le)
    _ = (n : ℝ) * (Fintype.card F : ℝ) * G.N_max * G.M_e * (G.δstar / 2) := by ring
    _ < G.δ₀ / 8 := G.scale_bound

private lemma gaifullinMapWithList_perm (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L₁ L₂ : List F} (hperm : L₁.Perm L₂) (hnd : L₁.Nodup)
    (hL : ∀ f ∈ L₁, P.slack y f < G.δ₀) :
    gaifullinMapWithList G ρ L₁ y = gaifullinMapWithList G ρ L₂ y := by
  classical
  have hnd₂ : L₂.Nodup := hperm.nodup_iff.mp hnd
  have hL₂ : ∀ f ∈ L₂, P.slack y f < G.δ₀ := fun f hf ↦ hL f (hperm.mem_iff.mpr hf)
  have hfin : L₁.toFinset = L₂.toFinset := by ext f; simp [hperm.mem_iff]
  rw [gaifullinMapWithList_eq_linear G hρ hy hnd hL,
    gaifullinMapWithList_eq_linear G hρ hy hnd₂ hL₂,
    peelCollar_perm G hperm hy hnd hL, hfin]

private lemma gaifullinMapWithList_cons_of_eq_self (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {f : F} {rest : List F} (hnd : (f :: rest).Nodup)
    (hL : ∀ h ∈ f :: rest, P.slack y h < G.δ₀) (hf_id : ρ (P.slack y f) = P.slack y f) :
    gaifullinMapWithList G ρ (f :: rest) y = gaifullinMapWithList G ρ rest y := by
  classical
  have hnd' := List.nodup_cons.mp hnd
  have hf_lt : P.slack y f < G.δ₀ := hL f List.mem_cons_self
  have hrest : ∀ h ∈ rest, P.slack y h < G.δ₀ := fun h hh ↦ hL h (List.mem_cons_of_mem _ hh)
  let w := peelCollar G.ψ rest y
  have hw_face : w ∈ P.faceSet rest.toFinset := peelCollar_mem_faceSet G hy hnd'.2 hrest
  have hwP : w ∈ P.carrier := (GeomHPolytope.mem_faceSet_iff.mp hw_face).1
  have hw_sl : P.slack w f = P.slack y f := slack_peelCollar_eq G hy hnd'.2 hrest hnd'.1 hf_lt
  have hwΩ : w ∈ G.Ω f ∩ P.carrier := ⟨G.mem_Ω_of_slack_lt f w hwP (hw_sl ▸ hf_lt), hwP⟩
  let x := peelCollar G.ψ (f :: rest) y
  have hperm : (f :: rest).Perm (rest ++ [f]) := (List.perm_append_singleton f rest).symm
  have hx_eq : x = (G.ψ f w).1 := by
    change peelCollar G.ψ (f :: rest) y = (G.ψ f w).1
    rw [peelCollar_perm G hperm hy hnd hL, peelCollar_append, peelCollar_cons, peelCollar_nil]
  have hφx : G.φ f x (P.slack y f) = w := by
    rw [hx_eq, ← hw_sl, ← G.ψ_snd_eq_slack f w hwΩ]
    exact G.ψ_right f w hwΩ
  have hx_face : x ∈ P.faceSet (f :: rest).toFinset := peelCollar_mem_faceSet G hy hnd hL
  have hfin : (rest ++ [f]).toFinset = (f :: rest).toFinset := by
    ext h; simp only [List.mem_toFinset]; exact hperm.symm.mem_iff
  have hnd_app : (rest ++ [f]).Nodup := hperm.nodup_iff.mp hnd
  have hr_ico : ∀ h ∈ rest ++ [f], ρ (P.slack y h) ∈ Ico 0 G.δ := fun h hh ↦ by
    have hh' : h ∈ f :: rest := hperm.mem_iff.mpr hh
    have hnn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy h
    exact ⟨hρ.nonneg _ hnn, (hρ.lt_δ₀ _ hnn (hL h hh')).trans_le G.δ₀_lt_δ⟩
  calc gaifullinMapWithList G ρ (f :: rest) y
      = x + ∑ h ∈ (f :: rest).toFinset, ρ (P.slack y h) • G.e (f :: rest).toFinset h x :=
        gaifullinMapWithList_eq_linear G hρ hy hnd hL
    _ = x + ∑ h ∈ (rest ++ [f]).toFinset, ρ (P.slack y h) • G.e (rest ++ [f]).toFinset h x := by
        rw [hfin]
    _ = multiCollarList G.φ x ((rest ++ [f]).map fun h ↦ (h, ρ (P.slack y h))) :=
        (multiCollarList_eq_linear G hnd_app (hfin ▸ hx_face)
          (fun h ↦ ρ (P.slack y h)) hr_ico).symm
    _ = multiCollarList G.φ (G.φ f x (P.slack y f))
          (rest.map fun h ↦ (h, ρ (P.slack y h))) := by
        rw [List.map_append, multiCollarList_append, List.map_singleton, multiCollarList_cons,
          multiCollarList_nil, hf_id]
    _ = gaifullinMapWithList G ρ rest y := by rw [hφx]; rfl

private lemma gaifullinMapWithList_drop_prefix (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    (L₁ L₂ : List F) (hnd : (L₁ ++ L₂).Nodup)
    (hL : ∀ f ∈ L₁ ++ L₂, P.slack y f < G.δ₀)
    (hL₁_id : ∀ f ∈ L₁, ρ (P.slack y f) = P.slack y f) :
    gaifullinMapWithList G ρ (L₁ ++ L₂) y = gaifullinMapWithList G ρ L₂ y := by
  induction L₁ with
  | nil => simp
  | cons f rest ih =>
    rw [List.cons_append] at hnd hL ⊢
    rw [gaifullinMapWithList_cons_of_eq_self G hρ hy hnd hL (hL₁_id f List.mem_cons_self)]
    exact ih (List.nodup_cons.mp hnd).2
      (fun h hh ↦ hL h (List.mem_cons_of_mem _ hh))
      (fun h hh ↦ hL₁_id h (List.mem_cons_of_mem _ hh))

private lemma list_perm_filter_not_append_filter {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter (fun a ↦ !p a) ++ L.filter p) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons a
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons a).trans (List.perm_middle.symm)

private lemma gaifullinMapWithList_eq_core (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L : List F} (hnd : L.Nodup) (hL : ∀ f ∈ L, P.slack y f < G.δ₀)
    (hcov : ∀ f, P.slack y f < G.δstar / 2 → f ∈ L) :
    gaifullinMapWithList G ρ L y =
      gaifullinMapWithList G ρ (slackLtList P (G.δstar / 2) y) y := by
  classical
  let p : F → Bool := fun f ↦ decide (P.slack y f < G.δstar / 2)
  let L_out := L.filter fun f ↦ !p f
  let L_in := L.filter p
  let L_core := slackLtList P (G.δstar / 2) y
  have hperm1 : L.Perm (L_out ++ L_in) := list_perm_filter_not_append_filter p L
  have hnd1 : (L_out ++ L_in).Nodup := hperm1.nodup_iff.mp hnd
  have hL1 : ∀ f ∈ L_out ++ L_in, P.slack y f < G.δ₀ := fun f hf ↦ hL f (hperm1.mem_iff.mpr hf)
  have hLout_id : ∀ f ∈ L_out, ρ (P.slack y f) = P.slack y f := fun f hf ↦ by
    have hge : G.δstar / 2 ≤ P.slack y f := by
      have hnp := (List.mem_filter.mp hf).2
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hnp
      exact hnp
    exact hρ.eq_self _ hge
  have hnd_in : L_in.Nodup := (List.nodup_append.mp hnd1).2.1
  have hnd_core : L_core.Nodup := slackLtList_nodup P (G.δstar / 2) y
  have hperm2 : L_in.Perm L_core := (List.perm_ext_iff_of_nodup hnd_in hnd_core).mpr fun f ↦ by
    simp only [L_in, L_core, p, List.mem_filter, decide_eq_true_eq, mem_slackLtList_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcov f h, h⟩⟩
  calc gaifullinMapWithList G ρ L y
      = gaifullinMapWithList G ρ (L_out ++ L_in) y :=
        gaifullinMapWithList_perm G hρ hy hperm1 hnd hL
    _ = gaifullinMapWithList G ρ L_in y :=
        gaifullinMapWithList_drop_prefix G hρ hy L_out L_in hnd1 hL1 hLout_id
    _ = gaifullinMapWithList G ρ L_core y :=
        gaifullinMapWithList_perm G hρ hy hperm2 hnd_in
          (fun f hf ↦ hL1 f (List.mem_append_right _ hf))

private lemma gaifullinMapWithList_invariance (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier)
    {L₁ L₂ : List F} (hnd₁ : L₁.Nodup) (hL₁ : ∀ f ∈ L₁, P.slack y f < G.δ₀)
    (hcov₁ : ∀ f, P.slack y f < G.δstar / 2 → f ∈ L₁)
    (hnd₂ : L₂.Nodup) (hL₂ : ∀ f ∈ L₂, P.slack y f < G.δ₀)
    (hcov₂ : ∀ f, P.slack y f < G.δstar / 2 → f ∈ L₂) :
    gaifullinMapWithList G ρ L₁ y = gaifullinMapWithList G ρ L₂ y :=
  (gaifullinMapWithList_eq_core G hρ hy hnd₁ hL₁ hcov₁).trans
    (gaifullinMapWithList_eq_core G hρ hy hnd₂ hL₂ hcov₂).symm

/-- List-invariance of `gaifullinForward`: any nodup facet list `L` whose facets have slack `< δ₀`
and which contains all facets of slack `< δstar / 2` computes `gaifullinForward G y`. -/
theorem gaifullinForward_eq_mapWithList (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) {L : List F} (hnd : L.Nodup)
    (hL : ∀ f ∈ L, P.slack y f < G.δ₀)
    (hcov : ∀ f, P.slack y f < G.δstar / 2 → f ∈ L) :
    gaifullinForward G y = gaifullinMapWithList G (collarSquareMap G.δstar) L y := by
  rw [gaifullinForward_def]
  refine gaifullinMapWithList_invariance G (isRescalingProfile_forward G) hy
    (slackLtList_nodup P (G.δ₀ / 2) y) (fun f hf ↦ ?_) (fun f hf ↦ ?_) hnd hL hcov
  · have h := mem_slackLtList_iff.mp hf
    linarith [G.δ₀_pos]
  · exact mem_slackLtList_iff.mpr (by linarith [G.δstar_lt, G.δstar_pos])

/-- List-invariance of `gaifullinInverse`: any nodup facet list `L` whose facets have slack `< δ₀`
and which contains all facets of slack `< δstar / 2` computes `gaifullinInverse G z`. -/
theorem gaifullinInverse_eq_mapWithList (G : GaifullinCollarData P) {z : Fin n → ℝ}
    (hz : z ∈ P.carrier) {L : List F} (hnd : L.Nodup)
    (hL : ∀ f ∈ L, P.slack z f < G.δ₀)
    (hcov : ∀ f, P.slack z f < G.δstar / 2 → f ∈ L) :
    gaifullinInverse G z =
      gaifullinMapWithList G (fun s ↦ collarSqrtInv G.δstar (Real.sqrt s)) L z := by
  rw [gaifullinInverse_def]
  refine gaifullinMapWithList_invariance G (isRescalingProfile_inverse G) hz
    (slackLtList_nodup P (G.δ₀ / 2) z) (fun f hf ↦ ?_) (fun f hf ↦ ?_) hnd hL hcov
  · have h := mem_slackLtList_iff.mp hf
    linarith [G.δ₀_pos]
  · exact mem_slackLtList_iff.mpr (by linarith [G.δstar_lt, G.δstar_pos])

private lemma gaifullinMap_mem_carrier_and_slack (G : GaifullinCollarData P)
    {ρ : ℝ → ℝ} (hρ : IsRescalingProfile G ρ) {y : Fin n → ℝ} (hy : y ∈ P.carrier) :
    let L₀ := slackLtList P (G.δ₀ / 2) y
    let y' := gaifullinMapWithList G ρ L₀ y
    y' ∈ P.carrier ∧
      (∀ g, g ∉ L₀ → 3 * G.δ₀ / 8 < P.slack y' g) ∧
      (∀ f, P.slack y' f = 0 ↔ P.slack y f = 0) := by
  let L₀ := slackLtList P (G.δ₀ / 2) y
  have hnd₀ : L₀.Nodup := slackLtList_nodup P (G.δ₀ / 2) y
  have hL₀ : ∀ f ∈ L₀, P.slack y f < G.δ₀ := fun f hf ↦ by
    have h := mem_slackLtList_iff.mp hf
    linarith [G.δ₀_pos]
  have hout : ∀ g, g ∉ L₀ → 3 * G.δ₀ / 8 < P.slack (gaifullinMapWithList G ρ L₀ y) g := by
    intro g hg
    have hge : G.δ₀ / 2 ≤ P.slack y g := by
      by_contra hlt
      exact hg (mem_slackLtList_iff.mpr (not_le.mp hlt))
    have habs := abs_slack_gaifullinMapWithList_sub_lt G hρ hy hnd₀ hL₀ g
    linarith [(abs_lt.mp habs).1]
  have hmem : gaifullinMapWithList G ρ L₀ y ∈ P.carrier := by
    refine GeomHPolytope.slack_nonneg_iff_mem_carrier.mp fun f ↦ ?_
    by_cases hf : f ∈ L₀
    · rw [slack_gaifullinMapWithList_mem G hρ hy hnd₀ hL₀ hf]
      exact hρ.nonneg _ (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f)
    · linarith [hout f hf, G.δ₀_pos]
  have hzero : ∀ f, P.slack (gaifullinMapWithList G ρ L₀ y) f = 0 ↔ P.slack y f = 0 := by
    intro f
    by_cases hf : f ∈ L₀
    · rw [slack_gaifullinMapWithList_mem G hρ hy hnd₀ hL₀ hf]
      exact hρ.eq_zero_iff _ (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f)
    · have h1 : 0 < P.slack (gaifullinMapWithList G ρ L₀ y) f := by linarith [hout f hf, G.δ₀_pos]
      have h2 : 0 < P.slack y f := by
        by_contra hle
        exact hf (mem_slackLtList_iff.mpr (by linarith [not_lt.mp hle, G.δ₀_pos]))
      exact ⟨fun h ↦ absurd h h1.ne', fun h ↦ absurd h h2.ne'⟩
  exact ⟨hmem, hout, hzero⟩

/-- `gaifullinForward` maps `P.carrier` into `P.carrier`. -/
theorem gaifullinForward_mem_carrier (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) : gaifullinForward G y ∈ P.carrier := by
  rw [gaifullinForward_def]
  exact (gaifullinMap_mem_carrier_and_slack G (isRescalingProfile_forward G) hy).1

/-- `gaifullinInverse` maps `P.carrier` into `P.carrier`. -/
theorem gaifullinInverse_mem_carrier (G : GaifullinCollarData P) {z : Fin n → ℝ}
    (hz : z ∈ P.carrier) : gaifullinInverse G z ∈ P.carrier := by
  rw [gaifullinInverse_def]
  exact (gaifullinMap_mem_carrier_and_slack G (isRescalingProfile_inverse G) hz).1

/-- Slack formula for `gaifullinForward` on any facet with slack `< G.δ₀`. -/
theorem slack_gaifullinForward_of_lt (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) {f : F} (hf : P.slack y f < G.δ₀) :
    P.slack (gaifullinForward G y) f = collarSquareMap G.δstar (P.slack y f) := by
  classical
  let σ : Finset F := insert f (Finset.univ.filter fun g ↦ P.slack y g < G.δstar / 2)
  have hnd : σ.toList.Nodup := Finset.nodup_toList σ
  have hL : ∀ g ∈ σ.toList, P.slack y g < G.δ₀ := fun g hg ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_toList.mp hg) with rfl | hgt
    · exact hf
    · linarith [(Finset.mem_filter.mp hgt).2, G.δstar_lt, G.δ₀_pos]
  have hcov : ∀ g, P.slack y g < G.δstar / 2 → g ∈ σ.toList := fun g hg ↦
    Finset.mem_toList.mpr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩))
  rw [gaifullinForward_eq_mapWithList G hy hnd hL hcov]
  exact slack_gaifullinMapWithList_mem G (isRescalingProfile_forward G) hy hnd hL
    (Finset.mem_toList.mpr (Finset.mem_insert_self f _))

/-- Slack formula for `gaifullinInverse` on any facet with slack `< G.δ₀`. -/
theorem slack_gaifullinInverse_of_lt (G : GaifullinCollarData P) {z : Fin n → ℝ}
    (hz : z ∈ P.carrier) {f : F} (hf : P.slack z f < G.δ₀) :
    P.slack (gaifullinInverse G z) f = collarSqrtInv G.δstar (Real.sqrt (P.slack z f)) := by
  classical
  let σ : Finset F := insert f (Finset.univ.filter fun g ↦ P.slack z g < G.δstar / 2)
  have hnd : σ.toList.Nodup := Finset.nodup_toList σ
  have hL : ∀ g ∈ σ.toList, P.slack z g < G.δ₀ := fun g hg ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_toList.mp hg) with rfl | hgt
    · exact hf
    · linarith [(Finset.mem_filter.mp hgt).2, G.δstar_lt, G.δ₀_pos]
  have hcov : ∀ g, P.slack z g < G.δstar / 2 → g ∈ σ.toList := fun g hg ↦
    Finset.mem_toList.mpr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩))
  rw [gaifullinInverse_eq_mapWithList G hz hnd hL hcov]
  exact slack_gaifullinMapWithList_mem G (isRescalingProfile_inverse G) hz hnd hL
    (Finset.mem_toList.mpr (Finset.mem_insert_self f _))

/-- Exact facet-zero preservation for `gaifullinForward`. -/
theorem slack_gaifullinForward_eq_zero_iff (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) (f : F) :
    P.slack (gaifullinForward G y) f = 0 ↔ P.slack y f = 0 := by
  rw [gaifullinForward_def]
  exact (gaifullinMap_mem_carrier_and_slack G (isRescalingProfile_forward G) hy).2.2 f

/-- Exact facet-zero preservation for `gaifullinInverse`. -/
theorem slack_gaifullinInverse_eq_zero_iff (G : GaifullinCollarData P) {z : Fin n → ℝ}
    (hz : z ∈ P.carrier) (f : F) :
    P.slack (gaifullinInverse G z) f = 0 ↔ P.slack z f = 0 := by
  rw [gaifullinInverse_def]
  exact (gaifullinMap_mem_carrier_and_slack G (isRescalingProfile_inverse G) hz).2.2 f

/-- Active-facet preservation for `gaifullinForward`. -/
theorem activeFacets_gaifullinForward (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) :
    P.activeFacets (gaifullinForward G y) = P.activeFacets y := by
  ext f
  simp only [GeomHPolytope.mem_activeFacets_iff]
  have h := slack_gaifullinForward_eq_zero_iff G hy f
  rw [GeomHPolytope.slack_apply, GeomHPolytope.slack_apply, sub_eq_zero, sub_eq_zero] at h
  exact ⟨fun h1 ↦ (h.mp h1.symm).symm, fun h2 ↦ (h.mpr h2.symm).symm⟩

/-- Active-facet preservation for `gaifullinInverse`. -/
theorem activeFacets_gaifullinInverse (G : GaifullinCollarData P) {z : Fin n → ℝ}
    (hz : z ∈ P.carrier) :
    P.activeFacets (gaifullinInverse G z) = P.activeFacets z := by
  ext f
  simp only [GeomHPolytope.mem_activeFacets_iff]
  have h := slack_gaifullinInverse_eq_zero_iff G hz f
  rw [GeomHPolytope.slack_apply, GeomHPolytope.slack_apply, sub_eq_zero, sub_eq_zero] at h
  exact ⟨fun h1 ↦ (h.mp h1.symm).symm, fun h2 ↦ (h.mpr h2.symm).symm⟩

/-- Vertex-open preservation for `gaifullinForward`. -/
theorem gaifullinForward_mem_vertexOpen_iff (G : GaifullinCollarData P) (v : Fin n → ℝ)
    (y : P.carrier) :
    (⟨gaifullinForward G y.1, gaifullinForward_mem_carrier G y.2⟩ : P.carrier) ∈ P.vertexOpen v ↔
      y ∈ P.vertexOpen v := by
  simp only [GeomHPolytope.mem_vertexOpen_iff]
  refine forall₂_congr fun f _ ↦ ?_
  have hnn1 := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr (gaifullinForward_mem_carrier G y.2) f
  have hnn2 := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr y.2 f
  have h0 := slack_gaifullinForward_eq_zero_iff G y.2 f
  exact ⟨fun hpos ↦ lt_of_le_of_ne hnn2 fun heq ↦ hpos.ne' (h0.mpr heq.symm),
    fun hpos ↦ lt_of_le_of_ne hnn1 fun heq ↦ hpos.ne' (h0.mp heq.symm)⟩

/-- Vertex-open preservation for `gaifullinInverse`. -/
theorem gaifullinInverse_mem_vertexOpen_iff (G : GaifullinCollarData P) (v : Fin n → ℝ)
    (z : P.carrier) :
    (⟨gaifullinInverse G z.1, gaifullinInverse_mem_carrier G z.2⟩ : P.carrier) ∈ P.vertexOpen v ↔
      z ∈ P.vertexOpen v := by
  simp only [GeomHPolytope.mem_vertexOpen_iff]
  refine forall₂_congr fun f _ ↦ ?_
  have hnn1 := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr (gaifullinInverse_mem_carrier G z.2) f
  have hnn2 := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr z.2 f
  have h0 := slack_gaifullinInverse_eq_zero_iff G z.2 f
  exact ⟨fun hpos ↦ lt_of_le_of_ne hnn2 fun heq ↦ hpos.ne' (h0.mpr heq.symm),
    fun hpos ↦ lt_of_le_of_ne hnn1 fun heq ↦ hpos.ne' (h0.mp heq.symm)⟩

private lemma multiCollarList_mem_faceSet' [DecidableEq F] (G : GaifullinCollarData P) :
    ∀ (L : List F) (τ : Finset F) (x : Fin n → ℝ) (r : F → ℝ),
      L.Nodup → (∀ f ∈ L, f ∉ τ) → x ∈ P.faceSet (τ ∪ L.toFinset) →
      (∀ f ∈ L, r f ∈ Ico 0 G.δ) →
      multiCollarList G.φ x (L.map fun f ↦ (f, r f)) ∈ P.faceSet τ := by
  intro L
  induction L with
  | nil => intro τ x r _ _ hx _; simpa using hx
  | cons f rest ih =>
    intro τ x r hnd havoid hx hr
    have hnd' := List.nodup_cons.mp hnd
    have hfin : insert f τ ∪ rest.toFinset = τ ∪ (f :: rest).toFinset := by
      ext h; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, List.mem_toFinset]
      tauto
    have hw : multiCollarList G.φ x (rest.map fun g ↦ (g, r g)) ∈ P.faceSet (insert f τ) :=
      ih (insert f τ) x r hnd'.2
        (fun g hg hc ↦ (Finset.mem_insert.mp hc).elim (fun heq ↦ hnd'.1 (heq ▸ hg))
          (havoid g (List.mem_cons_of_mem _ hg)))
        (hfin.symm ▸ hx) (fun g hg ↦ hr g (List.mem_cons_of_mem _ hg))
    have hw' : multiCollarList G.φ x (rest.map fun g ↦ (g, r g)) ∈ P.faceSet τ ∩ P.facet f := by
      rw [GeomHPolytope.mem_faceSet_iff] at hw
      exact ⟨GeomHPolytope.mem_faceSet_iff.mpr
          ⟨hw.1, fun g hg ↦ hw.2 g (Finset.mem_insert_of_mem hg)⟩,
        GeomHPolytope.mem_facet_iff.mpr ⟨hw.1, hw.2 f (Finset.mem_insert_self f τ)⟩⟩
    rw [List.map_cons, multiCollarList_cons]
    exact (G.hsys.isCollar f).face_invariant τ (havoid f List.mem_cons_self) ⟨_, hw'⟩ _ hw'
      (r f) (hr f List.mem_cons_self)

private lemma peelCollar_multiCollarList [DecidableEq F] (G : GaifullinCollarData P) :
    ∀ (L : List F) (x : Fin n → ℝ) (r : F → ℝ),
      L.Nodup → x ∈ P.faceSet L.toFinset → (∀ f ∈ L, r f ∈ Ico 0 G.δ) →
      peelCollar G.ψ L (multiCollarList G.φ x (L.map fun f ↦ (f, r f))) = x := by
  intro L
  induction L with
  | nil => intro x _ _ _ _; simp
  | cons f rest ih =>
    intro x r hnd hx hr
    have hnd' := List.nodup_cons.mp hnd
    have hfin : ({f} : Finset F) ∪ rest.toFinset = (f :: rest).toFinset := by
      ext h; simp
    have hw_fac : multiCollarList G.φ x (rest.map fun g ↦ (g, r g)) ∈ P.facet f := by
      rw [← GeomHPolytope.faceSet_singleton]
      exact multiCollarList_mem_faceSet' G rest {f} x r hnd'.2
        (fun g hg hc ↦ hnd'.1 ((Finset.mem_singleton.mp hc) ▸ hg))
        (hfin.symm ▸ hx) (fun g hg ↦ hr g (List.mem_cons_of_mem _ hg))
    have hx_rest : x ∈ P.faceSet rest.toFinset := by
      rw [GeomHPolytope.mem_faceSet_iff] at hx ⊢
      exact ⟨hx.1, fun g hg ↦ hx.2 g (List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hg)))⟩
    rw [List.map_cons, multiCollarList_cons, peelCollar_cons,
      G.ψ_left f _ hw_fac (r f) (hr f List.mem_cons_self)]
    exact ih x r hnd'.2 hx_rest (fun g hg ↦ hr g (List.mem_cons_of_mem _ hg))

private lemma gaifullinMap_leftInverse (G : GaifullinCollarData P)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : IsRescalingProfile G ρ₁) (hρ₂ : IsRescalingProfile G ρ₂)
    (hinv : ∀ t, 0 ≤ t → ρ₂ (ρ₁ t) = t) {y : Fin n → ℝ} (hy : y ∈ P.carrier) :
    gaifullinMapWithList G ρ₂
        (slackLtList P (G.δ₀ / 2) (gaifullinMapWithList G ρ₁ (slackLtList P (G.δ₀ / 2) y) y))
        (gaifullinMapWithList G ρ₁ (slackLtList P (G.δ₀ / 2) y) y) = y := by
  classical
  set L₀ := slackLtList P (G.δ₀ / 2) y
  set y' := gaifullinMapWithList G ρ₁ L₀ y
  set L' := slackLtList P (G.δ₀ / 2) y'
  have hnd₀ : L₀.Nodup := slackLtList_nodup P (G.δ₀ / 2) y
  have hL₀ : ∀ f ∈ L₀, P.slack y f < G.δ₀ := fun f hf ↦ by
    have h := mem_slackLtList_iff.mp hf
    linarith [G.δ₀_pos]
  obtain ⟨hy'P, hout, _⟩ := gaifullinMap_mem_carrier_and_slack G hρ₁ hy
  have hL₀' : ∀ f ∈ L₀, P.slack y' f < G.δ₀ := fun f hf ↦ by
    change P.slack (gaifullinMapWithList G ρ₁ L₀ y) f < G.δ₀
    rw [slack_gaifullinMapWithList_mem G hρ₁ hy hnd₀ hL₀ hf]
    exact hρ₁.lt_δ₀ _ (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f) (hL₀ f hf)
  have hcov₀' : ∀ g, P.slack y' g < G.δstar / 2 → g ∈ L₀ := fun g hg ↦ by
    by_contra hnot
    have h38 := hout g hnot
    linarith [G.δstar_lt, G.δstar_pos, G.δ₀_pos]
  have hinv_eq : gaifullinMapWithList G ρ₂ L' y' = gaifullinMapWithList G ρ₂ L₀ y' :=
    gaifullinMapWithList_invariance G hρ₂ hy'P
      (slackLtList_nodup P (G.δ₀ / 2) y')
      (fun f hf ↦ by
        have h := mem_slackLtList_iff.mp hf
        linarith [G.δ₀_pos])
      (fun _ hf ↦ mem_slackLtList_iff.mpr (by linarith [G.δstar_lt, G.δstar_pos]))
      hnd₀ hL₀' hcov₀'
  rw [hinv_eq, gaifullinMapWithList_apply]
  have hpeel : peelCollar G.ψ L₀ y' = peelCollar G.ψ L₀ y :=
    peelCollar_multiCollarList G L₀ (peelCollar G.ψ L₀ y) (fun f ↦ ρ₁ (P.slack y f)) hnd₀
      (peelCollar_mem_faceSet G hy hnd₀ hL₀) fun f hf ↦ by
        have hnn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f
        exact ⟨hρ₁.nonneg _ hnn, (hρ₁.lt_δ₀ _ hnn (hL₀ f hf)).trans_le G.δ₀_lt_δ⟩
  have hmap : L₀.map (fun f ↦ (f, ρ₂ (P.slack y' f))) = L₀.map (fun f ↦ (f, P.slack y f)) :=
    List.map_congr_left fun f hf ↦ by
      congr 1
      change ρ₂ (P.slack (gaifullinMapWithList G ρ₁ L₀ y) f) = P.slack y f
      rw [slack_gaifullinMapWithList_mem G hρ₁ hy hnd₀ hL₀ hf,
        hinv _ (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy f)]
  rw [hpeel, hmap, multiCollarList_peelCollar_slack G hy hnd₀ hL₀]

/-- `gaifullinInverse G` is a left inverse to `gaifullinForward G` on `P.carrier`. -/
theorem gaifullinInverse_gaifullinForward (G : GaifullinCollarData P) {y : Fin n → ℝ}
    (hy : y ∈ P.carrier) : gaifullinInverse G (gaifullinForward G y) = y := by
  rw [gaifullinInverse_def, gaifullinForward_def]
  exact gaifullinMap_leftInverse G (isRescalingProfile_forward G) (isRescalingProfile_inverse G)
    (fun t ht ↦ by
      rw [sqrt_collarSquareMap_of_nonneg G.δstar_pos ht,
        collarSqrtInv_collarSqrtMap G.δstar_pos G.δstar_le_half]) hy

/-- `gaifullinForward G` is a left inverse to `gaifullinInverse G` on `P.carrier`. -/
theorem gaifullinForward_gaifullinInverse (G : GaifullinCollarData P) {z : Fin n → ℝ}
    (hz : z ∈ P.carrier) : gaifullinForward G (gaifullinInverse G z) = z := by
  rw [gaifullinForward_def, gaifullinInverse_def]
  exact gaifullinMap_leftInverse G (isRescalingProfile_inverse G) (isRescalingProfile_forward G)
    (fun s hs ↦ by
      rw [collarSquareMap_apply, collarSqrtMap_collarSqrtInv G.δstar_pos G.δstar_le_half,
        Real.sq_sqrt hs]) hz

end GaifullinGlobalMap

section SmoothnessAndDiffeomorph

variable {F : Type*} [Fintype F] {n : ℕ}

private lemma contDiffAt_peelCollar {P : GeomHPolytope F n} (G : GaifullinCollarData P) :
    ∀ (L : List F) {y₀ : Fin n → ℝ},
      y₀ ∈ P.carrier → L.Nodup → (∀ f ∈ L, P.slack y₀ f < G.δ₀) →
      ContDiffAt ℝ ∞ (peelCollar G.ψ L) y₀ := by
  intro L
  induction L with
  | nil =>
    intro y₀ _ _ _
    exact contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ peelCollar_nil _ _)
  | cons f rest ih =>
    intro y₀ hy₀ hnd hL
    have hnd' := List.nodup_cons.mp hnd
    have hf_lt : P.slack y₀ f < G.δ₀ := hL f List.mem_cons_self
    have hy₀Ω : y₀ ∈ G.Ω f := G.mem_Ω_of_slack_lt f y₀ hy₀ hf_lt
    have hψ_at : ContDiffAt ℝ ∞ (fun y ↦ (G.ψ f y).1) y₀ :=
      contDiffAt_fst.comp y₀ ((G.ψ_contDiffOn f).contDiffAt ((G.Ω_open f).mem_nhds hy₀Ω))
    have hy₁P : (G.ψ f y₀).1 ∈ P.carrier :=
      (GeomHPolytope.mem_facet_iff.mp (G.ψ_mapsTo f ⟨hy₀Ω, hy₀⟩).1).1
    have hrest : ∀ g ∈ rest, P.slack (G.ψ f y₀).1 g < G.δ₀ := fun g hg ↦ by
      have hne : g ≠ f := fun heq ↦ hnd'.1 (heq ▸ hg)
      rw [G.slack_ψ_fst_eq f g y₀ hy₀ hf_lt (hL g (List.mem_cons_of_mem _ hg)) hne]
      exact hL g (List.mem_cons_of_mem _ hg)
    have hih := ih hy₁P hnd'.2 hrest
    refine (hih.comp y₀ hψ_at).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact peelCollar_cons G.ψ f rest y

private lemma contDiffAt_multiCollarList [DecidableEq F] {P : GeomHPolytope F n}
    (G : GaifullinCollarData P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ : E} {b : E → Fin n → ℝ} {c : F → E → ℝ} :
    ∀ (L : List F),
      L.Nodup → ContDiffAt ℝ ∞ b r₀ → b r₀ ∈ P.faceSet L.toFinset →
      (∀ f ∈ L, ContDiffAt ℝ ∞ (c f) r₀) → (∀ f ∈ L, c f r₀ ∈ Ico 0 G.δ) →
      ContDiffAt ℝ ∞ (fun r ↦ multiCollarList G.φ (b r) (L.map fun f ↦ (f, c f r))) r₀ := by
  intro L
  induction L with
  | nil =>
    intro _ hb _ _ _
    simp_rw [List.map_nil, multiCollarList_nil]
    exact hb
  | cons f rest ih =>
    intro hnd hb hb_face hc hc_ico
    have hnd' := List.nodup_cons.mp hnd
    have hb_rest : b r₀ ∈ P.faceSet rest.toFinset := by
      rw [GeomHPolytope.mem_faceSet_iff] at hb_face ⊢
      exact ⟨hb_face.1, fun g hg ↦ hb_face.2 g (List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hg)))⟩
    have hrest_diff := ih hnd'.2 hb hb_rest
      (fun g hg ↦ hc g (List.mem_cons_of_mem _ hg))
      (fun g hg ↦ hc_ico g (List.mem_cons_of_mem _ hg))
    have hfin : ({f} : Finset F) ∪ rest.toFinset = (f :: rest).toFinset := by
      ext h; simp
    have hw_fac : multiCollarList G.φ (b r₀) (rest.map fun g ↦ (g, c g r₀)) ∈ P.facet f := by
      rw [← GeomHPolytope.faceSet_singleton]
      exact multiCollarList_mem_faceSet' G rest {f} (b r₀) (fun g ↦ c g r₀) hnd'.2
        (fun g hg hmem ↦ hnd'.1 ((Finset.mem_singleton.mp hmem) ▸ hg))
        (hfin.symm ▸ hb_face) (fun g hg ↦ hc_ico g (List.mem_cons_of_mem _ hg))
    have hcf_ico := hc_ico f List.mem_cons_self
    have hmem_prod : (multiCollarList G.φ (b r₀) (rest.map fun g ↦ (g, c g r₀)), c f r₀) ∈
        G.U f ×ˢ Ioo (-G.δ) G.δ :=
      ⟨G.facet_sub_U f hw_fac, by linarith [hcf_ico.1, G.hsys.delta_pos], hcf_ico.2⟩
    have hφ_at : ContDiffAt ℝ ∞ (Function.uncurry (G.φ f))
        (multiCollarList G.φ (b r₀) (rest.map fun g ↦ (g, c g r₀)), c f r₀) :=
      (G.φ_contDiffOn f).contDiffAt (((G.U_open f).prod isOpen_Ioo).mem_nhds hmem_prod)
    simp_rw [List.map_cons, multiCollarList_cons]
    exact hφ_at.comp r₀ (hrest_diff.prodMk (hc f List.mem_cons_self))

private lemma chartExtend_image_mem_nhdsWithin {M : Type*} [TopologicalSpace M]
    (φ : OpenPartialHomeomorph M (EuclideanQuadrant n)) {W : Set M} {x₀ : M}
    (hW_open : IsOpen W) (hx₀W : x₀ ∈ W) (hW_sub : W ⊆ φ.source) :
    φ.extend (𝓡c n) '' W ∈ 𝓝[Set.range (𝓡c n)] (φ.extend (𝓡c n) x₀) := by
  have himg_open : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source hW_open hW_sub
  rw [isOpen_induced_iff] at himg_open
  obtain ⟨U, hU_open, hU_eq⟩ := himg_open
  have hmemU : φ.extend (𝓡c n) x₀ ∈ U := by
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply]
    have hq : φ x₀ ∈ Subtype.val ⁻¹' U := by
      rw [hU_eq]
      exact Set.mem_image_of_mem φ hx₀W
    exact hq
  refine mem_nhdsWithin.mpr ⟨U, hU_open, hmemU, fun z hz ↦ ?_⟩
  rcases hz with ⟨hzU, q, rfl⟩
  have hq : q ∈ φ '' W := by
    rw [← hU_eq]
    exact hzU
  obtain ⟨x, hxW, rfl⟩ := hq
  exact Set.mem_image_of_mem (φ.extend (𝓡c n)) hxW

private lemma linearVertexChart_extend_symm_val (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (x : P.LinearPolytopeCorners) :
    (P.vertexSlackHomeomorph hP hv).symm
        (fun s ↦ ((P.linearVertexChart hP hv).extend (𝓡c n) x) s) = x.toCarrier.1 := by
  have h : (fun s ↦ ((P.linearVertexChart hP hv).extend (𝓡c n) x) s) =
      P.vertexSlackHomeomorph hP hv x.toCarrier.1 := by
    ext s
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.linearVertexChart_apply,
      GeomHPolytope.vertexSlackHomeomorph_apply]
  rw [h, Homeomorph.symm_apply_apply]

private lemma quadraticVertexChart_extend_symm_val (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (z : P.QuadraticPolytopeCorners) :
    (P.vertexSlackHomeomorph hP hv).symm
        (fun s ↦ (((P.quadraticVertexChart hP hv).extend (𝓡c n) z) s) ^ 2) = z.toCarrier.1 := by
  have h : (fun s ↦ (((P.quadraticVertexChart hP hv).extend (𝓡c n) z) s) ^ 2) =
      P.vertexSlackHomeomorph hP hv z.toCarrier.1 := by
    ext s
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.quadraticVertexChart_apply,
      GeomHPolytope.vertexSlackHomeomorph_apply,
      Real.sq_sqrt (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr z.toCarrier.2 _)]
  rw [h, Homeomorph.symm_apply_apply]

private lemma contMDiff_gaifullinForward (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (G : GaifullinCollarData P) :
    ContMDiff (𝓡c n) (𝓡c n) ∞ (fun x : P.LinearPolytopeCorners ↦
      (⟨⟨gaifullinForward G x.toCarrier.1,
        gaifullinForward_mem_carrier G x.toCarrier.2⟩⟩ : P.QuadraticPolytopeCorners)) := by
  classical
  let f_fwd : P.LinearPolytopeCorners → P.QuadraticPolytopeCorners :=
    fun x ↦ ⟨⟨gaifullinForward G x.toCarrier.1, gaifullinForward_mem_carrier G x.toCarrier.2⟩⟩
  intro x₀
  obtain ⟨v, hv, hx₀v⟩ := GeomHPolytope.exists_vertex_mem_vertexOpen hP.out x₀.toCarrier
  let φ := P.linearVertexChart hP.out hv
  let ψ := P.quadraticVertexChart hP.out hv
  have hx₀_src : x₀ ∈ φ.source := by
    dsimp only [φ]
    rw [GeomHPolytope.linearVertexChart_source]
    exact hx₀v
  let y₀ := x₀.toCarrier.1
  let σ₀ : Finset F := Finset.univ.filter fun f ↦ P.slack y₀ f < G.δ₀ / 2
  let L₀ : List F := σ₀.toList
  have hnd₀ : L₀.Nodup := Finset.nodup_toList σ₀
  have hL₀ : ∀ f ∈ L₀, P.slack y₀ f < G.δ₀ := fun f hf ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2
    linarith [G.δ₀_pos]
  let W : Set P.LinearPolytopeCorners :=
    φ.source ∩
      (⋂ f ∈ σ₀, {x : P.LinearPolytopeCorners | P.slack x.toCarrier.1 f < G.δ₀}) ∩
      (⋂ g ∈ σ₀ᶜ, {x : P.LinearPolytopeCorners | G.δstar / 2 < P.slack x.toCarrier.1 g})
  have hcont_val : Continuous fun x : P.LinearPolytopeCorners ↦ x.toCarrier.1 :=
    (continuous_subtype_val.comp P.linearPolytopeCornersHomeomorph.continuous).congr
      fun x ↦ by simp
  have hW_open : IsOpen W :=
    (φ.open_source.inter (isOpen_biInter_finset fun f _ ↦
      isOpen_lt ((P.continuous_slack_coord f).comp hcont_val) continuous_const)).inter
      (isOpen_biInter_finset fun g _ ↦
        isOpen_lt continuous_const ((P.continuous_slack_coord g).comp hcont_val))
  have hx₀W : x₀ ∈ W := by
    refine ⟨⟨hx₀_src, Set.mem_iInter₂.mpr fun f hf ↦ hL₀ f (Finset.mem_toList.mpr hf)⟩,
      Set.mem_iInter₂.mpr fun g hg ↦ ?_⟩
    change G.δstar / 2 < P.slack x₀.toCarrier.1 g
    have hge : G.δ₀ / 2 ≤ P.slack x₀.toCarrier.1 g := by
      by_contra hlt
      exact (Finset.mem_compl.mp hg) (Finset.mem_filter.mpr ⟨Finset.mem_univ g, not_le.mp hlt⟩)
    linarith [G.δstar_lt, G.δstar_pos]
  have hW_fwd : ∀ x ∈ W,
      gaifullinForward G x.toCarrier.1 =
        gaifullinMapWithList G (collarSquareMap G.δstar) L₀ x.toCarrier.1 := by
    intro x hx
    refine gaifullinForward_eq_mapWithList G x.toCarrier.2 hnd₀
      (fun f hf ↦ Set.mem_iInter₂.mp hx.1.2 f (Finset.mem_toList.mp hf))
      (fun g hg ↦ ?_)
    by_contra hnot
    have hg_compl : g ∈ σ₀ᶜ := Finset.mem_compl.mpr fun hm ↦ hnot (Finset.mem_toList.mpr hm)
    have hgt : G.δstar / 2 < P.slack x.toCarrier.1 g := Set.mem_iInter₂.mp hx.2 g hg_compl
    linarith
  let y_lin : EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun r ↦ (P.vertexSlackHomeomorph hP.out hv).symm (fun t ↦ r t)
  let F_loc : EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun r ↦ gaifullinMapWithList G (collarSquareMap G.δstar) L₀ (y_lin r)
  let g_fwd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun r ↦
    WithLp.toLp 2 fun s ↦
      if (P.vertexActiveEquiv hv s).1 ∈ σ₀ then
        collarSqrtMap G.δstar (r s)
      else
        Real.sqrt (P.slack (F_loc r) (P.vertexActiveEquiv hv s).1)
  let z₀ := φ.extend (𝓡c n) x₀
  have hy_lin_diff : ContDiff ℝ ∞ y_lin :=
    (GeomHPolytope.contDiff_vertexSlackHomeomorph_symm hP.out hv).comp
      (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  have hy_lin_z₀ : y_lin z₀ = x₀.toCarrier.1 := linearVertexChart_extend_symm_val P hP.out hv x₀
  have hFloc_diff : ContDiffAt ℝ ∞ F_loc z₀ := by
    have hpeel₀ : ContDiffAt ℝ ∞ (peelCollar G.ψ L₀) (y_lin z₀) := by
      rw [hy_lin_z₀]
      exact contDiffAt_peelCollar G L₀ x₀.toCarrier.2 hnd₀ hL₀
    have hpeel : ContDiffAt ℝ ∞ (fun r ↦ peelCollar G.ψ L₀ (y_lin r)) z₀ :=
      hpeel₀.comp z₀ hy_lin_diff.contDiffAt
    have hface : peelCollar G.ψ L₀ (y_lin z₀) ∈ P.faceSet L₀.toFinset := by
      rw [hy_lin_z₀]; exact peelCollar_mem_faceSet G x₀.toCarrier.2 hnd₀ hL₀
    refine contDiffAt_multiCollarList G L₀ hnd₀ hpeel hface
      (fun f _ ↦ ((contDiff_collarSquareMap G.δstar_pos).comp
        ((contDiff_slack_coord' P f).comp hy_lin_diff)).contDiffAt)
      (fun f hf ↦ ?_)
    rw [hy_lin_z₀]
    have hnn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr x₀.toCarrier.2 f
    exact ⟨(isRescalingProfile_forward G).nonneg _ hnn,
      ((isRescalingProfile_forward G).lt_δ₀ _ hnn (hL₀ f hf)).trans_le G.δ₀_lt_δ⟩
  have hgfwd_diff : ContDiffAt ℝ ∞ g_fwd z₀ := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp z₀
      (contDiffAt_pi.mpr fun s ↦ ?_)
    split_ifs with hs
    · exact ((contDiff_collarSqrtMap G.δstar_pos).comp
        ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) s).comp
          (EuclideanSpace.equiv (Fin n) ℝ).contDiff)).contDiffAt
    · have hpos : 0 < P.slack (F_loc z₀) (P.vertexActiveEquiv hv s).1 := by
        have h38 := (gaifullinMap_mem_carrier_and_slack G (isRescalingProfile_forward G)
          x₀.toCarrier.2).2.1 (P.vertexActiveEquiv hv s).1
          (fun hm ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_slackLtList_iff.mp hm⟩))
        have hFz₀ : F_loc z₀ =
            gaifullinMapWithList G (collarSquareMap G.δstar)
              (slackLtList P (G.δ₀ / 2) y₀) y₀ := by
          dsimp only [F_loc]; rw [hy_lin_z₀]
          refine gaifullinMapWithList_invariance G (isRescalingProfile_forward G) x₀.toCarrier.2
            hnd₀ hL₀
            (fun f hf ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ f, by linarith [G.δstar_lt, G.δstar_pos]⟩))
            (slackLtList_nodup P (G.δ₀ / 2) y₀)
            (fun f hf ↦ by linarith [mem_slackLtList_iff.mp hf, G.δ₀_pos])
            (fun f hf ↦ mem_slackLtList_iff.mpr (by linarith [G.δstar_lt, G.δstar_pos]))
        rw [hFz₀]
        linarith [G.δ₀_pos]
      exact (Real.contDiffAt_sqrt hpos.ne').comp z₀
        ((contDiff_slack_coord' P _).contDiffAt.comp z₀ hFloc_diff)
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas (𝓡c n) ∞ P.LinearPolytopeCorners :=
    IsManifold.subset_maximalAtlas (I := 𝓡c n) (n := ∞)
      (GeomHPolytope.linearVertexChart_mem_atlas P hv)
  have hψ_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡c n) ∞ P.QuadraticPolytopeCorners :=
    IsManifold.subset_maximalAtlas (I := 𝓡c n) (n := ∞)
      (GeomHPolytope.quadraticVertexChart_mem_atlas P hv)
  have hcont_at : ContinuousAt f_fwd x₀ := by
    have hφ_cont : ContinuousAt (φ.extend (𝓡c n)) x₀ :=
      (φ.contMDiffAt_extend hφ_atlas hx₀_src).continuousAt
    have hF_comp : ContinuousAt (F_loc ∘ φ.extend (𝓡c n)) x₀ :=
      ContinuousAt.comp hFloc_diff.continuousAt hφ_cont
    have hval_cont : ContinuousAt (fun x ↦ (f_fwd x).toCarrier.1) x₀ := by
      refine hF_comp.congr ?_
      filter_upwards [hW_open.mem_nhds hx₀W] with x hxW
      change F_loc (φ.extend (𝓡c n) x) = gaifullinForward G x.toCarrier.1
      have hy_x : y_lin (φ.extend (𝓡c n) x) = x.toCarrier.1 :=
        linearVertexChart_extend_symm_val P hP.out hv x
      dsimp only [F_loc]
      rw [hy_x, hW_fwd x hxW]
    have hsub_cont : ContinuousAt (fun x ↦ (f_fwd x).toCarrier) x₀ :=
      IsInducing.subtypeVal.continuousAt_iff.mpr hval_cont
    have hf_eq : f_fwd = fun x ↦ P.quadraticPolytopeCornersHomeomorph.symm (f_fwd x).toCarrier :=
      funext fun x ↦ GeomHPolytope.QuadraticPolytopeCorners.ext (by simp)
    rw [hf_eq]
    exact ContinuousAt.comp P.quadraticPolytopeCornersHomeomorph.symm.continuous.continuousAt
      hsub_cont
  have hfx₀_src : f_fwd x₀ ∈ ψ.source := by
    dsimp only [ψ]
    rw [GeomHPolytope.quadraticVertexChart_source]
    exact (gaifullinForward_mem_vertexOpen_iff G v x₀.toCarrier).mpr hx₀v
  change ContMDiffAt (𝓡c n) (𝓡c n) ∞ f_fwd x₀
  rw [contMDiffAt_iff_of_mem_maximalAtlas hφ_atlas hψ_atlas hx₀_src hfx₀_src]
  refine ⟨hcont_at, ?_⟩
  have hnhds : φ.extend (𝓡c n) '' W ∈ 𝓝[Set.range (𝓡c n)] z₀ :=
    chartExtend_image_mem_nhdsWithin φ hW_open hx₀W (inter_subset_left.trans inter_subset_left)
  have heq : ψ.extend (𝓡c n) ∘ f_fwd ∘ (φ.extend (𝓡c n)).symm =ᶠ[𝓝[Set.range (𝓡c n)] z₀] g_fwd := by
    filter_upwards [hnhds] with r hr
    obtain ⟨x, hxW, rfl⟩ := hr
    have hx_src : x ∈ φ.source := hxW.1.1
    simp only [Function.comp_apply, φ.extend_left_inv (I := 𝓡c n) hx_src]
    ext s
    dsimp only [ψ, g_fwd]
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.quadraticVertexChart_apply]
    change Real.sqrt (P.slack (gaifullinForward G x.toCarrier.1) (P.vertexActiveEquiv hv s).1) =
      if (P.vertexActiveEquiv hv s).1 ∈ σ₀ then
        collarSqrtMap G.δstar ((φ.extend (𝓡c n) x) s)
      else
        Real.sqrt (P.slack (F_loc (φ.extend (𝓡c n) x)) (P.vertexActiveEquiv hv s).1)
    split_ifs with hs
    · have hf_lt : P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1 < G.δ₀ :=
        Set.mem_iInter₂.mp hxW.1.2 _ hs
      rw [slack_gaifullinForward_of_lt G x.toCarrier.2 hf_lt,
        sqrt_collarSquareMap_of_nonneg G.δstar_pos
          (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr x.toCarrier.2 _)]
      dsimp only [φ]
      rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.linearVertexChart_apply]
    · have hy_x : y_lin (φ.extend (𝓡c n) x) = x.toCarrier.1 :=
        linearVertexChart_extend_symm_val P hP.out hv x
      dsimp only [F_loc]
      rw [hy_x, hW_fwd x hxW]
  refine hgfwd_diff.contDiffWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ?_)
  dsimp only [z₀]
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  exact Set.mem_range_self (φ x₀)

private lemma contMDiff_gaifullinInverse (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (G : GaifullinCollarData P) :
    ContMDiff (𝓡c n) (𝓡c n) ∞ (fun z : P.QuadraticPolytopeCorners ↦
      (⟨⟨gaifullinInverse G z.toCarrier.1,
        gaifullinInverse_mem_carrier G z.toCarrier.2⟩⟩ : P.LinearPolytopeCorners)) := by
  classical
  let f_inv : P.QuadraticPolytopeCorners → P.LinearPolytopeCorners :=
    fun z ↦ ⟨⟨gaifullinInverse G z.toCarrier.1, gaifullinInverse_mem_carrier G z.toCarrier.2⟩⟩
  intro z₀_pt
  obtain ⟨v, hv, hz₀v⟩ := GeomHPolytope.exists_vertex_mem_vertexOpen hP.out z₀_pt.toCarrier
  let φ := P.quadraticVertexChart hP.out hv
  let ψ := P.linearVertexChart hP.out hv
  have hz₀_src : z₀_pt ∈ φ.source := by
    dsimp only [φ]
    rw [GeomHPolytope.quadraticVertexChart_source]
    exact hz₀v
  let y₀ := z₀_pt.toCarrier.1
  let σ₀ : Finset F := Finset.univ.filter fun f ↦ P.slack y₀ f < G.δ₀ / 2
  let L₀ : List F := σ₀.toList
  have hnd₀ : L₀.Nodup := Finset.nodup_toList σ₀
  have hL₀ : ∀ f ∈ L₀, P.slack y₀ f < G.δ₀ := fun f hf ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2
    linarith [G.δ₀_pos]
  let W : Set P.QuadraticPolytopeCorners :=
    φ.source ∩
      (⋂ f ∈ σ₀, {z : P.QuadraticPolytopeCorners | P.slack z.toCarrier.1 f < G.δ₀}) ∩
      (⋂ g ∈ σ₀ᶜ, {z : P.QuadraticPolytopeCorners | G.δstar / 2 < P.slack z.toCarrier.1 g})
  have hcont_val : Continuous fun z : P.QuadraticPolytopeCorners ↦ z.toCarrier.1 :=
    (continuous_subtype_val.comp P.quadraticPolytopeCornersHomeomorph.continuous).congr
      fun z ↦ by simp
  have hW_open : IsOpen W :=
    (φ.open_source.inter (isOpen_biInter_finset fun f _ ↦
      isOpen_lt ((P.continuous_slack_coord f).comp hcont_val) continuous_const)).inter
      (isOpen_biInter_finset fun g _ ↦
        isOpen_lt continuous_const ((P.continuous_slack_coord g).comp hcont_val))
  have hz₀W : z₀_pt ∈ W := by
    refine ⟨⟨hz₀_src, Set.mem_iInter₂.mpr fun f hf ↦ hL₀ f (Finset.mem_toList.mpr hf)⟩,
      Set.mem_iInter₂.mpr fun g hg ↦ ?_⟩
    change G.δstar / 2 < P.slack z₀_pt.toCarrier.1 g
    have hge : G.δ₀ / 2 ≤ P.slack z₀_pt.toCarrier.1 g := by
      by_contra hlt
      exact (Finset.mem_compl.mp hg) (Finset.mem_filter.mpr ⟨Finset.mem_univ g, not_le.mp hlt⟩)
    linarith [G.δstar_lt, G.δstar_pos]
  have hW_inv : ∀ z ∈ W,
      gaifullinInverse G z.toCarrier.1 =
        gaifullinMapWithList G (fun s ↦ collarSqrtInv G.δstar (Real.sqrt s)) L₀ z.toCarrier.1 := by
    intro z hz
    refine gaifullinInverse_eq_mapWithList G z.toCarrier.2 hnd₀
      (fun f hf ↦ Set.mem_iInter₂.mp hz.1.2 f (Finset.mem_toList.mp hf))
      (fun g hg ↦ ?_)
    by_contra hnot
    have hg_compl : g ∈ σ₀ᶜ := Finset.mem_compl.mpr fun hm ↦ hnot (Finset.mem_toList.mpr hm)
    have hgt : G.δstar / 2 < P.slack z.toCarrier.1 g := Set.mem_iInter₂.mp hz.2 g hg_compl
    linarith
  let y_quad : EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun u ↦ (P.vertexSlackHomeomorph hP.out hv).symm (fun t ↦ (u t) ^ 2)
  let c_inv : F → EuclideanSpace ℝ (Fin n) → ℝ := fun f u ↦
    if hmem : f ∈ P.activeFacets v then
      collarSqrtInv G.δstar (u ((P.vertexActiveEquiv hv).symm ⟨f, hmem⟩))
    else
      collarSqrtInv G.δstar (Real.sqrt (P.slack (y_quad u) f))
  let G_loc : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun u ↦
    multiCollarList G.φ (peelCollar G.ψ L₀ (y_quad u)) (L₀.map fun f ↦ (f, c_inv f u))
  let g_inv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦
    WithLp.toLp 2 fun s ↦ P.slack (G_loc u) (P.vertexActiveEquiv hv s).1
  let u₀ := φ.extend (𝓡c n) z₀_pt
  have hy_quad_diff : ContDiff ℝ ∞ y_quad :=
    (GeomHPolytope.contDiff_vertexSlackHomeomorph_symm hP.out hv).comp
      (contDiff_pi.mpr fun t ↦
        ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) t).comp
          (EuclideanSpace.equiv (Fin n) ℝ).contDiff).pow 2)
  have hy_quad_u₀ : y_quad u₀ = z₀_pt.toCarrier.1 :=
    quadraticVertexChart_extend_symm_val P hP.out hv z₀_pt
  have hc_inv_eq : ∀ z : P.QuadraticPolytopeCorners, ∀ f : F,
      c_inv f (φ.extend (𝓡c n) z) =
        collarSqrtInv G.δstar (Real.sqrt (P.slack z.toCarrier.1 f)) := by
    intro z f
    dsimp only [c_inv]
    split_ifs with hmem
    · dsimp only [φ]
      rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.quadraticVertexChart_apply]
      simp
    · have hy_z : y_quad (φ.extend (𝓡c n) z) = z.toCarrier.1 :=
        quadraticVertexChart_extend_symm_val P hP.out hv z
      rw [hy_z]
  have hGloc_diff : ContDiffAt ℝ ∞ G_loc u₀ := by
    have hpeel₀ : ContDiffAt ℝ ∞ (peelCollar G.ψ L₀) (y_quad u₀) := by
      rw [hy_quad_u₀]
      exact contDiffAt_peelCollar G L₀ z₀_pt.toCarrier.2 hnd₀ hL₀
    have hpeel : ContDiffAt ℝ ∞ (fun u ↦ peelCollar G.ψ L₀ (y_quad u)) u₀ :=
      hpeel₀.comp u₀ hy_quad_diff.contDiffAt
    have hface : peelCollar G.ψ L₀ (y_quad u₀) ∈ P.faceSet L₀.toFinset := by
      rw [hy_quad_u₀]; exact peelCollar_mem_faceSet G z₀_pt.toCarrier.2 hnd₀ hL₀
    refine contDiffAt_multiCollarList G L₀ hnd₀ hpeel hface (fun f _ ↦ ?_) (fun f hf ↦ ?_)
    · dsimp only [c_inv]
      split_ifs with hmem
      · exact ((contDiff_collarSqrtInv G.δstar_pos G.δstar_le_half).comp
          ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) _).comp
            (EuclideanSpace.equiv (Fin n) ℝ).contDiff)).contDiffAt
      · have hpos : 0 < P.slack (y_quad u₀) f := by
          rw [hy_quad_u₀]
          exact GeomHPolytope.mem_vertexOpen_iff.mp hz₀v f hmem
        exact (contDiff_collarSqrtInv G.δstar_pos G.δstar_le_half).contDiffAt.comp u₀
          ((Real.contDiffAt_sqrt hpos.ne').comp u₀
            ((contDiff_slack_coord' P f).comp hy_quad_diff).contDiffAt)
    · rw [hc_inv_eq z₀_pt f]
      have hnn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr z₀_pt.toCarrier.2 f
      exact ⟨(isRescalingProfile_inverse G).nonneg _ hnn,
        ((isRescalingProfile_inverse G).lt_δ₀ _ hnn (hL₀ f hf)).trans_le G.δ₀_lt_δ⟩
  have hginv_diff : ContDiffAt ℝ ∞ g_inv u₀ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp u₀
      (contDiffAt_pi.mpr fun s ↦ (contDiff_slack_coord' P _).contDiffAt.comp u₀ hGloc_diff)
  have hGloc_eq : ∀ z ∈ W, G_loc (φ.extend (𝓡c n) z) = gaifullinInverse G z.toCarrier.1 := by
    intro z hzW
    have hy_z : y_quad (φ.extend (𝓡c n) z) = z.toCarrier.1 :=
      quadraticVertexChart_extend_symm_val P hP.out hv z
    rw [hW_inv z hzW, gaifullinMapWithList_apply]
    dsimp only [G_loc]
    rw [hy_z]
    congr 1
    exact List.map_congr_left fun f _ ↦ congr_arg (Prod.mk f) (hc_inv_eq z f)
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas (𝓡c n) ∞ P.QuadraticPolytopeCorners :=
    IsManifold.subset_maximalAtlas (I := 𝓡c n) (n := ∞)
      (GeomHPolytope.quadraticVertexChart_mem_atlas P hv)
  have hψ_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡c n) ∞ P.LinearPolytopeCorners :=
    IsManifold.subset_maximalAtlas (I := 𝓡c n) (n := ∞)
      (GeomHPolytope.linearVertexChart_mem_atlas P hv)
  have hcont_at : ContinuousAt f_inv z₀_pt := by
    have hφ_cont : ContinuousAt (φ.extend (𝓡c n)) z₀_pt :=
      (φ.contMDiffAt_extend hφ_atlas hz₀_src).continuousAt
    have hG_comp : ContinuousAt (G_loc ∘ φ.extend (𝓡c n)) z₀_pt :=
      ContinuousAt.comp hGloc_diff.continuousAt hφ_cont
    have hval_cont : ContinuousAt (fun z ↦ (f_inv z).toCarrier.1) z₀_pt := by
      refine hG_comp.congr ?_
      filter_upwards [hW_open.mem_nhds hz₀W] with z hzW
      exact hGloc_eq z hzW
    have hsub_cont : ContinuousAt (fun z ↦ (f_inv z).toCarrier) z₀_pt :=
      IsInducing.subtypeVal.continuousAt_iff.mpr hval_cont
    have hf_eq : f_inv = fun z ↦ P.linearPolytopeCornersHomeomorph.symm (f_inv z).toCarrier :=
      funext fun z ↦ GeomHPolytope.LinearPolytopeCorners.ext (by simp)
    rw [hf_eq]
    exact ContinuousAt.comp P.linearPolytopeCornersHomeomorph.symm.continuous.continuousAt
      hsub_cont
  have hfz₀_src : f_inv z₀_pt ∈ ψ.source := by
    dsimp only [ψ]
    rw [GeomHPolytope.linearVertexChart_source]
    exact (gaifullinInverse_mem_vertexOpen_iff G v z₀_pt.toCarrier).mpr hz₀v
  change ContMDiffAt (𝓡c n) (𝓡c n) ∞ f_inv z₀_pt
  rw [contMDiffAt_iff_of_mem_maximalAtlas hφ_atlas hψ_atlas hz₀_src hfz₀_src]
  refine ⟨hcont_at, ?_⟩
  have hnhds : φ.extend (𝓡c n) '' W ∈ 𝓝[Set.range (𝓡c n)] u₀ :=
    chartExtend_image_mem_nhdsWithin φ hW_open hz₀W (inter_subset_left.trans inter_subset_left)
  have heq : ψ.extend (𝓡c n) ∘ f_inv ∘ (φ.extend (𝓡c n)).symm =ᶠ[𝓝[Set.range (𝓡c n)] u₀] g_inv := by
    filter_upwards [hnhds] with u hu
    obtain ⟨z, hzW, rfl⟩ := hu
    have hz_src : z ∈ φ.source := hzW.1.1
    simp only [Function.comp_apply, φ.extend_left_inv (I := 𝓡c n) hz_src]
    ext s
    dsimp only [ψ, g_inv]
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.linearVertexChart_apply]
    change P.slack (gaifullinInverse G z.toCarrier.1) (P.vertexActiveEquiv hv s).1 =
      P.slack (G_loc (φ.extend (𝓡c n) z)) (P.vertexActiveEquiv hv s).1
    rw [hGloc_eq z hzW]
  refine hginv_diff.contDiffWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ?_)
  dsimp only [u₀]
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  exact Set.mem_range_self (φ z₀_pt)

/-- Explicit Gaifullin $C^\infty$ diffeomorphism between the linear and quadratic
manifold-with-corners structures on any compact simple $H$-polytope `P`. -/
def linearToQuadraticDiffeomorph (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    P.LinearPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ P.QuadraticPolytopeCorners :=
  let G := gaifullinCollarData hP.out
  { toFun := fun x ↦ ⟨⟨gaifullinForward G x.toCarrier.1,
      gaifullinForward_mem_carrier G x.toCarrier.2⟩⟩
    invFun := fun z ↦ ⟨⟨gaifullinInverse G z.toCarrier.1,
      gaifullinInverse_mem_carrier G z.toCarrier.2⟩⟩
    left_inv := fun x ↦ GeomHPolytope.LinearPolytopeCorners.ext (Subtype.ext
      (gaifullinInverse_gaifullinForward G x.toCarrier.2))
    right_inv := fun z ↦ GeomHPolytope.QuadraticPolytopeCorners.ext (Subtype.ext
      (gaifullinForward_gaifullinInverse G z.toCarrier.2))
    contMDiff_toFun := contMDiff_gaifullinForward P G
    contMDiff_invFun := contMDiff_gaifullinInverse P G }

@[simp]
lemma linearToQuadraticDiffeomorph_val (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (x : P.LinearPolytopeCorners) :
    (linearToQuadraticDiffeomorph P x).toCarrier.1 =
      gaifullinForward (gaifullinCollarData hP.out) x.toCarrier.1 := by
  rfl

/-- `linearToQuadraticDiffeomorph P` preserves active facets (hence every face stratum of `P`). -/
theorem linearToQuadraticDiffeomorph_activeFacets (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (x : P.LinearPolytopeCorners) :
    P.activeFacets (linearToQuadraticDiffeomorph P x).toCarrier.1 =
      P.activeFacets x.toCarrier.1 := by
  rw [linearToQuadraticDiffeomorph_val]
  exact activeFacets_gaifullinForward (gaifullinCollarData hP.out) x.toCarrier.2

/-- Every compact simple $H$-polytope `P` admits a stratum-preserving $C^\infty$ diffeomorphism
between its linear and quadratic manifold-with-corners structures. -/
theorem exists_linearToQuadraticDiffeomorph (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    ∃ Φ : P.LinearPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ P.QuadraticPolytopeCorners,
      ∀ x : P.LinearPolytopeCorners,
        P.activeFacets (Φ x).toCarrier.1 = P.activeFacets x.toCarrier.1 :=
  ⟨linearToQuadraticDiffeomorph P, linearToQuadraticDiffeomorph_activeFacets P⟩

end SmoothnessAndDiffeomorph

end Papers.arxiv_2503_00446
