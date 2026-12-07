module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.PontryaginDifference
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Optimization.Control.TubeMpc.Pontryagin

/-!
# Minkowski Sum, Pontryagin Difference, Polyhedra, and Positive Invariant Sets

Formalization of Section 2 (set operations, polyhedra, polytopes, H- and V-representations) and
Section 3.1–3.2 (standing system/constraint/tractability assumptions 1–5 and 8, H-representation
Pontryagin difference tightening Proposition 6, and positively / robust positively invariant sets
Definition 7) of Georg Schildbach, *Robust MPC for Large-scale Linear Systems*
(`arXiv:2510.01794v2`).

## Main declarations

- `Papers.arxiv_2510_01794.isConvexPolyhedron_iff_exists_matrixPolyhedron`,
  `Papers.arxiv_2510_01794.isPolytope_iff_isConvexPolyhedron_and_isBounded`,
  `Papers.arxiv_2510_01794.isConvexPolyhedron_of_isPolytope`,
  `Papers.arxiv_2510_01794.isPolytope_image_mulVec`,
  `Papers.arxiv_2510_01794.isConvexPolyhedron_image_mulVec_of_isPolytope`: exact H-representation
  and Minkowski–Weyl bridges between `Matrix.matrixPolyhedron G h`, `TauCeti.IsConvexPolyhedron`,
  and `Convex.IsPolytope` on `n → ℝ`, and linear image preservation (`K.mulVec '' 𝔻`).
- `Papers.arxiv_2510_01794.supportFuncRow`,
  `Papers.arxiv_2510_01794.pontryaginDiff_matrixPolyhedron_image_eq`,
  `Papers.arxiv_2510_01794.pontryaginDiff_matrixPolyhedron_eq`: row-wise support function
  tightening (Proposition 6) showing that $\mathbb{U} \ominus K\mathbb{D}$ and
  $\mathbb{X} \ominus \mathbb{D}$ retain the exact half-space matrix $G$ and shift the
  right-hand side by $s_i = \sup_{d \in \mathbb{D}} (G K d)_i$, using `Set.pontryaginDiff`.
- `Papers.arxiv_2510_01794.IsLinearPISet`, `Papers.arxiv_2510_01794.IsLinearRPISet`,
  `Papers.arxiv_2510_01794.IsFeedbackRPISet`: positive invariant (PI) and robust positive
  invariant (RPI) sets (Definition 7) for discrete-time linear systems
  $x_{k+1} = A x_k + B u_k + d_k$, with exact bridges to `Dynamics.IsPositiveInvariantSet` and
  `Dynamics.IsRobustPositiveInvariantSet`.

## Source correspondence

Compiled source `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):

- Section 2 (Minkowski sum $S \oplus T$ and Pontryagin difference $S \ominus T$):
  Pointwise set addition `S + T` (`open scoped Pointwise`) and canonical `Set.pontryaginDiff`
  (`Set.mem_pontryaginDiff_iff`, `Set.pontryaginDiff_add_right`, `Set.isClosed_pontryaginDiff`,
  `Set.isBounded_pontryaginDiff`, `Set.isCompact_pontryaginDiff`).
- Section 2, Assumption 1, Assumption 2,
  Assumption 3, Assumption 4, and
  Assumption 5: `Matrix.matrixPolyhedron`,
  `TauCeti.IsConvexPolyhedron`, `Convex.IsPolytope`,
  `isConvexPolyhedron_iff_exists_matrixPolyhedron`,
  `isPolytope_iff_isConvexPolyhedron_and_isBounded`, `isConvexPolyhedron_of_isPolytope`.
- Section 3.2, linear transformation image (`RMPCforLSLinear_vs.tex:290`):
  `isPolytope_image_mulVec`, `isConvexPolyhedron_image_mulVec_of_isPolytope`.
- Section 3.2, Proposition 6: `supportFuncRow`, `exists_mem_supportFuncRow_eq`,
  `mem_pontryaginDiff_matrixPolyhedron_image_iff`, `pontryaginDiff_matrixPolyhedron_image_eq`,
  `pontryaginDiff_matrixPolyhedron_eq`.
- Section 3.2, Definition 7 and Assumption 8:
  `IsLinearPISet`, `IsLinearRPISet`, `IsFeedbackRPISet`,
  `isLinearPISet_iff_isPositiveInvariantSet`, `isLinearRPISet_iff_isRobustPositiveInvariantSet`,
  `isFeedbackRPISet_iff_isRobustPositiveInvariantSet`.
-/

public section

namespace Papers.arxiv_2510_01794

open scoped Pointwise Matrix

/-! ### 1. Polyhedra, polytopes, and H- / V-representations -/

section PolyhedraAndPolytopes

/-- Equivalence between canonical convex polyhedra (`TauCeti.IsConvexPolyhedron P`) on `n → ℝ` and
finite-intersection H-representations `Matrix.matrixPolyhedron G h` (Assumptions 2 and 3,
`RMPCforLSLinear_vs.tex:268, 276`). -/
theorem isConvexPolyhedron_iff_exists_matrixPolyhedron {n : Type*} [Fintype n]
    (P : Set (n → ℝ)) :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (p : ℕ) (G : Matrix (Fin p) n ℝ) (h : Fin p → ℝ), P = Matrix.matrixPolyhedron G h := by
  classical
  constructor
  · rw [TauCeti.isConvexPolyhedron_iff]
    rintro ⟨p, g, rfl⟩
    let G : Matrix (Fin p) n ℝ := Matrix.of fun i j ↦ g i (Pi.single j 1) - g i 0
    let h : Fin p → ℝ := fun i ↦ -g i 0
    refine ⟨p, G, h, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    have hlin (y : n → ℝ) : (g i).linear y = g i y - g i 0 := by
      simpa using (g i).toAffineMap.linear_apply_vsub y 0
    have hx : x = ∑ j : n, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hmul : (G *ᵥ x) i = g i x - g i 0 := by
      calc
        (G *ᵥ x) i = ∑ j : n, G i j * x j := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ j : n, x j * (g i).linear (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [G, hlin, mul_comm]
        _ = (g i).linear (∑ j : n, x j • Pi.single j (1 : ℝ)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        _ = (g i).linear x := by rw [← hx]
        _ = g i x - g i 0 := hlin x
    rw [hmul]
    dsimp [h]
    exact ⟨fun hgi ↦ by linarith, fun hgi ↦ by linarith⟩
  · rintro ⟨p, G, h, rfl⟩
    let g : Fin p → ((n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
      { toFun := fun x ↦ (G *ᵥ x) i - h i
        linear := LinearMap.proj i ∘ₗ G.mulVecLin
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, Matrix.mulVec_add, Pi.add_apply, LinearMap.coe_comp,
            Function.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply]
          ring
        cont := by
          have hcont : Continuous (fun x : n → ℝ ↦ (G *ᵥ x) i) := by
            change Continuous fun x : n → ℝ ↦ ∑ j : n, G i j * x j
            fun_prop
          exact hcont.sub continuous_const }
    have heq : Matrix.matrixPolyhedron G h = {x : n → ℝ | ∀ i, g i x ≤ 0} := by
      ext x
      simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      change (G *ᵥ x) i ≤ h i ↔ (G *ᵥ x) i - h i ≤ 0
      exact sub_nonpos.symm
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Minkowski–Weyl characterization on `n → ℝ`: a subset `P` is a convex polytope
(`Convex.IsPolytope P`) if and only if it is a bounded convex polyhedron
(`TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P`), matching Section 2 and Assumption 2(b). -/
theorem isPolytope_iff_isConvexPolyhedron_and_isBounded {n : Type*} [Finite n]
    (P : Set (n → ℝ)) :
    Convex.IsPolytope P ↔ TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P := by
  have := Fintype.ofFinite n
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ ↦ ⟨?_, Bornology.isBounded_empty⟩, fun _ ↦ Convex.isPolytope_empty⟩
    rw [isConvexPolyhedron_iff_exists_matrixPolyhedron]
    refine ⟨1, 0, fun _ ↦ (-1 : ℝ), ?_⟩
    ext x
    simp only [Set.mem_empty_iff_false, Matrix.mem_matrixPolyhedron_iff, Pi.le_def,
      Matrix.zero_mulVec, Pi.zero_apply, false_iff, not_forall]
    exact ⟨0, by norm_num⟩
  · constructor
    · intro hpoly
      have hcpt : Convex.IsCompactPolyhedron P :=
        Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne, hpoly⟩
      exact ⟨hcpt.isConvexPolyhedron, hpoly.isBounded⟩
    · rintro ⟨hpolyh, hbdd⟩
      have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hpolyh.isClosed hbdd
      have hcpt : Convex.IsCompactPolyhedron P :=
        Convex.isCompactPolyhedron_iff.mpr ⟨hne, hcomp, hpolyh⟩
      exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcpt).2

/-- Every convex polytope in `n → ℝ` is a convex polyhedron. -/
theorem isConvexPolyhedron_of_isPolytope {n : Type*} [Finite n] {P : Set (n → ℝ)}
    (hP : Convex.IsPolytope P) :
    TauCeti.IsConvexPolyhedron P :=
  ((isPolytope_iff_isConvexPolyhedron_and_isBounded P).mp hP).1

/-- The linear image `K.mulVec '' 𝔻` of a convex polytope `𝔻` under a matrix `K` is a convex
polytope. -/
theorem isPolytope_image_mulVec {m n : Type*} [Fintype n]
    (K : Matrix m n ℝ) {𝔻 : Set (n → ℝ)} (h𝔻 : Convex.IsPolytope 𝔻) :
    Convex.IsPolytope (K.mulVec '' 𝔻) := by
  simpa [Matrix.coe_mulVecLin] using h𝔻.image_linearMap K.mulVecLin

/-- Linear image polyhedrality (`RMPCforLSLinear_vs.tex:290`, illustrating Assumption 5 at
`RMPCforLSLinear_vs.tex:286`): for any polytope disturbance set `𝔻 ⊆ ℝⁿ` and matrix
`K ∈ ℝ^{m × n}`, the linear image `K.mulVec '' 𝔻` is a convex polyhedron in `ℝᵐ`. -/
theorem isConvexPolyhedron_image_mulVec_of_isPolytope {m n : Type*} [Finite m] [Fintype n]
    (K : Matrix m n ℝ) {𝔻 : Set (n → ℝ)} (h𝔻 : Convex.IsPolytope 𝔻) :
    TauCeti.IsConvexPolyhedron (K.mulVec '' 𝔻) :=
  isConvexPolyhedron_of_isPolytope (isPolytope_image_mulVec K h𝔻)

end PolyhedraAndPolytopes

/-! ### 2. H-representation tightening under Pontryagin difference -/

section PontryaginTightening

/-- The row-wise support function $s_i = \sup_{d \in D} (G (K d))_i$ used to tighten the $i$-th
half-space inequality of `Matrix.matrixPolyhedron G h` under the linear image `K.mulVec '' D`. -/
@[expose]
noncomputable def supportFuncRow {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (K : Matrix m n ℝ) (D : Set (n → ℝ)) (i : p) : ℝ :=
  sSup ((fun d : n → ℝ ↦ (G *ᵥ (K *ᵥ d)) i) '' D)

/-- Definitional equality for `supportFuncRow`. -/
lemma supportFuncRow_def {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (K : Matrix m n ℝ) (D : Set (n → ℝ)) (i : p) :
    supportFuncRow G K D i = sSup ((fun d : n → ℝ ↦ (G *ᵥ (K *ᵥ d)) i) '' D) :=
  rfl

private lemma continuous_row_mulVec_mulVec {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (K : Matrix m n ℝ) (i : p) :
    Continuous (fun d : n → ℝ ↦ (G *ᵥ (K *ᵥ d)) i) := by
  have hform : (fun d : n → ℝ ↦ (G *ᵥ (K *ᵥ d)) i) =
      fun d ↦ ∑ j : m, G i j * ∑ k : n, K j k * d k := by
    ext d
    simp [Matrix.mulVec, dotProduct]
  rw [hform]
  fun_prop

/-- For any compact set `D` and `d ∈ D`, `(G *ᵥ (K *ᵥ d)) i ≤ supportFuncRow G K D i`. -/
lemma le_supportFuncRow {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (K : Matrix m n ℝ) {D : Set (n → ℝ)} (hD_cpt : IsCompact D)
    {d : n → ℝ} (hd : d ∈ D) (i : p) :
    (G *ᵥ (K *ᵥ d)) i ≤ supportFuncRow G K D i := by
  have hbdd : BddAbove ((fun d' : n → ℝ ↦ (G *ᵥ (K *ᵥ d')) i) '' D) :=
    (hD_cpt.image (continuous_row_mulVec_mulVec G K i)).bddAbove
  exact le_csSup hbdd ⟨d, hd, rfl⟩

/-- If `0 ∈ D`, then every tightening offset `supportFuncRow G K D i` is nonnegative. -/
lemma supportFuncRow_nonneg_of_zero_mem {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (K : Matrix m n ℝ) {D : Set (n → ℝ)} (hD_cpt : IsCompact D)
    (h0 : (0 : n → ℝ) ∈ D) (i : p) :
    0 ≤ supportFuncRow G K D i := by
  have h := le_supportFuncRow G K hD_cpt h0 i
  simpa using h

/-- On a nonempty compact set `D`, the row-wise support function `supportFuncRow G K D i` is
attained at some point `d ∈ D`. -/
theorem exists_mem_supportFuncRow_eq {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (K : Matrix m n ℝ) {D : Set (n → ℝ)}
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (i : p) :
    ∃ d ∈ D, (G *ᵥ (K *ᵥ d)) i = supportFuncRow G K D i := by
  have hf := continuous_row_mulVec_mulVec G K i
  have hmem : supportFuncRow G K D i ∈ (fun d : n → ℝ ↦ (G *ᵥ (K *ᵥ d)) i) '' D :=
    (hD_cpt.image hf).sSup_mem (hD_ne.image _)
  rcases hmem with ⟨d, hd, hdeq⟩
  exact ⟨d, hd, hdeq⟩

/-- **H-representation Pontryagin tightening (membership form, Proposition 6 at
`RMPCforLSLinear_vs.tex:295`)**: for nonempty compact `D`,
`u ∈ Set.pontryaginDiff (Matrix.matrixPolyhedron G h) (K.mulVec '' D)` if and only if
`G *ᵥ u ≤ h - supportFuncRow G K D`. -/
theorem mem_pontryaginDiff_matrixPolyhedron_image_iff {p m n : Type*} [Fintype m] [Fintype n]
    {G : Matrix p m ℝ} {h : p → ℝ} {K : Matrix m n ℝ} {D : Set (n → ℝ)}
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) {u : m → ℝ} :
    u ∈ Set.pontryaginDiff (Matrix.matrixPolyhedron G h) (K.mulVec '' D) ↔
      G *ᵥ u ≤ h - supportFuncRow G K D := by
  simp only [Set.mem_pontryaginDiff_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec_add, Pi.le_def,
    Pi.add_apply, Pi.sub_apply]
  constructor
  · intro hu i
    obtain ⟨d, hd, hdeq⟩ := exists_mem_supportFuncRow_eq G K hD_ne hD_cpt i
    have hdi := hu d hd i
    rw [hdeq] at hdi
    linarith
  · intro hu d hd i
    have hsi := hu i
    have hdi := le_supportFuncRow G K hD_cpt hd i
    linarith

/-- **H-representation Pontryagin tightening (set equality, Proposition 6 at
`RMPCforLSLinear_vs.tex:295`)**: for nonempty compact `D`,
`Set.pontryaginDiff (Matrix.matrixPolyhedron G h) (K.mulVec '' D)` is the H-representation
polyhedron with the exact same facet matrix `G` and tightened right-hand side
`h - supportFuncRow G K D`. -/
theorem pontryaginDiff_matrixPolyhedron_image_eq {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (h : p → ℝ) (K : Matrix m n ℝ) {D : Set (n → ℝ)}
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) :
    Set.pontryaginDiff (Matrix.matrixPolyhedron G h) (K.mulVec '' D) =
      Matrix.matrixPolyhedron G (h - supportFuncRow G K D) := by
  ext u
  exact mem_pontryaginDiff_matrixPolyhedron_image_iff hD_ne hD_cpt

/-- **Direct H-representation Pontryagin tightening (`K = 1`)**: for nonempty compact `D`,
`Set.pontryaginDiff (Matrix.matrixPolyhedron G h) D` equals
`Matrix.matrixPolyhedron G (h - supportFuncRow G 1 D)`, preserving the facet matrix `G` and
shifting the right-hand side by `supportFuncRow G 1 D`. -/
theorem pontryaginDiff_matrixPolyhedron_eq {p n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix p n ℝ) (h : p → ℝ) {D : Set (n → ℝ)}
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) :
    Set.pontryaginDiff (Matrix.matrixPolyhedron G h) D =
      Matrix.matrixPolyhedron G (h - supportFuncRow G 1 D) := by
  have himg : ((1 : Matrix n n ℝ).mulVec '' D) = D := by
    ext d
    simp
  conv_lhs => rw [← himg]
  exact pontryaginDiff_matrixPolyhedron_image_eq G h 1 hD_ne hD_cpt

/-- Tightening an H-representation polyhedron by a nonempty polytope `D` (`Convex.IsPolytope D`)
yields an H-representation polyhedron with the same facet matrix `G` (Proposition 6 combined with
Assumption 2(b), `RMPCforLSLinear_vs.tex:268, 295`). -/
theorem pontryaginDiff_matrixPolyhedron_image_of_isPolytope {p m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix p m ℝ) (h : p → ℝ) (K : Matrix m n ℝ) {D : Set (n → ℝ)}
    (hD_ne : D.Nonempty) (hD_poly : Convex.IsPolytope D) :
    Set.pontryaginDiff (Matrix.matrixPolyhedron G h) (K.mulVec '' D) =
      Matrix.matrixPolyhedron G (h - supportFuncRow G K D) :=
  pontryaginDiff_matrixPolyhedron_image_eq G h K hD_ne hD_poly.isCompact

end PontryaginTightening

/-! ### 3. Positively invariant (PI) and robust positively invariant (RPI) sets -/

section InvariantSets

/-- A set `𝒞𝒳 ⊆ 𝕏` is a *positively invariant (PI) set* (Definition 7(a),
`RMPCforLSLinear_vs.tex:325`) of the linear system $x_{k+1} = A x_k + B u_k$ under linear state
feedback $u_k = K x_k$ and constraints `(𝕏, 𝕌)` if `K *ᵥ x ∈ 𝕌` and `(A + B * K) *ᵥ x ∈ 𝒞𝒳` for
every `x ∈ 𝒞𝒳`. -/
@[expose]
def IsLinearPISet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝒞𝒳 : Set (n → ℝ)) : Prop :=
  𝒞𝒳 ⊆ 𝕏 ∧ ∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌 ∧ (A + B * K) *ᵥ x ∈ 𝒞𝒳

/-- Definitional equality for `IsLinearPISet`. -/
lemma isLinearPISet_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝒞𝒳 : Set (n → ℝ)) :
    IsLinearPISet A B K 𝕏 𝕌 𝒞𝒳 =
      (𝒞𝒳 ⊆ 𝕏 ∧ ∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌 ∧ (A + B * K) *ᵥ x ∈ 𝒞𝒳) :=
  rfl

/-- A set `𝒞𝒳 ⊆ 𝕏` is a *robust positively invariant (RPI) set* (Definition 7(b),
`RMPCforLSLinear_vs.tex:325`) of the linear system $x_{k+1} = A x_k + B u_k + d_k$ under linear
state feedback $u_k = K x_k$, disturbance set `𝔻`, and constraints `(𝕏, 𝕌)` if `K *ᵥ x ∈ 𝕌` and
`(A + B * K) *ᵥ x + d ∈ 𝒞𝒳` for every `x ∈ 𝒞𝒳` and `d ∈ 𝔻`. -/
@[expose]
def IsLinearRPISet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) : Prop :=
  𝒞𝒳 ⊆ 𝕏 ∧ ∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌 ∧ ∀ d ∈ 𝔻, (A + B * K) *ᵥ x + d ∈ 𝒞𝒳

/-- Definitional equality for `IsLinearRPISet`. -/
lemma isLinearRPISet_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) :
    IsLinearRPISet A B K 𝕏 𝕌 𝔻 𝒞𝒳 =
      (𝒞𝒳 ⊆ 𝕏 ∧ ∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌 ∧ ∀ d ∈ 𝔻, (A + B * K) *ᵥ x + d ∈ 𝒞𝒳) :=
  rfl

/-- A set `𝒞𝒳 ⊆ 𝕏` is a *feedback robust positively invariant (RPI) set* (generalizing
Definition 7(b) at `RMPCforLSLinear_vs.tex:325` to general state feedback, cf. Assumption 8 at
`RMPCforLSLinear_vs.tex:331`) of the linear system $x_{k+1} = A x_k + B u_k + d_k$ under a
state-feedback law `κ : (n → ℝ) → (m → ℝ)`, disturbance set `𝔻`, and constraints `(𝕏, 𝕌)` if
`κ x ∈ 𝕌` and `A *ᵥ x + B *ᵥ κ x + d ∈ 𝒞𝒳` for every `x ∈ 𝒞𝒳` and `d ∈ 𝔻`. -/
@[expose]
def IsFeedbackRPISet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) : Prop :=
  𝒞𝒳 ⊆ 𝕏 ∧ ∀ x ∈ 𝒞𝒳, κ x ∈ 𝕌 ∧ ∀ d ∈ 𝔻, A *ᵥ x + B *ᵥ κ x + d ∈ 𝒞𝒳

/-- Definitional equality for `IsFeedbackRPISet`. -/
lemma isFeedbackRPISet_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) :
    IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 𝒞𝒳 =
      (𝒞𝒳 ⊆ 𝕏 ∧ ∀ x ∈ 𝒞𝒳, κ x ∈ 𝕌 ∧ ∀ d ∈ 𝔻, A *ᵥ x + B *ᵥ κ x + d ∈ 𝒞𝒳) :=
  rfl

/-- Exact bridge from `IsLinearPISet` to `Dynamics.IsPositiveInvariantSet` for the closed-loop
linear operator `x ↦ (A + B * K) *ᵥ x`. -/
theorem isLinearPISet_iff_isPositiveInvariantSet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝒞𝒳 : Set (n → ℝ)) :
    IsLinearPISet A B K 𝕏 𝕌 𝒞𝒳 ↔
      (∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌) ∧
        Dynamics.IsPositiveInvariantSet (fun x ↦ (A + B * K) *ᵥ x) 𝕏 𝒞𝒳 := by
  simp only [IsLinearPISet, Dynamics.isPositiveInvariantSet_iff]
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨fun x hx ↦ (h x hx).1, hX, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hU, hX, hstep⟩ ↦ ⟨hX, fun x hx ↦ ⟨hU x hx, hstep x hx⟩⟩⟩

/-- Exact bridge from `IsLinearRPISet` to `Dynamics.IsRobustPositiveInvariantSet` for the
closed-loop linear dynamics `(x, d) ↦ (A + B * K) *ᵥ x + d`. -/
theorem isLinearRPISet_iff_isRobustPositiveInvariantSet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) :
    IsLinearRPISet A B K 𝕏 𝕌 𝔻 𝒞𝒳 ↔
      (∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌) ∧
        Dynamics.IsRobustPositiveInvariantSet (fun x d ↦ (A + B * K) *ᵥ x + d) 𝕏 𝔻 𝒞𝒳 := by
  simp only [IsLinearRPISet, Dynamics.isRobustPositiveInvariantSet_iff]
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨fun x hx ↦ (h x hx).1, hX, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hU, hX, hstep⟩ ↦ ⟨hX, fun x hx ↦ ⟨hU x hx, hstep x hx⟩⟩⟩

/-- Exact bridge from `IsFeedbackRPISet` to `Dynamics.IsRobustPositiveInvariantSet` for the
closed-loop dynamics `(x, d) ↦ A *ᵥ x + B *ᵥ κ x + d`. -/
theorem isFeedbackRPISet_iff_isRobustPositiveInvariantSet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) :
    IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 𝒞𝒳 ↔
      (∀ x ∈ 𝒞𝒳, κ x ∈ 𝕌) ∧
        Dynamics.IsRobustPositiveInvariantSet (fun x d ↦ A *ᵥ x + B *ᵥ κ x + d) 𝕏 𝔻 𝒞𝒳 := by
  simp only [IsFeedbackRPISet, Dynamics.isRobustPositiveInvariantSet_iff]
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨fun x hx ↦ (h x hx).1, hX, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hU, hX, hstep⟩ ↦ ⟨hX, fun x hx ↦ ⟨hU x hx, hstep x hx⟩⟩⟩

/-- `IsLinearRPISet` is the linear state-feedback specialization `κ x = K *ᵥ x` of
`IsFeedbackRPISet`. -/
theorem isLinearRPISet_iff_isFeedbackRPISet {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) :
    IsLinearRPISet A B K 𝕏 𝕌 𝔻 𝒞𝒳 ↔
      IsFeedbackRPISet A B (fun x ↦ K *ᵥ x) 𝕏 𝕌 𝔻 𝒞𝒳 := by
  simp only [IsLinearRPISet, IsFeedbackRPISet, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Under zero disturbance `𝔻 = {0}`, `IsLinearRPISet` reduces to `IsLinearPISet`. -/
theorem isLinearRPISet_singleton_zero_iff {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝒞𝒳 : Set (n → ℝ)) :
    IsLinearRPISet A B K 𝕏 𝕌 ({0} : Set (n → ℝ)) 𝒞𝒳 ↔
      IsLinearPISet A B K 𝕏 𝕌 𝒞𝒳 := by
  simp [IsLinearRPISet, IsLinearPISet]

/-- Pontryagin-difference characterization of linear RPI sets: `𝒞𝒳` is an RPI set under
disturbance set `𝔻` if and only if `𝒞𝒳 ⊆ 𝕏`, `K *ᵥ x ∈ 𝕌` for all `x ∈ 𝒞𝒳`, and the nominal
closed-loop image `(A + B * K) *ᵥ x` lies in `Set.pontryaginDiff 𝒞𝒳 𝔻` for all `x ∈ 𝒞𝒳`. -/
theorem isLinearRPISet_iff_image_subset_pontryaginDiff {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 𝒞𝒳 : Set (n → ℝ)) :
    IsLinearRPISet A B K 𝕏 𝕌 𝔻 𝒞𝒳 ↔
      𝒞𝒳 ⊆ 𝕏 ∧ (∀ x ∈ 𝒞𝒳, K *ᵥ x ∈ 𝕌) ∧
        ∀ x ∈ 𝒞𝒳, (A + B * K) *ᵥ x ∈ Set.pontryaginDiff 𝒞𝒳 𝔻 := by
  simp only [IsLinearRPISet, Set.mem_pontryaginDiff_iff]
  exact ⟨fun ⟨hX, h⟩ ↦ ⟨hX, fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hX, hU, hP⟩ ↦ ⟨hX, fun x hx ↦ ⟨hU x hx, hP x hx⟩⟩⟩

end InvariantSets

/-! ### 4. Non-degenerate `Fin 2 → ℝ` polytope and RPI set witness -/

section ConcreteWitness

private def boxMatrix2 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | _, _ => 0

private def boxRhs2 (r : ℝ) : Fin 4 → ℝ := fun _ ↦ r

private lemma mem_matrixPolyhedron_box_iff {r : ℝ} {x : Fin 2 → ℝ} :
    x ∈ Matrix.matrixPolyhedron boxMatrix2 (boxRhs2 r) ↔ |x 0| ≤ r ∧ |x 1| ≤ r := by
  simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, boxMatrix2, boxRhs2, Matrix.of_apply, abs_le]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ i
    fin_cases i <;> simp <;> linarith

private lemma isPolytope_box (r : ℝ) :
    Convex.IsPolytope (Matrix.matrixPolyhedron boxMatrix2 (boxRhs2 r)) := by
  rw [isPolytope_iff_isConvexPolyhedron_and_isBounded]
  refine ⟨(isConvexPolyhedron_iff_exists_matrixPolyhedron _).mpr ⟨4, boxMatrix2, boxRhs2 r, rfl⟩,
    ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
  refine ⟨max r 0, fun x hx ↦ ?_⟩
  obtain ⟨h0, h1⟩ := mem_matrixPolyhedron_box_iff.mp hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (le_max_right r 0)]
  intro i
  fin_cases i
  · simpa [Real.dist_eq] using le_trans h0 (le_max_left r 0)
  · simpa [Real.dist_eq] using le_trans h1 (le_max_left r 0)

/-- Non-vacuity witness on `Fin 2 → ℝ`: concrete 2D box polytopes `𝕏`, `𝕌`, `𝔻`, `𝒞𝒳` with
`0 ∈ 𝔻`, non-trivial Pontryagin difference tightening, and a linear feedback gain `K` realizing
`IsLinearRPISet` (and hence `Dynamics.IsRobustPositiveInvariantSet`). -/
theorem exists_isLinearRPISet_polytope_witness :
    ∃ (A B K : Matrix (Fin 2) (Fin 2) ℝ) (𝕏 𝕌 𝔻 𝒞𝒳 : Set (Fin 2 → ℝ)),
      Convex.IsPolytope 𝕏 ∧ Convex.IsPolytope 𝕌 ∧ Convex.IsPolytope 𝔻 ∧ Convex.IsPolytope 𝒞𝒳 ∧
        (0 : Fin 2 → ℝ) ∈ 𝔻 ∧ 𝒞𝒳.Nonempty ∧ IsLinearRPISet A B K 𝕏 𝕌 𝔻 𝒞𝒳 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := (-(1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let 𝕏 := Matrix.matrixPolyhedron boxMatrix2 (boxRhs2 2)
  let 𝕌 := Matrix.matrixPolyhedron boxMatrix2 (boxRhs2 1)
  let 𝔻 := Matrix.matrixPolyhedron boxMatrix2 (boxRhs2 (1 / 4))
  let 𝒞𝒳 := Matrix.matrixPolyhedron boxMatrix2 (boxRhs2 1)
  refine ⟨A, B, K, 𝕏, 𝕌, 𝔻, 𝒞𝒳,
    isPolytope_box 2, isPolytope_box 1, isPolytope_box (1 / 4), isPolytope_box 1,
    ?_, ⟨0, ?_⟩, ?_, ?_⟩
  · rw [mem_matrixPolyhedron_box_iff]
    norm_num
  · rw [mem_matrixPolyhedron_box_iff]
    norm_num
  · intro x hx
    obtain ⟨h0, h1⟩ := mem_matrixPolyhedron_box_iff.mp hx
    rw [mem_matrixPolyhedron_box_iff]
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    obtain ⟨hx0, hx1⟩ := mem_matrixPolyhedron_box_iff.mp hx
    refine ⟨?_, fun d hd ↦ ?_⟩
    · rw [mem_matrixPolyhedron_box_iff]
      have hk : K *ᵥ x = (-(1 / 4 : ℝ)) • x := by
        simp [K, Matrix.neg_mulVec, Matrix.smul_mulVec]
      rw [hk, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
      norm_num at *
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hd0, hd1⟩ := mem_matrixPolyhedron_box_iff.mp hd
      rw [mem_matrixPolyhedron_box_iff]
      have hcl : (A + B * K) *ᵥ x = (1 / 4 : ℝ) • x := by
        have hABK : A + B * K = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [A, B, K] <;> norm_num
        rw [hABK, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [Pi.add_apply, Pi.add_apply, hcl, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hstep0 : |(1 / 4 : ℝ) * x 0 + d 0| ≤ 1 := by
        calc
          |(1 / 4 : ℝ) * x 0 + d 0| ≤ |(1 / 4 : ℝ) * x 0| + |d 0| := abs_add_le _ _
          _ = (1 / 4 : ℝ) * |x 0| + |d 0| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) := by linarith
          _ ≤ 1 := by norm_num
      have hstep1 : |(1 / 4 : ℝ) * x 1 + d 1| ≤ 1 := by
        calc
          |(1 / 4 : ℝ) * x 1 + d 1| ≤ |(1 / 4 : ℝ) * x 1| + |d 1| := abs_add_le _ _
          _ = (1 / 4 : ℝ) * |x 1| + |d 1| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) := by linarith
          _ ≤ 1 := by norm_num
      exact ⟨hstep0, hstep1⟩

end ConcreteWitness

end Papers.arxiv_2510_01794
