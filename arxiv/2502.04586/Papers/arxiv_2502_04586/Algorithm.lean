module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Garner, Amir Mirzendehdel, "Automatic
   Ply Partitioning for Laminar Composite Process Planning", arXiv:2502.04586 (v1),
   https://arxiv.org/abs/2502.04586v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04586.Optimization

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Topology.Order.Compact

/-!
# Open/Closed Stay-Out Attainment, Executable Algorithm 1, and Seam-Tree Beam Search

This module completes the optimization and search formalization of Garner and Mirzendehdel
(`arXiv:2502.04586v1`), proved under standard Lean axioms:

* **Open-interior vs. closed-hull stay-out attainment (`method.tex:96–101, 175`, Eqs. (8), (13))**:
  proves that for stay-out zones represented by their open polygonal interiors
  `interior ((stayOutPoly r).hull ℝ)`, `IsFeasibleSeamDesign` coincides identically with
  `IsPolyhedralStayOutFeasible`, yielding direct compactness and global LP attainment
  (`exists_branch_isLeast_endpointCoverageObjective_interior`); conversely, proves on an explicit
  one-ply witness that over closed stay-out hulls `(stayOutPoly r).hull ℝ` (open offset complement
  `∉ Set.Icc`), the LP infimum `-1/2` is not attained
  (`not_exists_isLeast_endpointCoverageObjective_closed_stayOut`), demonstrating the mathematical
  necessity of the closed stay-out relaxation.
* **Executable Algorithm 1 (`method.tex:203–222`, Alg. 1; `results.tex:40`)**: defines the explicit
  seam-design state machine (`SeamDesignState`, `alg1CandidateSolutions`, `alg1TryPlaceSeamOnPly`,
  `alg1PlyLoop`, `alg1PlySeq`, `alg1Run`) enumerating linear branch subdomains `SeamBranchChoice`
  (preserving coverage of already-completed plies while re-optimizing all existing seams) sorted by
  decreasing last-seam reach, solving each branch LP via
  `exists_isLeast_endpointCoverageObjective_on_covered_branch`, and proving unconditional
  well-founded termination within `⌊max 0 polyMaxOffset / wMin⌋₊ + 1` iterations per ply,
  feasibility preservation, full polygonal coverage upon success, and a concrete one-ply witness.
* **Seam-design tree beam search (`method.tex:183–185`; `results.tex:40–42`)**: instantiates
  `exhaustiveFrontier` and `beamFrontier` over `SeamSearchNode` (seam-count vectors paired with
  linear branch choices and LP optimal costs), proves exact frontier coincidence including beam
  width `10000`, and proves on a concrete finite tree that greedy search (`B = 1`) can miss the
  global optimum found by exhaustive search.

## Main declarations

* `isFeasibleSeamDesign_interior_iff_isPolyhedralStayOutFeasible`,
  `isCompact_feasibleSet_interior`,
  `exists_branch_isLeast_endpointCoverageObjective_interior`,
  `not_exists_isLeast_endpointCoverageObjective_closed_stayOut`,
  `sInf_endpointCoverageObjective_closed_stayOut_ge`.
* `coveredBranchSubdomain`, `exists_isLeast_endpointCoverageObjective_on_covered_branch`,
  `SeamDesignState`, `Alg1Result`, `branchLPOptimum`, `alg1CandidateSolutions`,
  `alg1TryPlaceSeamOnPly`, `alg1PlyLoop`, `alg1PlySeq`, `alg1Run`,
  `alg1Run_feasible`, `alg1Run_feasible_interior`, `alg1Run_numSeams_le`,
  `alg1Run_covers_plyPoly`, `alg1Run_onePly_succeeds_example`.
* `SeamSearchNode`, `seamRootNode`, `seamChildren`, `seamNodeCost`, `seamSearch_node_feasible`,
  `seamBeamFrontier_eq_exhaustiveFrontier`,
  `seamBeamFrontier_tenThousand_eq_exhaustiveFrontier`,
  `greedy_beam_one_suboptimal_example`.
-/

public section

namespace Papers.arxiv_2502_04586

open Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Section 1: Open-Interior vs. Closed-Hull Stay-Out Equivalence and Non-Attainment -/

/-- When every transverse normal `n j` is nonzero and every stay-out polygon `stayOutPoly r` has
nonempty planar interior, `IsFeasibleSeamDesign` against the open interiors
`interior ((stayOutPoly r).hull ℝ)` coincides identically with `IsPolyhedralStayOutFeasible`. -/
theorem isFeasibleSeamDesign_interior_iff_isPolyhedralStayOutFeasible {m sCount : ℕ}
    {vCount numSeams : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    (hn : ∀ j : Fin m, n j ≠ 0)
    (hne : ∀ r : Fin sCount, (interior ((stayOutPoly r).hull ℝ)).Nonempty)
    {ws wl wMin xFlimMin xSmallMin : ℝ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} :
    IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
        ws wl wMin xFlimMin xSmallMin x ↔
      IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin x := by
  simp only [isFeasibleSeamDesign_iff, isPolyhedralStayOutFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  refine forall₃_congr fun j i r ↦ ?_
  rw [stayOutProj_interior_hull_eq_Ioo (hn j) (stayOutPoly r) (hne r)]

/-- Compactness of the `IsFeasibleSeamDesign` feasible set when stay-out zones are the open
interiors `interior ((stayOutPoly r).hull ℝ)`. -/
theorem isCompact_feasibleSet_interior {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (hn : ∀ j : Fin m, n j ≠ 0)
    (hne : ∀ r : Fin sCount, (interior ((stayOutPoly r).hull ℝ)).Nonempty)
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    IsCompact {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
      IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
        ws wl wMin xFlimMin xSmallMin x} := by
  have heq : {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
      IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
        ws wl wMin xFlimMin xSmallMin x} =
      polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin := by
    ext x
    rw [mem_ofPred_eq, mem_polyhedralFeasibleSet_iff]
    exact @isFeasibleSeamDesign_interior_iff_isPolyhedralStayOutFeasible m sCount vCount numSeams
      soVerts _ O n plyPoly stayOutPoly hn hne ws wl wMin xFlimMin xSmallMin x
  rw [heq]
  exact isCompact_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
    xFlimMin xSmallMin

/-- Global LP attainment directly over `IsFeasibleSeamDesign` when stay-out zones are the open
interiors `interior ((stayOutPoly r).hull ℝ)`. -/
theorem exists_branch_isLeast_endpointCoverageObjective_interior {m sCount : ℕ}
    {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (hn : ∀ j : Fin m, n j ≠ 0)
    (hne_int : ∀ r : Fin sCount, (interior ((stayOutPoly r).hull ℝ)).Nonempty)
    (ws wl wMin xFlimMin xSmallMin : ℝ)
    (hne : {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
      IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
        ws wl wMin xFlimMin xSmallMin x}.Nonempty) :
    ∃ σStar : SeamBranchChoice m sCount vCount numSeams,
      ∃ xStar ∈ branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin σStar,
        IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
          ws wl wMin xFlimMin xSmallMin xStar ∧
        IsLeast (endpointCoverageObjective '' {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
          IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
            ws wl wMin xFlimMin xSmallMin x})
          (endpointCoverageObjective xStar) := by
  have heq : {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
      IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
        ws wl wMin xFlimMin xSmallMin x} =
      polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin := by
    ext x
    rw [mem_ofPred_eq, mem_polyhedralFeasibleSet_iff]
    exact @isFeasibleSeamDesign_interior_iff_isPolyhedralStayOutFeasible m sCount vCount numSeams
      soVerts _ O n plyPoly stayOutPoly hn hne_int ws wl wMin xFlimMin xSmallMin x
  have hne_poly : (polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin).Nonempty := by rwa [← heq]
  obtain ⟨σStar, xStar, hx_branch, hx_least, _⟩ :=
    exists_branch_isLeast_endpointCoverageObjective numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin hne_poly
  have hx_feas : IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
      ws wl wMin xFlimMin xSmallMin xStar :=
    (@isFeasibleSeamDesign_interior_iff_isPolyhedralStayOutFeasible m sCount vCount numSeams
      soVerts _ O n plyPoly stayOutPoly hn hne_int ws wl wMin xFlimMin xSmallMin xStar).mpr
      (mem_polyhedralFeasibleSet_iff.mp
        (branchSubdomain_subset_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin σStar hx_branch))
  refine ⟨σStar, xStar, hx_branch, hx_feas, ?_⟩
  simpa only [heq] using hx_least

/-- Over closed stay-out hulls `(stayOutPoly r).hull ℝ`, every `IsFeasibleSeamDesign` point lies in
`polyhedralFeasibleSet`, so the infimum of `endpointCoverageObjective` on closed-hull feasible
designs is bounded below by the global LP minimum over `polyhedralFeasibleSet`. -/
theorem sInf_endpointCoverageObjective_closed_stayOut_ge {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ)
    (hne : {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
      IsFeasibleSeamDesign O n plyPoly (fun r ↦ (stayOutPoly r).hull ℝ)
        ws wl wMin xFlimMin xSmallMin x}.Nonempty) :
    ∃ xStar ∈ polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin,
      endpointCoverageObjective xStar ≤
        sInf (endpointCoverageObjective '' {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ |
          IsFeasibleSeamDesign O n plyPoly (fun r ↦ (stayOutPoly r).hull ℝ)
            ws wl wMin xFlimMin xSmallMin x}) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hne_poly : (polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin).Nonempty := ⟨x₀, mem_polyhedralFeasibleSet_iff.mpr
    hx₀.isPolyhedralStayOutFeasible⟩
  obtain ⟨σStar, xStar, hx_branch, hx_least, _⟩ :=
    exists_branch_isLeast_endpointCoverageObjective numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin hne_poly
  refine ⟨xStar, branchSubdomain_subset_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly
    ws wl wMin xFlimMin xSmallMin σStar hx_branch, ?_⟩
  refine le_csInf ⟨endpointCoverageObjective x₀, mem_image_of_mem _ hx₀⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx_least.2 (mem_image_of_mem _ (mem_polyhedralFeasibleSet_iff.mpr
    hx.isPolyhedralStayOutFeasible))

/-- Necessity of closed stay-out boundary relaxation for LP attainment: on a concrete 1-ply,
1-seam, 1-stay-out-rectangle problem (`ws = 2, wl = 0, wMin = 1/10`, stay-out `[1/2, 5/2] ×
[0, 1]`), the strict open-complement feasible set `{x | IsFeasibleSeamDesign ... (fun r ↦
(stayOutPoly r).hull ℝ) ... x}` is nonempty, its `endpointCoverageObjective` has infimum `-1 / 2`,
yet no feasible design attains the minimum (whereas `IsPolyhedralStayOutFeasible` attains
`-1 / 2` at `x 0 1 = 1 / 2`). -/
theorem not_exists_isLeast_endpointCoverageObjective_closed_stayOut :
    let m : ℕ := 1
    let sCount : ℕ := 1
    let vCount : Fin m → ℕ := fun _ ↦ 4
    let numSeams : Fin m → ℕ := fun _ ↦ 1
    let soVerts : Fin sCount → ℕ := fun _ ↦ 4
    let O : Fin m → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let n : Fin m → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j) :=
      fun _ ↦ Polygon.unitSquarePolygon
    let stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r) :=
      fun _ ↦ ⟨![!₂[(1 : ℝ) / 2, 0], !₂[5 / 2, 0], !₂[5 / 2, 1], !₂[(1 : ℝ) / 2, 1]]⟩
    let F : Set (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :=
      {x | IsFeasibleSeamDesign O n plyPoly (fun r ↦ (stayOutPoly r).hull ℝ)
        2 0 (1 / 10) 0 0 x}
    F.Nonempty ∧ ¬ ∃ xStar ∈ F,
      IsLeast (endpointCoverageObjective '' F) (endpointCoverageObjective xStar) := by
  intro m sCount vCount numSeams soVerts O n plyPoly stayOutPoly F
  have hso_min : polyMinOffset (O 0) (n 0) (stayOutPoly 0) = 1 / 2 := by
    apply le_antisymm
    · exact (polyMinOffset_le_vertex (O 0) (n 0) (stayOutPoly 0) 0).trans_eq (by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [O, n, stayOutPoly])
    · rw [le_polyMinOffset_iff]; intro k
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [O, n, stayOutPoly] <;> norm_num
  have hso_max : polyMaxOffset (O 0) (n 0) (stayOutPoly 0) = 5 / 2 := by
    apply le_antisymm
    · rw [polyMaxOffset_le_iff]; intro k
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [O, n, stayOutPoly] <;> norm_num
    · exact (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [O, n, stayOutPoly] :
        (5 : ℝ) / 2 ≤ ⟪stayOutPoly 0 1 - O 0, n 0⟫_ℝ).trans
        (vertex_le_polyMaxOffset (O 0) (n 0) (stayOutPoly 0) 1)
  have hmem_iff : ∀ {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ},
      x ∈ F ↔ x 0 0 = 0 ∧ 1 / 10 ≤ x 0 1 ∧ x 0 1 < 1 / 2 := by
    intro x
    constructor
    · intro hx
      rw [mem_ofPred_eq, isFeasibleSeamDesign_iff] at hx
      rcases hx with ⟨h1, _, _, h4, _, _, h7⟩
      have hx0 : x 0 0 = 0 := h7 0
      have h10 := h1 0 0
      simp only [subPlyWidth_def, add_zero] at h10
      have hx_lo : 1 / 10 ≤ x 0 1 := by
        have := h10.1
        change 1 / 10 ≤ x 0 1 - x 0 0 at this
        linarith
      have hx_hi : x 0 1 ≤ 2 := by
        have := h10.2
        change x 0 1 - x 0 0 ≤ 2 at this
        linarith
      have hnot := h4 0 0 0
      change x 0 1 ∉ stayOutProj (O 0) (n 0) ((stayOutPoly 0).hull ℝ) at hnot
      rw [notMem_stayOutProj_hull_iff, hso_min, hso_max] at hnot
      rcases hnot with hlt | hgt
      · exact ⟨hx0, hx_lo, hlt⟩
      · linarith
    · rintro ⟨hx0, hx_lo, hx_lt⟩
      rw [mem_ofPred_eq, isFeasibleSeamDesign_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j i; fin_cases j; fin_cases i
        change (1 / 10 ≤ x 0 1 - x 0 0 ∧ subPlyWidth (x 0 0) (x 0 1) 0 ≤ 2)
        rw [subPlyWidth_def, hx0, sub_zero, add_zero]
        exact ⟨hx_lo, by linarith⟩
      · intro s₁ s₂ hne _; exfalso; apply hne
        rcases s₁ with ⟨j₁, i₁⟩; rcases s₂ with ⟨j₂, i₂⟩
        fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂; rfl
      · intro s₁ s₂ _ h12 _ _
        have hj1 : s₁.1 = 0 := Fin.eq_zero s₁.1
        have hj2 : s₂.1 = 0 := Fin.eq_zero s₂.1
        rw [hj1, hj2] at h12
        exact False.elim (h12 (lineDet_self _))
      · intro j i r; fin_cases j; fin_cases i; fin_cases r
        change x 0 1 ∉ stayOutProj (O 0) (n 0) ((stayOutPoly 0).hull ℝ)
        rw [notMem_stayOutProj_hull_iff, hso_min, hso_max]
        exact Or.inl hx_lt
      · intro j i; fin_cases j; fin_cases i
        exact satisfiesPlyQuality_of_nonpos (O 0) (n 0) (plyPoly 0) (le_refl 0) (le_refl 0) _
      · intro j i; fin_cases j; fin_cases i
        · change 0 ≤ x 0 0; linarith
        · change 0 ≤ x 0 1; linarith
      · intro j; fin_cases j; exact hx0
  have hmk : ∀ t : ℝ, 1 / 10 ≤ t → t < 1 / 2 →
      (fun (_ : Fin m) (i : Fin 2) ↦ if i.val = 0 then (0 : ℝ) else t) ∈ F := fun t ht0 ht1 ↦
    hmem_iff.mpr ⟨rfl, ht0, ht1⟩
  refine ⟨⟨_, hmk (1 / 10) (le_refl _) (by norm_num)⟩, ?_⟩
  rintro ⟨xStar, hxStar, _, hleast⟩
  obtain ⟨_, _, hx_lt⟩ := hmem_iff.mp hxStar
  let t' : ℝ := (xStar 0 1 + 1 / 2) / 2
  have ht'_lo : 1 / 10 ≤ t' := by dsimp [t']; linarith
  have ht'_lt : t' < 1 / 2 := by dsimp [t']; linarith
  have hy_mem := hmk t' ht'_lo ht'_lt
  have hle := hleast (mem_image_of_mem _ hy_mem)
  simp only [endpointCoverageObjective_apply, m, Fin.sum_univ_one] at hle
  simp only [numSeams, Fin.val_last] at hle
  have hlast2 : xStar 0 (Fin.last (numSeams 0)) = xStar 0 1 := rfl
  rw [hlast2] at hle
  dsimp [t'] at hle
  norm_num at hle
  linarith

/-! ### Section 2: Executable Algorithm 1 State Machine and Termination Proofs -/

/-- Branch subdomain `branchSubdomain ... σ` restricted to preserve full ply coverage
`polyMaxOffset (O j) (n j) (plyPoly j) ≤ x j (Fin.last (numSeams j))` on all previously
completed plies `j.val < jCur`. -/
def coveredBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    Set (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :=
  branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ ∩
    {x | ∀ j : Fin m, j.val < jCur →
      polyMaxOffset (O j) (n j) (plyPoly j) ≤ x j (Fin.last (numSeams j))}

theorem coveredBranchSubdomain_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ =
      branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ ∩
        {x | ∀ j : Fin m, j.val < jCur →
          polyMaxOffset (O j) (n j) (plyPoly j) ≤ x j (Fin.last (numSeams j))} := by rfl

theorem coveredBranchSubdomain_subset {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ ⊆
      branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ :=
  inter_subset_left

theorem isClosed_coveredBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    IsClosed (coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
      xSmallMin jCur σ) := by
  refine (isClosed_branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
    xSmallMin σ).inter ?_
  rw [show {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ | ∀ j : Fin m, j.val < jCur →
      polyMaxOffset (O j) (n j) (plyPoly j) ≤ x j (Fin.last (numSeams j))} =
      ⋂ j : Fin m, ⋂ _ : j.val < jCur, {x | polyMaxOffset (O j) (n j) (plyPoly j) ≤
        x j (Fin.last (numSeams j))} by ext; simp]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const ((continuous_apply (Fin.last (numSeams j))).comp
      (continuous_apply j))

theorem isCompact_coveredBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    IsCompact (coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
      xSmallMin jCur σ) :=
  (isCompact_branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
    σ).of_isClosed_subset
    (isClosed_coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
      xSmallMin jCur σ)
    (coveredBranchSubdomain_subset numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
      xSmallMin jCur σ)

/-- Every nonempty covered convex polyhedral branch subdomain attains its minimum of
`endpointCoverageObjective`. -/
theorem exists_isLeast_endpointCoverageObjective_on_covered_branch {m sCount : ℕ}
    {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams)
    (hne : (coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
      jCur σ).Nonempty) :
    ∃ xBranch ∈ coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
        xSmallMin jCur σ,
      IsLeast (endpointCoverageObjective '' coveredBranchSubdomain numSeams O n plyPoly
        stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ) (endpointCoverageObjective xBranch) := by
  obtain ⟨_, ⟨xBranch, hx, rfl⟩, hy⟩ :=
    ((isCompact_coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
      xSmallMin jCur σ).image (continuous_endpointCoverageObjective m numSeams)).exists_isLeast
      (hne.image _)
  exact ⟨xBranch, hx, ⟨mem_image_of_mem _ hx, hy⟩⟩

/-- State of Algorithm 1 recording per-ply placed seam counts `numSeams` and offset arrays `x`. -/
structure SeamDesignState (m : ℕ) where
  /-- Number of placed cut seams on each ply `j : Fin m`. -/
  numSeams : Fin m → ℕ
  /-- Seam offsets on each ply `j : Fin m` (`x j 0 = 0`, placed seams `x j i.succ`). -/
  x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ

/-- Return bundle of Algorithm 1 containing the final seam state and partition-completion status. -/
structure Alg1Result (m : ℕ) where
  /-- Final multi-ply seam layout produced by Algorithm 1. -/
  state : SeamDesignState m
  /-- `true` iff every ply reached full coverage `polyMaxOffset ≤ x j (Fin.last (numSeams j))`. -/
  succeeded : Bool

/-- Initial empty seam design state (`numSeams = 0`, `x = 0`). -/
def initialSeamDesignState (m : ℕ) : SeamDesignState m where
  numSeams := fun _ ↦ 0
  x := fun _ _ ↦ 0

theorem initialSeamDesignState_def (m : ℕ) :
    initialSeamDesignState m = ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩ := by rfl

/-- The initial empty seam design state is trivially `IsPolyhedralStayOutFeasible`. -/
theorem isPolyhedralStayOutFeasible_initialSeamDesignState {m sCount : ℕ}
    {vCount : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
      (initialSeamDesignState m).x := by
  rw [isPolyhedralStayOutFeasible_iff]
  refine ⟨fun j i ↦ Fin.elim0 i, fun s₁ ↦ Fin.elim0 s₁.2, fun s₁ ↦ Fin.elim0 s₁.2,
    fun j i ↦ Fin.elim0 i, fun j i ↦ Fin.elim0 i, fun j i ↦ le_refl 0, fun j ↦ rfl⟩

/-- Canonical local LP optimizer on a single covered convex polyhedral branch subdomain
`coveredBranchSubdomain ... jCur σ`, returning `some xBranch` attaining the LP minimum when
nonempty and `none` when infeasible (`∅`). -/
noncomputable def branchLPOptimum {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (jCur : ℕ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    Option (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) := by
  classical
  exact
    if hne : (coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin jCur σ).Nonempty then
      some (Classical.choose (exists_isLeast_endpointCoverageObjective_on_covered_branch
        numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ hne))
    else
      none

theorem branchLPOptimum_spec {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {numSeams : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {jCur : ℕ}
    {σ : SeamBranchChoice m sCount vCount numSeams}
    {xOpt : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (h : branchLPOptimum numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ =
      some xOpt) :
    xOpt ∈ coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin
        xSmallMin jCur σ ∧
      IsLeast (endpointCoverageObjective '' coveredBranchSubdomain numSeams O n plyPoly
        stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ) (endpointCoverageObjective xOpt) := by
  classical
  dsimp [branchLPOptimum] at h
  split_ifs at h with hne
  · cases h
    exact Classical.choose_spec (exists_isLeast_endpointCoverageObjective_on_covered_branch
      numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin jCur σ hne)

theorem branchLPOptimum_isSome_iff {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {numSeams : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {jCur : ℕ}
    {σ : SeamBranchChoice m sCount vCount numSeams} :
    (branchLPOptimum numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
        jCur σ).isSome ↔
      (coveredBranchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin jCur σ).Nonempty := by
  classical
  dsimp [branchLPOptimum]
  split_ifs with hne <;> simp [hne]

/-- Candidate locally-optimized seam extensions for inserting one new seam on ply `j`, obtained by
enumerating all finite linear branch subdomains `SeamBranchChoice` (preserving coverage of earlier
plies `< j`) and ordering successful LP solutions by decreasing last-seam offset on ply `j`
("starting from farthest to previous seam"). -/
noncomputable def alg1CandidateSolutions {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) (j : Fin m)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    List (∀ k : Fin m, Fin (Function.update numSeams j (numSeams j + 1) k + 1) → ℝ) := by
  classical
  let numSeams' := Function.update numSeams j (numSeams j + 1)
  let _ : Fintype (SeamBranchChoice m sCount vCount numSeams') := Fintype.ofFinite _
  let sols := (Finset.univ : Finset (SeamBranchChoice m sCount vCount numSeams')).toList.filterMap
    (fun σ ↦ branchLPOptimum numSeams' O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
      j.val σ)
  exact sols.mergeSort (fun x y ↦
    decide (y j (Fin.last (numSeams' j)) ≤ x j (Fin.last (numSeams' j))))

theorem alg1CandidateSolutions_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) (j : Fin m)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    alg1CandidateSolutions numSeams j O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin =
      let numSeams' := Function.update numSeams j (numSeams j + 1)
      let _ : Fintype (SeamBranchChoice m sCount vCount numSeams') :=
        @Fintype.ofFinite _ (by classical infer_instance)
      let sols :=
        (Finset.univ : Finset (SeamBranchChoice m sCount vCount numSeams')).toList.filterMap
        (fun σ ↦ branchLPOptimum numSeams' O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
          j.val σ)
      sols.mergeSort (fun x y ↦
        @decide (y j (Fin.last (numSeams' j)) ≤ x j (Fin.last (numSeams' j)))
          (Classical.propDecidable _)) := by
  classical
  rfl

/-- One inner insertion attempt of Algorithm 1 on ply `j`: returns `some s'` with the first
successful (farthest-reaching) LP solution in `alg1CandidateSolutions`, or `none` if no linear
subspace is feasible. -/
noncomputable def alg1TryPlaceSeamOnPly {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) (j : Fin m)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) : Option (SeamDesignState m) :=
  match alg1CandidateSolutions numSeams j O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin with
  | [] => none
  | x' :: _ => some ⟨Function.update numSeams j (numSeams j + 1), x'⟩

theorem alg1TryPlaceSeamOnPly_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) (j : Fin m)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    alg1TryPlaceSeamOnPly numSeams j O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin =
      match alg1CandidateSolutions numSeams j O n plyPoly stayOutPoly ws wl wMin xFlimMin
          xSmallMin with
      | [] => none
      | x' :: _ => some ⟨Function.update numSeams j (numSeams j + 1), x'⟩ := by rfl

theorem alg1TryPlaceSeamOnPly_feasible {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] {numSeams : Fin m → ℕ} {j : Fin m} {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {s' : SeamDesignState m}
    (h : alg1TryPlaceSeamOnPly numSeams j O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin =
      some s') :
    s'.numSeams = Function.update numSeams j (numSeams j + 1) ∧
      IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin s'.x ∧
      (∀ k : Fin m, k.val < j.val →
        polyMaxOffset (O k) (n k) (plyPoly k) ≤ s'.x k (Fin.last (s'.numSeams k))) := by
  classical
  dsimp [alg1TryPlaceSeamOnPly] at h
  generalize hL : alg1CandidateSolutions numSeams j O n plyPoly stayOutPoly ws wl wMin xFlimMin
    xSmallMin = L at h
  cases L with
  | nil => simp at h
  | cons x' xs =>
      cases h
      have hx'_mem : x' ∈ alg1CandidateSolutions numSeams j O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin := by rw [hL]; simp
      dsimp [alg1CandidateSolutions] at hx'_mem
      rw [List.mem_mergeSort, List.mem_filterMap] at hx'_mem
      obtain ⟨σ, _, hσ⟩ := hx'_mem
      have hspec := (branchLPOptimum_spec hσ).1
      exact ⟨rfl, mem_polyhedralFeasibleSet_iff.mp
        (branchSubdomain_subset_polyhedralFeasibleSet _ O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin σ hspec.1), hspec.2⟩

theorem alg1TryPlaceSeamOnPly_isSome_iff {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] (numSeams : Fin m → ℕ) (j : Fin m)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    (alg1TryPlaceSeamOnPly numSeams j O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin).isSome ↔
      ∃ x ∈ polyhedralFeasibleSet (Function.update numSeams j (numSeams j + 1)) O n plyPoly
        stayOutPoly ws wl wMin xFlimMin xSmallMin,
        ∀ k : Fin m, k.val < j.val → polyMaxOffset (O k) (n k) (plyPoly k) ≤
          x k (Fin.last (Function.update numSeams j (numSeams j + 1) k)) := by
  classical
  dsimp [alg1TryPlaceSeamOnPly, alg1CandidateSolutions]
  set numSeams' := Function.update numSeams j (numSeams j + 1)
  let : Fintype (SeamBranchChoice m sCount vCount numSeams') := Fintype.ofFinite _
  set sols := (Finset.univ : Finset (SeamBranchChoice m sCount vCount numSeams')).toList.filterMap
    (fun σ ↦ branchLPOptimum numSeams' O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
      j.val σ)
  set sorted := sols.mergeSort (fun x y ↦
    decide (y j (Fin.last (numSeams' j)) ≤ x j (Fin.last (numSeams' j))))
  have hnonempty_iff : sorted ≠ [] ↔ sols ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, ← List.length_pos_iff_ne_nil, List.length_mergeSort]
  constructor
  · intro hsome
    cases h : sorted with
    | nil => simp [h] at hsome
    | cons x' xs =>
        have hne : sols ≠ [] := hnonempty_iff.mp (by simp [h])
        obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil sols hne
        rw [List.mem_filterMap] at hx₀
        obtain ⟨σ, _, hσ⟩ := hx₀
        have hspec := (branchLPOptimum_spec hσ).1
        exact ⟨x₀, branchSubdomain_subset_polyhedralFeasibleSet numSeams' O n plyPoly stayOutPoly
          ws wl wMin xFlimMin xSmallMin σ hspec.1, hspec.2⟩
  · rintro ⟨x, hx, hcov⟩
    have hxU : x ∈ ⋃ σ, branchSubdomain numSeams' O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin σ := by
      rwa [iUnion_branchSubdomain_eq_polyhedralFeasibleSet]
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp hxU
    have hsome_opt : (branchLPOptimum numSeams' O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin j.val σ).isSome := branchLPOptimum_isSome_iff.mpr ⟨x, hσ, hcov⟩
    obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp hsome_opt
    have hx₀_sols : x₀ ∈ sols := by
      rw [List.mem_filterMap]
      exact ⟨σ, Finset.mem_toList.mpr (Finset.mem_univ σ), hx₀⟩
    have hne : sorted ≠ [] := hnonempty_iff.mpr (List.ne_nil_of_mem hx₀_sols)
    cases h : sorted with
    | nil => exact absurd h hne
    | cons _ _ => rfl

/-- Executable `while` loop of Algorithm 1 on a single ply `j : Fin m`, inserting seams until
`polyMaxOffset (O j) (n j) (plyPoly j) ≤ s.x j (Fin.last (s.numSeams j))` (full ply coverage)
or no feasible subspace extension exists (`succeeded = false`). The safety cap
`⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1` is provably never triggered on
feasible states with `0 < wMin` (`alg1PlyLoop_guard_eq`). -/
noncomputable def alg1PlyLoop {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (j : Fin m)
    (s : SeamDesignState m) : Alg1Result m := by
  classical
  exact
    if hguard : s.x j (Fin.last (s.numSeams j)) < polyMaxOffset (O j) (n j) (plyPoly j) ∧
        s.numSeams j < ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 then
      if hstep : (alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin).isSome then
        alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin j
          ((alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
            xFlimMin xSmallMin).get hstep)
      else
        ⟨s, false⟩
    else
      ⟨s, decide (polyMaxOffset (O j) (n j) (plyPoly j) ≤ s.x j (Fin.last (s.numSeams j)))⟩
termination_by
  ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 - s.numSeams j
decreasing_by
  have hs'_upd := (alg1TryPlaceSeamOnPly_feasible (Option.some_get hstep).symm).1
  have hs'_j : ((alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin).get hstep).numSeams j = s.numSeams j + 1 := by simp [hs'_upd]
  rw [hs'_j]
  exact Nat.sub_lt_sub_left hguard.2 (Nat.lt_succ_self _)

private lemma polyMaxOffset_lt_implies_numSeams_lt {m sCount : ℕ} {vCount : Fin m → ℕ}
    [∀ j, NeZero (vCount j)] {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} (hwMin : 0 < wMin) (j : Fin m)
    {s : SeamDesignState m}
    (hfeas : IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin s.x)
    (hlt : s.x j (Fin.last (s.numSeams j)) < polyMaxOffset (O j) (n j) (plyPoly j)) :
    s.numSeams j < ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 := by
  have hbounds := polyhedralFeasibleSet_coord_bounds (mem_polyhedralFeasibleSet_iff.mpr hfeas) j
    (Fin.last (s.numSeams j))
  have h1 : (s.numSeams j : ℝ) * wMin ≤ s.x j (Fin.last (s.numSeams j)) := by
    simpa using hbounds.1
  have h2 : (s.numSeams j : ℝ) < max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin := by
    rw [lt_div_iff₀ hwMin]
    exact h1.trans_lt (hlt.trans_le (le_max_right _ _))
  have hfloor : (s.numSeams j : ℝ) <
      (⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 : ℕ) := by
    push_cast
    exact h2.trans (Nat.lt_floor_add_one _)
  exact Nat.cast_lt.mp hfloor

theorem alg1PlyLoop_spec {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) (j : Fin m)
    (s : SeamDesignState m)
    (hfeas : IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin s.x)
    (hcov_in : ∀ k : Fin m, k.val < j.val →
      polyMaxOffset (O k) (n k) (plyPoly k) ≤ s.x k (Fin.last (s.numSeams k)))
    (hbound_in : s.numSeams j ≤ ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1) :
    let res := alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin j s
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
        res.state.x ∧
      res.state.numSeams j ≤ ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 ∧
      (∀ k : Fin m, k ≠ j → res.state.numSeams k = s.numSeams k) ∧
      (∀ k : Fin m, k.val < j.val →
        polyMaxOffset (O k) (n k) (plyPoly k) ≤ res.state.x k (Fin.last (res.state.numSeams k))) ∧
      (res.succeeded = true → polyMaxOffset (O j) (n j) (plyPoly j) ≤
        res.state.x j (Fin.last (res.state.numSeams j))) := by
  classical
  dsimp only
  by_cases hguard : s.x j (Fin.last (s.numSeams j)) < polyMaxOffset (O j) (n j) (plyPoly j) ∧
      s.numSeams j < ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1
  · by_cases hstep : (alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin).isSome
    · have hloop : alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin j s =
          alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin j
            ((alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
              xFlimMin xSmallMin).get hstep) := by
        rw [alg1PlyLoop]; split_ifs; rfl
      rw [hloop]
      let s' := (alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin).get hstep
      obtain ⟨hs'_upd, hs'_feas, hs'_cov⟩ :=
        alg1TryPlaceSeamOnPly_feasible (Option.some_get hstep).symm
      have hs'_bound : s'.numSeams j ≤
          ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 := by
        have hs'_j : s'.numSeams j = s.numSeams j + 1 := by
          dsimp [s']; rw [hs'_upd, Function.update_self]
        have := hguard.2; omega
      have hrec := alg1PlyLoop_spec O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin hwMin j
        s' hs'_feas hs'_cov hs'_bound
      refine ⟨hrec.1, hrec.2.1, fun k hk ↦ ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
      rw [hrec.2.2.1 k hk]
      dsimp [s']; rw [hs'_upd, Function.update_of_ne hk]
    · have hloop : alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin j s =
          ⟨s, false⟩ := by
        rw [alg1PlyLoop]; split_ifs; rfl
      rw [hloop]
      refine ⟨hfeas, hbound_in, fun _ _ ↦ rfl, hcov_in, fun h ↦ by simp at h⟩
  · have hloop : alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin j s =
        ⟨s, decide (polyMaxOffset (O j) (n j) (plyPoly j) ≤ s.x j (Fin.last (s.numSeams j)))⟩ := by
      rw [alg1PlyLoop]; split_ifs; rfl
    rw [hloop]
    refine ⟨hfeas, hbound_in, fun _ _ ↦ rfl, hcov_in, fun hsuc ↦ ?_⟩
    exact of_decide_eq_true hsuc
termination_by
  ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 - s.numSeams j
decreasing_by
  have hs'_upd := (alg1TryPlaceSeamOnPly_feasible (Option.some_get hstep).symm).1
  have hs'_j : ((alg1TryPlaceSeamOnPly s.numSeams j O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin).get hstep).numSeams j = s.numSeams j + 1 := by
    rw [hs'_upd, Function.update_self]
  rw [hs'_j]
  exact Nat.sub_lt_sub_left hguard.2 (Nat.lt_succ_self _)

/-- On every feasible state `s` with `0 < wMin`, the `alg1PlyLoop` termination guard
`s.x j (Fin.last _) < polyMaxOffset` strictly implies `s.numSeams j < bound`, so the loop
only exits when `polyMaxOffset ≤ lastSeam` or `alg1TryPlaceSeamOnPly` returns `none`. -/
theorem alg1PlyLoop_guard_eq {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) (j : Fin m)
    {s : SeamDesignState m} (hfeas : IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl
      wMin xFlimMin xSmallMin s.x) :
    (s.x j (Fin.last (s.numSeams j)) < polyMaxOffset (O j) (n j) (plyPoly j) ∧
        s.numSeams j < ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1) ↔
      s.x j (Fin.last (s.numSeams j)) < polyMaxOffset (O j) (n j) (plyPoly j) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, polyMaxOffset_lt_implies_numSeams_lt hwMin j hfeas h⟩⟩

/-- Outer sequential ply loop of Algorithm 1 over plies `0, 1, ..., k - 1`. -/
noncomputable def alg1PlySeq {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) : ℕ → Alg1Result m
  | 0 => ⟨initialSeamDesignState m, true⟩
  | k + 1 =>
      let prev := alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k
      if h : k < m then
        if prev.succeeded then
          alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin ⟨k, h⟩ prev.state
        else
          prev
      else
        prev

theorem alg1PlySeq_zero {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin 0 =
      ⟨initialSeamDesignState m, true⟩ := by rfl

theorem alg1PlySeq_succ {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (k : ℕ) :
    alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin (k + 1) =
      let prev := alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k
      if h : k < m then
        if prev.succeeded then
          alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin ⟨k, h⟩ prev.state
        else prev
      else prev := by rfl

theorem alg1PlySeq_def {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (k : ℕ) :
    alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k =
      match k with
      | 0 => ⟨initialSeamDesignState m, true⟩
      | k' + 1 =>
          let prev := alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k'
          if h : k' < m then
            if prev.succeeded then
              alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin ⟨k', h⟩ prev.state
            else prev
          else prev := by
  cases k <;> rfl

/-- Full executable Algorithm 1 (`Generate seam pattern`, `method.tex:203–222`) initializing
`x ← {}` and iterating `alg1PlyLoop` sequentially across all plies `j : Fin m`. -/
noncomputable def alg1Run {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) : Alg1Result m :=
  alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin m

theorem alg1Run_def {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    alg1Run O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin =
      alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin m := by rfl

private lemma alg1PlySeq_invariant {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) (k : ℕ) :
    let res := alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
        res.state.x ∧
      (∀ j : Fin m,
        res.state.numSeams j ≤ ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1) ∧
      (∀ j : Fin m, k ≤ j.val → res.state.numSeams j = 0) ∧
      (res.succeeded = true → ∀ j : Fin m, j.val < k → polyMaxOffset (O j) (n j) (plyPoly j) ≤
        res.state.x j (Fin.last (res.state.numSeams j))) := by
  induction k with
  | zero =>
      refine ⟨isPolyhedralStayOutFeasible_initialSeamDesignState O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, fun _ _ h ↦ by omega⟩
  | succ k ih =>
      dsimp only
      by_cases hk : k < m
      · by_cases hsuc : (alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
            k).succeeded = true
        · have hseq : alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin (k + 1) =
              alg1PlyLoop O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin ⟨k, hk⟩
                (alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k).state := by
            dsimp only [alg1PlySeq]; split_ifs; rfl
          rw [hseq]
          have hk0 : (alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
              k).state.numSeams ⟨k, hk⟩ = 0 := ih.2.2.1 ⟨k, hk⟩ (le_refl k)
          have hstep := alg1PlyLoop_spec O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin hwMin
            ⟨k, hk⟩ _ ih.1 (fun j hj ↦ ih.2.2.2 hsuc j hj) (by rw [hk0]; exact Nat.zero_le _)
          refine ⟨hstep.1, fun j ↦ ?_, fun j hj ↦ ?_, fun hok j hj ↦ ?_⟩
          · by_cases hjk : j.val = k
            · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
              rw [hj_eq]; exact hstep.2.1
            · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Fin.val h)
              rw [hstep.2.2.1 j hne]
              exact ih.2.1 j
          · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
            rw [hstep.2.2.1 j hne]
            exact ih.2.2.1 j (by omega)
          · by_cases hjk : j.val = k
            · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
              rw [hj_eq]; exact hstep.2.2.2.2 hok
            · exact hstep.2.2.2.1 j (by dsimp only; omega)
        · have hseq : alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin (k + 1) =
              alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k := by
            dsimp only [alg1PlySeq]; split_ifs; rfl
          rw [hseq]
          refine ⟨ih.1, ih.2.1, fun j hj ↦ ih.2.2.1 j (by omega), fun hok ↦ ?_⟩
          exact False.elim (hsuc hok)
      · have hseq : alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin (k + 1) =
            alg1PlySeq O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin k := by
          dsimp only [alg1PlySeq]; split_ifs; rfl
        rw [hseq]
        refine ⟨ih.1, ih.2.1, fun j hj ↦ ih.2.2.1 j (by omega), fun hok j hj ↦ ?_⟩
        exact ih.2.2.2 hok j (by omega)

/-- Soundness of Algorithm 1: the final seam layout produced by `alg1Run` always satisfies
`IsPolyhedralStayOutFeasible`. -/
theorem alg1Run_feasible {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) :
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
      (alg1Run O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin).state.x :=
  (alg1PlySeq_invariant O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin hwMin m).1

/-- When transverse normals are nonzero and stay-out polygons have nonempty interior, the output of
`alg1Run` satisfies `IsFeasibleSeamDesign` against the open stay-out interiors. -/
theorem alg1Run_feasible_interior {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (hn : ∀ j : Fin m, n j ≠ 0)
    (hne_int : ∀ r : Fin sCount, (interior ((stayOutPoly r).hull ℝ)).Nonempty)
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) :
    IsFeasibleSeamDesign O n plyPoly (fun r ↦ interior ((stayOutPoly r).hull ℝ))
      ws wl wMin xFlimMin xSmallMin
      (alg1Run O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin).state.x :=
  (isFeasibleSeamDesign_interior_iff_isPolyhedralStayOutFeasible hn hne_int).mpr
    (alg1Run_feasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin hwMin)

/-- Exact termination seam-count bound for executable Algorithm 1 on every ply `j : Fin m`,
recovering `alg1_termination_bound_ply` directly on `alg1Run`. -/
theorem alg1Run_numSeams_le {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) (j : Fin m) :
    (alg1Run O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin).state.numSeams j ≤
      ⌊max 0 (polyMaxOffset (O j) (n j) (plyPoly j)) / wMin⌋₊ + 1 :=
  (alg1PlySeq_invariant O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin hwMin m).2.1 j

private lemma subPlySlab_subset_iUnion_succ (O dPerp : EuclideanSpace ℝ (Fin 2)) (wl : ℝ)
    (hwl : 0 ≤ wl) :
    ∀ (k : ℕ) (y : Fin (k + 2) → ℝ),
      subPlySlab O dPerp (y 0) (y (Fin.last (k + 1))) wl ⊆
        ⋃ i : Fin (k + 1), subPlySlab O dPerp (y i.castSucc) (y i.succ) wl := by
  intro k
  induction k with
  | zero =>
      intro y p hp
      exact mem_iUnion.mpr ⟨0, hp⟩
  | succ k ih =>
      intro y p hp
      have hsub := subPlySlab_subset_union_adjacent O dPerp (y 0) (y (Fin.last (k + 1)).castSucc)
        (y (Fin.last (k + 2))) hwl hp
      rcases hsub with hp_left | hp_right
      · have hp_rec := ih (fun i ↦ y i.castSucc) hp_left
        rw [mem_iUnion] at hp_rec ⊢
        obtain ⟨i, hi⟩ := hp_rec
        exact ⟨i.castSucc, hi⟩
      · exact mem_iUnion.mpr ⟨Fin.last (k + 1), hp_right⟩

/-- Complete ply-polygon coverage upon successful termination of Algorithm 1: if `alg1Run` returns
`succeeded = true`, `0 ≤ wl`, and `0 ≤ polyMinOffset (O j) (n j) (plyPoly j) < polyMaxOffset
(O j) (n j) (plyPoly j)` on ply `j`, then the placed sub-ply slabs cover `(plyPoly j).hull ℝ`. -/
theorem alg1Run_covers_plyPoly {m sCount : ℕ} {vCount : Fin m → ℕ} [∀ j, NeZero (vCount j)]
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hwMin : 0 < wMin) (hwl : 0 ≤ wl)
    (hsuc : (alg1Run O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin).succeeded = true)
    (j : Fin m) (hmin : 0 ≤ polyMinOffset (O j) (n j) (plyPoly j))
    (hmax : 0 < polyMaxOffset (O j) (n j) (plyPoly j)) :
    let st := (alg1Run O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin).state
    (plyPoly j).hull ℝ ⊆ ⋃ i : Fin (st.numSeams j),
      subPlySlab (O j) (n j) (st.x j i.castSucc) (st.x j i.succ) wl := by
  intro st p hp
  have hinv := alg1PlySeq_invariant O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin hwMin m
  have hfeas := hinv.1
  have hcov : polyMaxOffset (O j) (n j) (plyPoly j) ≤ st.x j (Fin.last (st.numSeams j)) :=
    hinv.2.2.2 hsuc j j.isLt
  have hcoord : transverseCoord (O j) (n j) p ∈
      Set.Icc (polyMinOffset (O j) (n j) (plyPoly j)) (polyMaxOffset (O j) (n j) (plyPoly j)) := by
    rw [← stayOutProj_hull_eq_Icc]
    exact mem_stayOutProj_iff.mpr ⟨p, hp, by
      rw [transverseCoord_apply, inner_sub_left, real_inner_comm p, real_inner_comm (O j)]⟩
  have hx0 : st.x j 0 = 0 := (isPolyhedralStayOutFeasible_iff.mp hfeas).2.2.2.2.2.2 j
  have hne0 : st.numSeams j ≠ 0 := by
    intro h0
    have hlast0 : st.x j (Fin.last (st.numSeams j)) = 0 := by
      rw [← hx0]
      congr 1
      ext
      simp [h0]
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hslab : p ∈ subPlySlab (O j) (n j) (st.x j 0) (st.x j (Fin.last (st.numSeams j))) wl := by
    rw [mem_subPlySlab_iff, hx0]
    refine ⟨?_, ?_⟩
    · linarith [hcoord.1, hmin, hwl]
    · linarith [hcoord.2, hcov, hwl]
  have hsub := subPlySlab_subset_iUnion_succ (O j) (n j) wl hwl k
    (fun i : Fin (k + 2) ↦ st.x j (Fin.cast (by omega) i)) (by simpa [hk] using hslab)
  rw [mem_iUnion] at hsub ⊢
  obtain ⟨i, hi⟩ := hsub
  refine ⟨Fin.cast hk.symm i, ?_⟩
  simpa [hk] using hi

/-- Concrete non-vacuity witness for executable Algorithm 1: on a 1-ply `unitSquarePolygon`
instance (`ws = 2, wl = 0, wMin = 1/2`), `alg1Run` succeeds (`succeeded = true`), terminates within
`3` seams (`numSeams 0 ≤ 3`), satisfies `IsPolyhedralStayOutFeasible`, and covers the ply. -/
theorem alg1Run_onePly_succeeds_example :
    let m : ℕ := 1
    let sCount : ℕ := 0
    let vCount : Fin m → ℕ := fun _ ↦ 4
    let soVerts : Fin sCount → ℕ := fun _ ↦ 4
    let O : Fin m → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let n : Fin m → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j) :=
      fun _ ↦ Polygon.unitSquarePolygon
    let stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r) := fun r ↦ Fin.elim0 r
    let res := alg1Run O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0
    res.succeeded = true ∧
      IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 res.state.x ∧
      res.state.numSeams 0 ≤ 3 ∧
      (plyPoly 0).hull ℝ ⊆ ⋃ i : Fin (res.state.numSeams 0),
        subPlySlab (O 0) (n 0) (res.state.x 0 i.castSucc) (res.state.x 0 i.succ) 0 := by
  intro m sCount vCount soVerts O n plyPoly stayOutPoly res
  have hmax : polyMaxOffset (O 0) (n 0) (plyPoly 0) = 1 := by
    apply le_antisymm
    · rw [polyMaxOffset_le_iff]; intro k
      dsimp only [vCount] at k
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [O, n, plyPoly]
    · exact (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [O, n, plyPoly] :
        (1 : ℝ) ≤ ⟪plyPoly 0 1 - O 0, n 0⟫_ℝ).trans
        (vertex_le_polyMaxOffset (O 0) (n 0) (plyPoly 0) 1)
  have hmin : polyMinOffset (O 0) (n 0) (plyPoly 0) = 0 := by
    apply le_antisymm
    · exact (polyMinOffset_le_vertex (O 0) (n 0) (plyPoly 0) 0).trans_eq (by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [O, n, plyPoly])
    · rw [le_polyMinOffset_iff]; intro k
      dsimp only [vCount] at k
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [O, n, plyPoly]
  have hloop_suc : ∀ s : SeamDesignState m,
      IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 s.x →
      s.numSeams 0 ≤ 3 →
      (alg1PlyLoop O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 0 s).succeeded = true := by
    intro s hs_feas hs_le
    have hbound : ⌊max 0 (polyMaxOffset (O 0) (n 0) (plyPoly 0)) / ((1 : ℝ) / 2)⌋₊ + 1 = 3 := by
      rw [hmax]; norm_num
    revert hs_feas hs_le
    generalize hrem : 3 - s.numSeams 0 = rem
    induction rem generalizing s with
    | zero =>
        intro hs_feas hs_le
        have hnot_guard : ¬ (s.x 0 (Fin.last (s.numSeams 0)) <
            polyMaxOffset (O 0) (n 0) (plyPoly 0) ∧
            s.numSeams 0 < ⌊max 0 (polyMaxOffset (O 0) (n 0) (plyPoly 0)) /
              ((1 : ℝ) / 2)⌋₊ + 1) := by
          intro h; rw [hbound] at h; omega
        have hloop : alg1PlyLoop O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 0 s =
            ⟨s, decide (polyMaxOffset (O 0) (n 0) (plyPoly 0) ≤
              s.x 0 (Fin.last (s.numSeams 0)))⟩ := by
          rw [alg1PlyLoop]; split_ifs; rfl
        rw [hloop]
        have hnot : ¬ s.x 0 (Fin.last (s.numSeams 0)) < 1 := by
          intro hlt
          have hlt_b := polyMaxOffset_lt_implies_numSeams_lt (by norm_num : (0 : ℝ) < 1 / 2) 0
            hs_feas (by rw [hmax]; exact hlt)
          rw [hbound] at hlt_b; omega
        rw [hmax]; exact decide_eq_true (not_lt.mp hnot)
    | succ d ih =>
        intro hs_feas hs_le
        by_cases hguard : s.x 0 (Fin.last (s.numSeams 0)) <
            polyMaxOffset (O 0) (n 0) (plyPoly 0) ∧ s.numSeams 0 < 3
        · have hsome : (alg1TryPlaceSeamOnPly s.numSeams 0 O n plyPoly stayOutPoly 2 0
              (1 / 2) 0 0).isSome := by
            rw [alg1TryPlaceSeamOnPly_isSome_iff]
            let xExt : ∀ j : Fin m, Fin (Function.update s.numSeams 0 (s.numSeams 0 + 1) j + 1) →
                ℝ := fun j i ↦
              if hj : j = 0 then
                if hi : i.val ≤ s.numSeams 0 then s.x 0 ⟨i.val, by omega⟩
                else s.x 0 (Fin.last (s.numSeams 0)) + 1 / 2
              else 0
            refine ⟨xExt, ?_, fun k hk ↦ by fin_cases k; exact False.elim (by simp at hk)⟩
            rw [mem_polyhedralFeasibleSet_iff, isPolyhedralStayOutFeasible_iff]
            have hfe := isPolyhedralStayOutFeasible_iff.mp hs_feas
            have hx_eval : ∀ i : Fin (Function.update s.numSeams 0 (s.numSeams 0 + 1) 0 + 1),
                xExt 0 i = if hi : i.val ≤ s.numSeams 0 then s.x 0 ⟨i.val, by omega⟩
                  else s.x 0 (Fin.last (s.numSeams 0)) + 1 / 2 := fun i ↦ by simp [xExt]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j i
              obtain rfl : j = 0 := Fin.eq_zero j
              have hi_bound : i.val ≤ s.numSeams 0 := by
                have hlt' : i.val < Function.update s.numSeams 0 (s.numSeams 0 + 1) 0 := i.isLt
                simp only [Function.update_self] at hlt'
                omega
              by_cases hlt : i.val < s.numSeams 0
              · have h1' : (1 / 2 : ℝ) ≤
                      s.x 0 ⟨i.val + 1, by omega⟩ - s.x 0 ⟨i.val, by omega⟩ ∧
                    s.x 0 ⟨i.val + 1, by omega⟩ - s.x 0 ⟨i.val, by omega⟩ + 0 ≤ 2 := by
                  simpa [subPlyWidth_def] using hfe.1 0 ⟨i.val, hlt⟩
                have hc : xExt 0 i.castSucc = s.x 0 ⟨i.val, by omega⟩ := by
                  rw [hx_eval]; simp [show i.val ≤ s.numSeams 0 by omega]
                have hs : xExt 0 i.succ = s.x 0 ⟨i.val + 1, by omega⟩ := by
                  rw [hx_eval]; simp [show i.val + 1 ≤ s.numSeams 0 by omega]
                rw [hc, hs, subPlyWidth_def]
                exact ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
              · have heq : i.val = s.numSeams 0 := by omega
                have hc : xExt 0 i.castSucc = s.x 0 (Fin.last (s.numSeams 0)) := by
                  rw [hx_eval]; simp [heq]; rfl
                have hs : xExt 0 i.succ = s.x 0 (Fin.last (s.numSeams 0)) + 1 / 2 := by
                  rw [hx_eval]; simp [heq]
                rw [hc, hs, subPlyWidth_def]
                constructor <;> norm_num
            · intro s₁ s₂ _ _
              exact abs_nonneg _
            · intro s₁ s₂ s₃ h12 _ _
              have hj1 : s₁.1 = 0 := Fin.eq_zero s₁.1
              have hj2 : s₂.1 = 0 := Fin.eq_zero s₂.1
              rw [hj1, hj2] at h12
              exact False.elim (h12 (lineDet_self _))
            · intro j i r; exact Fin.elim0 r
            · intro j i; exact satisfiesPlyQuality_of_nonpos _ _ _ (le_refl 0) (le_refl 0) _
            · intro j i
              obtain rfl : j = 0 := Fin.eq_zero j
              rw [hx_eval]; split_ifs
              · exact hfe.2.2.2.2.2.1 0 _
              · linarith [hfe.2.2.2.2.2.1 0 (Fin.last (s.numSeams 0))]
            · intro j
              obtain rfl : j = 0 := Fin.eq_zero j
              rw [hx_eval]; simp [hfe.2.2.2.2.2.2 0]
          have hloop : alg1PlyLoop O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 0 s =
              alg1PlyLoop O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 0
                ((alg1TryPlaceSeamOnPly s.numSeams 0 O n plyPoly stayOutPoly 2 0
                  (1 / 2) 0 0).get hsome) := by
            rw [alg1PlyLoop, hbound]; split_ifs; rfl
          rw [hloop]
          let s' := (alg1TryPlaceSeamOnPly s.numSeams 0 O n plyPoly stayOutPoly 2 0
            (1 / 2) 0 0).get hsome
          obtain ⟨hs'_upd, hs'_feas, _⟩ :=
            alg1TryPlaceSeamOnPly_feasible (Option.some_get hsome).symm
          have hs'_0 : s'.numSeams 0 = s.numSeams 0 + 1 := by
            dsimp [s']; rw [hs'_upd, Function.update_self]
          exact ih s' (by omega) hs'_feas (by omega)
        · have hnot_guard : ¬ (s.x 0 (Fin.last (s.numSeams 0)) <
              polyMaxOffset (O 0) (n 0) (plyPoly 0) ∧
              s.numSeams 0 < ⌊max 0 (polyMaxOffset (O 0) (n 0) (plyPoly 0)) /
                ((1 : ℝ) / 2)⌋₊ + 1) := by
            rwa [hbound]
          have hloop : alg1PlyLoop O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 0 s =
              ⟨s, decide (polyMaxOffset (O 0) (n 0) (plyPoly 0) ≤
                s.x 0 (Fin.last (s.numSeams 0)))⟩ := by
            rw [alg1PlyLoop]; split_ifs; rfl
          rw [hloop]
          exact decide_eq_true (not_lt.mp fun hlt ↦ hguard ⟨hlt, by
            rw [← hbound]
            exact polyMaxOffset_lt_implies_numSeams_lt (by norm_num : (0 : ℝ) < 1 / 2) 0
              hs_feas hlt⟩)
  have hsuc : res.succeeded = true := by
    change (alg1PlySeq O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0 1).succeeded = true
    dsimp [alg1PlySeq]
    exact hloop_suc (initialSeamDesignState m)
      (isPolyhedralStayOutFeasible_initialSeamDesignState O n plyPoly stayOutPoly 2 0
        (1 / 2) 0 0) (by simp [initialSeamDesignState])
  have hfeas := alg1Run_feasible O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hle := alg1Run_numSeams_le O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0
    (by norm_num : (0 : ℝ) < 1 / 2) 0
  have hle3 : res.state.numSeams 0 ≤ 3 := by
    have hb : ⌊max 0 (polyMaxOffset (O 0) (n 0) (plyPoly 0)) / ((1 : ℝ) / 2)⌋₊ + 1 = 3 := by
      rw [hmax]; norm_num
    exact hle.trans_eq hb
  have hcov := alg1Run_covers_plyPoly O n plyPoly stayOutPoly 2 0 (1 / 2) 0 0
    (by norm_num : (0 : ℝ) < 1 / 2) (le_refl 0) hsuc 0 (by rw [hmin]) (by rw [hmax]; norm_num)
  exact ⟨hsuc, hfeas, hle3, hcov⟩

/-! ### Section 3: Seam-Design Tree Beam Search -/

/-- Node of the multi-ply seam-design search tree (`method.tex:183–185, 193–198`): a per-ply seam
count vector `numSeams` paired with a linear branch choice `branch`. -/
structure SeamSearchNode (m sCount : ℕ) (vCount : Fin m → ℕ) where
  /-- Per-ply seam counts at this tree node. -/
  numSeams : Fin m → ℕ
  /-- Linear branch subdomain choice at `numSeams`. -/
  branch : SeamBranchChoice m sCount vCount numSeams

/-- Canonical list key injecting `SeamSearchNode` into `List ℕ` for total ordering. -/
noncomputable def seamSearchNodeListKey {m sCount : ℕ} {vCount : Fin m → ℕ}
    (u : SeamSearchNode m sCount vCount) : List ℕ :=
  let _ : Fintype (SeamBranchChoice m sCount vCount u.numSeams) := Fintype.ofFinite _
  List.ofFn u.numSeams ++
    [(Fintype.equivFin (SeamBranchChoice m sCount vCount u.numSeams) u.branch).val]

theorem seamSearchNodeListKey_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    (u : SeamSearchNode m sCount vCount) :
    seamSearchNodeListKey u =
      let _ : Fintype (SeamBranchChoice m sCount vCount u.numSeams) := Fintype.ofFinite _
      List.ofFn u.numSeams ++
        [(Fintype.equivFin (SeamBranchChoice m sCount vCount u.numSeams) u.branch).val] := by
  rfl

theorem seamSearchNodeListKey_injective (m sCount : ℕ) (vCount : Fin m → ℕ) :
    Function.Injective (seamSearchNodeListKey (m := m) (sCount := sCount) (vCount := vCount)) := by
  intro a b h
  dsimp [seamSearchNodeListKey] at h
  have hlen : (List.ofFn a.numSeams).length = (List.ofFn b.numSeams).length := by simp
  obtain ⟨hfst, hsnd⟩ := List.append_inj h hlen
  have hnum : a.numSeams = b.numSeams := List.ofFn_injective hfst
  cases a with | mk na ba =>
  cases b with | mk nb bb =>
  dsimp at hnum
  subst hnum
  let _ : Fintype (SeamBranchChoice m sCount vCount na) := Fintype.ofFinite _
  simp only [List.cons.injEq, and_true] at hsnd
  have heqv : Fintype.equivFin (SeamBranchChoice m sCount vCount na) ba =
      Fintype.equivFin (SeamBranchChoice m sCount vCount na) bb := Fin.ext hsnd
  exact congrArg (SeamSearchNode.mk na) ((Fintype.equivFin _).injective heqv)

noncomputable instance instLinearOrderSeamSearchNode (m sCount : ℕ) (vCount : Fin m → ℕ) :
    LinearOrder (SeamSearchNode m sCount vCount) :=
  let _ := Classical.decEq (SeamSearchNode m sCount vCount)
  LinearOrder.lift' seamSearchNodeListKey (seamSearchNodeListKey_injective m sCount vCount)

/-- Root node of the seam-design search tree (`numSeams = 0`). -/
def seamRootNode (m sCount : ℕ) (vCount : Fin m → ℕ) : SeamSearchNode m sCount vCount where
  numSeams := fun _ ↦ 0
  branch := ⟨fun s₁ ↦ Fin.elim0 s₁.2, fun s₁ ↦ Fin.elim0 s₁.2, fun _ i ↦ Fin.elim0 i,
    fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩

theorem seamRootNode_def (m sCount : ℕ) (vCount : Fin m → ℕ) :
    seamRootNode m sCount vCount =
      ⟨fun _ ↦ 0, ⟨fun s₁ ↦ Fin.elim0 s₁.2, fun s₁ ↦ Fin.elim0 s₁.2, fun _ i ↦ Fin.elim0 i,
        fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩⟩ := by rfl

/-- Children of a seam-design tree node `u`: all feasible one-seam extensions
`(Function.update u.numSeams j (u.numSeams j + 1), σ')` across plies `j : Fin m` and linear
branch choices `σ'`. -/
noncomputable def seamChildren {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (u : SeamSearchNode m sCount vCount) :
    Finset (SeamSearchNode m sCount vCount) := by
  classical
  exact
    if (branchSubdomain u.numSeams O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin u.branch).Nonempty then
      (Finset.univ : Finset (Fin m)).biUnion fun j ↦
        let numSeams' := Function.update u.numSeams j (u.numSeams j + 1)
        let _ : Fintype (SeamBranchChoice m sCount vCount numSeams') := Fintype.ofFinite _
        (Finset.univ.filter fun σ' : SeamBranchChoice m sCount vCount numSeams' ↦
          (branchSubdomain numSeams' O n plyPoly stayOutPoly ws wl wMin
            xFlimMin xSmallMin σ').Nonempty).image (fun σ' ↦ ⟨numSeams', σ'⟩)
    else
      ∅

theorem seamChildren_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (u : SeamSearchNode m sCount vCount) :
    seamChildren O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u =
      @ite _ (branchSubdomain u.numSeams O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin u.branch).Nonempty (Classical.propDecidable _)
        ((Finset.univ : Finset (Fin m)).biUnion fun j ↦
          let numSeams' := Function.update u.numSeams j (u.numSeams j + 1)
          let _ : Fintype (SeamBranchChoice m sCount vCount numSeams') :=
            @Fintype.ofFinite _ (by classical infer_instance)
          (@Finset.filter _ (fun σ' : SeamBranchChoice m sCount vCount numSeams' ↦
            (branchSubdomain numSeams' O n plyPoly stayOutPoly ws wl wMin
              xFlimMin xSmallMin σ').Nonempty) (fun _ ↦ Classical.propDecidable _)
            Finset.univ).image (fun σ' ↦ ⟨numSeams', σ'⟩))
        ∅ := by
  classical
  rfl

/-- Local LP optimal cost `endpointCoverageObjective` on node `u`'s linear branch subdomain. -/
noncomputable def seamNodeCost {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (u : SeamSearchNode m sCount vCount) : ℝ := by
  classical
  exact
    if hne : (branchSubdomain u.numSeams O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin u.branch).Nonempty then
      endpointCoverageObjective (Classical.choose
        (exists_isLeast_endpointCoverageObjective_on_branch
          u.numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u.branch hne))
    else
      0

theorem seamNodeCost_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (u : SeamSearchNode m sCount vCount) :
    seamNodeCost O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u =
      @dite _ (branchSubdomain u.numSeams O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin u.branch).Nonempty (Classical.propDecidable _)
        (fun hne ↦ endpointCoverageObjective (Classical.choose
          (exists_isLeast_endpointCoverageObjective_on_branch
            u.numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u.branch hne)))
        (fun _ ↦ 0) := by
  rcases u with ⟨numSeams, branch⟩
  classical
  rfl

/-- Every node reached in the seam-design exhaustive or beam frontier represents a nonempty
feasible LP branch `IsPolyhedralStayOutFeasible` attaining `seamNodeCost`. -/
theorem seamSearch_node_feasible {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (k : ℕ) {u : SeamSearchNode m sCount vCount}
    (hu : u ∈ exhaustiveFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin xFlimMin
      xSmallMin) (seamRootNode m sCount vCount) k) :
    ∃ xOpt ∈ branchSubdomain u.numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
        u.branch,
      IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin xOpt ∧
      IsLeast (endpointCoverageObjective '' branchSubdomain u.numSeams O n plyPoly stayOutPoly
        ws wl wMin xFlimMin xSmallMin u.branch) (endpointCoverageObjective xOpt) ∧
      endpointCoverageObjective xOpt =
        seamNodeCost O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u := by
  classical
  have hne : (branchSubdomain u.numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin u.branch).Nonempty := by
    induction k generalizing u with
    | zero =>
        rw [exhaustiveFrontier_zero, Finset.mem_singleton] at hu
        subst hu
        refine ⟨fun _ _ ↦ 0, ?_⟩
        rw [mem_branchSubdomain_iff]
        refine ⟨fun _ i ↦ Fin.elim0 i, fun s₁ ↦ Fin.elim0 s₁.2, fun s₁ ↦ Fin.elim0 s₁.2,
          fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i,
          fun _ _ ↦ le_refl 0, fun _ ↦ rfl⟩
    | succ k _ =>
        rw [exhaustiveFrontier_succ, Finset.mem_biUnion] at hu
        obtain ⟨v, _, huv⟩ := hu
        dsimp [seamChildren] at huv
        split_ifs at huv with hv
        · rw [Finset.mem_biUnion] at huv
          obtain ⟨j, _, hmem⟩ := huv
          rw [Finset.mem_image] at hmem
          obtain ⟨σ', hσ', rfl⟩ := hmem
          rw [Finset.mem_filter] at hσ'
          exact hσ'.2
        · simp at huv
  let xOpt := Classical.choose (exists_isLeast_endpointCoverageObjective_on_branch
    u.numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u.branch hne)
  have hxSpec := Classical.choose_spec (exists_isLeast_endpointCoverageObjective_on_branch
    u.numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin u.branch hne)
  refine ⟨xOpt, hxSpec.1, mem_polyhedralFeasibleSet_iff.mp
    (branchSubdomain_subset_polyhedralFeasibleSet _ O n plyPoly stayOutPoly
      ws wl wMin xFlimMin xSmallMin u.branch hxSpec.1), hxSpec.2, ?_⟩
  dsimp [seamNodeCost]
  simp [hne, xOpt]

/-- Beam search over the seam-design search tree coincides identically with exhaustive breadth-first
search up to depth `d` whenever every generation `k ≤ d` has cardinality at most `B`. -/
theorem seamBeamFrontier_eq_exhaustiveFrontier {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (B d : ℕ)
    (hcap : ∀ k ≤ d, (exhaustiveFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin) (seamRootNode m sCount vCount) k).card ≤ B) :
    ∀ k ≤ d, beamFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin)
      (beamPrune (seamNodeCost O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin) B)
      (seamRootNode m sCount vCount) k =
      exhaustiveFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin)
        (seamRootNode m sCount vCount) k :=
  beamFrontier_beamPrune_eq_exhaustiveFrontier _ _ _ B d hcap

/-- Beam width `10000` specialization (`results.tex:40–42`) on the seam-design search tree. -/
theorem seamBeamFrontier_tenThousand_eq_exhaustiveFrontier {m sCount : ℕ} {vCount : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (d : ℕ)
    (hcap : ∀ k ≤ d, (exhaustiveFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin) (seamRootNode m sCount vCount) k).card ≤ 10000) :
    ∀ k ≤ d, beamFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin)
      (beamPrune (seamNodeCost O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin) 10000)
      (seamRootNode m sCount vCount) k =
      exhaustiveFrontier (seamChildren O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin)
        (seamRootNode m sCount vCount) k :=
  seamBeamFrontier_eq_exhaustiveFrontier O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin
    10000 d hcap

/-- Finite-tree counterexample explaining why `results.tex:40–42`'s greedy (`B = 1`) match with
beam search (`B = 10000`) is an empirical property of the synthetic benchmark rather than a
universal tree identity: on a 2-step tree over `Fin 5` (`0 → {1, 2}`, `1 → {3}`, `2 → {4}`) with
costs `[0, 1, 2, 10, -10]`, greedy beam search (`B = 1`) prunes node `2` at depth `1` and reaches
only cost `10` at depth `2`, missing node `4` of cost `-10` retained by exhaustive / `B ≥ 2` beam
search. -/
theorem greedy_beam_one_suboptimal_example :
    let children : Fin 5 → Finset (Fin 5) := ![{1, 2}, {3}, {4}, ∅, ∅]
    let cost : Fin 5 → ℝ := ![0, 1, 2, 10, -10]
    (4 : Fin 5) ∈ exhaustiveFrontier children 0 2 ∧
      (4 : Fin 5) ∈ beamFrontier children (beamPrune cost 2) 0 2 ∧
      beamFrontier children (beamPrune cost 1) 0 2 = {3} ∧
      ∀ y ∈ beamFrontier children (beamPrune cost 1) 0 2, cost 4 < cost y := by
  intro children cost
  have hbeam1_1 : beamFrontier children (beamPrune cost 1) 0 1 = {1} := by
    rw [beamFrontier_succ, beamFrontier_zero]
    have hbi : ({0} : Finset (Fin 5)).biUnion children = {1, 2} := by decide
    rw [hbi]
    have hsub : beamPrune cost 1 {1, 2} ⊆ {1, 2} := beamPrune_subset cost 1 {1, 2}
    have hmin : ∃ x ∈ beamPrune cost 1 {1, 2}, ∀ y ∈ ({1, 2} : Finset (Fin 5)), cost x ≤ cost y :=
      exists_min_cost_mem_beamPrune cost (le_refl 1) (by decide)
    obtain ⟨x, hx, hle⟩ := hmin
    have hx_mem : x ∈ ({1, 2} : Finset (Fin 5)) := hsub hx
    have hx1 : x = 1 := by
      rcases Finset.mem_insert.mp hx_mem with rfl | hx2
      · rfl
      · rw [Finset.mem_singleton] at hx2
        subst hx2
        exfalso
        have := hle 1 (by decide)
        dsimp [cost] at this; norm_num at this
    subst hx1
    have hcard : (beamPrune cost 1 {1, 2}).card ≤ 1 := beamPrune_card_le cost 1 {1, 2}
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun z hz ↦ by
      by_contra hne
      have h2 : 2 ≤ (beamPrune cost 1 {1, 2}).card :=
        Finset.one_lt_card.mpr ⟨1, hx, z, hz, fun h ↦ hne h.symm⟩
      omega⟩
  have hbeam1_2 : beamFrontier children (beamPrune cost 1) 0 2 = {3} := by
    rw [beamFrontier_succ, hbeam1_1]
    have hbi : ({1} : Finset (Fin 5)).biUnion children = {3} := by decide
    rw [hbi]
    exact beamPrune_eq_self_of_card_le cost 1 (by decide)
  have hexh : (4 : Fin 5) ∈ exhaustiveFrontier children 0 2 := by
    rw [exhaustiveFrontier_succ, exhaustiveFrontier_succ, exhaustiveFrontier_zero]
    decide
  have hbeam2 : (4 : Fin 5) ∈ beamFrontier children (beamPrune cost 2) 0 2 := by
    have hcap : ∀ k ≤ 2, (exhaustiveFrontier children 0 k).card ≤ 2 := fun k hk ↦ by
      interval_cases k
      · simp
      · rw [exhaustiveFrontier_succ, exhaustiveFrontier_zero]; decide
      · rw [exhaustiveFrontier_succ, exhaustiveFrontier_succ, exhaustiveFrontier_zero]; decide
    rw [beamFrontier_beamPrune_eq_exhaustiveFrontier children cost 0 2 2 hcap 2 (le_refl 2)]
    exact hexh
  refine ⟨hexh, hbeam2, hbeam1_2, fun y hy ↦ ?_⟩
  rw [hbeam1_2, Finset.mem_singleton] at hy
  subst hy
  dsimp [cost]; norm_num

end Papers.arxiv_2502_04586
