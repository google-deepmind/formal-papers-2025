module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_19381.OrthantWedgeProjection

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Minimum-Length Segments Cut from the Nonnegative Orthant

Formalization under standard Lean axioms of Proposition 8 (`\label{dfl}`) and the counting and
uniqueness remark from Section 3 of Mushkarov–Nikolov (`arXiv:2502.19381v2`) for minimum-length
segments cut from $K = (\mathbb{R}_0^+)^n$:

* `exists_zero_coords_of_orthant_line_segment`: boundary coordinate extraction for segments cut
  from $K$ by 1-dimensional affine lines through $A \in \mathrm{int}(K)$.
* `min_segment_nonnegOrthant`, `prop_dfl`: Proposition 8 proving the minimal cut length
  $(a_1^{2/3} + a_2^{2/3})^{3/2}$ for $0 < a_1 \le a_2 \le \dots \le a_n$ ($n \ge 2$).
* `orthantMinSegmentLines`, `ncard_orthantMinSegmentLines_of_lt`,
  `ncard_orthantMinSegmentLines_of_eq`, `ncard_orthantMinSegmentLines_eq_one_iff`,
  `existsUnique_orthantMinSegmentLine_iff`: exact counting ($k - 1$ and $\binom{k}{2}$) and
  uniqueness ($a_2 < a_3$) of minimizing lines.

## Source correspondence

* Section 3 (`cone.tex`, lines 434–470, `arXiv:2502.19381v2`):
  Proposition 8 (`\label{dfl}`) and the counting/uniqueness remark (noting the proof display on
  lines 461–462 prints exponent $1/3$ for Proposition 8's $2/3$).

## Formalization notes

Minor typographical notes on `cone.tex` lines 458 and 461–462 are recorded in
`Papers/arxiv-2502.19381/README.md` under `Formalization Notes`.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_19381

/-! ### Minimum-length orthant cuts in higher dimensions -/

section OrthantMinimumCut

private lemma exists_neg_coord_of_segment_cut {n : ℕ} {A B C u : EuclideanSpace ℝ (Fin n)}
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hA : A ∈ ProperCone.nonnegOrthant (Fin n))
    (hA_l : A ∈ l) (hu_dir : u ∈ l.direction) (hu_ne : u ≠ 0)
    (hseg : (ProperCone.nonnegOrthant (Fin n) : Set _) ∩ (l : Set _) = segment ℝ B C) :
    (Finset.univ.filter (fun k : Fin n ↦ u.ofLp k < 0)).Nonempty := by
  by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
  refine not_ray_subset_segment A B C hu_ne fun t ht ↦ hseg.subset ⟨?_, ?_⟩
  · refine ProperCone.mem_nonnegOrthant_iff.mpr fun k ↦ ?_
    have hk : 0 ≤ u.ofLp k := not_lt.mp fun hlt ↦ by
      have : k ∈ (∅ : Finset (Fin n)) := hEmp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
      simp at this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [ProperCone.mem_nonnegOrthant_iff.mp hA k]
  · rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (l.direction.smul_mem t hu_dir) hA_l

/-- **Boundary-coordinate extraction for orthant line cuts**: if `A ∈ interior K` and a
1-dimensional affine line `l` through `A` cuts `K ∩ l = segment ℝ B C`, then `B ≠ C`, `0 ∉ l`,
`A ∈ openSegment ℝ B C`, and there exist `i ≠ j` with `B_i = 0` and `C_j = 0`; moreover, every
such pair satisfies the two-coordinate wedge projection inequality and rigidity
characterization. -/
theorem exists_zero_coords_of_orthant_line_segment {n : ℕ}
    {A B C : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hl_dim : Module.finrank ℝ l.direction = 1) (hA_mem : A ∈ l)
    (hseg : (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
      (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C) :
    B ≠ C ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l ∧ A ∈ openSegment ℝ B C ∧
      (∃ i j : Fin n, i ≠ j ∧ B.ofLp i = 0 ∧ C.ofLp j = 0) ∧
      ∀ (i j : Fin n), B.ofLp i = 0 → C.ofLp j = 0 →
        ∃ hij : i ≠ j,
          orthantTwoCoordWedge n i j ∩ (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C ∧
          (A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
            dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ∧
          dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ≤ dist B C ∧
          ((A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = dist B C ↔
            l = orthantPlanarMinLine n A i j hij) := by
  have hA_pos := ProperCone.mem_interior_nonnegOrthant_iff.mp hA
  obtain ⟨u, hu_dir, hu_ne, hl_mk⟩ := exists_dir_mk'_of_finrank_one hl_dim hA_mem
  have hS_neg := exists_neg_coord_of_segment_cut (interior_subset hA) hA_mem hu_dir hu_ne hseg
  have hS_pos : (Finset.univ.filter (fun k : Fin n ↦ 0 < u.ofLp k)).Nonempty := by
    obtain ⟨k, hk⟩ := exists_neg_coord_of_segment_cut (interior_subset hA) hA_mem
      (l.direction.neg_mem hu_dir) (neg_ne_zero.mpr hu_ne) hseg
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
      simpa using (Finset.mem_filter.mp hk).2⟩⟩
  obtain ⟨ht₁_neg, ht₂_pos, ⟨i₁, _, _, hi₁_0⟩, ⟨j₁, _, _, hj₁_0⟩, hseg_int⟩ :=
    orthant_line_cut_interval hA hS_pos hS_neg
  rw [← hl_mk] at hseg_int
  set t₁ := (Finset.univ.filter (fun k : Fin n ↦ 0 < u.ofLp k)).sup' hS_pos
    (fun k ↦ -A.ofLp k / u.ofLp k)
  set t₂ := (Finset.univ.filter (fun k : Fin n ↦ u.ofLp k < 0)).inf' hS_neg
    (fun k ↦ -A.ofLp k / u.ofLp k)
  have hA_openPQ : A ∈ openSegment ℝ (A + t₁ • u) (A + t₂ • u) := by
    have hdiff : 0 < t₂ - t₁ := by linarith
    refine ⟨t₂ / (t₂ - t₁), -t₁ / (t₂ - t₁), div_pos ht₂_pos hdiff,
      div_pos (neg_pos.mpr ht₁_neg) hdiff, by field_simp [hdiff.ne']; ring, ?_⟩
    calc (t₂ / (t₂ - t₁)) • (A + t₁ • u) + (-t₁ / (t₂ - t₁)) • (A + t₂ • u)
        = (t₂ / (t₂ - t₁) + -t₁ / (t₂ - t₁)) • A +
            ((t₂ / (t₂ - t₁)) * t₁ + (-t₁ / (t₂ - t₁)) * t₂) • u := by module
      _ = A := by
            rw [show t₂ / (t₂ - t₁) + -t₁ / (t₂ - t₁) = 1 by field_simp [hdiff.ne']; ring,
              show (t₂ / (t₂ - t₁)) * t₁ + (-t₁ / (t₂ - t₁)) * t₂ = 0 by
                field_simp [hdiff.ne']; ring, one_smul, zero_smul, add_zero]
  have hswap := eq_or_eq_swap_of_segment_eq (hseg_int.symm.trans hseg)
  have hex_ij : ∃ i j : Fin n, B.ofLp i = 0 ∧ C.ofLp j = 0 :=
    hswap.elim (fun ⟨h1, h2⟩ ↦ ⟨i₁, j₁, h1 ▸ hi₁_0, h2 ▸ hj₁_0⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨j₁, i₁, h1 ▸ hj₁_0, h2 ▸ hi₁_0⟩)
  have hA_openBC : A ∈ openSegment ℝ B C :=
    hswap.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hA_openPQ)
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ openSegment_symm ℝ (A + t₁ • u) (A + t₂ • u) ▸ hA_openPQ)
  have hB_l : B ∈ l := (hseg.symm.subset (left_mem_segment ℝ B C)).2
  have hC_l : C ∈ l := (hseg.symm.subset (right_mem_segment ℝ B C)).2
  have hforall : ∀ (i j : Fin n), B.ofLp i = 0 → C.ofLp j = 0 →
      ∃ hij : i ≠ j,
        orthantTwoCoordWedge n i j ∩ (l : Set _) = segment ℝ B C ∧
        (A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
          dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ∧
        dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ≤ dist B C ∧
        ((A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = dist B C ↔
          l = orthantPlanarMinLine n A i j hij) := by
    intro i j hBi hCj; rcases hA_openBC with ⟨a, b, ha, hb, _, hAbc⟩
    have hAi_eq : A.ofLp i = b * C.ofLp i := by
      simpa [hBi] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hAbc.symm
    have hAj_eq : A.ofLp j = a * B.ofLp j := by
      simpa [hCj] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) hAbc.symm
    have hCi_pos : 0 < C.ofLp i := by nlinarith [hA_pos i]
    have hBj_pos : 0 < B.ofLp j := by nlinarith [hA_pos j]
    have hij : i ≠ j := fun hEq ↦ by subst hEq; linarith
    have hl_span := eq_affineSpan_pair_of_finrank_one hl_dim hB_l hC_l
      (fun hEq ↦ by subst hEq; linarith)
    have hwedge_seg : orthantTwoCoordWedge n i j ∩ (l : Set _) = segment ℝ B C := by
      refine Subset.antisymm ?_
        (hseg ▸ inter_subset_inter_left _ (nonnegOrthant_subset_orthantTwoCoordWedge n i j))
      rintro x ⟨hxW, hxl⟩
      have hmem := l.vsub_mem_direction hxl hB_l
      rw [hl_span, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton,
        vsub_eq_sub, vsub_eq_sub] at hmem
      rcases hmem with ⟨s, hs_eq⟩
      have hx_eq : x = (1 + s) • B + (-s) • C := by
        calc x = B + (x - B) := by abel
          _ = B + s • (B - C) := by rw [← hs_eq]
          _ = (1 + s) • B + (-s) • C := by module
      rw [mem_orthantTwoCoordWedge_iff, hx_eq] at hxW
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBi, hCj] at hxW
      refine (segment_eq_image ℝ B C).symm ▸ ⟨-s, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      dsimp only; rw [sub_neg_eq_add]; exact hx_eq.symm
    have hw := (min_segment_orthantTwoCoordWedge hij (hA_pos i) (hA_pos j)).1
      l B C hl_dim hA_mem hwedge_seg
    exact ⟨hij, hwedge_seg, hw.2.2.1, hw.2.2.2.1,
      ⟨fun hEq ↦ hw.2.2.2.2.2.mp hEq.symm, fun hEq ↦ (hw.2.2.2.2.2.mpr hEq).symm⟩⟩
  obtain ⟨i₀, j₀, hBi₀, hCj₀⟩ := hex_ij
  obtain ⟨hij₀, hwedge₀, _⟩ := hforall i₀ j₀ hBi₀ hCj₀
  have hw₀ := (min_segment_orthantTwoCoordWedge hij₀ (hA_pos i₀) (hA_pos j₀)).1
    l B C hl_dim hA_mem hwedge₀
  exact ⟨hw₀.1, hw₀.2.1, hA_openBC, ⟨i₀, j₀, hij₀, hBi₀, hCj₀⟩, hforall⟩

private lemma min_pair_rpow_le_and_eq_iff {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) {i j : Fin n} (hij : i < j) :
    let L₀ := (A.ofLp ⟨0, by omega⟩ ^ (2 / 3 : ℝ) + A.ofLp ⟨1, by omega⟩ ^ (2 / 3 : ℝ)) ^
      (3 / 2 : ℝ)
    let L := (A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
    L₀ ≤ L ∧ (L = L₀ ↔ A.ofLp i = A.ofLp ⟨0, by omega⟩ ∧ A.ofLp j = A.ofLp ⟨1, by omega⟩) := by
  let z₀ : Fin n := ⟨0, by omega⟩; let z₁ : Fin n := ⟨1, by omega⟩
  have ha0 : A.ofLp z₀ ≤ A.ofLp i := hmono (Fin.le_def.mpr (Nat.zero_le i.1))
  have ha1 : A.ofLp z₁ ≤ A.ofLp j :=
    hmono (Fin.le_def.mpr (by have := Fin.lt_def.mp hij; dsimp [z₁]; omega))
  have ha1_pos : 0 < A.ofLp z₁ :=
    hpos.trans_le (hmono (Fin.le_def.mpr (by dsimp [z₀, z₁]; omega)))
  have hr0 := Real.rpow_le_rpow hpos.le ha0 (by positivity : (0 : ℝ) ≤ 2 / 3)
  have hr1 := Real.rpow_le_rpow ha1_pos.le ha1 (by positivity : (0 : ℝ) ≤ 2 / 3)
  have hs_pos : 0 < A.ofLp z₀ ^ (2 / 3 : ℝ) + A.ofLp z₁ ^ (2 / 3 : ℝ) := by positivity
  refine ⟨Real.rpow_le_rpow hs_pos.le (add_le_add hr0 hr1) (by positivity),
    ⟨fun hEq ↦ ?_, fun ⟨hi_eq, hj_eq⟩ ↦ by rw [hi_eq, hj_eq]⟩⟩
  have hsum_eq : A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ) =
      A.ofLp z₀ ^ (2 / 3 : ℝ) + A.ofLp z₁ ^ (2 / 3 : ℝ) := by_contra fun hne ↦
    (Real.rpow_lt_rpow hs_pos.le (lt_of_le_of_ne (add_le_add hr0 hr1) (Ne.symm hne))
      (by positivity : (0 : ℝ) < 3 / 2)).ne' hEq
  refine ⟨?_, ?_⟩ <;> by_contra hne
  · exact (Real.rpow_lt_rpow hpos.le (lt_of_le_of_ne ha0 (Ne.symm hne))
      (by positivity : (0 : ℝ) < 2 / 3)).ne' (by linarith)
  · exact (Real.rpow_lt_rpow ha1_pos.le (lt_of_le_of_ne ha1 (Ne.symm hne))
      (by positivity : (0 : ℝ) < 2 / 3)).ne' (by linarith)

/-- **Minimum-length segment cut from the nonnegative orthant in $\mathbb{R}^n$**: for $2 \le n$
and $A = (a_0, \dots, a_{n-1})$ with $0 < a_0 \le a_1 \le \dots \le a_{n-1}$, the minimum length
of a segment cut from `ProperCone.nonnegOrthant (Fin n)` by a 1-dimensional affine line through
`A` is `(a_0 ^ (2 / 3) + a_1 ^ (2 / 3)) ^ (3 / 2)`. -/
theorem min_segment_nonnegOrthant {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) :
    let K := ProperCone.nonnegOrthant (Fin n)
    let L : ℝ := (A.ofLp ⟨0, by omega⟩ ^ (2 / 3 : ℝ) + A.ofLp ⟨1, by omega⟩ ^ (2 / 3 : ℝ)) ^
      (3 / 2 : ℝ)
    (∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B C : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l.direction = 1 → A ∈ l →
      (K : Set (EuclideanSpace ℝ (Fin n))) ∩ (l : Set (EuclideanSpace ℝ (Fin n))) =
        segment ℝ B C →
      B ≠ C ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l ∧ L ≤ dist B C) ∧
    ∃ (l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B₀ C₀ : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l₀.direction = 1 ∧ A ∈ l₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l₀ ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ∩ (l₀ : Set (EuclideanSpace ℝ (Fin n))) =
        segment ℝ B₀ C₀ ∧ B₀ ≠ C₀ ∧ dist B₀ C₀ = L := by
  have hA_int : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun k ↦
      hpos.trans_le (hmono (Fin.le_def.mpr (Nat.zero_le k.1)))
  refine ⟨fun l B C hl_dim hA_mem hseg ↦ ?_, ?_⟩
  · obtain ⟨hBC, h0_l, _, ⟨i, j, hij, hBi, hCj⟩, hforall⟩ :=
      exists_zero_coords_of_orthant_line_segment hA_int hl_dim hA_mem hseg
    obtain ⟨_, _, hle1, hle2, _⟩ := hforall i j hBi hCj
    refine ⟨hBC, h0_l, ?_⟩
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · exact (min_pair_rpow_le_and_eq_iff hn hpos hmono hij_lt).1.trans (hle1.trans hle2)
    · have hcomm : (A.ofLp j ^ (2 / 3 : ℝ) + A.ofLp i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
          (A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by rw [add_comm]
      exact (min_pair_rpow_le_and_eq_iff hn hpos hmono hji_lt).1.trans (hcomm ▸ hle1.trans hle2)
  · let i₀ : Fin n := ⟨0, by omega⟩; let j₀ : Fin n := ⟨1, by omega⟩
    have hij₀ : i₀ ≠ j₀ := Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega)
    have ha1_pos : 0 < A.ofLp j₀ :=
      hpos.trans_le (hmono (Fin.le_def.mpr (by dsimp [i₀, j₀]; omega)))
    obtain ⟨hl₀_dim, hA_l₀, h0_l₀, B₀, C₀, _, hBC₀, hdist₀, hK_sub⟩ :=
      (min_segment_orthantTwoCoordWedge hij₀ hpos ha1_pos).2
    exact ⟨orthantPlanarMinLine n A i₀ j₀ hij₀, B₀, C₀, hl₀_dim, hA_l₀, h0_l₀,
      (hK_sub (interior_subset hA_int)).2, hBC₀, hdist₀⟩

/-- Alias of `min_segment_nonnegOrthant` corresponding to Proposition 8 (`\label{dfl}`). -/
theorem prop_dfl {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) :
    let K := ProperCone.nonnegOrthant (Fin n)
    let L : ℝ := (A.ofLp ⟨0, by omega⟩ ^ (2 / 3 : ℝ) + A.ofLp ⟨1, by omega⟩ ^ (2 / 3 : ℝ)) ^
      (3 / 2 : ℝ)
    (∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B C : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l.direction = 1 → A ∈ l →
      (K : Set (EuclideanSpace ℝ (Fin n))) ∩ (l : Set (EuclideanSpace ℝ (Fin n))) =
        segment ℝ B C →
      B ≠ C ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l ∧ L ≤ dist B C) ∧
    ∃ (l₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B₀ C₀ : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l₀.direction = 1 ∧ A ∈ l₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l₀ ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) ∩ (l₀ : Set (EuclideanSpace ℝ (Fin n))) =
        segment ℝ B₀ C₀ ∧ B₀ ≠ C₀ ∧ dist B₀ C₀ = L :=
  min_segment_nonnegOrthant hn hpos hmono

end OrthantMinimumCut

/-! ### Exact counting and uniqueness of minimal-segment lines -/

section CountingAndUniqueness

/-- The set of 1-dimensional affine lines through `A` cutting a segment of minimal length
`(A_0 ^ (2 / 3) + A_1 ^ (2 / 3)) ^ (3 / 2)` from `ProperCone.nonnegOrthant (Fin n)`. -/
def orthantMinSegmentLines (n : ℕ) (hn : 2 ≤ n) (A : EuclideanSpace ℝ (Fin n)) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :=
  {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) |
    Module.finrank ℝ l.direction = 1 ∧ A ∈ l ∧ ∃ B C : EuclideanSpace ℝ (Fin n),
      (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
        (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C ∧
      dist B C = (A.ofLp ⟨0, by omega⟩ ^ (2 / 3 : ℝ) + A.ofLp ⟨1, by omega⟩ ^ (2 / 3 : ℝ)) ^
        (3 / 2 : ℝ)}

/-- Definitional unfolding of `orthantMinSegmentLines`. -/
lemma orthantMinSegmentLines_def (n : ℕ) (hn : 2 ≤ n) (A : EuclideanSpace ℝ (Fin n)) :
    orthantMinSegmentLines n hn A =
      {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) |
        Module.finrank ℝ l.direction = 1 ∧ A ∈ l ∧ ∃ B C : EuclideanSpace ℝ (Fin n),
          (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
            (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C ∧
          dist B C = (A.ofLp ⟨0, by omega⟩ ^ (2 / 3 : ℝ) + A.ofLp ⟨1, by omega⟩ ^ (2 / 3 : ℝ)) ^
            (3 / 2 : ℝ)} := by rfl

@[simp, grind =]
lemma mem_orthantMinSegmentLines_iff {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} :
    l ∈ orthantMinSegmentLines n hn A ↔
      Module.finrank ℝ l.direction = 1 ∧ A ∈ l ∧ ∃ B C : EuclideanSpace ℝ (Fin n),
        (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
          (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C ∧
        dist B C = (A.ofLp ⟨0, by omega⟩ ^ (2 / 3 : ℝ) + A.ofLp ⟨1, by omega⟩ ^ (2 / 3 : ℝ)) ^
          (3 / 2 : ℝ) := by rw [orthantMinSegmentLines_def]; rfl

/-- Exact pair characterization of `orthantMinSegmentLines` for monotone positive coordinates. -/
theorem mem_orthantMinSegmentLines_iff_exists_pair {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp)
    {l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} :
    l ∈ orthantMinSegmentLines n hn A ↔
      ∃ (i j : Fin n) (hij : i < j),
        A.ofLp i = A.ofLp ⟨0, by omega⟩ ∧ A.ofLp j = A.ofLp ⟨1, by omega⟩ ∧
          l = orthantPlanarMinLine n A i j hij.ne := by
  have hA_int : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun k ↦
      hpos.trans_le (hmono (Fin.le_def.mpr (Nat.zero_le k.1)))
  have hA_pos := ProperCone.mem_interior_nonnegOrthant_iff.mp hA_int
  rw [mem_orthantMinSegmentLines_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hl_dim, hA_mem, B, C, hseg, hdist⟩
    obtain ⟨_, _, _, ⟨i', j', hij', hBi', hCj'⟩, hforall⟩ :=
      exists_zero_coords_of_orthant_line_segment hA_int hl_dim hA_mem hseg
    obtain ⟨hij_ne, _, hle1, hle2, hiff_eq⟩ := hforall i' j' hBi' hCj'
    rcases lt_or_gt_of_ne hij' with hij_lt | hji_lt
    · have hp := min_pair_rpow_le_and_eq_iff hn hpos hmono hij_lt
      have hL := le_antisymm (hle1.trans hle2) (hdist ▸ hp.1)
      obtain ⟨hi_eq, hj_eq⟩ := hp.2.mp (hL.trans hdist)
      exact ⟨i', j', hij_lt, hi_eq, hj_eq, hiff_eq.mp hL⟩
    · have hp := min_pair_rpow_le_and_eq_iff hn hpos hmono hji_lt
      have hcomm : (A.ofLp j' ^ (2 / 3 : ℝ) + A.ofLp i' ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
          (A.ofLp i' ^ (2 / 3 : ℝ) + A.ofLp j' ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by rw [add_comm]
      have hL := le_antisymm (hle1.trans hle2) (hdist ▸ hcomm ▸ hp.1)
      obtain ⟨hj_eq, hi_eq⟩ := hp.2.mp (hcomm.trans (hL.trans hdist))
      exact ⟨j', i', hji_lt, hj_eq, hi_eq, by
        rw [hiff_eq.mp hL, orthantPlanarMinLine_comm hij_ne (hA_pos i') (hA_pos j')]⟩
  · rintro ⟨i, j, hij, hi_eq, hj_eq, rfl⟩
    obtain ⟨hl_dim, hA_mem, _, B₀, C₀, _, _, hdist₀, hK_sub⟩ :=
      (min_segment_orthantTwoCoordWedge hij.ne (hA_pos i) (hA_pos j)).2
    exact ⟨hl_dim, hA_mem, B₀, C₀, (hK_sub (interior_subset hA_int)).2,
      by rw [hdist₀, hi_eq, hj_eq]⟩

private lemma orthantPlanarMinLine_support_iff {n : ℕ} {A : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} (hij : i ≠ j) (hi : 0 < A.ofLp i) (hj : 0 < A.ofLp j) (m : Fin n) :
    (∃ v ∈ (orthantPlanarMinLine n A i j hij).direction, v.ofLp m ≠ 0) ↔ m = i ∨ m = j := by
  let l₀ := orthantPlanarMinLine n A i j hij
  obtain ⟨_, hA_l₀, _, B₀, C₀, hseg₀, hBC₀, _, _⟩ :=
    (min_segment_orthantTwoCoordWedge hij hi hj).2
  refine ⟨fun ⟨v, hv_dir, hvm⟩ ↦ by_contra fun hnot ↦ by
      push Not at hnot
      have hle := AffineSubspace.direction_le (orthantPlanarMinLine_le_plane n A i j hij) hv_dir
      rw [direction_orthantCoordPlane, mem_orthantCoordSpan_iff] at hle
      exact hvm (hle m hnot.1 hnot.2),
    fun hm ↦ ?_⟩
  let v₀ := B₀ - C₀
  have hv₀_dir : v₀ ∈ l₀.direction :=
    l₀.vsub_mem_direction (hseg₀.symm.subset (left_mem_segment ℝ B₀ C₀)).2
      (hseg₀.symm.subset (right_mem_segment ℝ B₀ C₀)).2
  have hno_nonneg : ∀ w ∈ l₀.direction, w ≠ 0 → ¬(0 ≤ w.ofLp i ∧ 0 ≤ w.ofLp j) :=
    fun w hw hne ⟨hwi, hwj⟩ ↦ not_ray_subset_segment A B₀ C₀ hne fun t ht ↦ hseg₀.subset
      ⟨(mem_orthantTwoCoordWedge_iff).mpr
        ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith,
          by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
        by
          rw [add_comm]
          exact AffineSubspace.vadd_mem_of_mem_direction (l₀.direction.smul_mem t hw) hA_l₀⟩
  refine ⟨v₀, hv₀_dir, fun h0 ↦ ?_⟩
  have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr hBC₀
  rcases hm with rfl | rfl
  · rcases le_or_gt 0 (v₀.ofLp j) with h | h
    · exact hno_nonneg v₀ hv₀_dir hv₀_ne ⟨h0.ge, h⟩
    · exact hno_nonneg (-v₀) (l₀.direction.neg_mem hv₀_dir) (neg_ne_zero.mpr hv₀_ne)
        ⟨by simp [h0], by simp; linarith⟩
  · rcases le_or_gt 0 (v₀.ofLp i) with h | h
    · exact hno_nonneg v₀ hv₀_dir hv₀_ne ⟨h, h0.ge⟩
    · exact hno_nonneg (-v₀) (l₀.direction.neg_mem hv₀_dir) (neg_ne_zero.mpr hv₀_ne)
        ⟨by simp; linarith, by simp [h0]⟩

/-- Injectivity of `(i, j) ↦ orthantPlanarMinLine n A i j _` on ordered pairs `i < j` when
`A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _)`. -/
theorem orthantPlanarMinLine_injOn {n : ℕ} {A : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    {i j i' j' : Fin n} (hij : i < j) (hij' : i' < j')
    (hEq : orthantPlanarMinLine n A i j hij.ne = orthantPlanarMinLine n A i' j' hij'.ne) :
    i = i' ∧ j = j' := by
  have hpos := ProperCone.mem_interior_nonnegOrthant_iff.mp hA
  have hset : ∀ m : Fin n, (m = i ∨ m = j) ↔ (m = i' ∨ m = j') := fun m ↦ by
    rw [← orthantPlanarMinLine_support_iff hij.ne (hpos i) (hpos j) m,
      ← orthantPlanarMinLine_support_iff hij'.ne (hpos i') (hpos j') m, hEq]
  rcases (hset i).mp (Or.inl rfl) with rfl | rfl
  · refine ⟨rfl, ?_⟩
    rcases (hset j).mp (Or.inr rfl) with rfl | rfl
    · exact absurd hij (lt_irrefl _)
    · rfl
  · rcases (hset i').mpr (Or.inl rfl) with rfl | rfl
    · exact absurd hij' (lt_irrefl _)
    · exact absurd (hij.trans hij') (lt_irrefl _)

private noncomputable def orthantMinPairFinset (n : ℕ) (hn : 2 ≤ n)
    (A : EuclideanSpace ℝ (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ A.ofLp p.1 = A.ofLp ⟨0, by omega⟩ ∧ A.ofLp p.2 = A.ofLp ⟨1, by omega⟩

private lemma finite_and_ncard_orthantMinSegmentLines {n : ℕ} (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) :
    (orthantMinSegmentLines n hn A).Finite ∧
      (orthantMinSegmentLines n hn A).ncard = (orthantMinPairFinset n hn A).card := by
  classical
  have hA_int : A ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set _) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun k ↦
      hpos.trans_le (hmono (Fin.le_def.mpr (Nat.zero_le k.1)))
  let φ : Fin n × Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := fun p ↦
    if h : p.1 < p.2 then orthantPlanarMinLine n A p.1 p.2 h.ne else ⊥
  have hS_eq : orthantMinSegmentLines n hn A =
      ((orthantMinPairFinset n hn A).image φ : Set _) := by
    ext l
    rw [mem_orthantMinSegmentLines_iff_exists_pair hn hpos hmono, Finset.coe_image, mem_image]
    refine ⟨fun ⟨i, j, hij, hi0, hj1, hEq⟩ ↦ ⟨(i, j), Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hi0, hj1⟩), by simp [φ, hij, hEq]⟩, ?_⟩
    rintro ⟨⟨i, j⟩, hp, rfl⟩
    obtain ⟨_, hij, hi0, hj1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact ⟨i, j, hij, hi0, hj1, by simp [φ, hij]⟩
  have hinj : Set.InjOn φ (orthantMinPairFinset n hn A : Set _) := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' hφ
    obtain ⟨_, hij, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨_, hij', _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
    simp only [φ, hij, hij', ↓reduceDIte] at hφ
    obtain ⟨rfl, rfl⟩ := orthantPlanarMinLine_injOn hA_int hij hij' hφ; rfl
  rw [hS_eq]; exact ⟨Finset.finite_toSet _, (Set.ncard_coe_finset _).trans
    (Finset.card_image_of_injOn hinj)⟩

/-- `orthantMinSegmentLines n hn A` is finite whenever `0 < A_0` and `Monotone A.ofLp`. -/
theorem finite_orthantMinSegmentLines {n : ℕ} (hn : 2 ≤ n) {A : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) :
    (orthantMinSegmentLines n hn A).Finite :=
  (finite_and_ncard_orthantMinSegmentLines hn hpos hmono).1

/-- **Counting formula when $a_1 < a_2 = \dots = a_k$**: for $3 \le n$ and $2 \le k \le n$, if
$A_0 < A_1 = A_{k-1}$ and $A_1 < A_m$ for all $m \ge k$, there are `k - 1` lines through `A`
cutting segments of minimal length from `ProperCone.nonnegOrthant (Fin n)`. -/
theorem ncard_orthantMinSegmentLines_of_lt {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp)
    (h01 : A.ofLp ⟨0, by omega⟩ < A.ofLp ⟨1, by omega⟩)
    (hk_eq : A.ofLp ⟨k - 1, by omega⟩ = A.ofLp ⟨1, by omega⟩)
    (hk_gt : ∀ m : Fin n, k ≤ m.1 → A.ofLp ⟨1, by omega⟩ < A.ofLp m) :
    (orthantMinSegmentLines n (by omega) A).ncard = k - 1 := by
  rw [(finite_and_ncard_orthantMinSegmentLines (by omega) hpos hmono).2, ← Nat.card_Ico 1 k]
  refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
  · intro p hp; obtain ⟨_, hij, _, hj1⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ico.mpr ⟨by have := Fin.lt_def.mp hij; omega,
      not_le.mp fun hge ↦ (hk_gt p.2 hge).ne' hj1⟩
  · intro p₁ hp₁ p₂ hp₂ hj_eq
    obtain ⟨_, _, hi1, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, _, hi2, _⟩ := Finset.mem_filter.mp hp₂
    have hz : ∀ q : Fin n, A.ofLp q = A.ofLp ⟨0, by omega⟩ → q = ⟨0, by omega⟩ := fun q hq ↦
      by_contra fun hne ↦ by
        have hge : (⟨1, by omega⟩ : Fin n) ≤ q :=
          Fin.le_def.mpr (by have := Fin.val_ne_of_ne hne; dsimp at this ⊢; omega)
        linarith [hmono hge, hq]
    exact Prod.ext ((hz p₁.1 hi1).trans (hz p₂.1 hi2).symm) (Fin.ext hj_eq)
  · intro m hm; rw [Finset.mem_Ico] at hm; let j : Fin n := ⟨m, by omega⟩
    refine ⟨(⟨0, by omega⟩, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mpr (by dsimp [j]; omega), rfl, ?_⟩, rfl⟩
    exact le_antisymm (hk_eq ▸ hmono (Fin.le_def.mpr (by dsimp [j]; omega)))
      (hmono (Fin.le_def.mpr (by dsimp [j]; exact hm.1)))

/-- Direct corollary of `ncard_orthantMinSegmentLines_of_lt` when `k < n` and
$a_1 < a_2 = a_k < a_{k+1}$. -/
theorem ncard_orthantMinSegmentLines_of_lt_succ {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k < n) {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩)
    (hmono : Monotone A.ofLp) (h01 : A.ofLp ⟨0, by omega⟩ < A.ofLp ⟨1, by omega⟩)
    (hk_eq : A.ofLp ⟨k - 1, by omega⟩ = A.ofLp ⟨1, by omega⟩)
    (hk_lt : A.ofLp ⟨k - 1, by omega⟩ < A.ofLp ⟨k, hkn⟩) :
    (orthantMinSegmentLines n (by omega) A).ncard = k - 1 :=
  ncard_orthantMinSegmentLines_of_lt hn hk2 hkn.le hpos hmono h01 hk_eq fun _ hm ↦
    (hk_eq ▸ hk_lt).trans_le (hmono (Fin.le_def.mpr hm))

/-- **Counting formula when $a_1 = a_2 = \dots = a_k$**: for $3 \le n$ and $2 \le k \le n$, if
$A_0 = A_{k-1}$ and $A_0 < A_m$ for all $m \ge k$, there are `Nat.choose k 2` lines through `A`
cutting segments of minimal length from `ProperCone.nonnegOrthant (Fin n)`. -/
theorem ncard_orthantMinSegmentLines_of_eq {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp)
    (hk_eq : A.ofLp ⟨k - 1, by omega⟩ = A.ofLp ⟨0, by omega⟩)
    (hk_gt : ∀ m : Fin n, k ≤ m.1 → A.ofLp ⟨0, by omega⟩ < A.ofLp m) :
    (orthantMinSegmentLines n (by omega) A).ncard = k.choose 2 := by
  rw [(finite_and_ncard_orthantMinSegmentLines (by omega) hpos hmono).2,
    ← Finset.card_range k, ← Finset.card_powersetCard]
  have h01 : A.ofLp ⟨1, by omega⟩ = A.ofLp ⟨0, by omega⟩ :=
    le_antisymm (hk_eq ▸ hmono (Fin.le_def.mpr (by dsimp; omega)))
      (hmono (Fin.le_def.mpr (by dsimp; omega)))
  refine Finset.card_bij (fun p _ ↦ ({p.1.1, p.2.1} : Finset ℕ)) ?_ ?_ ?_
  · intro p hp; obtain ⟨_, hij, _, hj1⟩ := Finset.mem_filter.mp hp
    have hj_lt : p.2.1 < k := not_le.mp fun hge ↦ by linarith [hk_gt p.2 hge, hj1, h01]
    have hp12 : p.1.1 < p.2.1 := Fin.lt_def.mp hij
    refine Finset.mem_powersetCard.mpr ⟨fun m hm ↦ ?_, Finset.card_pair hp12.ne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact Finset.mem_range.mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 : p₁.1.1 < p₁.2.1 := Fin.lt_def.mp (Finset.mem_filter.mp hp₁).2.1
    have h2 : p₂.1.1 < p₂.2.1 := Fin.lt_def.mp (Finset.mem_filter.mp hp₂).2.1
    have hm1 := Finset.ext_iff.mp hEq p₁.1.1; have hm2 := Finset.ext_iff.mp hEq p₁.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff] at hm1 hm2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro s hs; obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a < k := Finset.mem_range.mp (hsub (Finset.mem_insert_self a {b}))
    have hb : b < k := Finset.mem_range.mp (hsub (Finset.mem_insert_of_mem (by simp)))
    have hmk : ∀ {x y : ℕ}, x < y → y < k → ∃ p ∈ orthantMinPairFinset n (by omega) A,
        ({p.1.1, p.2.1} : Finset ℕ) = {x, y} := fun {x y} hxy hyk ↦ by
      let i : Fin n := ⟨x, by omega⟩; let j : Fin n := ⟨y, by omega⟩
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hxy, ?_, ?_⟩, rfl⟩
      · exact le_antisymm (hk_eq ▸ hmono (Fin.le_def.mpr (by dsimp [i]; omega)))
          (hmono (Fin.le_def.mpr (Nat.zero_le i.1)))
      · rw [h01]; exact le_antisymm (hk_eq ▸ hmono (Fin.le_def.mpr (by dsimp [j]; omega)))
          (hmono (Fin.le_def.mpr (Nat.zero_le j.1)))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨p, hp, hEq⟩ := hmk hlt hb; exact ⟨p, hp, hEq⟩
    · obtain ⟨p, hp, hEq⟩ := hmk hgt ha; exact ⟨p, hp, hEq.trans (Finset.pair_comm b a)⟩

/-- Direct corollary of `ncard_orthantMinSegmentLines_of_eq` when `k < n` and
$a_1 = a_2 = a_k < a_{k+1}$. -/
theorem ncard_orthantMinSegmentLines_of_eq_succ {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k < n) {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩)
    (hmono : Monotone A.ofLp) (hk_eq : A.ofLp ⟨k - 1, by omega⟩ = A.ofLp ⟨0, by omega⟩)
    (hk_lt : A.ofLp ⟨k - 1, by omega⟩ < A.ofLp ⟨k, hkn⟩) :
    (orthantMinSegmentLines n (by omega) A).ncard = k.choose 2 :=
  ncard_orthantMinSegmentLines_of_eq hn hk2 hkn.le hpos hmono hk_eq fun _ hm ↦
    (hk_eq ▸ hk_lt).trans_le (hmono (Fin.le_def.mpr hm))

/-- **Uniqueness characterization (`Set.ncard = 1`)**: for $3 \le n$ and
$0 < a_0 \le a_1 \le \dots \le a_{n-1}$, `(orthantMinSegmentLines n _ A).ncard = 1` iff
$a_1 < a_2$ (1-indexed $a_2 < a_3$). -/
theorem ncard_orthantMinSegmentLines_eq_one_iff {n : ℕ} (hn : 3 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) :
    (orthantMinSegmentLines n (by omega) A).ncard = 1 ↔
      A.ofLp ⟨1, by omega⟩ < A.ofLp ⟨2, by omega⟩ := by
  rw [(finite_and_ncard_orthantMinSegmentLines (by omega) hpos hmono).2]
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp₀ : p₀ ∈ orthantMinPairFinset n (by omega) A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [p₀]; omega), rfl, rfl⟩
  refine ⟨fun hcard ↦ by_contra fun hnot ↦ ?_, fun hlt ↦ ?_⟩
  · have h12 : A.ofLp ⟨2, by omega⟩ = A.ofLp ⟨1, by omega⟩ :=
      le_antisymm (not_lt.mp hnot) (hmono (Fin.le_def.mpr (by dsimp; omega)))
    let p₁ : Fin n × Fin n := (⟨0, by omega⟩, ⟨2, by omega⟩)
    have htwo : 1 < (orthantMinPairFinset n (by omega) A).card := Finset.one_lt_card.mpr
      ⟨p₀, hp₀, p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by dsimp [p₁]; omega), rfl, h12⟩, fun hEq ↦ by
          have := congrArg (fun q : Fin n × Fin n ↦ q.2.1) hEq; dsimp [p₀, p₁] at this; omega⟩
    omega
  · have hsingle : orthantMinPairFinset n (by omega) A = {p₀} := by
      ext p; simp only [Finset.mem_singleton]
      refine ⟨fun hp ↦ ?_, fun hEq ↦ hEq ▸ hp₀⟩
      obtain ⟨_, hij, _, hj1⟩ := Finset.mem_filter.mp hp
      have hj_lt2 : p.2.1 < 2 := not_le.mp fun hge ↦
        by linarith [hlt.trans_le (hmono (Fin.le_def.mpr hge)), hj1]
      have hij_val : p.1.1 < p.2.1 := Fin.lt_def.mp hij
      exact Prod.ext (Fin.ext (by dsimp [p₀]; omega)) (Fin.ext (by dsimp [p₀]; omega))
    rw [hsingle, Finset.card_singleton]

/-- **Uniqueness characterization (`∃!`)**: for $3 \le n$ and
$0 < a_0 \le a_1 \le \dots \le a_{n-1}$, there exists a unique minimizing line through `A` iff
$a_1 < a_2$ (1-indexed $a_2 < a_3$). -/
theorem existsUnique_orthantMinSegmentLine_iff {n : ℕ} (hn : 3 ≤ n)
    {A : EuclideanSpace ℝ (Fin n)} (hpos : 0 < A.ofLp ⟨0, by omega⟩) (hmono : Monotone A.ofLp) :
    (∃! l, l ∈ orthantMinSegmentLines n (by omega) A) ↔
      A.ofLp ⟨1, by omega⟩ < A.ofLp ⟨2, by omega⟩ := by
  rw [← ncard_orthantMinSegmentLines_eq_one_iff hn hpos hmono, Set.ncard_eq_one]
  exact ⟨fun ⟨l, hl, hu⟩ ↦ ⟨l, ext fun l' ↦ ⟨hu l', fun hEq ↦ hEq ▸ hl⟩⟩,
    fun ⟨l, hEq⟩ ↦ ⟨l, hEq ▸ mem_singleton l, fun l' hl' ↦ by simpa [hEq] using hl'⟩⟩

end CountingAndUniqueness

end Papers.arxiv_2502_19381
