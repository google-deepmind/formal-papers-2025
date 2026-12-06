module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.Domains

/-!
# Sinogram Discretization Grids, Cell Partitions, and Sparse-Angle Geometry

This module defines the limited-angle, full-angle, and sparse-angle sinogram discretization grids
(`LimitedAngleGrid`, `SinogramGrid`, `SparseAngleSet`, `SparseAngleGrid`), their angular, detector,
and sinogram cell partitions (`angleCell`, `detectorCell`, `sinogramCell`, `sinogramBasis`,
`sinogramSpan`), and the sparse-angle sinogram domain, product measure, and continuous forward and
backprojection maps (`sparseSinogramDomain`, `sparseSinogramMeasure`, `sparseRadonFn`,
`sparseBackprojectionFn`).

## Main declarations

- **Discretization grids**: `LimitedAngleGrid`, `SinogramGrid`, `SparseAngleSet`,
  `SparseAngleGrid`, `SparseAngleGrid.toSinogramGrid`.
- **Angular, detector, and sinogram partitions**: `LimitedAngleGrid.angleCell`,
  `LimitedAngleGrid.angleCellLength`, `LimitedAngleGrid.deltaPhi`,
  `LimitedAngleGrid.detectorCenter`, `LimitedAngleGrid.detectorCell`,
  `LimitedAngleGrid.sinogramCell`, `LimitedAngleGrid.sinogramBasis`,
  `LimitedAngleGrid.sinogramSpan`.
- **Sparse-angle measure and continuous maps**: `SparseAngleSet.angleCellLength`,
  `sparseSinogramMeasure`, `sparseSinogramDomain`, `sparseRadonFn`, `sparseBackprojectionFn`.

## Source correspondence

From `balanced_resolutions.tex`:
- `\label{section_Radon_discretization}`: `LimitedAngleGrid`, `SinogramGrid`, `angleCell`,
  `angleCellLength`, `deltaPhi`, `detectorCenter`, `detectorCell`, `sinogramCell`, `sinogramBasis`,
  `sinogramSpan`.
- `\label{Cor_limited_angle}` and `\label{thm_convergence_sparse_angle}`:
  `SparseAngleSet`, `SparseAngleGrid`, `sparseSinogramMeasure`, `sparseSinogramDomain`,
  `sparseRadonFn`, `sparseBackprojectionFn`.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section GridStructures

/-- Discretization grid on $[a, b) \times [-1, 1)$ with $N_x \times N_x$ spatial pixels,
$N_\phi$ strictly increasing angles in $[a, b)$, and $N_s$ uniformly spaced detector bins. -/
@[ext]
structure LimitedAngleGrid (a b : ℝ) where
  /-- Number of spatial pixels along each axis. -/
  nx : ℕ
  /-- Number of projection angles. -/
  nphi : ℕ
  /-- Number of detector bins. -/
  ns : ℕ
  /-- Positivity of the spatial grid count. -/
  nx_pos : 0 < nx
  /-- Positivity of the angular grid count. -/
  nphi_pos : 0 < nphi
  /-- Positivity of the detector grid count. -/
  ns_pos : 0 < ns
  /-- Lower angular bound is nonnegative. -/
  ha : 0 ≤ a
  /-- Angular interval $[a, b)$ is nonempty. -/
  hab : a < b
  /-- Upper angular bound does not exceed $\pi$. -/
  hb : b ≤ Real.pi
  /-- Strictly increasing sequence of projection angles in $[a, b)$. -/
  phi : Fin nphi → ℝ
  /-- Strict monotonicity of the projection angles. -/
  phi_strictMono : StrictMono phi
  /-- Each projection angle lies in $[a, b)$. -/
  phi_mem : ∀ q : Fin nphi, phi q ∈ Set.Ico a b

/-- Full-angle sinogram discretization grid on $[0, \pi) \times [-1, 1)$. -/
abbrev SinogramGrid : Type := LimitedAngleGrid 0 Real.pi

/-- Finite strictly increasing sparse angle set $\mathbb{F} \subset [0, \pi)$. -/
@[ext]
structure SparseAngleSet where
  /-- Number of discrete angles in $\mathbb{F}$. -/
  nphi : ℕ
  /-- Positivity of the sparse angle count. -/
  nphi_pos : 0 < nphi
  /-- Strictly increasing sequence of angles in $[0, \pi)$. -/
  phi : Fin nphi → ℝ
  /-- Strict monotonicity of the angles. -/
  phi_strictMono : StrictMono phi
  /-- Each angle lies in $[0, \pi)$. -/
  phi_mem : ∀ q : Fin nphi, phi q ∈ Set.Ico 0 Real.pi

/-- Spatial and detector discretization attached to a fixed sparse angle set `F`. -/
@[ext]
structure SparseAngleGrid (F : SparseAngleSet) where
  /-- Number of spatial pixels along each axis. -/
  nx : ℕ
  /-- Number of detector bins. -/
  ns : ℕ
  /-- Positivity of the spatial grid count. -/
  nx_pos : 0 < nx
  /-- Positivity of the detector grid count. -/
  ns_pos : 0 < ns

/-- Canonical embedding of a `SparseAngleGrid F` into `SinogramGrid`. -/
@[expose]
def SparseAngleGrid.toSinogramGrid {F : SparseAngleSet} (G : SparseAngleGrid F) : SinogramGrid :=
  ⟨G.nx, F.nphi, G.ns, G.nx_pos, F.nphi_pos, G.ns_pos, le_rfl, Real.pi_pos, le_rfl, F.phi,
    F.phi_strictMono, F.phi_mem⟩

/-- Spatial grid count of `G.toSinogramGrid`. -/
@[simp, grind =]
theorem SparseAngleGrid.toSinogramGrid_nx {F : SparseAngleSet} (G : SparseAngleGrid F) :
    G.toSinogramGrid.nx = G.nx := by rfl

/-- Angular grid count of `G.toSinogramGrid`. -/
@[simp, grind =]
theorem SparseAngleGrid.toSinogramGrid_nphi {F : SparseAngleSet} (G : SparseAngleGrid F) :
    G.toSinogramGrid.nphi = F.nphi := by rfl

/-- Detector grid count of `G.toSinogramGrid`. -/
@[simp, grind =]
theorem SparseAngleGrid.toSinogramGrid_ns {F : SparseAngleSet} (G : SparseAngleGrid F) :
    G.toSinogramGrid.ns = G.ns := by rfl

/-- Projection angle map of `G.toSinogramGrid`. -/
@[simp, grind =]
theorem SparseAngleGrid.toSinogramGrid_phi {F : SparseAngleSet} (G : SparseAngleGrid F) :
    G.toSinogramGrid.phi = F.phi := by rfl

end GridStructures

section AngularAndDetectorCells

variable {a b : ℝ} (G : LimitedAngleGrid a b)

/-- Spatial resolution $\delta_x = 2 / N_x$ of the grid `G`. -/
noncomputable def LimitedAngleGrid.deltaX : ℝ := gridStep G.nx

/-- Definitional unfolding of `LimitedAngleGrid.deltaX`. -/
lemma LimitedAngleGrid.deltaX_def : G.deltaX = gridStep G.nx := by rfl

/-- Positivity of `G.deltaX`. -/
theorem LimitedAngleGrid.deltaX_pos : 0 < G.deltaX := gridStep_pos G.nx_pos

/-- Detector resolution $\delta_s = 2 / N_s$ of the grid `G`. -/
noncomputable def LimitedAngleGrid.deltaS : ℝ := gridStep G.ns

/-- Definitional unfolding of `LimitedAngleGrid.deltaS`. -/
lemma LimitedAngleGrid.deltaS_def : G.deltaS = gridStep G.ns := by rfl

/-- Positivity of `G.deltaS`. -/
theorem LimitedAngleGrid.deltaS_pos : 0 < G.deltaS := gridStep_pos G.ns_pos

/-- Lower endpoint of the $q$-th angular cell $\Phi_q$. -/
noncomputable def LimitedAngleGrid.angleCellLower (q : Fin G.nphi) : ℝ :=
  if h : q.1 = 0 then a
  else (G.phi ⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one) q.2⟩ +
    G.phi q) / 2

/-- Definitional unfolding of `LimitedAngleGrid.angleCellLower`. -/
lemma LimitedAngleGrid.angleCellLower_def (q : Fin G.nphi) :
    G.angleCellLower q =
      if h : q.1 = 0 then a
      else (G.phi ⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one) q.2⟩ +
        G.phi q) / 2 := by rfl

/-- Upper endpoint of the $q$-th angular cell $\Phi_q$. -/
noncomputable def LimitedAngleGrid.angleCellUpper (q : Fin G.nphi) : ℝ :=
  if h : q.1 + 1 = G.nphi then b
  else (G.phi q + G.phi ⟨q.1 + 1, lt_of_le_of_ne q.2 h⟩) / 2

/-- Definitional unfolding of `LimitedAngleGrid.angleCellUpper`. -/
lemma LimitedAngleGrid.angleCellUpper_def (q : Fin G.nphi) :
    G.angleCellUpper q =
      if h : q.1 + 1 = G.nphi then b
      else (G.phi q + G.phi ⟨q.1 + 1, lt_of_le_of_ne q.2 h⟩) / 2 := by rfl

/-- The $q$-th angular cell $\Phi_q \subset [a, b)$. -/
noncomputable def LimitedAngleGrid.angleCell (q : Fin G.nphi) : Set ℝ :=
  Set.Ico (G.angleCellLower q) (G.angleCellUpper q)

/-- Definitional unfolding of `LimitedAngleGrid.angleCell`. -/
lemma LimitedAngleGrid.angleCell_def (q : Fin G.nphi) :
    G.angleCell q = Set.Ico (G.angleCellLower q) (G.angleCellUpper q) := by rfl

/-- Membership characterization for `LimitedAngleGrid.angleCell`. -/
@[simp, grind =]
theorem LimitedAngleGrid.mem_angleCell_iff (q : Fin G.nphi) (φ : ℝ) :
    φ ∈ G.angleCell q ↔ G.angleCellLower q ≤ φ ∧ φ < G.angleCellUpper q := by rfl

/-- Measurability of each angular cell $\Phi_q$. -/
theorem LimitedAngleGrid.measurableSet_angleCell (q : Fin G.nphi) :
    MeasurableSet (G.angleCell q) := by
  rw [LimitedAngleGrid.angleCell_def]; exact measurableSet_Ico

/-- Width $|\Phi_q|$ of the $q$-th angular cell. -/
noncomputable def LimitedAngleGrid.angleCellLength (q : Fin G.nphi) : ℝ :=
  G.angleCellUpper q - G.angleCellLower q

/-- Definitional unfolding of `LimitedAngleGrid.angleCellLength`. -/
lemma LimitedAngleGrid.angleCellLength_def (q : Fin G.nphi) :
    G.angleCellLength q = G.angleCellUpper q - G.angleCellLower q := by rfl

private lemma angleCellLower_le_phi (q : Fin G.nphi) : G.angleCellLower q ≤ G.phi q := by
  rw [LimitedAngleGrid.angleCellLower_def]
  split_ifs with h
  · exact (G.phi_mem q).1
  · have hlt : (⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one) q.2⟩ :
        Fin G.nphi) < q := by change q.1 - 1 < q.1; omega
    linarith [G.phi_strictMono hlt]

private lemma phi_lt_angleCellUpper (q : Fin G.nphi) : G.phi q < G.angleCellUpper q := by
  rw [LimitedAngleGrid.angleCellUpper_def]
  split_ifs with h
  · exact (G.phi_mem q).2
  · have hlt : q < ⟨q.1 + 1, lt_of_le_of_ne q.2 h⟩ := by change q.1 < q.1 + 1; omega
    linarith [G.phi_strictMono hlt]

/-- Each angular cell $\Phi_q$ has strictly positive width $|\Phi_q| > 0$. -/
theorem LimitedAngleGrid.angleCellLength_pos (q : Fin G.nphi) : 0 < G.angleCellLength q := by
  rw [LimitedAngleGrid.angleCellLength_def]
  exact sub_pos.mpr ((angleCellLower_le_phi G q).trans_lt (phi_lt_angleCellUpper G q))

/-- Each projection angle $\phi_q$ lies in its angular cell $\Phi_q$. -/
theorem LimitedAngleGrid.phi_mem_angleCell (q : Fin G.nphi) : G.phi q ∈ G.angleCell q :=
  (LimitedAngleGrid.mem_angleCell_iff G q _).mpr ⟨angleCellLower_le_phi G q,
    phi_lt_angleCellUpper G q⟩

/-- Any $\phi \in \Phi_q$ satisfies $|\phi - \phi_q| \le |\Phi_q|$. -/
theorem LimitedAngleGrid.abs_sub_phi_le_angleCellLength {q : Fin G.nphi} {φ : ℝ}
    (hφ : φ ∈ G.angleCell q) : |φ - G.phi q| ≤ G.angleCellLength q := by
  have hmem := G.phi_mem_angleCell q
  rw [LimitedAngleGrid.mem_angleCell_iff] at hφ hmem
  rw [LimitedAngleGrid.angleCellLength_def]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma angleCellUpper_castSucc_eq_angleCellLower_succ
    (q : Fin G.nphi) (hq : q.1 + 1 < G.nphi) :
    G.angleCellUpper q = G.angleCellLower ⟨q.1 + 1, hq⟩ := by
  rw [LimitedAngleGrid.angleCellUpper_def, LimitedAngleGrid.angleCellLower_def]
  have h1 : ¬ (q.1 + 1 = G.nphi) := hq.ne
  have h2 : ¬ ((⟨q.1 + 1, hq⟩ : Fin G.nphi).1 = 0) := by simp
  rw [dite_eq_right h1, dite_eq_right h2]
  have heq1 : (⟨(⟨q.1 + 1, hq⟩ : Fin G.nphi).1 - 1,
      Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h2) zero_lt_one) hq⟩ : Fin G.nphi) = q :=
    Fin.ext (by simp)
  rw [heq1]

private lemma angleCellLower_mono : Monotone G.angleCellLower := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 < G.nphi),
      G.angleCellLower ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ G.angleCellLower ⟨k + 1, hk⟩ := fun k hk ↦ by
    rw [← angleCellUpper_castSucc_eq_angleCellLower_succ G ⟨k, Nat.lt_of_succ_lt hk⟩ hk]
    exact (angleCellLower_le_phi G _).trans (phi_lt_angleCellUpper G _).le
  have hnat : ∀ (i j : ℕ) (hi : i < G.nphi) (hj : j < G.nphi), i ≤ j →
      G.angleCellLower ⟨i, hi⟩ ≤ G.angleCellLower ⟨j, hj⟩ := by
    intro i j hi hj hij
    induction j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_of_succ_lt hj) (Nat.lt_succ_iff.mp hlt)).trans (hstep j hj)
  exact fun i j hij ↦ hnat i.1 j.1 i.2 j.2 hij

private lemma angleCellUpper_le_of_lt {i j : Fin G.nphi} (hij : i < j) :
    G.angleCellUpper i ≤ G.angleCellLower j := by
  have hi1 : i.1 + 1 < G.nphi := Nat.lt_of_le_of_lt hij j.2
  rw [angleCellUpper_castSucc_eq_angleCellLower_succ G i hi1]
  exact angleCellLower_mono G (show (⟨i.1 + 1, hi1⟩ : Fin G.nphi) ≤ j from hij)

/-- Distinct angular cells $\Phi_{q_1}$ and $\Phi_{q_2}$ are pairwise disjoint. -/
theorem LimitedAngleGrid.pairwise_disjoint_angleCell : Pairwise (Disjoint on G.angleCell) := by
  intro i j hne
  change Disjoint (G.angleCell i) (G.angleCell j)
  rw [Set.disjoint_iff_inter_eq_empty]
  ext φ
  simp only [Set.mem_inter_iff, LimitedAngleGrid.mem_angleCell_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hi hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · linarith [angleCellUpper_le_of_lt G hij]
  · linarith [angleCellUpper_le_of_lt G hji]

/-- The angular cells $\Phi_q$ partition $[a, b)$. -/
theorem LimitedAngleGrid.iUnion_angleCell : (⋃ q : Fin G.nphi, G.angleCell q) = Set.Ico a b := by
  ext φ
  simp only [Set.mem_iUnion, LimitedAngleGrid.mem_angleCell_iff, Set.mem_Ico]
  constructor
  · rintro ⟨q, h1, h2⟩
    have ha : a ≤ G.angleCellLower q := by
      have h0 := angleCellLower_mono G (show (⟨0, G.nphi_pos⟩ : Fin G.nphi) ≤ q from
        Nat.zero_le q.1)
      have h0eq : G.angleCellLower ⟨0, G.nphi_pos⟩ = a := by
        rw [LimitedAngleGrid.angleCellLower_def, dite_eq_left rfl]
      linarith
    have hb : G.angleCellUpper q ≤ b := by
      let last : Fin G.nphi := ⟨G.nphi - 1, Nat.sub_lt G.nphi_pos zero_lt_one⟩
      have hlast_eq : last.1 + 1 = G.nphi := Nat.sub_add_cancel G.nphi_pos
      have hlast : G.angleCellUpper last = b := by
        rw [LimitedAngleGrid.angleCellUpper_def, dite_eq_left hlast_eq]
      rcases eq_or_lt_of_le (show q ≤ last from Nat.le_sub_one_of_lt q.2) with rfl | hlt
      · exact hlast.le
      · exact ((angleCellUpper_le_of_lt G hlt).trans
          ((angleCellLower_le_phi G last).trans (phi_lt_angleCellUpper G last).le)).trans hlast.le
    exact ⟨ha.trans h1, h2.trans_le hb⟩
  · rintro ⟨ha, hb⟩
    classical
    let S : Finset (Fin G.nphi) := Finset.univ.filter (fun q ↦ G.angleCellLower q ≤ φ)
    have hS : S.Nonempty := ⟨⟨0, G.nphi_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [LimitedAngleGrid.angleCellLower_def, dite_eq_left rfl]; exact ha⟩⟩
    let q := S.max' hS
    refine ⟨q, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
    by_cases hlast : q.1 + 1 = G.nphi
    · rw [LimitedAngleGrid.angleCellUpper_def, dite_eq_left hlast]; exact hb
    · have hlt : q.1 + 1 < G.nphi := lt_of_le_of_ne q.2 hlast
      let q' : Fin G.nphi := ⟨q.1 + 1, hlt⟩
      rw [angleCellUpper_castSucc_eq_angleCellLower_succ G q hlt]
      by_contra hnot
      have hq'_le : q' ≤ q := Finset.le_max' S q'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩)
      change q.1 + 1 ≤ q.1 at hq'_le; omega

/-- The angular cell lengths sum to $b - a$. -/
theorem LimitedAngleGrid.sum_angleCellLength : (∑ q : Fin G.nphi, G.angleCellLength q) = b - a := by
  have hsum : ∀ (m : ℕ) (hm : m ≤ G.nphi) (hm_pos : 0 < m),
      (∑ q : Fin m, G.angleCellLength ⟨q.1, lt_of_lt_of_le q.2 hm⟩) =
        G.angleCellUpper ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm_pos zero_lt_one) hm⟩ - a := by
    intro m
    induction m with
    | zero => intro _ hm_pos; exact absurd hm_pos (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk _
      cases k with
      | zero =>
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, Nat.add_sub_cancel, LimitedAngleGrid.angleCellLength_def]
        rw [LimitedAngleGrid.angleCellLower_def, dite_eq_left rfl]
      | succ k' =>
        rw [Fin.sum_univ_castSucc]
        have hk_le : k' + 1 ≤ G.nphi := Nat.le_of_succ_le hk
        have hsub : (∑ x : Fin (k' + 1),
            G.angleCellLength ⟨x.castSucc.1, lt_of_lt_of_le x.castSucc.2 hk⟩) =
            G.angleCellUpper ⟨k', lt_of_lt_of_le (Nat.lt_succ_self _) hk_le⟩ - a := by
          simpa using ih hk_le (Nat.succ_pos k')
        rw [hsub]
        simp only [Fin.val_last, Nat.add_sub_cancel, LimitedAngleGrid.angleCellLength_def]
        rw [← angleCellUpper_castSucc_eq_angleCellLower_succ G
          ⟨k', lt_of_lt_of_le (Nat.lt_succ_self _) hk_le⟩ hk]; ring
  have hfin := hsum G.nphi le_rfl G.nphi_pos
  let last : Fin G.nphi := ⟨G.nphi - 1, Nat.sub_lt G.nphi_pos zero_lt_one⟩
  have hlast_eq : last.1 + 1 = G.nphi := Nat.sub_add_cancel G.nphi_pos
  have hlast : G.angleCellUpper last = b := by
    rw [LimitedAngleGrid.angleCellUpper_def, dite_eq_left hlast_eq]
  rw [hlast] at hfin; simpa using hfin

/-- The $1$-dimensional Lebesgue measure of $\Phi_q$ equals $|\Phi_q|$. -/
theorem LimitedAngleGrid.volume_angleCell (q : Fin G.nphi) :
    volume (G.angleCell q) = ENNReal.ofReal (G.angleCellLength q) := by
  rw [LimitedAngleGrid.angleCell_def, Real.volume_Ico, LimitedAngleGrid.angleCellLength_def]

/-- Maximum angular cell width $\delta_\phi = \max_q |\Phi_q|$. -/
noncomputable def LimitedAngleGrid.deltaPhi : ℝ :=
  Finset.univ.sup' ⟨⟨0, G.nphi_pos⟩, Finset.mem_univ _⟩ G.angleCellLength

/-- Definitional unfolding of `LimitedAngleGrid.deltaPhi`. -/
lemma LimitedAngleGrid.deltaPhi_def :
    G.deltaPhi = Finset.univ.sup' ⟨⟨0, G.nphi_pos⟩, Finset.mem_univ _⟩ G.angleCellLength := by rfl

/-- Every angular cell width satisfies $|\Phi_q| \le \delta_\phi$. -/
theorem LimitedAngleGrid.angleCellLength_le_deltaPhi (q : Fin G.nphi) :
    G.angleCellLength q ≤ G.deltaPhi := by
  rw [LimitedAngleGrid.deltaPhi_def]; exact Finset.le_sup' G.angleCellLength (Finset.mem_univ q)

/-- Positivity of $\delta_\phi$. -/
theorem LimitedAngleGrid.deltaPhi_pos : 0 < G.deltaPhi :=
  (G.angleCellLength_pos ⟨0, G.nphi_pos⟩).trans_le
    (G.angleCellLength_le_deltaPhi ⟨0, G.nphi_pos⟩)

/-- Average-to-maximum bound $(b - a) / N_\phi \le \delta_\phi$. -/
theorem LimitedAngleGrid.div_nphi_le_deltaPhi : (b - a) / G.nphi ≤ G.deltaPhi := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr G.nphi_pos)]
  calc
    b - a = ∑ q : Fin G.nphi, G.angleCellLength q := G.sum_angleCellLength.symm
    _ ≤ ∑ _q : Fin G.nphi, G.deltaPhi :=
        Finset.sum_le_sum fun q _ ↦ G.angleCellLength_le_deltaPhi q
    _ = G.deltaPhi * G.nphi := by simp [mul_comm]

/-- Detector center $s_p = (p + \tfrac{1}{2}) \delta_s - 1$. -/
noncomputable def LimitedAngleGrid.detectorCenter (p : Fin G.ns) : ℝ := gridCenter G.ns p

/-- Definitional unfolding of `LimitedAngleGrid.detectorCenter`. -/
lemma LimitedAngleGrid.detectorCenter_def (p : Fin G.ns) :
    G.detectorCenter p = gridCenter G.ns p := by rfl

/-- Detector bin $S_p = [s_p - \delta_s / 2, s_p + \delta_s / 2)$. -/
noncomputable def LimitedAngleGrid.detectorCell (p : Fin G.ns) : Set ℝ :=
  Set.Ico (G.detectorCenter p - G.deltaS / 2) (G.detectorCenter p + G.deltaS / 2)

/-- Definitional unfolding of `LimitedAngleGrid.detectorCell`. -/
lemma LimitedAngleGrid.detectorCell_def (p : Fin G.ns) :
    G.detectorCell p =
      Set.Ico (G.detectorCenter p - G.deltaS / 2) (G.detectorCenter p + G.deltaS / 2) := by rfl

/-- Membership characterization for `LimitedAngleGrid.detectorCell`. -/
@[simp, grind =]
theorem LimitedAngleGrid.mem_detectorCell_iff (p : Fin G.ns) (s : ℝ) :
    s ∈ G.detectorCell p ↔
      G.detectorCenter p - G.deltaS / 2 ≤ s ∧ s < G.detectorCenter p + G.deltaS / 2 := by rfl

/-- Measurability of each detector bin $S_p$. -/
theorem LimitedAngleGrid.measurableSet_detectorCell (p : Fin G.ns) :
    MeasurableSet (G.detectorCell p) := by
  rw [LimitedAngleGrid.detectorCell_def]; exact measurableSet_Ico

/-- Arithmetic progression formula $s_p = s_0 + p \delta_s$. -/
theorem LimitedAngleGrid.detectorCenter_eq_first_add (p : Fin G.ns) :
    G.detectorCenter p = G.detectorCenter ⟨0, G.ns_pos⟩ + (p.1 : ℝ) * G.deltaS := by
  rw [LimitedAngleGrid.detectorCenter_def, LimitedAngleGrid.detectorCenter_def,
    LimitedAngleGrid.deltaS_def, gridCenter_def, gridCenter_def]
  simp only [CharP.cast_eq_zero, zero_add]; ring

/-- First detector center $s_0 = -1 + \delta_s / 2$. -/
theorem LimitedAngleGrid.detectorCenter_zero :
    G.detectorCenter ⟨0, G.ns_pos⟩ = -1 + G.deltaS / 2 := by
  rw [LimitedAngleGrid.detectorCenter_def, LimitedAngleGrid.deltaS_def, gridCenter_def]
  simp only [CharP.cast_eq_zero, zero_add]; ring

/-- Last detector center $s_{N_s - 1} = 1 - \delta_s / 2$. -/
theorem LimitedAngleGrid.detectorCenter_last :
    G.detectorCenter ⟨G.ns - 1, Nat.sub_lt G.ns_pos zero_lt_one⟩ = 1 - G.deltaS / 2 := by
  rw [LimitedAngleGrid.detectorCenter_def, LimitedAngleGrid.deltaS_def, gridCenter_def,
    gridStep_def]
  change ((((G.ns - 1 : ℕ) : ℝ) + 1 / 2) * (2 / (G.ns : ℝ)) - 1) = 1 - 2 / (G.ns : ℝ) / 2
  rw [Nat.cast_sub G.ns_pos, Nat.cast_one]
  have hns : (G.ns : ℝ) ≠ 0 := (Nat.cast_pos.mpr G.ns_pos).ne'
  field_simp; ring

/-- Distinct detector bins $S_{p_1}$ and $S_{p_2}$ are pairwise disjoint. -/
theorem LimitedAngleGrid.pairwise_disjoint_detectorCell :
    Pairwise (Disjoint on G.detectorCell) := by
  intro p₁ p₂ hne
  change Disjoint (G.detectorCell p₁) (G.detectorCell p₂)
  rw [Set.disjoint_iff_inter_eq_empty]
  ext s
  simp only [Set.mem_inter_iff, LimitedAngleGrid.mem_detectorCell_iff,
    LimitedAngleGrid.detectorCenter_def, LimitedAngleGrid.deltaS_def,
    Set.mem_empty_iff_false, iff_false, not_and]
  rw [gridCenter_sub_half, gridCenter_add_half, gridCenter_sub_half, gridCenter_add_half]
  intro h1 h2
  have hδ : 0 < gridStep G.ns := gridStep_pos G.ns_pos
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · nlinarith [show (p₁.1 : ℝ) + 1 ≤ p₂.1 by exact_mod_cast hlt]
  · nlinarith [show (p₂.1 : ℝ) + 1 ≤ p₁.1 by exact_mod_cast hgt]

/-- The detector bins $S_p$ partition $[-1, 1)$. -/
theorem LimitedAngleGrid.iUnion_detectorCell :
    (⋃ p : Fin G.ns, G.detectorCell p) = Set.Ico (-1) 1 := by
  have hδ : 0 < gridStep G.ns := gridStep_pos G.ns_pos
  have hns : (0 : ℝ) < G.ns := Nat.cast_pos.mpr G.ns_pos
  have hmul : (G.ns : ℝ) * gridStep G.ns = 2 := by rw [gridStep_def, mul_div_cancel₀ _ hns.ne']
  ext s
  simp only [Set.mem_iUnion, LimitedAngleGrid.mem_detectorCell_iff,
    LimitedAngleGrid.detectorCenter_def, LimitedAngleGrid.deltaS_def, Set.mem_Ico]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    rw [gridCenter_sub_half] at hp1; rw [gridCenter_add_half] at hp2
    have hp0 : (0 : ℝ) ≤ (p.1 : ℝ) * gridStep G.ns := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hpub : ((p.1 : ℝ) + 1) * gridStep G.ns ≤ (G.ns : ℝ) * gridStep G.ns :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast p.2) hδ.le
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs0, hs1⟩
    let m : ℕ := Nat.floor ((s + 1) / gridStep G.ns)
    have hnonneg : 0 ≤ (s + 1) / gridStep G.ns := div_nonneg (by linarith) hδ.le
    have hm_lt_real : (m : ℝ) < G.ns :=
      (Nat.floor_le hnonneg).trans_lt ((div_lt_iff₀ hδ).mpr (by linarith))
    have hm_lt : m < G.ns := by exact_mod_cast hm_lt_real
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    have hlow := (le_div_iff₀ hδ).mp (Nat.floor_le hnonneg)
    have hhigh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((s + 1) / gridStep G.ns))
    rw [gridCenter_sub_half, gridCenter_add_half]
    exact ⟨by linarith, by linarith⟩

/-- Each detector bin $S_p$ has Lebesgue length $\delta_s$. -/
theorem LimitedAngleGrid.volume_detectorCell (p : Fin G.ns) :
    volume (G.detectorCell p) = ENNReal.ofReal G.deltaS := by
  rw [LimitedAngleGrid.detectorCell_def, Real.volume_Ico]
  rw [show G.detectorCenter p + G.deltaS / 2 - (G.detectorCenter p - G.deltaS / 2) = G.deltaS by
    ring]

/-- Any $s \in S_p$ satisfies $|s - s_p| \le \delta_s / 2$. -/
theorem LimitedAngleGrid.abs_sub_detectorCenter_le {p : Fin G.ns} {s : ℝ}
    (hs : s ∈ G.detectorCell p) : |s - G.detectorCenter p| ≤ G.deltaS / 2 := by
  rw [LimitedAngleGrid.mem_detectorCell_iff] at hs
  exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Sinogram pixel rectangle $\Phi_q \times S_p$. -/
noncomputable def LimitedAngleGrid.sinogramCell (q : Fin G.nphi) (p : Fin G.ns) : Set (ℝ × ℝ) :=
  G.angleCell q ×ˢ G.detectorCell p

/-- Definitional unfolding of `LimitedAngleGrid.sinogramCell`. -/
lemma LimitedAngleGrid.sinogramCell_def (q : Fin G.nphi) (p : Fin G.ns) :
    G.sinogramCell q p = G.angleCell q ×ˢ G.detectorCell p := by rfl

/-- Membership characterization for `LimitedAngleGrid.sinogramCell`. -/
@[simp, grind =]
theorem LimitedAngleGrid.mem_sinogramCell_iff (q : Fin G.nphi) (p : Fin G.ns) (ps : ℝ × ℝ) :
    ps ∈ G.sinogramCell q p ↔ ps.1 ∈ G.angleCell q ∧ ps.2 ∈ G.detectorCell p := by rfl

/-- Sinogram basis indicator $v_{qp} = \chi_{\Phi_q \times S_p}$. -/
noncomputable def LimitedAngleGrid.sinogramBasis (q : Fin G.nphi) (p : Fin G.ns) : ℝ × ℝ → ℝ :=
  Set.indicator (G.sinogramCell q p) 1

/-- Definitional unfolding of `LimitedAngleGrid.sinogramBasis`. -/
lemma LimitedAngleGrid.sinogramBasis_def (q : Fin G.nphi) (p : Fin G.ns) :
    G.sinogramBasis q p = Set.indicator (G.sinogramCell q p) 1 := by rfl

/-- Pointwise evaluation of `LimitedAngleGrid.sinogramBasis`. -/
@[simp, grind =]
theorem LimitedAngleGrid.sinogramBasis_apply (q : Fin G.nphi) (p : Fin G.ns) (ps : ℝ × ℝ) :
    G.sinogramBasis q p ps = Set.indicator (G.sinogramCell q p) 1 ps := by rfl

/-- The finite-dimensional subspace $V_\delta = \mathrm{span}\{v_{qp}\}$. -/
noncomputable def LimitedAngleGrid.sinogramSpan : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (fun qp : Fin G.nphi × Fin G.ns ↦ G.sinogramBasis qp.1 qp.2))

/-- Definitional unfolding of `LimitedAngleGrid.sinogramSpan`. -/
lemma LimitedAngleGrid.sinogramSpan_def :
    G.sinogramSpan =
      Submodule.span ℝ (Set.range (fun qp : Fin G.nphi × Fin G.ns ↦ G.sinogramBasis qp.1 qp.2)) :=
  by rfl

/-- Distinct sinogram cells $\Phi_{q_1} \times S_{p_1}$ and $\Phi_{q_2} \times S_{p_2}$ are
pairwise disjoint. -/
theorem LimitedAngleGrid.pairwise_disjoint_sinogramCell :
    Pairwise (Disjoint on fun qp : Fin G.nphi × Fin G.ns ↦ G.sinogramCell qp.1 qp.2) := by
  rintro ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ hne
  change Disjoint (G.sinogramCell q₁ p₁) (G.sinogramCell q₂ p₂)
  rw [LimitedAngleGrid.sinogramCell_def, LimitedAngleGrid.sinogramCell_def, Set.disjoint_prod]
  by_cases hq : q₁ = q₂
  · exact Or.inr (G.pairwise_disjoint_detectorCell fun h ↦ hne (Prod.ext hq h))
  · exact Or.inl (G.pairwise_disjoint_angleCell hq)

/-- The union of all sinogram cells $\Phi_q \times S_p$ equals $[a, b) \times [-1, 1)$. -/
theorem LimitedAngleGrid.iUnion_sinogramCell :
    (⋃ (q : Fin G.nphi) (p : Fin G.ns), G.sinogramCell q p) = Set.Ico a b ×ˢ Set.Ico (-1) 1 := by
  ext ⟨φ, s⟩
  simp only [Set.mem_iUnion, LimitedAngleGrid.mem_sinogramCell_iff, Set.mem_prod]
  constructor
  · rintro ⟨q, p, hq, hp⟩
    exact ⟨G.iUnion_angleCell ▸ Set.mem_iUnion.mpr ⟨q, hq⟩,
      G.iUnion_detectorCell ▸ Set.mem_iUnion.mpr ⟨p, hp⟩⟩
  · rintro ⟨hφ, hs⟩
    rw [← G.iUnion_angleCell, Set.mem_iUnion] at hφ
    rw [← G.iUnion_detectorCell, Set.mem_iUnion] at hs
    rcases hφ with ⟨q, hq⟩; rcases hs with ⟨p, hp⟩
    exact ⟨q, p, hq, hp⟩

/-- Measurability of each sinogram cell $\Phi_q \times S_p$. -/
theorem LimitedAngleGrid.measurableSet_sinogramCell (q : Fin G.nphi) (p : Fin G.ns) :
    MeasurableSet (G.sinogramCell q p) := by
  rw [LimitedAngleGrid.sinogramCell_def]
  exact (G.measurableSet_angleCell q).prod (G.measurableSet_detectorCell p)

/-- Product measure of a sinogram cell $\Phi_q \times S_p$ is $|\Phi_q| \delta_s$. -/
theorem LimitedAngleGrid.volume_sinogramCell (q : Fin G.nphi) (p : Fin G.ns) :
    volume (G.sinogramCell q p) = ENNReal.ofReal (G.angleCellLength q * G.deltaS) := by
  rw [LimitedAngleGrid.sinogramCell_def, Measure.volume_eq_prod, Measure.prod_prod,
    G.volume_angleCell, G.volume_detectorCell,
    ← ENNReal.ofReal_mul (G.angleCellLength_pos q).le]

/-- Equivalence between `limitedSinogramDomain a b` and the union of sinogram cells up to a
Lebesgue null set (the bottom edge $s = -1$). -/
theorem LimitedAngleGrid.iUnion_sinogramCell_ae_eq :
    (⋃ (q : Fin G.nphi) (p : Fin G.ns), G.sinogramCell q p) =ᵐ[volume]
      limitedSinogramDomain a b := by
  rw [G.iUnion_sinogramCell, limitedSinogramDomain_def]
  have hnull : (volume : Measure (ℝ × ℝ)) (Set.Ico a b ×ˢ {(-1 : ℝ)}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun ⟨φ, s⟩ ⟨⟨hφ, hs1, hs2⟩, hnot⟩ ↦ ?_) hnull, ?_⟩
  · refine ⟨hφ, ?_⟩
    by_contra hsne
    exact hnot ⟨hφ, lt_of_le_of_ne hs1 (Ne.symm hsne), hs2⟩
  · rw [Set.sdiff_eq_empty.mpr (Set.prod_mono le_rfl Set.Ioo_subset_Ico_self), measure_empty]

end AngularAndDetectorCells

section SparseSinogramMeasure

/-- Auxiliary sinogram grid associated to a `SparseAngleSet` for computing angular cell lengths. -/
@[expose]
def SparseAngleSet.toSinogramGrid (F : SparseAngleSet) : SinogramGrid :=
  ⟨1, F.nphi, 1, zero_lt_one, F.nphi_pos, zero_lt_one, le_rfl, Real.pi_pos, le_rfl, F.phi,
    F.phi_strictMono, F.phi_mem⟩

/-- Angle cell widths $|\Phi_q|$ for a `SparseAngleSet` viewed as a grid on $[0, \pi)$. -/
noncomputable def SparseAngleSet.angleCellLength (F : SparseAngleSet) (q : Fin F.nphi) : ℝ :=
  F.toSinogramGrid.angleCellLength q

/-- Definitional unfolding of `SparseAngleSet.angleCellLength`. -/
lemma SparseAngleSet.angleCellLength_def (F : SparseAngleSet) (q : Fin F.nphi) :
    F.angleCellLength q = F.toSinogramGrid.angleCellLength q := by rfl

/-- Positivity of `F.angleCellLength q`. -/
theorem SparseAngleSet.angleCellLength_pos (F : SparseAngleSet) (q : Fin F.nphi) :
    0 < F.angleCellLength q := by
  rw [SparseAngleSet.angleCellLength_def]
  exact LimitedAngleGrid.angleCellLength_pos F.toSinogramGrid q

/-- Compatibility of `SparseAngleSet.angleCellLength` with `SparseAngleGrid.toSinogramGrid`. -/
theorem SparseAngleSet.angleCellLength_eq_toSinogramGrid {F : SparseAngleSet}
    (G : SparseAngleGrid F) (q : Fin F.nphi) :
    G.toSinogramGrid.angleCellLength q = F.angleCellLength q := by
  simp [SparseAngleSet.angleCellLength_def, SparseAngleSet.toSinogramGrid,
    SparseAngleGrid.toSinogramGrid, LimitedAngleGrid.angleCellLength_def,
    LimitedAngleGrid.angleCellUpper_def, LimitedAngleGrid.angleCellLower_def]

/-- The angular cell lengths of a `SparseAngleSet` sum to $\pi$. -/
theorem SparseAngleSet.sum_angleCellLength (F : SparseAngleSet) :
    (∑ q : Fin F.nphi, F.angleCellLength q) = Real.pi := by
  simp_rw [SparseAngleSet.angleCellLength_def]
  change (∑ q : Fin F.toSinogramGrid.nphi, F.toSinogramGrid.angleCellLength q) = Real.pi
  rw [F.toSinogramGrid.sum_angleCellLength, sub_zero]

/-- The sparse-angle sinogram measure
$\left(\sum_{q} |\Phi_q| \delta_{\phi_q}\right) \otimes (\mathrm{vol} \mres (-1, 1))$
on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def sparseSinogramMeasure (F : SparseAngleSet) : Measure (ℝ × ℝ) :=
  (∑ q : Fin F.nphi, ENNReal.ofReal (F.angleCellLength q) • Measure.dirac (F.phi q)).prod
    (volume.restrict (Set.Ioo (-1 : ℝ) 1))

/-- Definitional unfolding of `sparseSinogramMeasure`. -/
lemma sparseSinogramMeasure_def (F : SparseAngleSet) :
    sparseSinogramMeasure F =
      (∑ q : Fin F.nphi, ENNReal.ofReal (F.angleCellLength q) • Measure.dirac (F.phi q)).prod
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by rfl

private instance instSFiniteFinsetSumDirac (F : SparseAngleSet) :
    SFinite (∑ q : Fin F.nphi, ENNReal.ofReal (F.angleCellLength q) • Measure.dirac (F.phi q)) := by
  rw [← Measure.sum_fintype]
  infer_instance

/-- `sparseSinogramMeasure F` is a finite measure on $\mathbb{R} \times \mathbb{R}$. -/
instance instIsFiniteMeasureSparseSinogramMeasure (F : SparseAngleSet) :
    IsFiniteMeasure (sparseSinogramMeasure F) := by
  rw [sparseSinogramMeasure_def]
  have h1 : IsFiniteMeasure
      (∑ q : Fin F.nphi, ENNReal.ofReal (F.angleCellLength q) • Measure.dirac (F.phi q)) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.sum_lt_top.mpr fun q _ ↦ ENNReal.ofReal_lt_top
  have h2 : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- Lebesgue integration against `sparseSinogramMeasure F` expands as a finite sum over `Fin F.nphi`
of weighted integrals over $(-1, 1)$. -/
theorem lintegral_sparseSinogramMeasure (F : SparseAngleSet) (h : ℝ × ℝ → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ x, h x ∂sparseSinogramMeasure F =
      ∑ q : Fin F.nphi, ENNReal.ofReal (F.angleCellLength q) *
        ∫⁻ s in Set.Ioo (-1 : ℝ) 1, h (F.phi q, s) := by
  rw [sparseSinogramMeasure_def, lintegral_prod _ hh.aemeasurable, ← Measure.sum_fintype,
    lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hh.lintegral_prod_right', smul_eq_mul]

/-- Bochner integration against `sparseSinogramMeasure F` expands as a finite sum over `Fin F.nphi`
of weighted integrals over $(-1, 1)$. -/
theorem integral_sparseSinogramMeasure (F : SparseAngleSet) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h : ℝ × ℝ → E}
    (hh : Integrable h (sparseSinogramMeasure F)) :
    ∫ x, h x ∂sparseSinogramMeasure F =
      ∑ q : Fin F.nphi, F.angleCellLength q •
        ∫ s in Set.Ioo (-1 : ℝ) 1, h (F.phi q, s) := by
  rw [sparseSinogramMeasure_def] at hh ⊢
  rw [integral_prod _ hh]
  have h_each : ∀ q ∈ (Finset.univ : Finset (Fin F.nphi)),
      Integrable (fun φ : ℝ ↦ ∫ s in Set.Ioo (-1 : ℝ) 1, h (φ, s))
        (ENNReal.ofReal (F.angleCellLength q) • Measure.dirac (F.phi q)) := fun q _ ↦
    hh.integral_prod_left.mono_measure <| Measure.le_iff.mpr fun s _ ↦ by
      simp only [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.single_le_sum
        (f := fun q' ↦ (ENNReal.ofReal (F.angleCellLength q') • Measure.dirac (F.phi q')) s)
        (fun _ _ ↦ zero_le) (Finset.mem_univ q)
  rw [integral_finsetSum_measure h_each]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (F.angleCellLength_pos q).le]

/-- The sparse-angle sinogram domain $\mathcal{S}_{\mathbb{F}} = \mathbb{F} \times (-1, 1)$. -/
def sparseSinogramDomain (F : SparseAngleSet) : Set (ℝ × ℝ) :=
  Set.range F.phi ×ˢ Set.Ioo (-1) 1

/-- Definitional unfolding of `sparseSinogramDomain`. -/
lemma sparseSinogramDomain_def (F : SparseAngleSet) :
    sparseSinogramDomain F = Set.range F.phi ×ˢ Set.Ioo (-1) 1 := by rfl

/-- Membership characterization for `sparseSinogramDomain`. -/
@[simp, grind =]
theorem mem_sparseSinogramDomain_iff (F : SparseAngleSet) (ps : ℝ × ℝ) :
    ps ∈ sparseSinogramDomain F ↔ ps.1 ∈ Set.range F.phi ∧ ps.2 ∈ Set.Ioo (-1) 1 := by rfl

/-- Measurability of `sparseSinogramDomain F`. -/
theorem measurableSet_sparseSinogramDomain (F : SparseAngleSet) :
    MeasurableSet (sparseSinogramDomain F) := by
  rw [sparseSinogramDomain_def]
  exact (Set.finite_range F.phi).measurableSet.prod measurableSet_Ioo

/-- Continuous sparse-angle Radon transform $\mathcal{R}_{\mathbb{F}} f$, supported on
$\mathcal{S}_{\mathbb{F}} = \mathbb{F} \times (-1, 1)$. -/
noncomputable def sparseRadonFn (F : SparseAngleSet) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ℝ × ℝ → ℝ :=
  Set.indicator (sparseSinogramDomain F) (fun ps ↦
    radonFn (Set.indicator radonSpatialDomain f) ps.1 ps.2)

/-- Definitional unfolding of `sparseRadonFn`. -/
lemma sparseRadonFn_def (F : SparseAngleSet) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sparseRadonFn F f =
      Set.indicator (sparseSinogramDomain F) (fun ps ↦
        radonFn (Set.indicator radonSpatialDomain f) ps.1 ps.2) := by rfl

/-- Pointwise evaluation of `sparseRadonFn`. -/
@[simp, grind =]
theorem sparseRadonFn_apply (F : SparseAngleSet) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ps : ℝ × ℝ) :
    sparseRadonFn F f ps =
      Set.indicator (sparseSinogramDomain F) (fun ps ↦
        radonFn (Set.indicator radonSpatialDomain f) ps.1 ps.2) ps := by rfl

/-- Evaluation of `sparseRadonFn F f` at $(\phi_q, s)$ for $s \in (-1, 1)$. -/
theorem sparseRadonFn_phi_eq (F : SparseAngleSet) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : Fin F.nphi) {s : ℝ} (hs : s ∈ Set.Ioo (-1) 1) :
    sparseRadonFn F f (F.phi q, s) =
      radonFn (Set.indicator radonSpatialDomain f) (F.phi q) s := by
  have hmem : (F.phi q, s) ∈ sparseSinogramDomain F :=
    (mem_sparseSinogramDomain_iff F _).mpr ⟨⟨q, rfl⟩, hs⟩
  rw [sparseRadonFn_apply, Set.indicator_of_mem hmem]

/-- Continuous sparse-angle backprojection
$(\mathcal{R}_{\mathbb{F}}^* g)(x) = \sum_{q=0}^{N_\phi - 1} |\Phi_q| \, g(\phi_q, x \cdot
\vartheta_{\phi_q})$. -/
noncomputable def sparseBackprojectionFn (F : SparseAngleSet) (g : ℝ × ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ ∑ q : Fin F.nphi, F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ)

/-- Definitional unfolding of `sparseBackprojectionFn`. -/
lemma sparseBackprojectionFn_def (F : SparseAngleSet) (g : ℝ × ℝ → ℝ) :
    sparseBackprojectionFn F g =
      fun x ↦ ∑ q : Fin F.nphi, F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) := by
  rfl

/-- Pointwise evaluation of `sparseBackprojectionFn`. -/
@[simp, grind =]
theorem sparseBackprojectionFn_apply (F : SparseAngleSet) (g : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sparseBackprojectionFn F g x =
      ∑ q : Fin F.nphi, F.angleCellLength q * g (F.phi q, ⟪x, radonDir (F.phi q)⟫_ℝ) := by rfl

end SparseSinogramMeasure

end Papers.arxiv_2503_03069
