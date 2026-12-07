module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengjun Xu, Takashi Goda, "Constructive
   quasi-uniform sequences over triangles", arXiv:2511.07909 (v2),
   https://arxiv.org/abs/2511.07909v2, DOI: https://doi.org/10.1090/mcom/4259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2511_07909.Defs
public import Papers.arxiv_2511_07909.PreliminaryVoronoi

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Voronoi-Guided Greedy Packing and Convergence (`arXiv:2511.07909v2`, Section 3.1)

This module formalizes Algorithms 1–2, Remark 3.1, Lemma 3.2, Theorem 3.3, and Remark 3.4 of
Hengjun Xu and Takashi Goda, *"Constructive quasi-uniform sequences over triangles"*
(`arXiv:2511.07909v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Simple greedy packing (Algorithm 1, `alg:greedy`)**: `IsSimpleGreedySeq` and
  `exists_simpleGreedySeq`.
* **Voronoi-guided greedy packing (Algorithm 2, `alg:VG`)**: `IsVGSeq`, `vgSeq`,
  `vgSeq_isVGSeq`, `isVGSeq_imp_isLargestEmptyDiskCenter`, `isSimpleGreedySeq_imp_isVGSeq`,
  `isVGSeq_iff_isSimpleGreedySeq_from_vertices`, and
  `isSimpleGreedySeq_iff_vgCandidates_union_vertices` (and Remark 3.1 candidate finiteness).
* **VG dynamics (Lemma 3.2, `lem:dynamics`)**: `vg_separationRadius_succ`,
  `vg_fillDistance_antitone`, `vgMaximizers`, `vg_largestEmptyDiskCenters_finite`,
  `vg_fillDistance_strict_decrease_maximizers`, and `vg_pairwise_dist_ge_of_meshRatio_gt_two`.
* **Main theorem & extension (Theorem 3.3 `thm:main`, Remark 3.4 `rem:extension`)**:
  `vg_meshRatio_le_two_of_init_le_two`, `vg_meshRatio_le_two_eventually`,
  `vg_isQuasiUniformSeq`, `greedyFrom_meshRatio_le_two_eventually`, and
  `simpleGreedy_meshRatio_le_two_eventually`.
-/

public section

open EuclideanGeometry MeasureTheory Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace Pointwise

namespace Papers.arxiv_2511_07909

/-! ### Private metric, domain, and packing helpers -/

section Helpers

private lemma isCompact_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsCompact t.closedInterior := by
  rw [← t.toPolygon_hull_eq_closedInterior]
  exact t.toPolygon.isCompact_hull

private lemma isClosed_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsClosed t.closedInterior :=
  (isCompact_closedInterior_tri t).isClosed

private lemma isBounded_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Bornology.IsBounded t.closedInterior :=
  (isCompact_closedInterior_tri t).isBounded

private lemma nonempty_interior_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (interior t.closedInterior).Nonempty := by
  rw [← t.convexHull_eq_closedInterior]
  exact t.nonempty_interior_convexHull

private lemma nonempty_closedInterior_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    t.closedInterior.Nonempty :=
  ⟨t.points 0, triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)⟩

private lemma vgCandidates_subset_closedInterior
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    vgCandidates t P ⊆ t.closedInterior := fun _ hx ↦
  (mem_vgCandidates_iff_or.mp hx).1

private lemma fillDistance_pos_of_finite_tri
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP_fin : P.Finite) (hP_ne : P.Nonempty) :
    0 < Metric.fillDistance P t.closedInterior := by
  obtain ⟨y₀, hy₀⟩ := nonempty_interior_closedInterior_tri t
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy₀)
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [e₀]
    nlinarith [norm_nonneg e₀]
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ y₀ + (δ / ((n : ℝ) + 2)) • e₀
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmn
    dsimp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    have h1 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have he0 : e₀ 0 = 1 := by simp [e₀]
      have h0' : δ / ((m : ℝ) + 2) = δ / ((n : ℝ) + 2) := by
        simpa [he0] using h0
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hδ_pos.ne', hm, hn] at h0'
      linarith
    exact_mod_cast add_right_cancel h1
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  have hdiff : (Set.range f \ P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hinf (hP_fin.subset hemp)
  obtain ⟨y, ⟨n, rfl⟩, hyP⟩ := hdiff
  have hy_ball : f n ∈ Metric.ball y₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm,
      show f n - y₀ = (δ / ((n : ℝ) + 2)) • e₀ by dsimp only [f]; abel,
      norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hδ_pos hn1
  have hy_mem : f n ∈ t.closedInterior := interior_subset (hball hy_ball)
  have hy_pos : 0 < Metric.infDist (f n) P :=
    (hP_fin.isClosed.notMem_iff_infDist_pos hP_ne).mp hyP
  exact hy_pos.trans_le (Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hy_mem)

private lemma two_mul_separationRadius_le_dist {E : Type*} [PseudoMetricSpace E]
    {P : Set E} {a b : E} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    2 * Metric.separationRadius P ≤ dist a b := by
  rw [Metric.separationRadius_def, ← mul_assoc]
  norm_num
  have hbdd : BddBelow ((fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, -, rfl⟩
    exact dist_nonneg
  have hmem : dist a b ∈ (fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2} :=
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Subtype.val h), rfl⟩
  exact csInf_le hbdd hmem

private lemma separationRadius_insert_eq_min {E : Type*} [MetricSpace E]
    {P : Set E} (hfin : P.Finite) (hnt : P.Nontrivial) {a : E} (ha : a ∉ P) :
    Metric.separationRadius (insert a P) =
      min (Metric.separationRadius P) (Metric.infDist a P / 2) := by
  have hP_ne : P.Nonempty := hnt.nonempty
  let S : Set ℝ := (fun p : P × P ↦ dist p.1.1 p.2.1) '' {p : P × P | p.1 ≠ p.2}
  let T : Set ℝ :=
    (fun p : ↥(insert a P) × ↥(insert a P) ↦ dist p.1.1 p.2.1) ''
      {p : ↥(insert a P) × ↥(insert a P) | p.1 ≠ p.2}
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    exact ⟨dist u v, (⟨u, hu⟩, ⟨v, hv⟩), fun h ↦ huv (congrArg Subtype.val h), rfl⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    exact ⟨dist u v, (⟨u, Set.mem_insert_of_mem a hu⟩, ⟨v, Set.mem_insert_of_mem a hv⟩),
      fun h ↦ huv (congrArg Subtype.val h), rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
  have hT_bdd : BddBelow T := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
  have hsInf_T_le_S : sInf T ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv, rfl⟩
    refine csInf_le hT_bdd
      ⟨(⟨u, Set.mem_insert_of_mem a hu⟩, ⟨v, Set.mem_insert_of_mem a hv⟩), ?_, rfl⟩
    intro h
    have huv' : u = v := congrArg Subtype.val h
    exact huv (Subtype.ext huv')
  have hsInf_T_le_inf : sInf T ≤ Metric.infDist a P := by
    obtain ⟨p₀, hp₀P, hp₀_eq⟩ := hfin.isCompact.exists_infDist_eq_dist hP_ne a
    rw [hp₀_eq]
    refine csInf_le hT_bdd
      ⟨(⟨a, Set.mem_insert a P⟩, ⟨p₀, Set.mem_insert_of_mem a hp₀P⟩), ?_, rfl⟩
    intro h
    have hap : a = p₀ := congrArg Subtype.val h
    exact ha (hap ▸ hp₀P)
  have hmin_le : min (sInf S) (Metric.infDist a P) ≤ sInf T := by
    refine le_csInf hT_ne ?_
    rintro _ ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv, rfl⟩
    dsimp only
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    rcases Set.mem_insert_iff.mp hu with rfl | huP <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvP
    · exact (huv' rfl).elim
    · exact (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hvP)
    · rw [dist_comm]
      exact (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem huP)
    · refine (min_le_left _ _).trans (csInf_le hS_bdd ?_)
      exact ⟨(⟨u, huP⟩, ⟨v, hvP⟩), fun h ↦ huv' (congrArg Subtype.val h), rfl⟩
  have hsInf_eq : sInf T = min (sInf S) (Metric.infDist a P) :=
    le_antisymm (le_min hsInf_T_le_S hsInf_T_le_inf) hmin_le
  rw [Metric.separationRadius_def, Metric.separationRadius_def]
  change (1 / 2 : ℝ) * sInf T = min ((1 / 2 : ℝ) * sInf S) (Metric.infDist a P / 2)
  rw [hsInf_eq]
  rcases le_total (sInf S) (Metric.infDist a P) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

private lemma infDist_eq_fillDistance_of_isLargestEmptyDiskCenter {E : Type*} [MetricSpace E]
    {P Ω : Set E} (hP_fin : P.Finite) (hP_ne : P.Nonempty)
    {x : E} (hx : IsLargestEmptyDiskCenter P Ω x) :
    x ∈ Ω ∧ Metric.infDist x P = Metric.fillDistance P Ω := by
  obtain ⟨hx_mem, hx_eq⟩ := isLargestEmptyDiskCenter_iff.mp hx
  refine ⟨hx_mem, ?_⟩
  rw [← emptyRadius_eq_infDist hP_fin.isClosed hP_ne, hx_eq,
    fillDistance_eq_maxEmptyRadius hP_fin.isClosed hP_ne]

private lemma isLargestEmptyDiskCenter_of_infDist_eq_fillDistance {E : Type*} [MetricSpace E]
    {P Ω : Set E} (hP_fin : P.Finite) (hP_ne : P.Nonempty)
    {x : E} (hx_mem : x ∈ Ω) (hx_eq : Metric.infDist x P = Metric.fillDistance P Ω) :
    IsLargestEmptyDiskCenter P Ω x := by
  rw [isLargestEmptyDiskCenter_iff]
  refine ⟨hx_mem, ?_⟩
  rw [emptyRadius_eq_infDist hP_fin.isClosed hP_ne,
    ← fillDistance_eq_maxEmptyRadius hP_fin.isClosed hP_ne, hx_eq]

private lemma fillDistance_seqPrefixSet_antitone {E : Type*} [PseudoMetricSpace E]
    (x : ℕ → E) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {n : ℕ} (hn : 1 ≤ n) :
    Metric.fillDistance (seqPrefixSet x (n + 1)) Ω ≤
      Metric.fillDistance (seqPrefixSet x n) Ω :=
  Metric.fillDistance_anti_left (seqPrefixSet_nonempty x (by omega))
    (seqPrefixSet_mono x (Nat.le_succ n)) hΩ

private lemma fillDistance_seqPrefixSet_anti_of_le {E : Type*} [PseudoMetricSpace E]
    (x : ℕ → E) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Metric.fillDistance (seqPrefixSet x n) Ω ≤ Metric.fillDistance (seqPrefixSet x m) Ω :=
  Metric.fillDistance_anti_left (seqPrefixSet_nonempty x (by omega))
    (seqPrefixSet_mono x hmn) hΩ

end Helpers

/-! ### Algorithm 1: Simple greedy packing (`alg:greedy`) -/

section Algorithm1

/-- **Algorithm 1 (`alg:greedy`, simple greedy packing)**: `x : ℕ → EuclideanSpace ℝ (Fin d)`
starts at `x 0 ∈ Ω` and at each step `n` chooses `x (n + 1)` as a center of a largest empty disk
for `seqPrefixSet x (n + 1)` in `Ω`. -/
def IsSimpleGreedySeq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  x 0 ∈ Ω ∧ ∀ n : ℕ, IsLargestEmptyDiskCenter (seqPrefixSet x (n + 1)) Ω (x (n + 1))

/-- Definitional unfolding of `IsSimpleGreedySeq`. -/
theorem isSimpleGreedySeq_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsSimpleGreedySeq Ω x =
      (x 0 ∈ Ω ∧ ∀ n : ℕ, IsLargestEmptyDiskCenter (seqPrefixSet x (n + 1)) Ω (x (n + 1))) := by
  rfl

/-- Characterization of `IsSimpleGreedySeq`. -/
@[simp] theorem isSimpleGreedySeq_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsSimpleGreedySeq Ω x ↔
      x 0 ∈ Ω ∧ ∀ n : ℕ, IsLargestEmptyDiskCenter (seqPrefixSet x (n + 1)) Ω (x (n + 1)) :=
  Iff.rfl

/-- Every term of a simple greedy packing sequence lies in `Ω`. -/
theorem IsSimpleGreedySeq.mem_domain {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : IsSimpleGreedySeq Ω x) (i : ℕ) :
    x i ∈ Ω := by
  cases i with
  | zero => exact hx.1
  | succ n => exact (isLargestEmptyDiskCenter_iff.mp (hx.2 n)).1

private noncomputable def simpleGreedyStep {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty) :
    EuclideanSpace ℝ (Fin d) :=
  Classical.choose
    (exists_isLargestEmptyDiskCenter hΩ_comp hΩ_ne S.finite_toSet.isClosed
      (Finset.coe_nonempty.mpr hS))

private noncomputable def simpleGreedyState {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) :
    ℕ → {S : Finset (EuclideanSpace ℝ (Fin d)) // S.Nonempty}
  | 0 => ⟨{Classical.choose hΩ_ne}, Finset.singleton_nonempty _⟩
  | n + 1 =>
    let cur := simpleGreedyState hΩ_comp hΩ_ne n
    ⟨insert (simpleGreedyStep hΩ_comp hΩ_ne cur.1 cur.2) cur.1, Finset.insert_nonempty _ _⟩

private noncomputable def simpleGreedySeq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => Classical.choose hΩ_ne
  | n + 1 =>
    let cur := simpleGreedyState hΩ_comp hΩ_ne n
    simpleGreedyStep hΩ_comp hΩ_ne cur.1 cur.2

private lemma simpleGreedyState_eq_seqPrefixFinset {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (n : ℕ) :
    (simpleGreedyState hΩ_comp hΩ_ne n).1 =
      seqPrefixFinset (simpleGreedySeq hΩ_comp hΩ_ne) (n + 1) := by
  induction n with
  | zero =>
    ext y
    simp [simpleGreedyState, simpleGreedySeq]
  | succ n ih =>
    rw [seqPrefixFinset_succ]
    change insert (simpleGreedySeq hΩ_comp hΩ_ne (n + 1))
        (simpleGreedyState hΩ_comp hΩ_ne n).1 =
      insert (simpleGreedySeq hΩ_comp hΩ_ne (n + 1)) _
    congr 1

/-- **Existence for Algorithm 1 (`alg:greedy`)**: every nonempty compact subset `Ω ⊂ ℝ^d` admits
a simple greedy packing sequence. -/
theorem exists_simpleGreedySeq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ x, IsSimpleGreedySeq Ω x := by
  refine ⟨simpleGreedySeq hΩ_comp hΩ_ne, Classical.choose_spec hΩ_ne, fun n ↦ ?_⟩
  let cur := simpleGreedyState hΩ_comp hΩ_ne n
  have hspec :=
    (Classical.choose_spec
      (exists_isLargestEmptyDiskCenter hΩ_comp hΩ_ne cur.1.finite_toSet.isClosed
        (Finset.coe_nonempty.mpr cur.2))).2
  have hset : (cur.1 : Set (EuclideanSpace ℝ (Fin d))) =
      seqPrefixSet (simpleGreedySeq hΩ_comp hΩ_ne) (n + 1) := by
    dsimp only [cur]
    rw [simpleGreedyState_eq_seqPrefixFinset, coe_seqPrefixFinset]
  rw [← hset]
  exact hspec

end Algorithm1

/-! ### Algorithm 2: Voronoi-guided greedy packing (`alg:VG`) -/

section Algorithm2

/-- **Algorithm 2 (`alg:VG`, Voronoi-guided greedy packing)**: `x` is initialized with the three
vertices of `t`, and for each `n ≥ 3`, `x n` is chosen from `vgCandidates t (seqPrefixSet x n)`
maximizing `Metric.infDist · (seqPrefixSet x n)`. -/
def IsVGSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  x 0 = t.points 0 ∧ x 1 = t.points 1 ∧ x 2 = t.points 2 ∧
    ∀ n : ℕ, 3 ≤ n →
      x n ∈ vgCandidates t (seqPrefixSet x n) ∧
        ∀ y ∈ vgCandidates t (seqPrefixSet x n),
          Metric.infDist y (seqPrefixSet x n) ≤ Metric.infDist (x n) (seqPrefixSet x n)

/-- Definitional unfolding of `IsVGSeq`. -/
theorem isVGSeq_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    IsVGSeq t x =
      (x 0 = t.points 0 ∧ x 1 = t.points 1 ∧ x 2 = t.points 2 ∧
        ∀ n : ℕ, 3 ≤ n →
          x n ∈ vgCandidates t (seqPrefixSet x n) ∧
            ∀ y ∈ vgCandidates t (seqPrefixSet x n),
              Metric.infDist y (seqPrefixSet x n) ≤ Metric.infDist (x n) (seqPrefixSet x n)) := by
  rfl

/-- Characterization of `IsVGSeq`. -/
@[simp] theorem isVGSeq_iff {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} :
    IsVGSeq t x ↔
      x 0 = t.points 0 ∧ x 1 = t.points 1 ∧ x 2 = t.points 2 ∧
        ∀ n : ℕ, 3 ≤ n →
          x n ∈ vgCandidates t (seqPrefixSet x n) ∧
            ∀ y ∈ vgCandidates t (seqPrefixSet x n),
              Metric.infDist y (seqPrefixSet x n) ≤ Metric.infDist (x n) (seqPrefixSet x n) :=
  Iff.rfl

/-- Every point of a VG sequence belongs to `t.closedInterior`. -/
theorem isVGSeq_mem_closedInterior {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) (i : ℕ) :
    x i ∈ t.closedInterior := by
  rcases hx with ⟨h0, h1, h2, hstep⟩
  by_cases hi : i < 3
  · interval_cases i
    · exact h0 ▸
        triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩)
    · exact h1 ▸
        triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨1, rfl⟩)
    · exact h2 ▸
        triangleVertexSet_subset_closedInterior t (mem_triangleVertexSet_iff.mpr ⟨2, rfl⟩)
  · exact vgCandidates_subset_closedInterior t _ (hstep i (by omega)).1

/-- Every prefix set `seqPrefixSet x n` of a VG sequence is contained in `t.closedInterior`. -/
theorem isVGSeq_seqPrefixSet_subset {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) (n : ℕ) :
    seqPrefixSet x n ⊆ t.closedInterior :=
  seqPrefixSet_subset_of_mem (isVGSeq_mem_closedInterior hx) n

/-- For `n ≥ 3`, `triangleVertexSet t ⊆ seqPrefixSet x n` whenever `x` starts at the vertices
of `t`. -/
theorem triangleVertexSet_subset_seqPrefixSet
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = t.points 0) (h1 : x 1 = t.points 1) (h2 : x 2 = t.points 2)
    {n : ℕ} (hn : 3 ≤ n) :
    triangleVertexSet t ⊆ seqPrefixSet x n := by
  intro y hy
  rw [mem_triangleVertexSet_iff] at hy
  rcases hy with ⟨i, rfl⟩
  fin_cases i
  · exact mem_seqPrefixSet_iff.mpr ⟨0, by omega, h0⟩
  · exact mem_seqPrefixSet_iff.mpr ⟨1, by omega, h1⟩
  · exact mem_seqPrefixSet_iff.mpr ⟨2, by omega, h2⟩

private noncomputable def vgStateFrom3 (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ℕ → {P : Finset (EuclideanSpace ℝ (Fin 2)) // triangleVertexSet t ⊆ (P : Set _)}
  | 0 => ⟨triangleVertices t, by rw [coe_triangleVertices]⟩
  | k + 1 =>
    let cur := vgStateFrom3 t k
    let x := Classical.choose
      (exists_largestEmptyDiskCenter_mem_vgCandidates t cur.1.finite_toSet cur.2)
    ⟨insert x cur.1, cur.2.trans (by simp)⟩

/-- Canonical sequence constructed by **Algorithm 2 (`alg:VG`)** on triangle `t`. -/
noncomputable def vgSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => t.points 0
  | 1 => t.points 1
  | 2 => t.points 2
  | k + 3 =>
    let cur := vgStateFrom3 t k
    Classical.choose
      (exists_largestEmptyDiskCenter_mem_vgCandidates t cur.1.finite_toSet cur.2)

/-- Initial vertex `0` of `vgSeq`. -/
@[simp] theorem vgSeq_zero (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    vgSeq t 0 = t.points 0 := by rfl

/-- Initial vertex `1` of `vgSeq`. -/
@[simp] theorem vgSeq_one (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    vgSeq t 1 = t.points 1 := by rfl

/-- Initial vertex `2` of `vgSeq`. -/
@[simp] theorem vgSeq_two (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    vgSeq t 2 = t.points 2 := by rfl

private lemma vgStateFrom3_eq_seqPrefixFinset
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (vgStateFrom3 t k).1 = seqPrefixFinset (vgSeq t) (k + 3) := by
  induction k with
  | zero =>
    ext y
    simp only [vgStateFrom3, triangleVertices_def, Finset.mem_insert, Finset.mem_singleton,
      mem_seqPrefixFinset_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  | succ k ih =>
    rw [seqPrefixFinset_succ]
    change insert (vgSeq t (k + 3)) (vgStateFrom3 t k).1 =
      insert (vgSeq t (k + 3)) _
    congr 1

/-- The canonical sequence `vgSeq t` satisfies `IsVGSeq t`. -/
theorem vgSeq_isVGSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsVGSeq t (vgSeq t) := by
  refine ⟨vgSeq_zero t, vgSeq_one t, vgSeq_two t, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let cur := vgStateFrom3 t k
  have hspec := Classical.choose_spec
    (exists_largestEmptyDiskCenter_mem_vgCandidates t cur.1.finite_toSet cur.2)
  have hset : (cur.1 : Set (EuclideanSpace ℝ (Fin 2))) =
      seqPrefixSet (vgSeq t) (k + 3) := by
    dsimp only [cur]
    rw [vgStateFrom3_eq_seqPrefixFinset, coe_seqPrefixFinset]
  change vgSeq t (k + 3) ∈ vgCandidates t _ ∧ _
  have hmem : vgSeq t (k + 3) ∈ vgCandidates t (seqPrefixSet (vgSeq t) (k + 3)) := by
    rw [← hset]
    exact hspec.1
  have hdisk : IsLargestEmptyDiskCenter (seqPrefixSet (vgSeq t) (k + 3)) t.closedInterior
      (vgSeq t (k + 3)) := by
    rw [← hset]
    exact hspec.2
  have hP_fin := finite_seqPrefixSet (vgSeq t) (k + 3)
  have hP_ne := seqPrefixSet_nonempty (vgSeq t) (n := k + 3) (by omega)
  have hinf_eq := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hdisk).2
  refine ⟨hmem, fun y hy ↦ ?_⟩
  rw [hinf_eq]
  exact Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t)
    (vgCandidates_subset_closedInterior t _ hy)

/-- Every point of `vgSeq t` lies in `t.closedInterior`. -/
theorem vgSeq_mem_closedInterior (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    vgSeq t n ∈ t.closedInterior :=
  isVGSeq_mem_closedInterior (vgSeq_isVGSeq t) n

/-- For any VG sequence `x`, every point `x n` (`n ≥ 3`) is a center of a largest empty disk
for `seqPrefixSet x n` in `t.closedInterior` (by Lemma 2.8). -/
theorem isVGSeq_imp_isLargestEmptyDiskCenter
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n) :
    IsLargestEmptyDiskCenter (seqPrefixSet x n) t.closedInterior (x n) := by
  have hP_fin := finite_seqPrefixSet x n
  have hP_ne := seqPrefixSet_nonempty x (n := n) (by omega)
  have hV_sub := triangleVertexSet_subset_seqPrefixSet hx.1 hx.2.1 hx.2.2.1 hn
  obtain ⟨z, hz_cand, hz_disk⟩ := exists_largestEmptyDiskCenter_mem_vgCandidates t hP_fin hV_sub
  have hz_inf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hz_disk).2
  obtain ⟨hx_cand, hx_max⟩ := hx.2.2.2 n hn
  have hx_mem : x n ∈ t.closedInterior := vgCandidates_subset_closedInterior t _ hx_cand
  have hle : Metric.infDist (x n) (seqPrefixSet x n) ≤
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hx_mem
  have hge : Metric.fillDistance (seqPrefixSet x n) t.closedInterior ≤
      Metric.infDist (x n) (seqPrefixSet x n) := by
    rw [← hz_inf]
    exact hx_max z hz_cand
  exact isLargestEmptyDiskCenter_of_infDist_eq_fillDistance hP_fin hP_ne hx_mem
    (le_antisymm hle hge)

/-- Characterization of `IsVGSeq` in terms of `IsLargestEmptyDiskCenter` for `n ≥ 3`. -/
theorem isVGSeq_iff_largestEmptyDiskCenter_ge_three
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} :
    IsVGSeq t x ↔
      x 0 = t.points 0 ∧ x 1 = t.points 1 ∧ x 2 = t.points 2 ∧
        ∀ n : ℕ, 3 ≤ n → IsLargestEmptyDiskCenter (seqPrefixSet x n) t.closedInterior (x n) := by
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1, fun n hn ↦ isVGSeq_imp_isLargestEmptyDiskCenter hx hn⟩
  · rintro ⟨h0, h1, h2, hstep⟩
    refine ⟨h0, h1, h2, fun n hn ↦ ?_⟩
    have hP_fin := finite_seqPrefixSet x n
    have hP_ne := seqPrefixSet_nonempty x (n := n) (by omega)
    have hV_sub := triangleVertexSet_subset_seqPrefixSet h0 h1 h2 hn
    have hdisk := hstep n hn
    have hinf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hdisk).2
    have hfill_pos : 0 < Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
      fillDistance_pos_of_finite_tri t hP_fin hP_ne
    have hx_cand : x n ∈ vgCandidates t (seqPrefixSet x n) := by
      rcases largestEmptyDiskCenter_classification t hP_fin hP_ne hdisk with hcand | hvert
      · exact hcand
      · exfalso
        have hxP : x n ∈ seqPrefixSet x n := hV_sub hvert
        rw [Metric.infDist_zero_of_mem hxP] at hinf
        linarith
    refine ⟨hx_cand, fun y hy ↦ ?_⟩
    rw [hinf]
    exact Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t)
      (vgCandidates_subset_closedInterior t _ hy)

/-- If the first three points generated by Algorithm 1 coincide with the vertices of `t`, then
the sequence satisfies Algorithm 2 (`IsVGSeq t x`). -/
theorem isSimpleGreedySeq_imp_isVGSeq
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsSimpleGreedySeq t.closedInterior x)
    (h0 : x 0 = t.points 0) (h1 : x 1 = t.points 1) (h2 : x 2 = t.points 2) :
    IsVGSeq t x := by
  refine isVGSeq_iff_largestEmptyDiskCenter_ge_three.mpr ⟨h0, h1, h2, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact hx.2 k

/-- Equivalence between Algorithm 2 (`IsVGSeq`) and Algorithm 1 (`IsSimpleGreedySeq`) when the
first three points coincide with the vertices of `t` and satisfy the initial greedy steps. -/
theorem isVGSeq_iff_isSimpleGreedySeq_from_vertices
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = t.points 0) (h1 : x 1 = t.points 1) (h2 : x 2 = t.points 2)
    (hg1 : IsLargestEmptyDiskCenter (seqPrefixSet x 1) t.closedInterior (x 1))
    (hg2 : IsLargestEmptyDiskCenter (seqPrefixSet x 2) t.closedInterior (x 2)) :
    IsVGSeq t x ↔ IsSimpleGreedySeq t.closedInterior x := by
  constructor
  · intro hx
    refine ⟨h0 ▸ triangleVertexSet_subset_closedInterior t
      (mem_triangleVertexSet_iff.mpr ⟨0, rfl⟩), fun n ↦ ?_⟩
    match n with
    | 0 => exact hg1
    | 1 => exact hg2
    | k + 2 => exact isVGSeq_imp_isLargestEmptyDiskCenter hx (by omega)
  · intro hx
    exact isSimpleGreedySeq_imp_isVGSeq hx h0 h1 h2

/-- Equivalence between Algorithm 1 on `t.closedInterior` and Voronoi-guided search over
`vgCandidates t P ∪ triangleVertexSet t` starting from `n = 1`. -/
theorem isSimpleGreedySeq_iff_vgCandidates_union_vertices
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} :
    IsSimpleGreedySeq t.closedInterior x ↔
      x 0 ∈ t.closedInterior ∧
        ∀ n : ℕ,
          x (n + 1) ∈ vgCandidates t (seqPrefixSet x (n + 1)) ∪ triangleVertexSet t ∧
            ∀ y ∈ vgCandidates t (seqPrefixSet x (n + 1)) ∪ triangleVertexSet t,
              Metric.infDist y (seqPrefixSet x (n + 1)) ≤
                Metric.infDist (x (n + 1)) (seqPrefixSet x (n + 1)) := by
  constructor
  · intro hx
    refine ⟨hx.1, fun n ↦ ?_⟩
    have hP_fin := finite_seqPrefixSet x (n + 1)
    have hP_ne := seqPrefixSet_nonempty x (n := n + 1) (by omega)
    have hdisk := hx.2 n
    have hinf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hdisk).2
    refine ⟨largestEmptyDiskCenter_classification t hP_fin hP_ne hdisk, fun y hy ↦ ?_⟩
    rw [hinf]
    have hy_mem : y ∈ t.closedInterior := by
      rcases hy with hy | hy
      · exact vgCandidates_subset_closedInterior t _ hy
      · exact triangleVertexSet_subset_closedInterior t hy
    exact Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hy_mem
  · rintro ⟨hx0, hstep⟩
    refine ⟨hx0, fun n ↦ ?_⟩
    have hP_fin := finite_seqPrefixSet x (n + 1)
    have hP_ne := seqPrefixSet_nonempty x (n := n + 1) (by omega)
    obtain ⟨hx_mem, hx_max⟩ := hstep n
    have hx_tri : x (n + 1) ∈ t.closedInterior := by
      rcases hx_mem with h | h
      · exact vgCandidates_subset_closedInterior t _ h
      · exact triangleVertexSet_subset_closedInterior t h
    obtain ⟨z, hz_mem, hz_disk⟩ :=
      exists_isLargestEmptyDiskCenter (isCompact_closedInterior_tri t)
        (nonempty_closedInterior_tri t) hP_fin.isClosed hP_ne
    have hz_inf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hz_disk).2
    have hz_cand : z ∈ vgCandidates t (seqPrefixSet x (n + 1)) ∪ triangleVertexSet t :=
      largestEmptyDiskCenter_classification t hP_fin hP_ne hz_disk
    have hle : Metric.infDist (x (n + 1)) (seqPrefixSet x (n + 1)) ≤
        Metric.fillDistance (seqPrefixSet x (n + 1)) t.closedInterior :=
      Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hx_tri
    have hge : Metric.fillDistance (seqPrefixSet x (n + 1)) t.closedInterior ≤
        Metric.infDist (x (n + 1)) (seqPrefixSet x (n + 1)) := by
      rw [← hz_inf]
      exact hx_max z hz_cand
    exact isLargestEmptyDiskCenter_of_infDist_eq_fillDistance hP_fin hP_ne hx_tri
      (le_antisymm hle hge)

end Algorithm2

/-! ### Shared greedy-packing dynamics and Euclidean ball packing -/

section GreedyDynamicsHelpers

private lemma greedyFrom_mem_domain {E : Type*} [MetricSpace E]
    {Ω : Set E} {x : ℕ → E} {m : ℕ}
    (hx_mem : ∀ i < m, x i ∈ Ω)
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    (i : ℕ) : x i ∈ Ω := by
  by_cases hi : i < m
  · exact hx_mem i hi
  · exact (isLargestEmptyDiskCenter_iff.mp (hx_step i (by omega))).1

private lemma greedyFrom_seqPrefixSet_nontrivial {E : Type*}
    (x : ℕ → E) {m : ℕ} (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    {k : ℕ} (hk : m ≤ k) :
    (seqPrefixSet x k).Nontrivial := by
  refine ⟨x 0, mem_seqPrefixSet_iff.mpr ⟨0, by omega, rfl⟩,
    x 1, mem_seqPrefixSet_iff.mpr ⟨1, by omega, rfl⟩, ?_⟩
  intro heq
  exact absurd (hinj (by simp [show 0 < m by omega]) (by simp [show 1 < m by omega]) heq)
    (by decide)

private lemma greedyFrom_separationRadius_pos {E : Type*} [MetricSpace E]
    (x : ℕ → E) {m : ℕ} (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    {k : ℕ} (hk : m ≤ k) :
    0 < Metric.separationRadius (seqPrefixSet x k) :=
  Metric.separationRadius_pos (finite_seqPrefixSet x k)
    (greedyFrom_seqPrefixSet_nontrivial x hm hinj hk)

private lemma greedyFrom_separationRadius_succ_of_fillDistance_pos {E : Type*} [MetricSpace E]
    {Ω : Set E} {x : ℕ → E} {m : ℕ} (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    {k : ℕ} (hk : m ≤ k)
    (hfill_pos : 0 < Metric.fillDistance (seqPrefixSet x k) Ω) :
    Metric.separationRadius (seqPrefixSet x (k + 1)) =
      if 2 < Metric.meshRatio (seqPrefixSet x k) Ω then
        Metric.separationRadius (seqPrefixSet x k)
      else
        Metric.fillDistance (seqPrefixSet x k) Ω / 2 := by
  have hP_fin := finite_seqPrefixSet x k
  have hP_nt := greedyFrom_seqPrefixSet_nontrivial x hm hinj hk
  have hP_ne : (seqPrefixSet x k).Nonempty := hP_nt.nonempty
  have hq_pos : 0 < Metric.separationRadius (seqPrefixSet x k) :=
    Metric.separationRadius_pos hP_fin hP_nt
  have hinf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne
    (hx_step k hk)).2
  have hnot : x k ∉ seqPrefixSet x k := by
    intro hmem
    rw [Metric.infDist_zero_of_mem hmem] at hinf
    linarith
  rw [seqPrefixSet_succ, separationRadius_insert_eq_min hP_fin hP_nt hnot, hinf]
  have hiff : 2 < Metric.meshRatio (seqPrefixSet x k) Ω ↔
      Metric.separationRadius (seqPrefixSet x k) <
        Metric.fillDistance (seqPrefixSet x k) Ω / 2 := by
    rw [Metric.meshRatio_def, lt_div_iff₀ hq_pos]
    constructor <;> intro h <;> linarith
  by_cases hgt : 2 < Metric.meshRatio (seqPrefixSet x k) Ω
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, min_eq_left (hiff.mp hgt).le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    have hle : Metric.fillDistance (seqPrefixSet x k) Ω / 2 ≤
        Metric.separationRadius (seqPrefixSet x k) := by
      by_contra! hlt
      exact hgt (hiff.mpr hlt)
    exact min_eq_right hle

private lemma greedyFrom_meshRatio_le_two_succ {E : Type*} [MetricSpace E]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {x : ℕ → E} {m : ℕ}
    (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    {k : ℕ} (hk : m ≤ k)
    (hρ : Metric.meshRatio (seqPrefixSet x k) Ω ≤ 2) :
    Metric.meshRatio (seqPrefixSet x (k + 1)) Ω ≤ 2 := by
  rcases (Metric.fillDistance_nonneg (seqPrefixSet x k) Ω).eq_or_lt with h0 | hpos
  · have h1 : Metric.fillDistance (seqPrefixSet x (k + 1)) Ω = 0 :=
      le_antisymm
        ((fillDistance_seqPrefixSet_antitone x hΩ_bdd (by omega)).trans h0.symm.le)
        (Metric.fillDistance_nonneg _ _)
    rw [Metric.meshRatio_def, h1, zero_div]
    norm_num
  · have hq_succ := greedyFrom_separationRadius_succ_of_fillDistance_pos hm hinj hx_step hk hpos
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hρ)] at hq_succ
    have hanti := fillDistance_seqPrefixSet_antitone x hΩ_bdd (by omega : 1 ≤ k)
    rw [Metric.meshRatio_def, hq_succ]
    have hhalf_pos : 0 < Metric.fillDistance (seqPrefixSet x k) Ω / 2 := by positivity
    rw [div_le_iff₀ hhalf_pos]
    linarith

private lemma greedyFrom_meshRatio_le_two_of_le_two {E : Type*} [MetricSpace E]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {x : ℕ → E} {m : ℕ}
    (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    {k n : ℕ} (hk : m ≤ k) (hkn : k ≤ n)
    (hρ : Metric.meshRatio (seqPrefixSet x k) Ω ≤ 2) :
    Metric.meshRatio (seqPrefixSet x n) Ω ≤ 2 := by
  induction hkn with
  | refl => exact hρ
  | @step n hkn ih =>
    exact greedyFrom_meshRatio_le_two_succ hΩ_bdd hm hinj hx_step (hk.trans hkn) ih

private lemma greedyFrom_separationRadius_eq_of_meshRatio_gt_two {E : Type*} [MetricSpace E]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {x : ℕ → E} {m : ℕ}
    (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    {n : ℕ} (hn : m ≤ n) (hgt : 2 < Metric.meshRatio (seqPrefixSet x n) Ω)
    {k : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    2 < Metric.meshRatio (seqPrefixSet x k) Ω ∧
      Metric.separationRadius (seqPrefixSet x k) =
        Metric.separationRadius (seqPrefixSet x m) := by
  have hgt_all : ∀ j, m ≤ j → j ≤ n → 2 < Metric.meshRatio (seqPrefixSet x j) Ω := by
    intro j hmj hjn
    by_contra! hle
    exact absurd hgt (not_lt.mpr (greedyFrom_meshRatio_le_two_of_le_two hΩ_bdd hm hinj hx_step
      hmj hjn hle))
  induction hmk with
  | refl => exact ⟨hgt_all m le_rfl hn, rfl⟩
  | @step k hmk ih =>
    obtain ⟨hk_gt, hk_q⟩ := ih (Nat.le_of_succ_le hkn)
    have hq_pos : 0 < Metric.separationRadius (seqPrefixSet x k) :=
      greedyFrom_separationRadius_pos x hm hinj hmk
    have hfill_pos : 0 < Metric.fillDistance (seqPrefixSet x k) Ω := by
      rw [Metric.meshRatio_def, lt_div_iff₀ hq_pos] at hk_gt
      linarith
    have hq_succ :=
      greedyFrom_separationRadius_succ_of_fillDistance_pos hm hinj hx_step hmk hfill_pos
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_gt h] at hq_succ
    exact ⟨hgt_all (k + 1) (Nat.le_succ_of_le hmk) hkn, hq_succ.trans hk_q⟩

private lemma greedyFrom_pairwise_dist_ge_of_meshRatio_gt_two {E : Type*} [MetricSpace E]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {x : ℕ → E} {m : ℕ}
    (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    {n : ℕ} (hn : m ≤ n) (hgt : 2 < Metric.meshRatio (seqPrefixSet x n) Ω)
    {i j : ℕ} (hij : i < j) (hjn : j < n) :
    2 * Metric.separationRadius (seqPrefixSet x m) ≤ dist (x i) (x j) := by
  by_cases hjm : j < m
  · have him : i < m := hij.trans hjm
    have hne : x i ≠ x j := fun h ↦ hij.ne (hinj (by simpa) (by simpa) h)
    exact two_mul_separationRadius_le_dist
      (mem_seqPrefixSet_iff.mpr ⟨i, him, rfl⟩)
      (mem_seqPrefixSet_iff.mpr ⟨j, hjm, rfl⟩) hne
  · have hmj : m ≤ j := by omega
    obtain ⟨hj_gt, hj_q⟩ := greedyFrom_separationRadius_eq_of_meshRatio_gt_two hΩ_bdd hm hinj
      hx_step hn hgt hmj hjn.le
    have hP_fin := finite_seqPrefixSet x j
    have hP_ne := seqPrefixSet_nonempty x (n := j) (by omega)
    have hj_inf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne
      (hx_step j hmj)).2
    have hq_pos : 0 < Metric.separationRadius (seqPrefixSet x j) :=
      greedyFrom_separationRadius_pos x hm hinj hmj
    have h2q_lt : 2 * Metric.separationRadius (seqPrefixSet x j) <
        Metric.fillDistance (seqPrefixSet x j) Ω := by
      rw [Metric.meshRatio_def, lt_div_iff₀ hq_pos] at hj_gt
      exact hj_gt
    have hxi_mem : x i ∈ seqPrefixSet x j := mem_seqPrefixSet_iff.mpr ⟨i, hij, rfl⟩
    have hinf_le : Metric.infDist (x j) (seqPrefixSet x j) ≤ dist (x i) (x j) := by
      rw [dist_comm]
      exact Metric.infDist_le_dist_of_mem hxi_mem
    linarith

/-- Volumetric packing upper bound: any `n` points in a compact domain `Ω ⊂ ℝ^d` (`d ≥ 1`) with
pairwise distances at least `2 * q > 0` satisfy
`n ≤ ⌊vol(Ω + B(0, q)) / vol(B(0, q))⌋`. -/
theorem packing_card_le_volume_div {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) {x : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {q : ℝ}
    (hq : 0 < q) (hx_mem : ∀ i < n, x i ∈ Ω)
    (hsep : ∀ i j : ℕ, i < j → j < n → 2 * q ≤ dist (x i) (x j)) :
    n ≤ Nat.floor
      (volume.real (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let S : Finset ℕ := Finset.range n
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.ball (x i) q) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rw [Metric.mem_ball] at hyi hyj
    have hi' : i < n := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < n := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have h2q : 2 * q ≤ dist (x i) (x j) := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hsep i j hlt hj'
      · rw [dist_comm]; exact hsep j i hlt hi'
    have htri : dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
    rw [dist_comm (x i) y] at htri
    linarith
  have hsub : (⋃ i ∈ S, Metric.ball (x i) q) ⊆
      Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    have hi' : i < n := Finset.mem_range.mp hi
    refine ⟨x i, hx_mem i hi', y - x i, ?_, add_sub_cancel (x i) y⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
    exact Metric.mem_ball.mp hyi
  have hvol_le : ∑ i ∈ S, volume (Metric.ball (x i) q) ≤
      volume (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact MeasureTheory.measure_mono hsub
  have hball_eq (y : EuclideanSpace ℝ (Fin d)) :
      volume (Metric.ball y q) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) := by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp_rw [hball_eq, Finset.sum_const, S, Finset.card_range, nsmul_eq_mul] at hvol_le
  have hsum_bdd : Bornology.IsBounded (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) :=
    hΩ_comp.isBounded.add Metric.isBounded_ball
  have hsum_ne_top : volume (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) ≠ ⊤ :=
    hsum_bdd.measure_lt_top.ne
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) :=
    Metric.measure_ball_pos volume 0 hq
  have hball_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  have hreal_le : (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) ≤
      volume.real (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) := by
    have htoReal := ENNReal.toReal_mono hsum_ne_top hvol_le
    simpa [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using htoReal
  have hv0_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q) :=
    ENNReal.toReal_pos hball_pos.ne' hball_ne_top
  exact Nat.le_floor ((le_div_iff₀ hv0_pos).mpr hreal_le)

end GreedyDynamicsHelpers

/-! ### Lemma 3.2 (`lem:dynamics`), Theorem 3.3 (`thm:main`), and Remark 3.4 (`rem:extension`) -/

section MainResults

private lemma isVGSeq_injOn_three {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) :
    Set.InjOn x (Set.Iio 3) := by
  intro i hi j hj hij
  have hi' : i < 3 := hi
  have hj' : j < 3 := hj
  interval_cases i <;> interval_cases j
  · rfl
  · exact absurd (hx.1.symm.trans (hij.trans hx.2.1)) (t.independent.injective.ne (by decide))
  · exact absurd (hx.1.symm.trans (hij.trans hx.2.2.1)) (t.independent.injective.ne (by decide))
  · exact absurd (hx.2.1.symm.trans (hij.trans hx.1)) (t.independent.injective.ne (by decide))
  · rfl
  · exact absurd (hx.2.1.symm.trans (hij.trans hx.2.2.1)) (t.independent.injective.ne (by decide))
  · exact absurd (hx.2.2.1.symm.trans (hij.trans hx.1)) (t.independent.injective.ne (by decide))
  · exact absurd (hx.2.2.1.symm.trans (hij.trans hx.2.1)) (t.independent.injective.ne (by decide))
  · rfl

/-- Every VG sequence `x` on a planar triangle `t` is injective. -/
theorem isVGSeq_injective {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) :
    Function.Injective x := by
  have hlt_ne : ∀ {i j : ℕ}, i < j → x i ≠ x j := by
    intro i j hij heq
    by_cases hj3 : j < 3
    · exact hij.ne (isVGSeq_injOn_three hx (hij.trans hj3) hj3 heq)
    · have hP_fin := finite_seqPrefixSet x j
      have hP_ne := seqPrefixSet_nonempty x (n := j) (by omega)
      have hdisk := isVGSeq_imp_isLargestEmptyDiskCenter hx (by omega : 3 ≤ j)
      have hinf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hdisk).2
      have hpos : 0 < Metric.fillDistance (seqPrefixSet x j) t.closedInterior :=
        fillDistance_pos_of_finite_tri t hP_fin hP_ne
      have hx_mem : x j ∈ seqPrefixSet x j := heq ▸ mem_seqPrefixSet_iff.mpr ⟨i, hij, rfl⟩
      rw [Metric.infDist_zero_of_mem hx_mem] at hinf
      linarith
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (hlt_ne h)
  · exact h
  · exact absurd heq.symm (hlt_ne h)

/-- **Lemma 3.2, Item 1 (`lem:dynamics`)**: separation radius recurrence along a VG sequence. -/
theorem vg_separationRadius_succ
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n) :
    Metric.separationRadius (seqPrefixSet x (n + 1)) =
      if 2 < Metric.meshRatio (seqPrefixSet x n) t.closedInterior then
        Metric.separationRadius (seqPrefixSet x n)
      else
        Metric.fillDistance (seqPrefixSet x n) t.closedInterior / 2 := by
  have hfill_pos : 0 < Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    fillDistance_pos_of_finite_tri t (finite_seqPrefixSet x n)
      (seqPrefixSet_nonempty x (n := n) (by omega))
  exact greedyFrom_separationRadius_succ_of_fillDistance_pos (by decide)
    (isVGSeq_injOn_three hx) (fun k hk ↦ isVGSeq_imp_isLargestEmptyDiskCenter hx hk) hn hfill_pos

/-- **Lemma 3.2, Item 2a (`lem:dynamics`)**: covering radius is nonincreasing along any
sequence prefix extension (`n ≥ 1`, hence in particular for `n ≥ 3` along a VG sequence). -/
theorem vg_fillDistance_antitone
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    Metric.fillDistance (seqPrefixSet x (n + 1)) t.closedInterior ≤
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
  Metric.fillDistance_anti_left
    (seqPrefixSet_nonempty x (n := n) (by omega))
    (seqPrefixSet_mono x (Nat.le_succ n))
    (isBounded_closedInterior_tri t)

/-- The set `X_n` of points in `t.closedInterior` attaining the covering radius
`fillDistance (seqPrefixSet x n) t.closedInterior` (Lemma 3.2). -/
def vgMaximizers (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | IsLargestEmptyDiskCenter (seqPrefixSet x n) t.closedInterior y}

/-- Definitional unfolding of `vgMaximizers`. -/
theorem vgMaximizers_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    vgMaximizers t x n =
      {y | IsLargestEmptyDiskCenter (seqPrefixSet x n) t.closedInterior y} := by
  rfl

/-- Membership characterization for `vgMaximizers`. -/
@[simp] theorem mem_vgMaximizers_iff {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ vgMaximizers t x n ↔ IsLargestEmptyDiskCenter (seqPrefixSet x n) t.closedInterior y :=
  Iff.rfl

/-- **Lemma 3.2, Item 2b (finiteness)**: for `n ≥ 3`, the set `vgMaximizers t x n` of largest
empty disk centers is finite. -/
theorem vg_largestEmptyDiskCenters_finite
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n) :
    (vgMaximizers t x n).Finite := by
  have hP_fin := finite_seqPrefixSet x n
  have hP_ne := seqPrefixSet_nonempty x (n := n) (by omega)
  have hV_sub := triangleVertexSet_subset_seqPrefixSet hx.1 hx.2.1 hx.2.2.1 hn
  have hpos : 0 < Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    fillDistance_pos_of_finite_tri t hP_fin hP_ne
  refine (vgCandidates_finite t hP_fin (isVGSeq_seqPrefixSet_subset hx n)).subset ?_
  intro y hy
  rw [mem_vgMaximizers_iff] at hy
  rcases largestEmptyDiskCenter_classification t hP_fin hP_ne hy with hcand | hvert
  · exact hcand
  · exfalso
    have hyP : y ∈ seqPrefixSet x n := hV_sub hvert
    have hinf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hP_fin hP_ne hy).2
    rw [Metric.infDist_zero_of_mem hyP] at hinf
    linarith

/-- **Lemma 3.2, Item 2b (strict decrease)**: after `|X_n|` additional VG steps, the covering
radius strictly decreases: `h(P_{n + |X_n|}; T) < h(P_n; T)`. -/
theorem vg_fillDistance_strict_decrease_maximizers
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n) :
    Metric.fillDistance (seqPrefixSet x (n + (vgMaximizers t x n).ncard)) t.closedInterior <
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior := by
  classical
  set m : ℕ := (vgMaximizers t x n).ncard
  have hX_fin : (vgMaximizers t x n).Finite := vg_largestEmptyDiskCenters_finite hx hn
  have hP_fin := finite_seqPrefixSet x n
  have hP_ne := seqPrefixSet_nonempty x (n := n) (by omega)
  have hpos : 0 < Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    fillDistance_pos_of_finite_tri t hP_fin hP_ne
  by_contra! hle
  have heq : Metric.fillDistance (seqPrefixSet x (n + m)) t.closedInterior =
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    le_antisymm
      (fillDistance_seqPrefixSet_anti_of_le x (isBounded_closedInterior_tri t)
        (by omega) (Nat.le_add_right n m))
      hle
  have heq_k : ∀ k : ℕ, k ≤ m →
      Metric.fillDistance (seqPrefixSet x (n + k)) t.closedInterior =
        Metric.fillDistance (seqPrefixSet x n) t.closedInterior := by
    intro k hk
    refine le_antisymm
      (fillDistance_seqPrefixSet_anti_of_le x (isBounded_closedInterior_tri t)
        (by omega) (Nat.le_add_right n k))
      ?_
    calc Metric.fillDistance (seqPrefixSet x n) t.closedInterior
        = Metric.fillDistance (seqPrefixSet x (n + m)) t.closedInterior := heq.symm
      _ ≤ Metric.fillDistance (seqPrefixSet x (n + k)) t.closedInterior :=
          fillDistance_seqPrefixSet_anti_of_le x (isBounded_closedInterior_tri t)
            (by omega) (Nat.add_le_add_left hk n)
  have hmem_X : ∀ k : ℕ, k < m → x (n + k) ∈ vgMaximizers t x n := by
    intro k hk
    have hnk : 3 ≤ n + k := by omega
    have hPk_fin := finite_seqPrefixSet x (n + k)
    have hPk_ne := seqPrefixSet_nonempty x (n := n + k) (by omega)
    have hdisk := isVGSeq_imp_isLargestEmptyDiskCenter hx hnk
    obtain ⟨hx_mem, hx_inf⟩ :=
      infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hPk_fin hPk_ne hdisk
    have hle_n : Metric.infDist (x (n + k)) (seqPrefixSet x n) ≤
        Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
      Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hx_mem
    have hge_n : Metric.fillDistance (seqPrefixSet x n) t.closedInterior ≤
        Metric.infDist (x (n + k)) (seqPrefixSet x n) := by
      rw [← heq_k k hk.le, ← hx_inf]
      exact Metric.infDist_le_infDist_of_subset (seqPrefixSet_mono x (Nat.le_add_right n k)) hP_ne
    rw [mem_vgMaximizers_iff]
    exact isLargestEmptyDiskCenter_of_infDist_eq_fillDistance hP_fin hP_ne hx_mem
      (le_antisymm hle_n hge_n)
  let M_fin : Finset (EuclideanSpace ℝ (Fin 2)) := hX_fin.toFinset
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range m).image (fun k ↦ x (n + k))
  have hS_sub : S ⊆ M_fin := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    exact hX_fin.mem_toFinset.mpr (hmem_X k (Finset.mem_range.mp hk))
  have hS_card : S.card = M_fin.card := by
    have hinj_k : Set.InjOn (fun k ↦ x (n + k)) (Finset.range m : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.add_left_cancel (isVGSeq_injective hx hab)
    rw [Finset.card_image_of_injOn hinj_k, Finset.card_range]
    exact Set.ncard_eq_toFinset_card _ hX_fin
  have hS_eq : S = M_fin := Finset.eq_of_subset_of_card_le hS_sub hS_card.ge
  have hX_sub : vgMaximizers t x n ⊆ seqPrefixSet x (n + m) := by
    intro y hy
    have hyM : y ∈ M_fin := hX_fin.mem_toFinset.mpr hy
    rw [← hS_eq, Finset.mem_image] at hyM
    obtain ⟨k, hk, rfl⟩ := hyM
    exact mem_seqPrefixSet_iff.mpr ⟨n + k, Nat.add_lt_add_left (Finset.mem_range.mp hk) n, rfl⟩
  have hPm_fin := finite_seqPrefixSet x (n + m)
  have hPm_ne := seqPrefixSet_nonempty x (n := n + m) (by omega)
  obtain ⟨z, hz_mem, hz_disk⟩ :=
    exists_isLargestEmptyDiskCenter (isCompact_closedInterior_tri t)
      (nonempty_closedInterior_tri t) hPm_fin.isClosed hPm_ne
  have hz_inf := (infDist_eq_fillDistance_of_isLargestEmptyDiskCenter hPm_fin hPm_ne hz_disk).2
  have hz_le : Metric.infDist z (seqPrefixSet x n) ≤
      Metric.fillDistance (seqPrefixSet x n) t.closedInterior :=
    Metric.le_fillDistance_of_mem (isBounded_closedInterior_tri t) hz_mem
  have hz_ge : Metric.fillDistance (seqPrefixSet x n) t.closedInterior ≤
      Metric.infDist z (seqPrefixSet x n) := by
    rw [← heq, ← hz_inf]
    exact Metric.infDist_le_infDist_of_subset (seqPrefixSet_mono x (Nat.le_add_right n m)) hP_ne
  have hz_max : z ∈ vgMaximizers t x n := by
    rw [mem_vgMaximizers_iff]
    exact isLargestEmptyDiskCenter_of_infDist_eq_fillDistance hP_fin hP_ne hz_mem
      (le_antisymm hz_le hz_ge)
  have hz_in : z ∈ seqPrefixSet x (n + m) := hX_sub hz_max
  rw [Metric.infDist_zero_of_mem hz_in] at hz_inf
  linarith

/-- **Lemma 3.2, Item 3 (`lem:dynamics`)**: if `2 < Metric.meshRatio (seqPrefixSet x n)
t.closedInterior` (`n ≥ 3`), then all pairwise distances among the first `n` points are at least
`2 * Metric.separationRadius (seqPrefixSet x 3)`. -/
theorem vg_pairwise_dist_ge_of_meshRatio_gt_two
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) {n : ℕ} (hn : 3 ≤ n)
    (hgt : 2 < Metric.meshRatio (seqPrefixSet x n) t.closedInterior)
    {i j : ℕ} (hij : i < j) (hjn : j < n) :
    2 * Metric.separationRadius (seqPrefixSet x 3) ≤ dist (x i) (x j) :=
  greedyFrom_pairwise_dist_ge_of_meshRatio_gt_two (isBounded_closedInterior_tri t) (by decide)
    (isVGSeq_injOn_three hx) (fun k hk ↦ isVGSeq_imp_isLargestEmptyDiskCenter hx hk)
    hn hgt hij hjn

/-- **Theorem 3.3, Item 1 (`thm:main`)**: if the initial three-vertex mesh ratio is at most `2`,
then `Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤ 2` for all `n ≥ 3`. -/
theorem vg_meshRatio_le_two_of_init_le_two
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x)
    (hinit : Metric.meshRatio (seqPrefixSet x 3) t.closedInterior ≤ 2)
    {n : ℕ} (hn : 3 ≤ n) :
    Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤ 2 :=
  greedyFrom_meshRatio_le_two_of_le_two (isBounded_closedInterior_tri t) (by decide)
    (isVGSeq_injOn_three hx) (fun k hk ↦ isVGSeq_imp_isLargestEmptyDiskCenter hx hk)
    le_rfl hn hinit

/-- **Theorem 3.3, Item 2 (`thm:main`)**: for any VG sequence on `t`, once
`n > Nat.floor ((t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2) / (Real.pi * q₃ ^ 2))` (with
`n ≥ 3`), the mesh ratio satisfies `Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤ 2`. -/
theorem vg_meshRatio_le_two_eventually
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x)
    {n : ℕ} (hn : 3 ≤ n)
    (hK : Nat.floor
      ((t.area + t.perimeter * Metric.separationRadius (seqPrefixSet x 3) +
        Real.pi * Metric.separationRadius (seqPrefixSet x 3) ^ 2) /
      (Real.pi * Metric.separationRadius (seqPrefixSet x 3) ^ 2)) < n) :
    Metric.meshRatio (seqPrefixSet x n) t.closedInterior ≤ 2 := by
  by_contra! hgt
  set q₃ : ℝ := Metric.separationRadius (seqPrefixSet x 3)
  have hq₃ : 0 < q₃ :=
    greedyFrom_separationRadius_pos x (by decide) (isVGSeq_injOn_three hx) le_rfl
  have hle_pack := packing_card_le_volume_div (by decide) (isCompact_closedInterior_tri t) hq₃
    (fun i _ ↦ isVGSeq_mem_closedInterior hx i)
    (fun i j hij hjn ↦ vg_pairwise_dist_ge_of_meshRatio_gt_two hx hn hgt hij hjn)
  have hvol_sum :
      volume.real (t.closedInterior + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q₃) =
        t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2 :=
    t.measureReal_closedInterior_add_ball hq₃
  have hvol_ball :
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) q₃) = Real.pi * q₃ ^ 2 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hq₃.le, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hvol_sum, hvol_ball] at hle_pack
  omega

/-- **Corollary (Theorem 3.3)**: every VG sequence on `t` is quasi-uniform over
`t.closedInterior`. -/
theorem vg_isQuasiUniformSeq (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : IsVGSeq t x) :
    IsQuasiUniformSeq x t.closedInterior := by
  refine isQuasiUniformSeq_iff.mpr ⟨isVGSeq_mem_closedInterior hx, isVGSeq_injective hx, ?_⟩
  let q₃ : ℝ := Metric.separationRadius (seqPrefixSet x 3)
  let K : ℕ := Nat.floor
    ((t.area + t.perimeter * q₃ + Real.pi * q₃ ^ 2) / (Real.pi * q₃ ^ 2))
  let I : Finset ℕ := Finset.Icc 2 (max 2 K)
  have hI_ne : I.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  let C : ℝ := max 2 (I.sup' hI_ne fun n ↦ Metric.meshRatio (seqPrefixSet x n) t.closedInterior)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  by_cases hn_le : n ≤ max 2 K
  · exact (Finset.le_sup' (fun m ↦ Metric.meshRatio (seqPrefixSet x m) t.closedInterior)
      (Finset.mem_Icc.mpr ⟨hn, hn_le⟩)).trans (le_max_right _ _)
  · have hn3 : 3 ≤ n := by omega
    have hnK : K < n := by omega
    exact (vg_meshRatio_le_two_eventually hx hn3 hnK).trans (le_max_left _ _)

/-- **Remark 3.4 (`rem:extension`, greedy packing from `m ≥ 2` distinct points)**: on any compact
domain `Ω ⊂ ℝ^d` (`d ≥ 1`), a greedy packing sequence initialized with `m ≥ 2` distinct points in
`Ω` attains mesh ratio `≤ 2` for all
`n > Nat.floor (volume.real (Ω + ball 0 q₀) / volume.real (ball 0 q₀))`. -/
theorem greedyFrom_meshRatio_le_two_eventually {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {m : ℕ} (hm : 2 ≤ m)
    (hx_mem : ∀ i < m, x i ∈ Ω) (hinj : Set.InjOn x (Set.Iio m))
    (hx_step : ∀ k, m ≤ k → IsLargestEmptyDiskCenter (seqPrefixSet x k) Ω (x k))
    {n : ℕ}
    (hK : Nat.floor
      (volume.real (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (Metric.separationRadius (seqPrefixSet x m))) /
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (Metric.separationRadius (seqPrefixSet x m)))) < n) :
    Metric.meshRatio (seqPrefixSet x n) Ω ≤ 2 := by
  set q₀ : ℝ := Metric.separationRadius (seqPrefixSet x m)
  have hq₀ : 0 < q₀ := greedyFrom_separationRadius_pos x hm hinj le_rfl
  have hm_le_K : m ≤ Nat.floor
      (volume.real (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q₀) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) q₀)) :=
    packing_card_le_volume_div hd hΩ_comp hq₀ hx_mem (fun i j hij hjm ↦ by
      have him : i < m := hij.trans hjm
      have hne : x i ≠ x j := fun h ↦ hij.ne (hinj (by simpa) (by simpa) h)
      exact two_mul_separationRadius_le_dist
        (mem_seqPrefixSet_iff.mpr ⟨i, him, rfl⟩)
        (mem_seqPrefixSet_iff.mpr ⟨j, hjm, rfl⟩) hne)
  have hmn : m ≤ n := by omega
  by_contra! hgt
  have hle_pack := packing_card_le_volume_div hd hΩ_comp hq₀
    (fun i _ ↦ greedyFrom_mem_domain hx_mem hx_step i)
    (fun i j hij hjn ↦
      greedyFrom_pairwise_dist_ge_of_meshRatio_gt_two hΩ_comp.isBounded hm hinj hx_step
        hmn hgt hij hjn)
  omega

/-- **Remark 3.4 (`rem:extension`, simple greedy specialization)**: if `x` is a simple greedy
packing sequence on compact `Ω ⊂ ℝ^d` (`d ≥ 1`) whose first `m ≥ 2` points are distinct, then
`Metric.meshRatio (seqPrefixSet x n) Ω ≤ 2` for all `n > K`. -/
theorem simpleGreedy_meshRatio_le_two_eventually {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : IsSimpleGreedySeq Ω x)
    {m : ℕ} (hm : 2 ≤ m) (hinj : Set.InjOn x (Set.Iio m))
    {n : ℕ}
    (hK : Nat.floor
      (volume.real (Ω + Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (Metric.separationRadius (seqPrefixSet x m))) /
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (Metric.separationRadius (seqPrefixSet x m)))) < n) :
    Metric.meshRatio (seqPrefixSet x n) Ω ≤ 2 := by
  refine greedyFrom_meshRatio_le_two_eventually hd hΩ_comp hm
    (fun i _ ↦ hx.mem_domain i) hinj (fun k hk ↦ ?_) hK
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  exact hx.2 r

end MainResults

end Papers.arxiv_2511_07909
