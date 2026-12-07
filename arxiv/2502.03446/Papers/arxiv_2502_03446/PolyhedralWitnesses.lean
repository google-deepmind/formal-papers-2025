module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "Cheap
   and stable quadrature on polyhedral elements", arXiv:2502.03446 (v1),
   https://arxiv.org/abs/2502.03446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03446.PolyhedralDomains
public import Papers.arxiv_2502_03446.PolyhedralQuadrature
public import Papers.arxiv_2502_03446.TorusPrismDomain
public import Mathlib.Analysis.Convex.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Concrete 3D Polyhedral Witnesses for `CheapQ` (`unitTetPoly`, `lPrism`, `torusPrismDomain`)

Non-degenerate 3D polyhedral quadrature witnesses inside `[-1, 1]^3` (`arXiv:2502.03446v1`,
Section 3), proved under standard Lean axioms:

1. **Convex simplex (`unitTetPoly`)**: `{x > 0, y > 0, z > 0, x + y + z < 1}`, with
   `cheapQ_unitTetPoly_{exact,tendsto_volume,stabilityRatio,error_bound,error_rate}`.
2. **Cell-decomposed nonconvex L-prism (`lPrismPoly`)**: finite disjoint union of two open box
   cells, with `cheapQ_lPrismPoly_{exact,tendsto_volume,stabilityRatio,error_bound,error_rate}`.
3. **Un-decomposed nonconvex L-prism (`lPrismDomain`)**: intrinsic 8-face exterior boundary
   `CheapQ` realization with no internal partition face at `x₀ = 0`:
   `cheapQ_lPrismDomain_{exact,tendsto_volume,stabilityRatio,error_bound,error_rate}`.
4. **Un-decomposed multiply-connected square-torus prism (`torusPrismDomain`)**: 3D square prism
   pierced by a central through-hole (`torusPrismHoleDisjoint`), certified via its 10 exterior
   planar faces:
   `cheapQ_torusPrismDomain_{exact,tendsto_volume,stabilityRatio,error_bound,error_rate}`.
-/

public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal Matrix NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2502_03446

private lemma error_rate_of_tendsto_and_bound
    {Ω : Set (Fin 3 → ℝ)} {w : (n : ℕ) → (Fin 3 → Fin (n + 1)) → ℝ}
    (htend : Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1), |w n idx|)
      Filter.atTop (nhds (volume.real Ω)))
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3))
    (hbound : ∀ n : ℕ, |(∫ x in Ω, f x) - ∑ idx : Fin 3 → Fin (n + 1),
        w n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤
      (volume.real Ω + ∑ idx : Fin 3 → Fin (n + 1), |w n idx|) *
        bestUniformPolyApproxError n (refCube 3) f) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(∫ x in Ω, f x) - ∑ idx : Fin 3 → Fin (n + 1),
      w n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let S : ℕ → ℝ := fun m ↦ ∑ idx : Fin 3 → Fin (m + 1), |w m idx|
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ S
  let pref : ℝ := volume.real Ω + max (volume.real Ω + 1) M₀ + 1
  have hpref_pos : 0 < pref := by
    have := MeasureTheory.measureReal_nonneg (μ := volume) (s := Ω)
    linarith [le_max_left (volume.real Ω + 1) M₀]
  have hab : ∀ j : Fin 3, (-1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hbox : refCube 3 = cartBox (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    rw [refCube_def, cartBox_def]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_jackson_bound_of_contDiffOn_cartBox hab (hbox ▸ hf)
  refine ⟨pref * C₀, mul_pos hpref_pos hC₀_pos, fun n hn ↦ ?_⟩
  have hSn : S n ≤ max (volume.real Ω + 1) M₀ := by
    by_cases hnN : N ≤ n
    · have hnd := (Real.dist_eq (S n) (volume.real Ω)) ▸ (hN n hnN)
      exact (le_of_lt (by linarith [(abs_lt.mp hnd).2])).trans (le_max_left _ _)
    · exact (Finset.le_sup' S (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  exact (hbound n).trans ((mul_le_mul_of_nonneg_right (by dsimp [pref]; linarith)
    (bestUniformPolyApproxError_nonneg n (refCube 3) f)).trans
    ((mul_le_mul_of_nonneg_left (hbox ▸ hC₀ n hn) hpref_pos.le).trans (le_of_eq (by ring))))

/-! ### 1. Convex Tetrahedron Witness (`unitTetPoly`) -/

section UnitTetrahedron

/-- Outer unit normals of `{x > 0, y > 0, z > 0, x + y + z < 1}`. -/
def tetNu : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => -EuclideanSpace.single 0 1 | 1 => -EuclideanSpace.single 1 1
  | 2 => -EuclideanSpace.single 2 1 | 3 => WithLp.toLp 2 (fun _ : Fin 3 ↦ (Real.sqrt 3)⁻¹)

/-- Half-space thresholds of `{x > 0, y > 0, z > 0, x + y + z < 1}`. -/
def tetC : Fin 4 → ℝ | 0 => 0 | 1 => 0 | 2 => 0 | 3 => (Real.sqrt 3)⁻¹

/-- Concrete non-box 3D tetrahedron `{x > 0, y > 0, z > 0, x + y + z < 1}` inside `[-1, 1]^3`. -/
def unitTetPoly : Set (Fin 3 → ℝ) := WithLp.ofLp '' TauCeti.openPolyhedron tetNu tetC

theorem norm_tetNu (i : Fin 4) : ‖tetNu i‖ = 1 := by
  fin_cases i <;> try (dsimp [tetNu]; simp [PiLp.norm_single])
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp only [tetNu, Fin.sum_univ_three, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change (Real.sqrt 3)⁻¹ ^ 2 + (Real.sqrt 3)⁻¹ ^ 2 + (Real.sqrt 3)⁻¹ ^ 2 = 1 ^ 2
  field_simp [h3]; norm_num

theorem pairwise_ne_tetNu : Pairwise fun i j ↦ tetNu i ≠ tetNu j := by
  intro i j hij h
  have hs3 : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hv : ∀ k : Fin 3, (tetNu i) k = (tetNu j) k :=
    fun k ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; simp only [tetNu, PiLp.neg_apply,
    PiLp.single_apply, Fin.isValue, PiLp.toLp_apply, ↓reduceIte, Fin.reduceEq] at h0 h1 h2; linarith

@[grind =]
theorem mem_unitTetPoly_iff {x : Fin 3 → ℝ} :
    x ∈ unitTetPoly ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 1 := by
  have hs3 : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hinner3 : ∀ p : EuclideanSpace ℝ (Fin 3),
      ⟪p, tetNu 3⟫ = (p 0 + p 1 + p 2) * (Real.sqrt 3)⁻¹ :=
    fun p ↦ by simp [tetNu, PiLp.inner_apply, Fin.sum_univ_three]; ring
  constructor
  · rintro ⟨p, hp, rfl⟩; rw [TauCeti.mem_openPolyhedron_iff] at hp
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    simp only [tetNu, tetC, inner_neg_right, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, one_mul, neg_lt_zero, Fin.isValue] at h0 h1 h2
    rw [hinner3] at h3; change (p 0 + p 1 + p 2) * (Real.sqrt 3)⁻¹ < (Real.sqrt 3)⁻¹ at h3
    exact ⟨h0, h1, h2, lt_of_mul_lt_mul_right (by simpa using h3) hs3.le⟩
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨WithLp.toLp 2 x, ?_, rfl⟩
    rw [TauCeti.mem_openPolyhedron_iff]; intro i; fin_cases i <;> dsimp
    · simpa [tetNu, tetC, inner_neg_right, EuclideanSpace.inner_single_right] using h0
    · simpa [tetNu, tetC, inner_neg_right, EuclideanSpace.inner_single_right] using h1
    · simpa [tetNu, tetC, inner_neg_right, EuclideanSpace.inner_single_right] using h2
    · rw [hinner3]; dsimp [tetC]; simpa only [one_mul] using mul_lt_mul_of_pos_right h3 hs3

theorem unitTetPoly_nonempty : unitTetPoly.Nonempty :=
  ⟨fun _ ↦ (1 / 4 : ℝ), mem_unitTetPoly_iff.mpr (by norm_num)⟩

theorem unitTetPoly_subset_refCube : unitTetPoly ⊆ refCube 3 := fun _ hx ↦
  let ⟨h0, h1, h2, h3⟩ := mem_unitTetPoly_iff.mp hx
  mem_refCube_iff.mpr fun k ↦ by fin_cases k <;> dsimp <;> constructor <;> linarith

theorem isBounded_openPolyhedron_tet : Bornology.IsBounded (TauCeti.openPolyhedron tetNu tetC) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun p hp ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := mem_unitTetPoly_iff.mp ⟨p, hp, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg p) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [show p 0 < 1 by linarith, show p 1 < 1 by linarith, show p 2 < 1 by linarith]

/-- The unit tetrahedron `unitTetPoly` has positive 3D Lebesgue volume. -/
theorem volume_unitTetPoly_pos : 0 < volume.real unitTetPoly := by
  let B₀ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) (1 / 4)
  have hB₀_sub : B₀ ⊆ unitTetPoly := fun x hx ↦ by
    rw [Set.mem_univ_pi] at hx; rw [mem_unitTetPoly_iff]
    exact ⟨(hx 0).1, (hx 1).1, (hx 2).1, by linarith [(hx 0).2, (hx 1).2, (hx 2).2]⟩
  have hB₀_pos : 0 < volume B₀ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi, Fin.prod_univ_three, Real.volume_Ioo]; simp
  exact ENNReal.toReal_pos (hB₀_pos.trans_le (measure_mono hB₀_sub)).ne'
    ((measure_mono unitTetPoly_subset_refCube).trans_lt (isCompact_refCube 3).measure_lt_top).ne

/-- **Tetrahedron `CheapQ` exactness**. -/
theorem cheapQ_unitTetPoly_exact (n : ℕ) {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in unitTetPoly, MvPolynomial.eval x f = ∑ idx : Fin 3 → Fin (n + 1),
      cheapQFacetWeight tetNu tetC n idx * MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f :=
  cheapQ_convexPolyhedron_exact norm_tetNu pairwise_ne_tetNu tetC isBounded_openPolyhedron_tet
    unitTetPoly_subset_refCube n hf

/-- **Tetrahedron `CheapQ` stability**. -/
theorem cheapQ_unitTetPoly_tendsto_volume : Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1),
    |cheapQFacetWeight tetNu tetC n idx|) Filter.atTop (nhds (volume.real unitTetPoly)) :=
  cheapQ_convexPolyhedron_tendsto_volume norm_tetNu pairwise_ne_tetNu tetC
    isBounded_openPolyhedron_tet unitTetPoly_subset_refCube

/-- **Tetrahedron `CheapQ` stability ratio**. -/
theorem cheapQ_unitTetPoly_stabilityRatio : Filter.Tendsto (fun n ↦ (∑ idx : Fin 3 → Fin (n + 1),
    |cheapQFacetWeight tetNu tetC n idx|) / volume.real unitTetPoly) Filter.atTop (nhds 1) := by
  simpa only [div_self volume_unitTetPoly_pos.ne'] using
    cheapQ_unitTetPoly_tendsto_volume.div_const (volume.real unitTetPoly)

/-- **Tetrahedron `CheapQ` error bound** for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_unitTetPoly_error_bound (n : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (refCube 3)) : |(∫ x in unitTetPoly, f x) - ∑ idx : Fin 3 → Fin (n + 1),
      cheapQFacetWeight tetNu tetC n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤
    (volume.real unitTetPoly + ∑ idx : Fin 3 → Fin (n + 1), |cheapQFacetWeight tetNu tetC n idx|) *
      bestUniformPolyApproxError n (refCube 3) f :=
  cheapQ_convexPolyhedron_error_bound norm_tetNu pairwise_ne_tetNu tetC
    isBounded_openPolyhedron_tet unitTetPoly_subset_refCube n hf

/-- **Tetrahedron `CheapQ` convergence rate** for intrinsic `f ∈ C^{k+1}([-1, 1]^3)`. -/
theorem cheapQ_unitTetPoly_error_rate {k : ℕ} {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(∫ x in unitTetPoly, f x) - ∑ idx : Fin 3 → Fin (n + 1),
      cheapQFacetWeight tetNu tetC n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤
        C * (n : ℝ) ^ (-(k : ℝ)) :=
  cheapQ_convexPolyhedron_error_rate norm_tetNu pairwise_ne_tetNu tetC
    isBounded_openPolyhedron_tet unitTetPoly_subset_refCube hf

end UnitTetrahedron

/-! ### 2. Cell-Decomposed Nonconvex 3D L-Prism Witness (`lPrismPoly`) -/

section LPrismBiUnion

/-- Outer unit normals of an axis-aligned 3D Cartesian box presentation. -/
def boxFacetNormal : Fin 3 ⊕ Fin 3 → EuclideanSpace ℝ (Fin 3)
  | Sum.inl k => EuclideanSpace.single k 1 | Sum.inr k => -EuclideanSpace.single k 1

/-- Half-space thresholds for `{x | ∀ k, a k < x k ∧ x k < b k}`. -/
def boxFacetThreshold (a b : Fin 3 → ℝ) : Fin 3 ⊕ Fin 3 → ℝ
  | Sum.inl k => b k | Sum.inr k => -a k

theorem norm_boxFacetNormal (i : Fin 3 ⊕ Fin 3) : ‖boxFacetNormal i‖ = 1 := by
  cases i <;> simp [boxFacetNormal, PiLp.norm_single]

theorem pairwise_ne_boxFacetNormal : Pairwise fun i j ↦ boxFacetNormal i ≠ boxFacetNormal j := by
  intro i j hij h; rcases i with k | k <;> rcases j with m | m <;>
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h
  · simp [boxFacetNormal, show k ≠ m from fun e ↦ hij (e ▸ rfl)] at hv
  · by_cases hkm : k = m <;> simp [boxFacetNormal, hkm] at hv; norm_num at hv
  · by_cases hkm : k = m <;> simp [boxFacetNormal, hkm] at hv; norm_num at hv
  · simp [boxFacetNormal, show k ≠ m from fun e ↦ hij (e ▸ rfl)] at hv

theorem mem_openPolyhedron_box_iff (a b : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ TauCeti.openPolyhedron boxFacetNormal (boxFacetThreshold a b) ↔
      ∀ k : Fin 3, a k < p k ∧ p k < b k := by
  rw [TauCeti.mem_openPolyhedron_iff]; constructor
  · intro hp k; have hl := hp (Sum.inl k); have hr := hp (Sum.inr k)
    simp only [boxFacetNormal, boxFacetThreshold, inner_neg_right,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at hl hr
    exact ⟨by linarith, hl⟩
  · intro hk i; rcases i with k | k <;> simp only [boxFacetNormal, boxFacetThreshold,
      inner_neg_right, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    · exact (hk k).2
    · linarith [(hk k).1]

theorem isBounded_openPolyhedron_box (a b : Fin 3 → ℝ) :
    Bornology.IsBounded (TauCeti.openPolyhedron boxFacetNormal (boxFacetThreshold a b)) := by
  let S := ∑ k : Fin 3, (max |a k| |b k|) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨S + 1, fun p hp ↦ ?_⟩
  rw [mem_openPolyhedron_box_iff] at hp; rw [Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg p) (by linarith), EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (by nlinarith)
  have habs : |p k| ≤ max |a k| |b k| := abs_le.mpr
    ⟨le_trans (neg_le.mp ((neg_le_abs (a k)).trans (le_max_left _ _))) (hp k).1.le,
      (hp k).2.le.trans ((le_abs_self (b k)).trans (le_max_right _ _))⟩
  simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (p k), habs]) habs

/-- Lower box corners for the two open box cells of the nonconvex 3D L-shaped prism. -/
def lPrismA : Fin 2 → Fin 3 → ℝ
  | 0 => ![-1 / 2, -1 / 2, -1 / 2] | 1 => ![0, -1 / 2, -1 / 2]

/-- Upper box corners for the two open box cells of the nonconvex 3D L-shaped prism. -/
def lPrismB : Fin 2 → Fin 3 → ℝ
  | 0 => ![0, 1 / 2, 1 / 2] | 1 => ![1 / 2, 0, 1 / 2]

/-- Concrete nonconvex 3D L-shaped prism `lPrismPoly ⊆ [-1, 1]^3`. -/
def lPrismPoly : Set (Fin 3 → ℝ) := ⋃ a ∈ (Finset.univ : Finset (Fin 2)),
  WithLp.ofLp '' TauCeti.openPolyhedron boxFacetNormal (boxFacetThreshold (lPrismA a) (lPrismB a))

@[grind =]
theorem mem_lPrismPoly_iff {x : Fin 3 → ℝ} : x ∈ lPrismPoly ↔
    (-1 / 2 < x 0 ∧ x 0 < 0 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 ∧ -1 / 2 < x 2 ∧ x 2 < 1 / 2) ∨
    (0 < x 0 ∧ x 0 < 1 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 0 ∧ -1 / 2 < x 2 ∧ x 2 < 1 / 2) := by
  rw [lPrismPoly, Set.mem_iUnion₂]; constructor
  · rintro ⟨a, _, p, hp, rfl⟩; rw [mem_openPolyhedron_box_iff] at hp; fin_cases a
    · exact Or.inl ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2, (hp 2).1, (hp 2).2⟩
    · exact Or.inr ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2, (hp 2).1, (hp 2).2⟩
  · rintro (⟨h0l, h0r, h1l, h1r, h2l, h2r⟩ | ⟨h0l, h0r, h1l, h1r, h2l, h2r⟩)
    · refine ⟨0, Finset.mem_univ _, WithLp.toLp 2 x, (mem_openPolyhedron_box_iff _ _ _).mpr
        fun k ↦ by fin_cases k <;> dsimp [lPrismA, lPrismB] <;> constructor <;> assumption, rfl⟩
    · refine ⟨1, Finset.mem_univ _, WithLp.toLp 2 x, (mem_openPolyhedron_box_iff _ _ _).mpr
        fun k ↦ by fin_cases k <;> dsimp [lPrismA, lPrismB] <;> constructor <;> assumption, rfl⟩

theorem disjoint_lPrism_cells :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise (fun a b ↦ Disjoint
      (TauCeti.openPolyhedron boxFacetNormal (boxFacetThreshold (lPrismA a) (lPrismB a)))
      (TauCeti.openPolyhedron boxFacetNormal (boxFacetThreshold (lPrismA b) (lPrismB b)))) := by
  intro a _ b _ hab; rw [Set.disjoint_left]; intro p hpa hpb
  rw [mem_openPolyhedron_box_iff] at hpa hpb; have hpa0 := hpa 0; have hpb0 := hpb 0
  fin_cases a <;> fin_cases b <;> simp [lPrismA, lPrismB] at hpa0 hpb0 <;>
    first | exact hab rfl | linarith

/-- `lPrismPoly` is nonconvex: midpoint `0` of `[-1/4, 1/4, 0]` and `[1/4, -1/4, 0]` is outside. -/
theorem not_convex_lPrismPoly : ¬Convex ℝ lPrismPoly := by
  intro hconv; let p₁ : Fin 3 → ℝ := ![-1 / 4, 1 / 4, 0]; let p₂ : Fin 3 → ℝ := ![1 / 4, -1 / 4, 0]
  have hmid := hconv ((mem_lPrismPoly_iff (x := p₁)).mpr (Or.inl (by norm_num [p₁])))
    ((mem_lPrismPoly_iff (x := p₂)).mpr (Or.inr (by norm_num [p₂])))
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have h0 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) 0 = 0 := by simp [p₁, p₂]; ring
  rw [mem_lPrismPoly_iff] at hmid; rcases hmid with h | h <;> linarith [h.1, h.2.1]

theorem lPrismPoly_subset_refCube : lPrismPoly ⊆ refCube 3 := fun _ hx ↦ mem_refCube_iff.mpr
  fun k ↦ by rcases mem_lPrismPoly_iff.mp hx with h | h <;> fin_cases k <;>
    dsimp <;> constructor <;> linarith

/-- The nonconvex L-prism `lPrismPoly` has positive 3D Lebesgue volume. -/
theorem volume_lPrismPoly_pos : 0 < volume.real lPrismPoly := by
  let B₀ : Set (Fin 3 → ℝ) := Set.univ.pi fun k : Fin 3 ↦
    if k = 0 then Set.Ioo (-1 / 2 : ℝ) 0 else Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hB₀_sub : B₀ ⊆ lPrismPoly := fun x hx ↦ by
    rw [Set.mem_univ_pi] at hx; rw [mem_lPrismPoly_iff]; left; have h0 := hx 0; have h1 := hx 1
    have h2 := hx 2; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  have hB₀_pos : 0 < volume B₀ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioo]; norm_num
  exact ENNReal.toReal_pos (hB₀_pos.trans_le (measure_mono hB₀_sub)).ne'
    ((measure_mono lPrismPoly_subset_refCube).trans_lt (isCompact_refCube 3).measure_lt_top).ne

/-- **Nonconvex L-prism `CheapQ` exactness**. -/
theorem cheapQ_lPrismPoly_exact (n : ℕ) {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in lPrismPoly, MvPolynomial.eval x f = ∑ idx : Fin 3 → Fin (n + 1),
      cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
        (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx *
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f :=
  cheapQ_biUnion_polyhedra_exact Finset.univ _ _ (fun _ _ ↦ norm_boxFacetNormal)
    (fun _ _ ↦ pairwise_ne_boxFacetNormal) (fun _ _ ↦ isBounded_openPolyhedron_box _ _)
    disjoint_lPrism_cells lPrismPoly_subset_refCube n hf

/-- **Nonconvex L-prism `CheapQ` asymptotic stability**. -/
theorem cheapQ_lPrismPoly_tendsto_volume : Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1),
    |cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
      (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx|)
    Filter.atTop (nhds (volume.real lPrismPoly)) :=
  cheapQ_biUnion_polyhedra_tendsto_volume Finset.univ _ _ (fun _ _ ↦ norm_boxFacetNormal)
    (fun _ _ ↦ pairwise_ne_boxFacetNormal) (fun _ _ ↦ isBounded_openPolyhedron_box _ _)
    disjoint_lPrism_cells lPrismPoly_subset_refCube

/-- **Nonconvex L-prism `CheapQ` stability ratio**. -/
theorem cheapQ_lPrismPoly_stabilityRatio : Filter.Tendsto (fun n ↦ (∑ idx : Fin 3 → Fin (n + 1),
    |cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
      (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx|) / volume.real lPrismPoly)
    Filter.atTop (nhds 1) := by simpa only [div_self volume_lPrismPoly_pos.ne'] using
  cheapQ_lPrismPoly_tendsto_volume.div_const (volume.real lPrismPoly)

/-- **Nonconvex L-prism `CheapQ` error bound** for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_lPrismPoly_error_bound (n : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (refCube 3)) : |(∫ x in lPrismPoly, f x) - ∑ idx : Fin 3 → Fin (n + 1),
      cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
        (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx *
        f (gaussChebyshevCubeNode 3 n idx)| ≤ (volume.real lPrismPoly + ∑ idx : Fin 3 → Fin (n + 1),
      |cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
        (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx|) *
      bestUniformPolyApproxError n (refCube 3) f :=
  cheapQ_biUnion_polyhedra_error_bound Finset.univ _ _ (fun _ _ ↦ norm_boxFacetNormal)
    (fun _ _ ↦ pairwise_ne_boxFacetNormal) (fun _ _ ↦ isBounded_openPolyhedron_box _ _)
    disjoint_lPrism_cells lPrismPoly_subset_refCube n hf

/-- **Nonconvex L-prism `CheapQ` convergence rate** for intrinsic `f ∈ C^{k+1}([-1, 1]^3)`. -/
theorem cheapQ_lPrismPoly_error_rate {k : ℕ} {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(∫ x in lPrismPoly, f x) - ∑ idx : Fin 3 → Fin (n + 1),
      cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
        (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx *
        f (gaussChebyshevCubeNode 3 n idx)| ≤ C * (n : ℝ) ^ (-(k : ℝ)) :=
  error_rate_of_tendsto_and_bound
    (w := fun n idx ↦ cheapQBiUnionFacetWeight Finset.univ (fun _ ↦ boxFacetNormal)
      (fun a ↦ boxFacetThreshold (lPrismA a) (lPrismB a)) n idx)
    cheapQ_lPrismPoly_tendsto_volume hf fun n ↦ cheapQ_lPrismPoly_error_bound n hf.continuousOn

end LPrismBiUnion

/-! ### 3. Un-Decomposed Nonconvex 3D L-Prism (`lPrismDomain`) -/

section LPrismIntrinsic

theorem lPrismDomain_nonempty : lPrismDomain.Nonempty :=
  ⟨WithLp.toLp 2 ![-1 / 4, 0, 0], mem_lPrismDomain_iff.mpr (by norm_num)⟩

private lemma lPrismDomain_subset_refCube' : WithLp.ofLp '' lPrismDomain ⊆ refCube 3 := by
  rw [show refCube 3 = {x : Fin 3 → ℝ | ∀ k : Fin 3, x k ∈ Set.Icc (-1) 1} from
    Set.ext fun _ ↦ mem_refCube_iff]
  exact lPrismDomain_subset_refCube

private lemma lPrismDomain_cover_null :
    μHE[2] (frontier lPrismDomain \ ⋃ i : Fin 8, lPrismFace i) = 0 := by
  simp [frontier_lPrismDomain_eq_iUnion_lPrismFace]

private lemma lPrismFace_subset_frontier (i : Fin 8) : lPrismFace i ⊆ frontier lPrismDomain := by
  rw [frontier_lPrismDomain_eq_iUnion_lPrismFace]; exact Set.subset_iUnion lPrismFace i

/-- **Un-decomposed nonconvex L-prism `CheapQ` exactness** using only its 8 actual exterior faces
`lPrismFace` (with no convex decomposition and no artificial internal partition wall). -/
theorem cheapQ_lPrismDomain_exact (n : ℕ) {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in WithLp.ofLp '' lPrismDomain, MvPolynomial.eval x f = ∑ idx : Fin 3 → Fin (n + 1),
      cheapQPolyhedralDomainWeight lPrismFace lPrismNormal n idx *
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f :=
  cheapQ_polyhedralDomain_exact isBoundedLipschitzDomain_lPrismDomain lPrismFace lPrismNormal
    measurableSet_lPrismFace norm_lPrismNormal lPrismDomain_cover_null lPrismFace_subset_frontier
    pairwise_disjoint_ae_lPrismFace ae_halfSpace_lPrismFace lPrismDomain_subset_refCube' n hf

/-- **Un-decomposed nonconvex L-prism `CheapQ` asymptotic stability**. -/
theorem cheapQ_lPrismDomain_tendsto_volume :
    Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1),
      |cheapQPolyhedralDomainWeight lPrismFace lPrismNormal n idx|)
      Filter.atTop (nhds (volume.real (WithLp.ofLp '' lPrismDomain))) :=
  cheapQ_polyhedralDomain_tendsto_volume isBoundedLipschitzDomain_lPrismDomain lPrismFace
    lPrismNormal measurableSet_lPrismFace norm_lPrismNormal lPrismDomain_cover_null
    lPrismFace_subset_frontier pairwise_disjoint_ae_lPrismFace ae_halfSpace_lPrismFace
    lPrismDomain_subset_refCube'

/-- **Un-decomposed nonconvex L-prism `CheapQ` stability ratio**. -/
theorem cheapQ_lPrismDomain_stabilityRatio :
    Filter.Tendsto (fun n ↦ (∑ idx : Fin 3 → Fin (n + 1),
      |cheapQPolyhedralDomainWeight lPrismFace lPrismNormal n idx|) /
      volume.real (WithLp.ofLp '' lPrismDomain)) Filter.atTop (nhds 1) := by
  simpa only [div_self volume_lPrismDomain_pos.ne'] using
    cheapQ_lPrismDomain_tendsto_volume.div_const (volume.real (WithLp.ofLp '' lPrismDomain))

/-- **Un-decomposed nonconvex L-prism `CheapQ` error bound** for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_lPrismDomain_error_bound (n : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (refCube 3)) :
    |(∫ x in WithLp.ofLp '' lPrismDomain, f x) - ∑ idx : Fin 3 → Fin (n + 1),
        cheapQPolyhedralDomainWeight lPrismFace lPrismNormal n idx *
          f (gaussChebyshevCubeNode 3 n idx)| ≤
      (volume.real (WithLp.ofLp '' lPrismDomain) + ∑ idx : Fin 3 → Fin (n + 1),
        |cheapQPolyhedralDomainWeight lPrismFace lPrismNormal n idx|) *
          bestUniformPolyApproxError n (refCube 3) f :=
  cheapQ_polyhedralDomain_error_bound isBoundedLipschitzDomain_lPrismDomain lPrismFace lPrismNormal
    measurableSet_lPrismFace norm_lPrismNormal lPrismDomain_cover_null lPrismFace_subset_frontier
    pairwise_disjoint_ae_lPrismFace ae_halfSpace_lPrismFace lPrismDomain_subset_refCube' n hf

/-- **Un-decomposed nonconvex L-prism `CheapQ` convergence rate** for intrinsic
`f ∈ C^{k+1}([-1, 1]^3)`. -/
theorem cheapQ_lPrismDomain_error_rate {k : ℕ} {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(∫ x in WithLp.ofLp '' lPrismDomain, f x) - ∑ idx : Fin 3 → Fin (n + 1),
          cheapQPolyhedralDomainWeight lPrismFace lPrismNormal n idx *
            f (gaussChebyshevCubeNode 3 n idx)| ≤ C * (n : ℝ) ^ (-(k : ℝ)) :=
  cheapQ_polyhedralDomain_error_rate isBoundedLipschitzDomain_lPrismDomain lPrismFace lPrismNormal
    measurableSet_lPrismFace norm_lPrismNormal lPrismDomain_cover_null lPrismFace_subset_frontier
    pairwise_disjoint_ae_lPrismFace ae_halfSpace_lPrismFace lPrismDomain_subset_refCube' hf

end LPrismIntrinsic

/-! ### 4. Un-Decomposed Multiply-Connected 3D Torus-Prism (`torusPrismDomain`) -/

section TorusPrismIntrinsic

theorem torusPrismDomain_nonempty : torusPrismDomain.Nonempty :=
  ⟨WithLp.toLp 2 ![-3 / 8, 0, 0], torusPrismHoleDisjoint.2.1⟩

private lemma torusPrismDomain_subset_refCube' : WithLp.ofLp '' torusPrismDomain ⊆ refCube 3 := by
  rw [show refCube 3 = {x : Fin 3 → ℝ | ∀ k : Fin 3, x k ∈ Set.Icc (-1) 1} from
    Set.ext fun _ ↦ mem_refCube_iff]
  exact torusPrismDomain_subset_refCube

private lemma torusPrismDomain_cover_null :
    μHE[2] (frontier torusPrismDomain \ ⋃ i : Fin 10, torusPrismFace i) = 0 := by
  simp [frontier_torusPrismDomain_eq_iUnion_torusPrismFace]

private lemma torusPrismFace_subset_frontier (i : Fin 10) :
    torusPrismFace i ⊆ frontier torusPrismDomain := by
  rw [frontier_torusPrismDomain_eq_iUnion_torusPrismFace]; exact Set.subset_iUnion torusPrismFace i

/-- **Un-decomposed multiply-connected torus-prism `CheapQ` exactness** using its 10 actual
exterior faces `torusPrismFace` (4 outer walls, 4 inner through-hole walls, 2 annular caps). -/
theorem cheapQ_torusPrismDomain_exact (n : ℕ) {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in WithLp.ofLp '' torusPrismDomain, MvPolynomial.eval x f = ∑ idx : Fin 3 → Fin (n + 1),
      cheapQPolyhedralDomainWeight torusPrismFace torusPrismNormal n idx *
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f :=
  cheapQ_polyhedralDomain_exact isBoundedLipschitzDomain_torusPrismDomain torusPrismFace
    torusPrismNormal measurableSet_torusPrismFace norm_torusPrismNormal torusPrismDomain_cover_null
    torusPrismFace_subset_frontier pairwise_disjoint_ae_torusPrismFace ae_halfSpace_torusPrismFace
    torusPrismDomain_subset_refCube' n hf

/-- **Un-decomposed multiply-connected torus-prism `CheapQ` asymptotic stability**. -/
theorem cheapQ_torusPrismDomain_tendsto_volume :
    Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1),
      |cheapQPolyhedralDomainWeight torusPrismFace torusPrismNormal n idx|)
      Filter.atTop (nhds (volume.real (WithLp.ofLp '' torusPrismDomain))) :=
  cheapQ_polyhedralDomain_tendsto_volume isBoundedLipschitzDomain_torusPrismDomain torusPrismFace
    torusPrismNormal measurableSet_torusPrismFace norm_torusPrismNormal torusPrismDomain_cover_null
    torusPrismFace_subset_frontier pairwise_disjoint_ae_torusPrismFace ae_halfSpace_torusPrismFace
    torusPrismDomain_subset_refCube'

/-- **Un-decomposed multiply-connected torus-prism `CheapQ` stability ratio**. -/
theorem cheapQ_torusPrismDomain_stabilityRatio :
    Filter.Tendsto (fun n ↦ (∑ idx : Fin 3 → Fin (n + 1),
      |cheapQPolyhedralDomainWeight torusPrismFace torusPrismNormal n idx|) /
      volume.real (WithLp.ofLp '' torusPrismDomain)) Filter.atTop (nhds 1) := by
  simpa only [div_self volume_torusPrismDomain_pos.ne'] using
    cheapQ_torusPrismDomain_tendsto_volume.div_const
      (volume.real (WithLp.ofLp '' torusPrismDomain))

/-- **Un-decomposed multiply-connected torus-prism `CheapQ` error bound** for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_torusPrismDomain_error_bound (n : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (refCube 3)) :
    |(∫ x in WithLp.ofLp '' torusPrismDomain, f x) - ∑ idx : Fin 3 → Fin (n + 1),
        cheapQPolyhedralDomainWeight torusPrismFace torusPrismNormal n idx *
          f (gaussChebyshevCubeNode 3 n idx)| ≤
      (volume.real (WithLp.ofLp '' torusPrismDomain) + ∑ idx : Fin 3 → Fin (n + 1),
        |cheapQPolyhedralDomainWeight torusPrismFace torusPrismNormal n idx|) *
          bestUniformPolyApproxError n (refCube 3) f :=
  cheapQ_polyhedralDomain_error_bound isBoundedLipschitzDomain_torusPrismDomain torusPrismFace
    torusPrismNormal measurableSet_torusPrismFace norm_torusPrismNormal torusPrismDomain_cover_null
    torusPrismFace_subset_frontier pairwise_disjoint_ae_torusPrismFace ae_halfSpace_torusPrismFace
    torusPrismDomain_subset_refCube' n hf

/-- **Un-decomposed multiply-connected torus-prism `CheapQ` convergence rate** for intrinsic
`f ∈ C^{k+1}([-1, 1]^3)`. -/
theorem cheapQ_torusPrismDomain_error_rate {k : ℕ} {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(∫ x in WithLp.ofLp '' torusPrismDomain, f x) - ∑ idx : Fin 3 → Fin (n + 1),
          cheapQPolyhedralDomainWeight torusPrismFace torusPrismNormal n idx *
            f (gaussChebyshevCubeNode 3 n idx)| ≤ C * (n : ℝ) ^ (-(k : ℝ)) :=
  cheapQ_polyhedralDomain_error_rate isBoundedLipschitzDomain_torusPrismDomain torusPrismFace
    torusPrismNormal measurableSet_torusPrismFace norm_torusPrismNormal torusPrismDomain_cover_null
    torusPrismFace_subset_frontier pairwise_disjoint_ae_torusPrismFace ae_halfSpace_torusPrismFace
    torusPrismDomain_subset_refCube' hf

end TorusPrismIntrinsic

end Papers.arxiv_2502_03446

end
