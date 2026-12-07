module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Maximally Orthogonal Frames and Spanning Property

This module formalizes Sections 2.1 and 2.2.1 of Sebastián Roca-Jerat and Juan Román-Roche,
*A genetic algorithm to generate maximally orthogonal frames in complex space*
(`arXiv:2504.21084v2` / `main_v2.tex`):

- Equivalence between finite frames in `ℂ^d = EuclideanSpace ℂ (Fin d)` (`d ≤ n`) and finite
  spanning sets, and between frames of size `n = d` and linear bases.
- The non-orthogonal neighbor set `φ_k^{\not\perp}` (Eq. (3)), the exact energy drop formula
  (Eq. (4)) when replacing a vector by a vector orthogonal to the span, and the lower bound of at
  least three vectors with nonempty non-orthogonal neighbor sets in any non-spanning unit-norm set
  of size `n > d` (`three_le_card_nonOrthogonalNeighbors_nonempty`, `prop:MOF`, `main_v2.tex:148`).
- `prop:MOF` (`proposition_MOF`, `proposition_MOF_of_strictMonoOn`): every unit-norm minimizer of
  `E_W` for a monotone weighting function `W` on `[0, 1]` satisfying `W(0) < W(x)` on `(0, 1]`
  (in particular, any `StrictMonoOn` function on `[0, 1]`) is a unit-norm frame.
- Existence of maximally orthogonal frames for weighting functions continuous on `ℝ` or on `[0, 1]`
  (`exists_isMaximallyOrthogonalFrame`, `exists_isMaximallyOrthogonalFrame_of_continuousOn`),
  characterization of MOFs with `n = d` as orthonormal bases, and existence plus the frame
  property for the `ε`-truncated projective Riesz `s`-energy (`main_v2.tex:184–185`).
-/

public section

namespace Papers.arxiv_2504_21084

open scoped BigOperators InnerProductSpace

/-! ### Finite-Dimensional Frame and Spanning Characterization -/

private lemma inner_eq_zero_of_forall_inner_eq_zero_of_span_eq_top {d n : ℕ}
    {Φ : Fin n → ComplexSpace d} (hspan : Submodule.span ℂ (Set.range Φ) = ⊤)
    {v : ComplexSpace d} (hv : ∀ i : Fin n, ⟪v, Φ i⟫_ℂ = 0) :
    v = 0 := by
  have hv_mem : v ∈ Submodule.span ℂ (Set.range Φ) := by
    rw [hspan]
    exact Submodule.mem_top
  have horth : ⟪v, v⟫_ℂ = 0 := by
    refine Submodule.span_induction (p := fun z _ => ⟪v, z⟫_ℂ = 0) ?_ ?_ ?_ ?_ hv_mem
    · rintro _ ⟨i, rfl⟩
      exact hv i
    · exact inner_zero_right v
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_right, hx, mul_zero]
  exact inner_self_eq_zero.mp horth

private lemma sum_overlap_sq_le_norm_sq {d n : ℕ} (Φ : Fin n → ComplexSpace d)
    (v : ComplexSpace d) :
    ∑ i : Fin n, overlap v (Φ i) ^ 2 ≤ (∑ i : Fin n, ‖Φ i‖ ^ 2) * ‖v‖ ^ 2 := by
  calc
    ∑ i : Fin n, overlap v (Φ i) ^ 2
        ≤ ∑ i : Fin n, ‖Φ i‖ ^ 2 * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [overlap_def]
          have h1 : ‖⟪v, Φ i⟫_ℂ‖ ≤ ‖v‖ * ‖Φ i‖ := norm_inner_le_norm v (Φ i)
          have h2 : ‖⟪v, Φ i⟫_ℂ‖ ^ 2 ≤ (‖v‖ * ‖Φ i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith [show (‖v‖ * ‖Φ i‖) ^ 2 = ‖Φ i‖ ^ 2 * ‖v‖ ^ 2 by ring]
    _ = (∑ i : Fin n, ‖Φ i‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [← Finset.sum_mul]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {K : Set X} {g : ι → X → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) K) :
    ContinuousOn (fun x => ∑ i ∈ s, g i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ)).continuousOn
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- In finite dimension `ℂ^d`, a family `Φ : Fin n → ℂ^d` with `d ≤ n` admits frame bounds
`0 < A ≤ B` if and only if its vectors span `ℂ^d`. -/
theorem isFiniteFrame_iff_span_eq_top {d n : ℕ} (hdn : d ≤ n) (Φ : Fin n → ComplexSpace d) :
    (∃ A B : ℝ, IsFiniteFrame Φ A B) ↔ Submodule.span ℂ (Set.range Φ) = ⊤ := by
  constructor
  · rintro ⟨A, B, hframe⟩
    rw [isFiniteFrame_iff] at hframe
    obtain ⟨_, hA, _, hbound⟩ := hframe
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hv0 : ∀ i : Fin n, overlap v (Φ i) = 0 := by
      intro i
      have hmem : Φ i ∈ Submodule.span ℂ (Set.range Φ) := Submodule.subset_span ⟨i, rfl⟩
      have hinner : ⟪v, Φ i⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal hmem hv)
      rw [overlap_def, hinner, norm_zero]
    have hle : A * ‖v‖ ^ 2 ≤ 0 := by
      have h1 := (hbound v).1
      simp only [hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at h1
      exact h1
    have hnsq : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp hnorm
  · intro hspan
    let B : ℝ := max 1 (∑ i : Fin n, ‖Φ i‖ ^ 2)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hupper : ∀ v : ComplexSpace d, ∑ i : Fin n, overlap v (Φ i) ^ 2 ≤ B * ‖v‖ ^ 2 := by
      intro v
      calc
        ∑ i : Fin n, overlap v (Φ i) ^ 2
            ≤ (∑ i : Fin n, ‖Φ i‖ ^ 2) * ‖v‖ ^ 2 := sum_overlap_sq_le_norm_sq Φ v
        _ ≤ B * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨1, B, isFiniteFrame_iff.mpr ⟨hdn, zero_lt_one, le_max_left _ _, fun v => ?_⟩⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      refine ⟨?_, hupper 0⟩
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · let f : ComplexSpace d → ℝ := fun v => ∑ i : Fin n, overlap v (Φ i) ^ 2
      have hf_cont : Continuous f := by
        refine continuous_sum_finset Finset.univ fun i _ => ?_
        have h1 : Continuous fun v : ComplexSpace d => overlap v (Φ i) := by
          simp_rw [overlap_def]
          exact (continuous_id.inner continuous_const).norm
        exact h1.pow 2
      have hS_comp : IsCompact (Metric.sphere (0 : ComplexSpace d) 1) :=
        isCompact_sphere (0 : ComplexSpace d) 1
      let e₀ : ComplexSpace d := EuclideanSpace.single ⟨0, hd⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hS_ne : (Metric.sphere (0 : ComplexSpace d) 1).Nonempty :=
        ⟨e₀, by simpa [Metric.mem_sphere] using he₀⟩
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
      have hv₀_norm : ‖v₀‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hv₀_norm
        exact zero_ne_one hv₀_norm
      have hf_v₀_pos : 0 < f v₀ := by
        have hf_nonneg : 0 ≤ f v₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
        refine lt_of_le_of_ne hf_nonneg (Ne.symm ?_)
        intro hf0
        have hall0 : ∀ i : Fin n, ⟪v₀, Φ i⟫_ℂ = 0 := by
          intro i
          have hsq0 : overlap v₀ (Φ i) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hf0 i
              (Finset.mem_univ i)
          have h0 : overlap v₀ (Φ i) = 0 := sq_eq_zero_iff.mp hsq0
          rw [overlap_def, norm_eq_zero] at h0
          exact h0
        exact hv₀_ne (inner_eq_zero_of_forall_inner_eq_zero_of_span_eq_top hspan hall0)
      let A : ℝ := min (f v₀) B
      have hA_pos : 0 < A := lt_min hf_v₀_pos hB_pos
      have hAB : A ≤ B := min_le_right _ _
      refine ⟨A, B, isFiniteFrame_iff.mpr ⟨hdn, hA_pos, hAB, fun v => ⟨?_, hupper v⟩⟩⟩
      by_cases hv : v = 0
      · subst hv
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : ComplexSpace d := (‖v‖⁻¹ : ℂ) • v
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le,
            inv_mul_cancel₀ hnv_pos.ne']
        have hu_mem : u ∈ Metric.sphere (0 : ComplexSpace d) 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
        have hfu_ge : f v₀ ≤ f u := hv₀_min hu_mem
        have hfu_eq : f u = (‖v‖ ^ 2)⁻¹ * f v := by
          simp only [f]
          have hterm : ∀ i : Fin n, overlap u (Φ i) ^ 2 = (‖v‖ ^ 2)⁻¹ * overlap v (Φ i) ^ 2 := by
            intro i
            rw [overlap_def, overlap_def, inner_smul_left, norm_mul, RCLike.norm_conj,
              norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
        have hA_le_fu : A ≤ (‖v‖ ^ 2)⁻¹ * f v := (min_le_left _ _).trans (hfu_ge.trans_eq hfu_eq)
        have hnv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
        calc
          A * ‖v‖ ^ 2 ≤ ((‖v‖ ^ 2)⁻¹ * f v) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hA_le_fu hnv_sq_pos.le
          _ = f v := by
            rw [mul_right_comm, inv_mul_cancel₀ hnv_sq_pos.ne', one_mul]

/-- A family of `n ≥ d` unit vectors in `ℂ^d` is a unit-norm frame iff it spans `ℂ^d`. -/
theorem isUnitNormFrame_iff_span_eq_top {d n : ℕ} (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    IsUnitNormFrame Φ ↔ Submodule.span ℂ (Set.range Φ) = ⊤ := by
  rw [isUnitNormFrame_iff, and_iff_right hΦ, isFiniteFrame_iff_span_eq_top hdn Φ]

/-- For `n = d`, a family `Φ : Fin d → ℂ^d` is a finite frame iff it is linearly independent. -/
theorem isFiniteFrame_iff_linearIndependent_of_eq {d : ℕ} (Φ : Fin d → ComplexSpace d) :
    (∃ A B : ℝ, IsFiniteFrame Φ A B) ↔ LinearIndependent ℂ Φ := by
  rw [isFiniteFrame_iff_span_eq_top le_rfl Φ]
  have hcard : Fintype.card (Fin d) = Module.finrank ℂ (ComplexSpace d) := by
    rw [finrank_euclideanSpace]
  constructor
  · intro hspan
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, finrank_top]
    exact hcard
  · intro hli
    exact hli.span_eq_top_of_card_eq_finrank' hcard

/-! ### Proposition 2.1: Non-Orthogonal Neighbors and Frame Property of MOFs -/

/-- The subset `φ_k^{\not\perp}` (Eq. (3)) of indices `j ≠ k` whose weighted overlap with `Φ k`
strictly exceeds `W 0`. -/
noncomputable def nonOrthogonalNeighbors {d n : ℕ} (W : ℝ → ℝ)
    (Φ : Fin n → ComplexSpace d) (k : Fin n) : Finset (Fin n) := by
  classical
  exact (Finset.univ.erase k).filter fun j => W (overlap (Φ k) (Φ j)) > W 0

theorem nonOrthogonalNeighbors_def {d n : ℕ} (W : ℝ → ℝ)
    (Φ : Fin n → ComplexSpace d) (k : Fin n)
    [DecidablePred fun j : Fin n => W (overlap (Φ k) (Φ j)) > W 0] :
    nonOrthogonalNeighbors W Φ k =
      (Finset.univ.erase k).filter fun j => W (overlap (Φ k) (Φ j)) > W 0 := by
  ext j
  simp [nonOrthogonalNeighbors]

@[simp]
theorem mem_nonOrthogonalNeighbors {d n : ℕ} {W : ℝ → ℝ}
    {Φ : Fin n → ComplexSpace d} {k j : Fin n} :
    j ∈ nonOrthogonalNeighbors W Φ k ↔ j ≠ k ∧ W (overlap (Φ k) (Φ j)) > W 0 := by
  classical
  simp [nonOrthogonalNeighbors]

/-- Replace the `k`-th vector of `Φ` by `ψ`. -/
def replaceVec {d n : ℕ} (Φ : Fin n → ComplexSpace d) (k : Fin n)
    (ψ : ComplexSpace d) : Fin n → ComplexSpace d :=
  Function.update Φ k ψ

theorem replaceVec_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) (k : Fin n)
    (ψ : ComplexSpace d) :
    replaceVec Φ k ψ = Function.update Φ k ψ := by rfl

@[simp]
theorem replaceVec_self {d n : ℕ} (Φ : Fin n → ComplexSpace d) (k : Fin n)
    (ψ : ComplexSpace d) :
    replaceVec Φ k ψ k = ψ := by
  simp [replaceVec_def]

@[simp]
theorem replaceVec_of_ne {d n : ℕ} (Φ : Fin n → ComplexSpace d) {k j : Fin n}
    (hjk : j ≠ k) (ψ : ComplexSpace d) :
    replaceVec Φ k ψ j = Φ j := by
  simp [replaceVec_def, hjk]

private lemma IsUnitNormVectors.replaceVec {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (k : Fin n) {ψ : ComplexSpace d} (hψ : ‖ψ‖ = 1) :
    IsUnitNormVectors (replaceVec Φ k ψ) := by
  rw [isUnitNormVectors_iff]
  intro i
  by_cases hik : i = k
  · subst hik
    rw [replaceVec_self, hψ]
  · rw [replaceVec_of_ne Φ hik, hΦ.norm_eq_one i]

private lemma overlapEnergy_split_at {d n : ℕ} (W : ℝ → ℝ)
    (Ψ : Fin n → ComplexSpace d) (k : Fin n) :
    overlapEnergy W Ψ =
      2 * (∑ j ∈ Finset.univ.erase k, W (overlap (Ψ k) (Ψ j))) +
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase i).erase k,
          W (overlap (Ψ i) (Ψ j)) := by
  rw [overlapEnergy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hinner : ∀ i ∈ Finset.univ.erase k,
      (∑ j ∈ Finset.univ.erase i, W (overlap (Ψ i) (Ψ j))) =
        W (overlap (Ψ k) (Ψ i)) +
          ∑ j ∈ (Finset.univ.erase i).erase k, W (overlap (Ψ i) (Ψ j)) := by
    intro i hi
    have hik : k ≠ i := (Finset.mem_erase.mp hi).1.symm
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hk_mem, overlap_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  ring

/-- Exact overlap-energy change (Eq. (4)) when replacing `Φ k` by a vector `ψ` orthogonal to
all vectors in `Φ`: the energy decreases by
`2 * ∑ j ∈ φ_k^{\not\perp}, (W(|⟨φ_k | φ_j⟩|) - W(0))`. -/
theorem overlapEnergy_replaceVec_orthogonal {d n : ℕ} {W : ℝ → ℝ}
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) (k : Fin n)
    {ψ : ComplexSpace d} (horth : ∀ j : Fin n, ⟪ψ, Φ j⟫_ℂ = 0)
    (hmono : MonotoneOn W (Set.Icc 0 1)) :
    overlapEnergy W (replaceVec Φ k ψ) =
      overlapEnergy W Φ -
        2 * ∑ j ∈ nonOrthogonalNeighbors W Φ k, (W (overlap (Φ k) (Φ j)) - W 0) := by
  rw [overlapEnergy_split_at W (replaceVec Φ k ψ) k, overlapEnergy_split_at W Φ k]
  have hterm1 : (∑ j ∈ Finset.univ.erase k,
      W (overlap (replaceVec Φ k ψ k) (replaceVec Φ k ψ j))) =
      ∑ j ∈ Finset.univ.erase k, W 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [replaceVec_self, replaceVec_of_ne Φ hjk, overlap_def, horth j, norm_zero]
  have hterm2 : (∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase i).erase k,
      W (overlap (replaceVec Φ k ψ i) (replaceVec Φ k ψ j))) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase i).erase k,
        W (overlap (Φ i) (Φ j)) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [replaceVec_of_ne Φ hik, replaceVec_of_ne Φ hjk]
  have hfilter : (∑ j ∈ nonOrthogonalNeighbors W Φ k, (W (overlap (Φ k) (Φ j)) - W 0)) =
      ∑ j ∈ Finset.univ.erase k, (W (overlap (Φ k) (Φ j)) - W 0) := by
    refine Finset.sum_subset
      (fun j hj => Finset.mem_erase.mpr ⟨(mem_nonOrthogonalNeighbors.mp hj).1, Finset.mem_univ j⟩)
      fun j hj hnot => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hnotgt : ¬ (W (overlap (Φ k) (Φ j)) > W 0) := by
      intro hgt
      exact hnot (mem_nonOrthogonalNeighbors.mpr ⟨hjk, hgt⟩)
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hov_mem : overlap (Φ k) (Φ j) ∈ Set.Icc 0 1 :=
      ⟨overlap_nonneg _ _, overlap_le_one (hΦ.norm_eq_one k) (hΦ.norm_eq_one j)⟩
    have hle : W 0 ≤ W (overlap (Φ k) (Φ j)) := hmono h0_mem hov_mem (overlap_nonneg _ _)
    have heq : W (overlap (Φ k) (Φ j)) = W 0 := le_antisymm (not_lt.mp hnotgt) hle
    rw [heq, sub_self]
  rw [hterm1, hterm2, hfilter, Finset.sum_sub_distrib]
  ring

private lemma exists_nonOrthogonalNeighbors_nonempty_of_not_span_le {d n : ℕ} (hdn : d ≤ n)
    {W : ℝ → ℝ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (hspan : Submodule.span ℂ (Set.range Φ) ≠ ⊤)
    (hstrict : ∀ x, 0 < x → x ≤ 1 → W 0 < W x) :
    ∃ k : Fin n, (nonOrthogonalNeighbors W Φ k).Nonempty := by
  by_contra hnone
  push Not at hnone
  have horth_pairs : ∀ i j : Fin n, i ≠ j → ⟪Φ i, Φ j⟫_ℂ = 0 := by
    intro i j hij
    have hemp : nonOrthogonalNeighbors W Φ i = ⊥ := hnone i
    have hnotmem : j ∉ nonOrthogonalNeighbors W Φ i := by
      rw [hemp]
      exact Finset.notMem_empty j
    have hnotgt : ¬ (W (overlap (Φ i) (Φ j)) > W 0) := by
      intro hgt
      exact hnotmem (mem_nonOrthogonalNeighbors.mpr ⟨hij.symm, hgt⟩)
    have hov_nonneg : 0 ≤ overlap (Φ i) (Φ j) := overlap_nonneg _ _
    have hov_le_one : overlap (Φ i) (Φ j) ≤ 1 :=
      overlap_le_one (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)
    have hov_zero : overlap (Φ i) (Φ j) = 0 := by
      by_contra hne0
      have hov_pos : 0 < overlap (Φ i) (Φ j) := lt_of_le_of_ne hov_nonneg (Ne.symm hne0)
      exact hnotgt (hstrict _ hov_pos hov_le_one)
    rw [overlap_def, norm_eq_zero] at hov_zero
    exact hov_zero
  have horth : Orthonormal ℂ Φ :=
    ⟨fun i => hΦ.norm_eq_one i, fun {i j} hij => horth_pairs i j hij⟩
  have hli : LinearIndependent ℂ Φ := horth.linearIndependent
  have hle_dim : Fintype.card (Fin n) ≤ Module.finrank ℂ (ComplexSpace d) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle_dim
  have heq : n = d := Nat.le_antisymm hle_dim hdn
  subst heq
  exact hspan ((isFiniteFrame_iff_span_eq_top le_rfl Φ).mp
    ((isFiniteFrame_iff_linearIndependent_of_eq Φ).mpr hli))

/-- If `n > d` unit vectors in `ℂ^d` fail to span `ℂ^d` and `W(x) > W(0)` for `x ∈ (0, 1]`,
then at least one vector `Φ k` has a non-empty non-orthogonal neighbor set `φ_k^{\not\perp}`. -/
theorem exists_nonOrthogonalNeighbors_nonempty_of_not_span {d n : ℕ} (hdn : d < n)
    {W : ℝ → ℝ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (hspan : Submodule.span ℂ (Set.range Φ) ≠ ⊤)
    (hstrict : ∀ x, 0 < x → x ≤ 1 → W 0 < W x) :
    ∃ k : Fin n, (nonOrthogonalNeighbors W Φ k).Nonempty :=
  exists_nonOrthogonalNeighbors_nonempty_of_not_span_le hdn.le hΦ hspan hstrict

/-- If `n > d` unit vectors in `ℂ^d` fail to span `ℂ^d` and `W(x) > W(0)` for `x ∈ (0, 1]`,
then at least three vectors in `Φ` have a non-empty non-orthogonal neighbor set (`prop:MOF`,
`main_v2.tex:148`). Only `W(0) < W(x)` on `(0, 1]` is needed. -/
theorem three_le_card_nonOrthogonalNeighbors_nonempty {d n : ℕ} (hdn : d < n)
    {W : ℝ → ℝ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (hspan : Submodule.span ℂ (Set.range Φ) ≠ ⊤)
    (hstrict : ∀ x, 0 < x → x ≤ 1 → W 0 < W x) :
    3 ≤ (Finset.univ.filter fun k : Fin n => (nonOrthogonalNeighbors W Φ k).Nonempty).card := by
  let S : Finset (Fin n) :=
    Finset.univ.filter fun k : Fin n => (nonOrthogonalNeighbors W Φ k).Nonempty
  let T : Finset (Fin n) := Finset.univ \ S
  obtain ⟨k₁, hk₁_ne⟩ := exists_nonOrthogonalNeighbors_nonempty_of_not_span hdn hΦ hspan hstrict
  have hk₁_S : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁_ne⟩
  have hk₁_not_T : k₁ ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hk₁_S
  have horth_T : ∀ t ∈ T, ∀ j : Fin n, j ≠ t → ⟪Φ t, Φ j⟫_ℂ = 0 := by
    intro t ht j hjt
    have ht_not_S : t ∉ S := (Finset.mem_sdiff.mp ht).2
    have hnot_ne : ¬ (nonOrthogonalNeighbors W Φ t).Nonempty := by
      intro hne
      exact ht_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
    have hnotmem : j ∉ nonOrthogonalNeighbors W Φ t := by
      intro hj
      exact hnot_ne ⟨j, hj⟩
    have hnotgt : ¬ (W (overlap (Φ t) (Φ j)) > W 0) := by
      intro hgt
      exact hnotmem (mem_nonOrthogonalNeighbors.mpr ⟨hjt, hgt⟩)
    have hov_nonneg : 0 ≤ overlap (Φ t) (Φ j) := overlap_nonneg _ _
    have hov_le_one : overlap (Φ t) (Φ j) ≤ 1 :=
      overlap_le_one (hΦ.norm_eq_one t) (hΦ.norm_eq_one j)
    have hov_zero : overlap (Φ t) (Φ j) = 0 := by
      by_contra hne0
      have hov_pos : 0 < overlap (Φ t) (Φ j) := lt_of_le_of_ne hov_nonneg (Ne.symm hne0)
      exact hnotgt (hstrict _ hov_pos hov_le_one)
    rw [overlap_def, norm_eq_zero] at hov_zero
    exact hov_zero
  let T' : Finset (Fin n) := insert k₁ T
  have hT'_orth : Orthonormal ℂ (fun t : T' => Φ t.1) := by
    refine ⟨fun t => hΦ.norm_eq_one t.1, fun {t₁ t₂} ht => ?_⟩
    have hne : t₁.1 ≠ t₂.1 := fun h => ht (Subtype.ext h)
    have hmem1 : t₁.1 = k₁ ∨ t₁.1 ∈ T := Finset.mem_insert.mp t₁.2
    have hmem2 : t₂.1 = k₁ ∨ t₂.1 ∈ T := Finset.mem_insert.mp t₂.2
    rcases hmem1 with h1 | h1
    · rcases hmem2 with h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · exact inner_eq_zero_symm.mp (horth_T t₂.1 h2 t₁.1 hne)
    · exact horth_T t₁.1 h1 t₂.1 hne.symm
  let M : Submodule ℂ (ComplexSpace d) := Submodule.span ℂ (Set.range Φ)
  let v : T' → M := fun t => ⟨Φ t.1, Submodule.subset_span ⟨t.1, rfl⟩⟩
  have hv_li : LinearIndependent ℂ v :=
    hT'_orth.linearIndependent.of_comp M.subtype
  have hcard_le_M : Fintype.card T' ≤ Module.finrank ℂ M := hv_li.fintype_card_le_finrank
  have hM_lt_top : M < ⊤ := lt_top_iff_ne_top.mpr hspan
  have hM_lt_d : Module.finrank ℂ M < d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_lt_finrank_of_lt hM_lt_top
  have hT'_card : T'.card = T.card + 1 := Finset.card_insert_of_notMem hk₁_not_T
  have hcard_T'_lt : T.card + 1 < d := by
    have h1 : T'.card ≤ Module.finrank ℂ M := by simpa [Fintype.card_coe] using hcard_le_M
    omega
  have hST_sum : S.card + T.card = n := by
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    have h := Finset.card_sdiff_add_card_eq_card hsub
    simpa [T, Finset.card_univ, Fintype.card_fin, add_comm] using h
  change 3 ≤ S.card
  omega

/-- **Proposition 2.1 (`prop:MOF`)**: Every maximally orthogonal frame `Φ̄_{d,n}[W]` with `d ≤ n`
for a weighting function `W` that is monotone on `[0, 1]` and satisfies `W(x) > W(0)` for all
`x ∈ (0, 1]` is a unit-norm frame for `ℂ^d`. -/
theorem proposition_MOF {d n : ℕ} (hdn : d ≤ n) {W : ℝ → ℝ}
    (hmono : MonotoneOn W (Set.Icc 0 1)) (hstrict : ∀ x, 0 < x → x ≤ 1 → W 0 < W x)
    {Φ : Fin n → ComplexSpace d} (hmof : IsMaximallyOrthogonalFrame W Φ) :
    IsUnitNormFrame Φ := by
  rw [isMaximallyOrthogonalFrame_iff] at hmof
  obtain ⟨hΦ, hmin⟩ := hmof
  rw [isUnitNormFrame_iff_span_eq_top hdn hΦ]
  by_contra hspan
  obtain ⟨k, hkne⟩ :=
    exists_nonOrthogonalNeighbors_nonempty_of_not_span_le hdn hΦ hspan hstrict
  have horth_ne_bot : (Submodule.span ℂ (Set.range Φ))ᗮ ≠ ⊥ := by
    intro hbot
    exact hspan (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let ψ : ComplexSpace d := (‖w‖⁻¹ : ℂ) • w
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnw_pos.le,
      inv_mul_cancel₀ hnw_pos.ne']
  have hψ_mem : ψ ∈ (Submodule.span ℂ (Set.range Φ))ᗮ :=
    Submodule.smul_mem _ _ hw_mem
  have hψ_orth : ∀ j : Fin n, ⟪ψ, Φ j⟫_ℂ = 0 := by
    intro j
    have hj_mem : Φ j ∈ Submodule.span ℂ (Set.range Φ) := Submodule.subset_span ⟨j, rfl⟩
    exact inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal hj_mem hψ_mem)
  let Φ' : Fin n → ComplexSpace d := replaceVec Φ k ψ
  have hΦ' : IsUnitNormVectors Φ' := hΦ.replaceVec k hψ_norm
  have henergy : overlapEnergy W Φ' =
      overlapEnergy W Φ -
        2 * ∑ j ∈ nonOrthogonalNeighbors W Φ k, (W (overlap (Φ k) (Φ j)) - W 0) :=
    overlapEnergy_replaceVec_orthogonal hΦ k hψ_orth hmono
  have hsum_pos :
      0 < ∑ j ∈ nonOrthogonalNeighbors W Φ k, (W (overlap (Φ k) (Φ j)) - W 0) := by
    refine Finset.sum_pos (fun j hj => ?_) hkne
    exact sub_pos.mpr (mem_nonOrthogonalNeighbors.mp hj).2
  have hlt : overlapEnergy W Φ' < overlapEnergy W Φ := by linarith
  exact not_lt_of_ge (hmin Φ' hΦ') hlt

/-- Every maximally orthogonal frame `Φ̄_{d,n}[W]` with `d ≤ n` for a strictly increasing
weighting function `W` on `[0, 1]` is a unit-norm frame for `ℂ^d` (`prop:MOF`). -/
theorem proposition_MOF_of_strictMonoOn {d n : ℕ} (hdn : d ≤ n) {W : ℝ → ℝ}
    (hstrict : StrictMonoOn W (Set.Icc 0 1))
    {Φ : Fin n → ComplexSpace d} (hmof : IsMaximallyOrthogonalFrame W Φ) :
    IsUnitNormFrame Φ :=
  proposition_MOF hdn hstrict.monotoneOn
    (fun _ hx0 hx1 => hstrict ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1⟩ hx0) hmof

/-! ### Existence of MOFs and Orthonormal Basis Characterization at `n = d` -/

/-- For `1 ≤ d` and any continuous weighting function `W : ℝ → ℝ`, there exists at least one
maximally orthogonal frame `Φ̄_{d,n}[W]` of size `n` in `ℂ^d`. -/
theorem exists_isMaximallyOrthogonalFrame {d n : ℕ} (hd : 1 ≤ d) {W : ℝ → ℝ}
    (hW : Continuous W) :
    ∃ Φ : Fin n → ComplexSpace d, IsMaximallyOrthogonalFrame W Φ := by
  let K : Set (Fin n → ComplexSpace d) :=
    {Φ | ∀ i : Fin n, Φ i ∈ Metric.sphere (0 : ComplexSpace d) 1}
  have hK_comp : IsCompact K :=
    isCompact_pi_infinite fun _ => isCompact_sphere (0 : ComplexSpace d) 1
  let e₀ : ComplexSpace d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hK_ne : K.Nonempty := ⟨fun _ => e₀, fun _ => by simpa [Metric.mem_sphere] using he₀⟩
  have henergy_eq : overlapEnergy (d := d) (n := n) W =
      fun Φ => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, W (overlap (Φ i) (Φ j)) := by
    ext Φ
    rw [overlapEnergy_def]
  have henergy_cont : Continuous (overlapEnergy (d := d) (n := n) W) := by
    rw [henergy_eq]
    refine continuous_sum_finset Finset.univ fun i _ =>
      continuous_sum_finset (Finset.univ.erase i) fun j _ => ?_
    have hov_cont : Continuous fun Φ : Fin n → ComplexSpace d => overlap (Φ i) (Φ j) := by
      simp_rw [overlap_def]
      exact ((continuous_apply i).inner (continuous_apply j)).norm
    exact hW.comp hov_cont
  obtain ⟨Φ, hΦ_mem, hΦ_min⟩ := hK_comp.exists_isMinOn hK_ne henergy_cont.continuousOn
  refine ⟨Φ, isMaximallyOrthogonalFrame_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isUnitNormVectors_iff]
    intro i
    simpa [K, Metric.mem_sphere, dist_zero_right] using hΦ_mem i
  · intro Ψ hΨ
    rw [isUnitNormVectors_iff] at hΨ
    refine hΦ_min (fun i => ?_)
    simpa [K, Metric.mem_sphere, dist_zero_right] using hΨ i

/-- For `1 ≤ d` and any weighting function `W : ℝ → ℝ` continuous on `[0, 1]`, there exists
at least one maximally orthogonal frame `Φ̄_{d,n}[W]` of size `n` in `ℂ^d`. -/
theorem exists_isMaximallyOrthogonalFrame_of_continuousOn {d n : ℕ} (hd : 1 ≤ d)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc 0 1)) :
    ∃ Φ : Fin n → ComplexSpace d, IsMaximallyOrthogonalFrame W Φ := by
  let K : Set (Fin n → ComplexSpace d) :=
    {Φ | ∀ i : Fin n, Φ i ∈ Metric.sphere (0 : ComplexSpace d) 1}
  have hK_comp : IsCompact K :=
    isCompact_pi_infinite fun _ => isCompact_sphere (0 : ComplexSpace d) 1
  let e₀ : ComplexSpace d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hK_ne : K.Nonempty := ⟨fun _ => e₀, fun _ => by simpa [Metric.mem_sphere] using he₀⟩
  have henergy_eq : overlapEnergy (d := d) (n := n) W =
      fun Φ => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, W (overlap (Φ i) (Φ j)) := by
    ext Φ
    rw [overlapEnergy_def]
  have henergy_contOn : ContinuousOn (overlapEnergy (d := d) (n := n) W) K := by
    rw [henergy_eq]
    refine continuousOn_sum_finset Finset.univ fun i _ =>
      continuousOn_sum_finset (Finset.univ.erase i) fun j _ => ?_
    have hov_cont : Continuous fun Φ : Fin n → ComplexSpace d => overlap (Φ i) (Φ j) := by
      simp_rw [overlap_def]
      exact ((continuous_apply i).inner (continuous_apply j)).norm
    refine hW.comp hov_cont.continuousOn fun Φ hΦ => ?_
    have hi : ‖Φ i‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hΦ i
    have hj : ‖Φ j‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hΦ j
    exact ⟨overlap_nonneg _ _, overlap_le_one hi hj⟩
  obtain ⟨Φ, hΦ_mem, hΦ_min⟩ := hK_comp.exists_isMinOn hK_ne henergy_contOn
  refine ⟨Φ, isMaximallyOrthogonalFrame_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isUnitNormVectors_iff]
    intro i
    simpa [K, Metric.mem_sphere, dist_zero_right] using hΦ_mem i
  · intro Ψ hΨ
    rw [isUnitNormVectors_iff] at hΨ
    refine hΦ_min (fun i => ?_)
    simpa [K, Metric.mem_sphere, dist_zero_right] using hΨ i

/-- For `n = d`, a family `Φ : Fin d → ℂ^d` is a maximally orthogonal frame for `W` (monotone on
`[0, 1]` with `W(x) > W(0)` on `(0, 1]`) if and only if `Φ` is an orthonormal basis of `ℂ^d`. -/
theorem isMaximallyOrthogonalFrame_eq_dim_iff_orthonormal {d : ℕ} {W : ℝ → ℝ}
    (hmono : MonotoneOn W (Set.Icc 0 1)) (hstrict : ∀ x, 0 < x → x ≤ 1 → W 0 < W x)
    (Φ : Fin d → ComplexSpace d) :
    IsMaximallyOrthogonalFrame W Φ ↔ Orthonormal ℂ Φ := by
  have hlower : ∀ Ψ : Fin d → ComplexSpace d, IsUnitNormVectors Ψ →
      (∑ i : Fin d, ∑ _j ∈ Finset.univ.erase i, W 0) ≤ overlapEnergy W Ψ := by
    intro Ψ hΨ
    rw [overlapEnergy_def]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hov_mem : overlap (Ψ i) (Ψ j) ∈ Set.Icc 0 1 :=
      ⟨overlap_nonneg _ _, overlap_le_one (hΨ.norm_eq_one i) (hΨ.norm_eq_one j)⟩
    exact hmono h0_mem hov_mem (overlap_nonneg _ _)
  have horth_energy : ∀ Ψ : Fin d → ComplexSpace d, Orthonormal ℂ Ψ →
      overlapEnergy W Ψ = ∑ i : Fin d, ∑ _j ∈ Finset.univ.erase i, W 0 := by
    intro Ψ horth
    rw [overlapEnergy_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [overlap_def, horth.2 hij, norm_zero]
  constructor
  · intro hmof
    rw [isMaximallyOrthogonalFrame_iff] at hmof
    obtain ⟨hΦ, hmin⟩ := hmof
    let Ψ₀ : Fin d → ComplexSpace d := fun i => EuclideanSpace.single i 1
    have horth₀ : Orthonormal ℂ Ψ₀ := by
      refine ⟨fun i => by simp [Ψ₀], fun {i j} hij => ?_⟩
      simp [Ψ₀, EuclideanSpace.inner_single_left, hij]
    have hΨ₀ : IsUnitNormVectors Ψ₀ := isUnitNormVectors_iff.mpr fun i => horth₀.1 i
    have heq_sum : overlapEnergy W Φ = ∑ i : Fin d, ∑ _j ∈ Finset.univ.erase i, W 0 :=
      le_antisymm ((hmin Ψ₀ hΨ₀).trans_eq (horth_energy Ψ₀ horth₀)) (hlower Φ hΦ)
    rw [overlapEnergy_def] at heq_sum
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ j ∈ Finset.univ.erase i,
        W 0 = W (overlap (Φ i) (Φ j)) := by
      have houter := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
        Finset.sum_le_sum fun j _ =>
          hmono h0_mem ⟨overlap_nonneg _ _, overlap_le_one (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)⟩
            (overlap_nonneg _ _))).mp heq_sum.symm
      intro i hi j hj
      exact (Finset.sum_eq_sum_iff_of_le (fun j' _ =>
        hmono h0_mem ⟨overlap_nonneg _ _, overlap_le_one (hΦ.norm_eq_one i) (hΦ.norm_eq_one j')⟩
          (overlap_nonneg _ _))).mp (houter i hi) j hj
    refine ⟨fun i => hΦ.norm_eq_one i, fun {i j} hij => ?_⟩
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hw_eq : W (overlap (Φ i) (Φ j)) = W 0 := (hterm_eq i (Finset.mem_univ i) j hj_mem).symm
    have hov_nonneg : 0 ≤ overlap (Φ i) (Φ j) := overlap_nonneg _ _
    have hov_le_one : overlap (Φ i) (Φ j) ≤ 1 :=
      overlap_le_one (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)
    have hov_zero : overlap (Φ i) (Φ j) = 0 := by
      by_contra hne0
      have hov_pos : 0 < overlap (Φ i) (Φ j) := lt_of_le_of_ne hov_nonneg (Ne.symm hne0)
      linarith [hstrict _ hov_pos hov_le_one]
    rw [overlap_def, norm_eq_zero] at hov_zero
    exact hov_zero
  · intro horth
    have hΦ : IsUnitNormVectors Φ := isUnitNormVectors_iff.mpr fun i => horth.1 i
    refine isMaximallyOrthogonalFrame_iff.mpr ⟨hΦ, fun Ψ hΨ => ?_⟩
    rw [horth_energy Φ horth]
    exact hlower Ψ hΨ

/-! ### Truncated Projective Riesz `s`-Energy MOFs -/

private lemma truncatedRieszEnergy_eq_overlapEnergy {d n : ℕ} (ε s : ℝ)
    (Φ : Fin n → ComplexSpace d) :
    truncatedRieszEnergy ε s Φ =
      overlapEnergy (fun x => (chordalDistance (min x (1 - ε))) ^ (-s)) Φ := by
  rw [truncatedRieszEnergy_def, overlapEnergy_def]

private lemma chordalDistance_min_pos_of_mem_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < chordalDistance (min x (1 - ε)) :=
  chordalDistance_pos_of_lt_one (le_min hx.1 (by linarith))
    ((min_le_right x (1 - ε)).trans_lt (by linarith))

private lemma continuousOn_truncatedRieszWeight {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℝ) :
    ContinuousOn (fun x => (chordalDistance (min x (1 - ε))) ^ (-s)) (Set.Icc 0 1) := by
  have hcd_eq : (fun x : ℝ => chordalDistance (min x (1 - ε))) =
      fun x => 2 * Real.sqrt (1 - (min x (1 - ε)) ^ 2) := by
    ext x
    rw [chordalDistance_def]
  have hcd_cont : Continuous fun x : ℝ => chordalDistance (min x (1 - ε)) := by
    rw [hcd_eq]
    exact continuous_const.mul
      ((continuous_const.sub ((continuous_id.min continuous_const).pow 2)).sqrt)
  exact hcd_cont.continuousOn.rpow_const fun x hx =>
    Or.inl (chordalDistance_min_pos_of_mem_Icc hε0 hε1 hx).ne'

/-- Equivalence between minimizing `truncatedRieszEnergy ε s` among unit-norm tuples and being a
maximally orthogonal frame for `W(x) = (chordalDistance (min x (1 - ε))) ^ (-s)`. -/
theorem isMaximallyOrthogonalFrame_truncatedRieszEnergy_iff {d n : ℕ} (ε s : ℝ)
    {Φ : Fin n → ComplexSpace d} :
    IsMaximallyOrthogonalFrame (fun x => (chordalDistance (min x (1 - ε))) ^ (-s)) Φ ↔
      IsUnitNormVectors Φ ∧
        ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
          truncatedRieszEnergy ε s Φ ≤ truncatedRieszEnergy ε s Ψ := by
  rw [isMaximallyOrthogonalFrame_iff]
  simp only [truncatedRieszEnergy_eq_overlapEnergy]

/-- For `1 ≤ d`, `0 < ε < 1`, and any `s : ℝ`, there exists a unit-norm `n`-tuple in `ℂ^d`
minimizing the `ε`-truncated projective Riesz `s`-energy (`main_v2.tex:184–185`). -/
theorem exists_isMaximallyOrthogonalFrame_truncatedRieszEnergy {d n : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℝ) :
    ∃ Φ : Fin n → ComplexSpace d,
      IsUnitNormVectors Φ ∧
        ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
          truncatedRieszEnergy ε s Φ ≤ truncatedRieszEnergy ε s Ψ := by
  obtain ⟨Φ, hmof⟩ := exists_isMaximallyOrthogonalFrame_of_continuousOn (n := n) hd
    (continuousOn_truncatedRieszWeight hε0 hε1 s)
  exact ⟨Φ, (isMaximallyOrthogonalFrame_truncatedRieszEnergy_iff ε s).mp hmof⟩

/-- For `d ≤ n`, `0 < ε < 1`, and `0 < s`, every unit-norm minimizer of the `ε`-truncated
projective Riesz `s`-energy is a unit-norm frame for `ℂ^d` (`prop:MOF`, `main_v2.tex:184–185`). -/
theorem proposition_MOF_truncatedRieszEnergy {d n : ℕ} (hdn : d ≤ n)
    {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hs : 0 < s)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (hmin : ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      truncatedRieszEnergy ε s Φ ≤ truncatedRieszEnergy ε s Ψ) :
    IsUnitNormFrame Φ := by
  let W : ℝ → ℝ := fun x => (chordalDistance (min x (1 - ε))) ^ (-s)
  have hmono : MonotoneOn W (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hmin_le : min x (1 - ε) ≤ min y (1 - ε) := min_le_min_right (1 - ε) hxy
    have hmin_x0 : 0 ≤ min x (1 - ε) := le_min hx.1 (by linarith)
    have hsq_le : (min x (1 - ε)) ^ 2 ≤ (min y (1 - ε)) ^ 2 :=
      pow_le_pow_left₀ hmin_x0 hmin_le 2
    have hcd_le : chordalDistance (min y (1 - ε)) ≤ chordalDistance (min x (1 - ε)) := by
      rw [chordalDistance_def, chordalDistance_def]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    have hcd_pos : 0 < chordalDistance (min y (1 - ε)) :=
      chordalDistance_min_pos_of_mem_Icc hε0 hε1 hy
    exact Real.rpow_le_rpow_of_nonpos hcd_pos hcd_le (by linarith)
  have hstrict : ∀ x, 0 < x → x ≤ 1 → W 0 < W x := by
    intro x hx0 hx1
    have h0_min : min (0 : ℝ) (1 - ε) = 0 := min_eq_left (by linarith)
    have hW0 : W 0 = (chordalDistance 0) ^ (-s) := by
      dsimp only [W]
      rw [h0_min]
    have hx_pos : 0 < min x (1 - ε) := lt_min hx0 (by linarith)
    have hx_lt1 : min x (1 - ε) < 1 := (min_le_right x (1 - ε)).trans_lt (by linarith)
    have hcd_pos : 0 < chordalDistance (min x (1 - ε)) :=
      chordalDistance_pos_of_lt_one hx_pos.le hx_lt1
    have hcd_lt : chordalDistance (min x (1 - ε)) < chordalDistance 0 := by
      rw [chordalDistance_def, chordalDistance_def]
      have hsq_pos : 0 < (min x (1 - ε)) ^ 2 := sq_pos_of_pos hx_pos
      have hsqrt_lt : Real.sqrt (1 - (min x (1 - ε)) ^ 2) < Real.sqrt (1 - (0 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
      linarith
    rw [hW0]
    exact Real.rpow_lt_rpow_of_neg hcd_pos hcd_lt (neg_lt_zero.mpr hs)
  have hmof : IsMaximallyOrthogonalFrame W Φ :=
    (isMaximallyOrthogonalFrame_truncatedRieszEnergy_iff ε s).mpr ⟨hΦ, hmin⟩
  exact proposition_MOF hdn hmono hstrict hmof

end Papers.arxiv_2504_21084
