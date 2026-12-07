module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Maaz, Timothy C. Y. Chan, "Formal
   Verification of Markov Processes with Learned Parameters", arXiv:2501.15767 (v2),
   https://arxiv.org/abs/2501.15767v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15767.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Markov Process Verification Quantities, MILP Closures, and Bilinear Programs

Formalizes full-chain partition restrictions, Bellman fixed-point characterizations, Neumann
series expansions, MILP-representability and piecewise-affine / ReLU neural network closures on
`TauCeti.IsConvexPolyhedron`, and bilinear program properties and structural decompositions on the
canonical carriers from `Papers.arxiv-2501.15767.Defs` under standard Lean axioms (corresponding to
`main.tex`, Sections 3 and 3.1, lines 174–257, Section 4,
lines 265–267, Appendix A, lines 493–606, and Appendix F.1–F.2, lines 770 and 830).

## Main additions and highlights

* **Reachability Neumann series** (`main.tex:189-192`): `hasSum_reachabilityValueVec_apply`,
  `hasSum_reachabilityProb`, alongside `hasSum_hittingTimeValueVec_apply`,
  `hasSum_expectedHittingTime`, `hasSum_discountedValueVec_apply`, and `hasSum_discountedReward`.
* **Piecewise-affine and multi-layer ReLU MILP closures** (`main.tex:213, 770, 830`):
  `IsPiecewiseAffineOnPolyhedra`, `isPiecewiseAffineOnPolyhedra_def`,
  `IsPiecewiseAffineOnPolyhedra.isMILPRepresentableFun`, `isPiecewiseAffineOnPolyhedra_affine`,
  `isPiecewiseAffineOnPolyhedra_relu`, `IsPiecewiseAffineOnPolyhedra.comp`, and
  `isMILPRepresentableFun_twoLayerReLU`.
* **Structural MILP decompositions and closedness** (`main.tex:266-267, 525-586`):
  `IsMILPRepresentableSet.isClosed`, `isMILPRepresentableSet_thetaSubproblem`,
  `isMILPRepresentableSet_discountedRewardLinearPart`,
  `isMILPRepresentableSet_reachabilityLinearPart_uniform`,
  `isMILPRepresentableSet_reachabilityLinearPart`,
  `isMILPRepresentableSet_hittingTimeLinearPart_uniform`,
  `isMILPRepresentableSet_hittingTimeLinearPart`, and
  `not_isMILPRepresentableSet_strictRowSubstochastic`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2501_15767

/-! ### 1. Markov Chain States and Full-Chain Partition Restrictions -/

section PartitionRestrictions

variable {ι : Type*}

private lemma transientSubmatrix_eq_submatrixClass (P : Matrix ι ι ℝ) (S : Set ι) :
    transientSubmatrix P S = P.submatrixClass Sᶜ := by
  ext i j; rw [transientSubmatrix_apply, Matrix.submatrixClass_apply]

private lemma fixedPoint_iff_one_sub_mulVec_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (b v : α → ℝ) : v = A *ᵥ v + b ↔ ((1 : Matrix α α ℝ) - A) *ᵥ v = b := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add']

private lemma one_sub_mulVec_eq_iff_eq_inv_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsUnit ((1 : Matrix α α ℝ) - A)) (b v : α → ℝ) :
    ((1 : Matrix α α ℝ) - A) *ᵥ v = b ↔ v = ((1 : Matrix α α ℝ) - A)⁻¹ *ᵥ b := by
  have hdet : IsUnit ((1 : Matrix α α ℝ) - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma sum_subtype_compl [Fintype ι] (S : Set ι) [DecidablePred (· ∈ S)] [Fintype (↥Sᶜ)]
    (f : ι → ℝ) : ∑ t : ↥Sᶜ, f t.1 = ∑ j ∈ Finset.univ.filter (· ∉ S), f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∉ S)) (fun _ ↦ by simp) f]

private lemma sum_subtype_mem [Fintype ι] (S : Set ι) [DecidablePred (· ∈ S)] [Fintype (↥S)]
    (f : ι → ℝ) : ∑ s : ↥S, f s.1 = ∑ j ∈ Finset.univ.filter (· ∈ S), f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (fun _ ↦ by simp) f]

/-- For a row-stochastic matrix `P`, state `i` is absorbing iff `P i i = 1`. -/
theorem isAbsorbingState_iff_diag_eq_one [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (i : ι) : IsAbsorbingState P i ↔ P i i = 1 := by
  rw [isAbsorbingState_iff]
  have hsplit : P i i + ∑ j ∈ Finset.univ.erase i, P i j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), Matrix.sum_row_of_mem_rowStochastic hP i]
  refine ⟨fun habs ↦ ?_, fun hdiag j hj ↦ ?_⟩
  · have hz : ∑ j ∈ Finset.univ.erase i, P i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ habs j (Finset.ne_of_mem_erase hj)
    linarith
  · have hsum0 : ∑ j ∈ Finset.univ.erase i, P i j = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)).mp
      hsum0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- For a row-stochastic matrix `P`, state `i` is transient iff `∃ j ≠ i, 0 < P i j`. -/
theorem isTransientState_iff_exists_ne_pos [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (i : ι) : IsTransientState P i ↔ ∃ j ≠ i, 0 < P i j := by
  rw [isTransientState_iff]
  exact ⟨fun ⟨j, hj, hne⟩ ↦ ⟨j, hj, lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hP)
    (Ne.symm hne)⟩, fun ⟨j, hj, hpos⟩ ↦ ⟨j, hj, hpos.ne'⟩⟩

/-- Restricting a stochastic initial distribution `π` to `Sᶜ` yields a substochastic vector. -/
theorem isSubstochasticVec_transientInitVec [Finite ι] {π : ι → ℝ}
    (hπ : π ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
    (S : Set ι) [Fintype (↥Sᶜ)] : IsSubstochasticVec (transientInitVec π S) := by
  classical
  cases nonempty_fintype ι
  have ⟨hnn, hsum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  rw [isSubstochasticVec_iff]; refine ⟨fun t ↦ by rw [transientInitVec_apply]; exact hnn t.1, ?_⟩
  simp only [transientInitVec_apply]; rw [sum_subtype_compl, ← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hnn j

/-- If `π` puts zero mass on `S`, its restriction `transientInitVec π S` sums to `1`. -/
theorem sum_transientInitVec_eq_one_of_eq_zero [Finite ι] {π : ι → ℝ}
    (hπ : π ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights))
    {S : Set ι} [Fintype (↥Sᶜ)] (hS : ∀ s ∈ S, π s = 0) :
    ∑ t : ↥Sᶜ, transientInitVec π S t = 1 := by
  classical
  cases nonempty_fintype ι
  have ⟨_, hsum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  simp only [transientInitVec_apply]; rw [sum_subtype_compl]
  have h2 : ∑ j ∈ Finset.univ.filter (· ∈ S), π j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hS j (Finset.mem_filter.mp hj).2
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (· ∈ S) π; linarith

/-- `targetTransitionMatrix P S` from `Sᶜ` to `S` is rectangular row-substochastic. -/
theorem isRectRowSubstochastic_targetTransitionMatrix [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) (S : Set ι) [Fintype (↥S)] :
    IsRectRowSubstochastic (targetTransitionMatrix P S) := by
  classical
  have hnn : ∀ i j, 0 ≤ P i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [isRectRowSubstochastic_iff]
  refine ⟨fun t s ↦ by rw [targetTransitionMatrix_apply]; exact hnn t.1 s.1, fun t ↦ ?_⟩
  simp only [targetTransitionMatrix_apply]
  rw [sum_subtype_mem, ← Matrix.sum_row_of_mem_rowStochastic hP t.1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hnn t.1 j

/-- Entries of `transientSubmatrix P S` are nonnegative when `P` is row-stochastic. -/
theorem transientSubmatrix_nonneg [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (S : Set ι) (t₁ t₂ : ↥Sᶜ) :
    0 ≤ transientSubmatrix P S t₁ t₂ := by
  rw [transientSubmatrix_apply]; exact Matrix.nonneg_of_mem_rowStochastic hP

/-- Partition of each transient row sum into transitions within `Sᶜ` and into `S`. -/
theorem transientSubmatrix_rowSum_add_targetTransitionMatrix_rowSum [Fintype ι]
    (P : Matrix ι ι ℝ) (S : Set ι) [Fintype (↥Sᶜ)] [Fintype (↥S)] (t : ↥Sᶜ) :
    ∑ t' : ↥Sᶜ, transientSubmatrix P S t t' + ∑ s : ↥S, targetTransitionMatrix P S t s =
      ∑ j : ι, P t.1 j := by
  classical
  simp only [transientSubmatrix_apply, targetTransitionMatrix_apply]
  rw [sum_subtype_compl, sum_subtype_mem, add_comm]
  exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (· ∈ S) (P t.1)

/-- Vector form `Q *ᵥ 1 + R *ᵥ 1 = 1` of the transient-target row partition. -/
theorem transientSubmatrix_mulVec_one_add_targetTransitionMatrix_mulVec_one [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι)
    (S : Set ι) [Fintype (↥Sᶜ)] [Fintype (↥S)] :
    transientSubmatrix P S *ᵥ (1 : ↥Sᶜ → ℝ) + targetTransitionMatrix P S *ᵥ (1 : ↥S → ℝ) = 1 := by
  ext t; change (transientSubmatrix P S *ᵥ 1) t + (targetTransitionMatrix P S *ᵥ 1) t = 1
  rw [mulVec_one_apply, mulVec_one_apply,
    transientSubmatrix_rowSum_add_targetTransitionMatrix_rowSum]
  exact Matrix.sum_row_of_mem_rowStochastic hP t.1

/-- When every state in `S` is absorbing, `(transientSubmatrix P S) ^ k` matches `P ^ k`. -/
theorem pow_transientSubmatrix_eq_pow [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    {S : Set ι} [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)]
    (habs : ∀ s ∈ S, IsAbsorbingState P s) (k : ℕ) (t₁ t₂ : ↥Sᶜ) :
    ((transientSubmatrix P S) ^ k) t₁ t₂ = (P ^ k) t₁.1 t₂.1 := by
  classical
  induction k generalizing t₁ t₂ with
  | zero => simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, ih, transientSubmatrix_apply]
    let g : ι → ℝ := fun j ↦ (P ^ k) t₁.1 j * P j t₂.1
    have h2 : ∑ j ∈ Finset.univ.filter (· ∈ S), g j = 0 := Finset.sum_eq_zero fun j hj ↦
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).2
      by simp [g, isAbsorbingState_iff.mp (habs j hjS) t₂.1 (fun heq ↦ t₂.2 (heq ▸ hjS))]
    have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (· ∈ S) g
    change ∑ u : ↥Sᶜ, g u.1 = ∑ j : ι, g j; rw [sum_subtype_compl]; linarith

/-- If survival in `Sᶜ` tends to `0`, `transientSubmatrix P S` has Perron root `< 1`. -/
theorem perronRoot_transientSubmatrix_lt_one_of_tendsto_zero [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {S : Set ι} [Fintype (↥Sᶜ)]
    [DecidableEq (↥Sᶜ)] (htend : ∀ t : ↥Sᶜ, Filter.Tendsto
      (fun k : ℕ ↦ ((transientSubmatrix P S ^ k) *ᵥ (1 : ↥Sᶜ → ℝ)) t) Filter.atTop (𝓝 0)) :
    (transientSubmatrix P S).perronRoot < 1 ∧
      IsUnit ((1 : Matrix (↥Sᶜ) (↥Sᶜ) ℝ) - transientSubmatrix P S) := by
  have hsub : (transientSubmatrix P S).IsRowSubstochastic := by
    rw [transientSubmatrix_eq_submatrixClass]
    exact (Matrix.IsRowSubstochastic.of_mem_rowStochastic hP).submatrixClass Sᶜ
  have hρ : (transientSubmatrix P S).perronRoot < 1 := by
    refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hsub fun t ↦ ?_
    obtain ⟨k, hk⟩ := ((tendsto_order.mp (htend t)).2 1 zero_lt_one).exists
    have hk_ne : k ≠ 0 := by
      rintro rfl; rw [pow_zero, Matrix.one_mulVec, Pi.one_apply] at hk; exact lt_irrefl 1 hk
    exact ⟨k, Nat.pos_of_ne_zero hk_ne, by simpa [mulVec_one_apply] using hk⟩
  exact ⟨hρ, Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ⟩

/-- If every state outside `S` reaches `S` in `P.supportDigraph`, Perron root `< 1`. -/
theorem perronRoot_transientSubmatrix_lt_one_of_reaches [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) {S : Set ι} [Fintype (↥Sᶜ)]
    [DecidableEq (↥Sᶜ)] (hreach : ∀ t ∉ S, ∃ s ∈ S,
      Relation.ReflTransGen P.supportDigraph.Adj t s) :
    (transientSubmatrix P S).perronRoot < 1 ∧
      IsUnit ((1 : Matrix (↥Sᶜ) (↥Sᶜ) ℝ) - transientSubmatrix P S) := by
  have hρ : (transientSubmatrix P S).perronRoot < 1 := by
    rw [transientSubmatrix_eq_submatrixClass]
    exact Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl
      (Matrix.IsRowSubstochastic.of_mem_rowStochastic hP) Sᶜ fun t ht ↦ by
        obtain ⟨s, hs, hpath⟩ := hreach t ht; exact ⟨s, Classical.not_not.mpr hs, hpath⟩
  exact ⟨hρ, Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ⟩

private lemma abel_sum_diff (a : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), ((t : ℝ) + 1) * (a t - a (t + 1)) =
      (∑ t ∈ Finset.range (N + 1), a t) - ((N : ℝ) + 1) * a (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]; simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_nat_mul_pow_entry {τ : Type*} [Fintype τ] [DecidableEq τ]
    {Q : Matrix τ τ ℝ} (hρ : Q.perronRoot < 1) (i j : τ) :
    Summable (fun t : ℕ ↦ ((t : ℝ) + 1) * (Q ^ t) i j) := by
  obtain ⟨μ, hρμ, hμ1⟩ := exists_between hρ
  have hμ_pos : 0 < μ := lt_of_le_of_lt (Matrix.perronRoot_nonneg Q) hρμ
  have hentry : Filter.Tendsto (fun t : ℕ ↦ (μ⁻¹ ^ (t + 1)) * (Q ^ t) i j) Filter.atTop (𝓝 0) :=
    (Matrix.hasSum_inv_smul_one_sub_apply hρμ i j).summable.tendsto_atTop_zero
  have hdom : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) * μ ^ (t + 1)) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := μ)
      (by rw [Real.norm_of_nonneg hμ_pos.le]; exact hμ1)).summable
    have h2 := (hasSum_geometric_of_lt_one hμ_pos.le hμ1).summable
    simpa [add_mul, one_mul, pow_succ, mul_assoc] using (h1.add h2).mul_right μ
  refine Summable.of_norm_bounded_eventually hdom ?_; rw [Nat.cofinite_eq_atTop]
  refine (Metric.tendsto_nhds.mp hentry 1 zero_lt_one).mono fun t ht ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr hμ_pos.le)] at ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hcancel : (μ⁻¹ * μ) ^ (t + 1) = 1 := by rw [inv_mul_cancel₀ hμ_pos.ne', one_pow]
  calc ((t : ℝ) + 1) * |(Q ^ t) i j|
      = ((t : ℝ) + 1) * ((μ⁻¹ * μ) ^ (t + 1) * |(Q ^ t) i j|) := by rw [hcancel, one_mul]
    _ = ((t : ℝ) + 1) * ((μ⁻¹ ^ (t + 1) * |(Q ^ t) i j|) * μ ^ (t + 1)) := by rw [mul_pow]; ring
    _ ≤ ((t : ℝ) + 1) * (1 * μ ^ (t + 1)) := by gcongr
    _ = ((t : ℝ) + 1) * μ ^ (t + 1) := by ring

private lemma tendsto_nat_mul_pow_entry_zero {τ : Type*} [Fintype τ] [DecidableEq τ]
    {Q : Matrix τ τ ℝ} (hρ : Q.perronRoot < 1) (i j : τ) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * (Q ^ (N + 1)) i j) Filter.atTop (𝓝 0) := by
  have h0 := (summable_nat_mul_pow_entry hρ i j).tendsto_atTop_zero.comp
    (Filter.tendsto_add_atTop_nat 1)
  have h1 := (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).summable.tendsto_atTop_zero
  have hsub := h0.sub (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h1 i) j)).comp
    (Filter.tendsto_add_atTop_nat 1))
  rw [Matrix.zero_apply, sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_; dsimp [Function.comp_def]; simp only [Nat.cast_add,
    Nat.cast_one]; ring

private lemma hasSum_expectedHittingTime_of_perronRoot_lt_one {τ : Type*} [Fintype τ]
    [DecidableEq τ] {Q : Matrix τ τ ℝ} (hρ : Q.perronRoot < 1) (πT : τ → ℝ) :
    HasSum (fun t : ℕ ↦ πT ⬝ᵥ ((Q ^ t) *ᵥ (1 : τ → ℝ))) (expectedHittingTime πT Q) := by
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  have hentry : ∀ i : τ, HasSum (fun t : ℕ ↦ ((Q ^ t) *ᵥ (1 : τ → ℝ)) i)
      (hittingTimeValueVec Q i) := fun i ↦ by
    rw [hittingTimeValueVec_def]
    simpa [Matrix.mulVec,
      dotProduct] using hasSum_sum fun j _ ↦ Pi.hasSum.mp (Pi.hasSum.mp hmat i) j
  rw [expectedHittingTime_def]
  simpa [dotProduct] using hasSum_sum fun i _ ↦ (hentry i).mul_left (πT i)

/-- When `Q.perronRoot < 1` and `Q *ᵥ 1 + R *ᵥ 1 = 1`, `∑' t, (t + 1) * πTᵀ Q^t R 1` converges to
`expectedHittingTime πT Q`. -/
theorem hasSum_step_mul_prob_eq_expectedHittingTime {τ σ : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype σ] {Q : Matrix τ τ ℝ} {R : Matrix τ σ ℝ}
    (hρ : Q.perronRoot < 1) (hrow : Q *ᵥ (1 : τ → ℝ) + R *ᵥ (1 : σ → ℝ) = 1) (πT : τ → ℝ) :
    HasSum (fun t : ℕ ↦ ((t : ℝ) + 1) * (πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ)))))
      (expectedHittingTime πT Q) := by
  have hR1 : R *ᵥ (1 : σ → ℝ) = (1 : τ → ℝ) - Q *ᵥ (1 : τ → ℝ) := eq_sub_of_add_eq' hrow
  have hstep : ∀ t : ℕ, πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ))) =
      πT ⬝ᵥ ((Q ^ t) *ᵥ (1 : τ → ℝ)) - πT ⬝ᵥ ((Q ^ (t + 1)) *ᵥ (1 : τ → ℝ)) := fun t ↦ by
    rw [hR1, Matrix.mulVec_sub, dotProduct_sub, pow_succ, ← Matrix.mulVec_mulVec]
  have hsumm : Summable
      (fun t : ℕ ↦ ((t : ℝ) + 1) * (πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ))))) := by
    have hsum_ij : Summable (fun t : ℕ ↦
        ∑ i : τ, ∑ j : τ, (πT i * (R *ᵥ (1 : σ → ℝ)) j) * (((t : ℝ) + 1) * (Q ^ t) i j)) :=
      summable_sum fun i _ ↦ summable_sum fun j _ ↦
        (summable_nat_mul_pow_entry hρ i j).mul_left (πT i * (R *ᵥ (1 : σ → ℝ)) j)
    refine hsum_ij.congr fun t ↦ ?_
    calc ∑ i : τ, ∑ j : τ, (πT i * (R *ᵥ (1 : σ → ℝ)) j) * (((t : ℝ) + 1) * (Q ^ t) i j)
        = ((t : ℝ) + 1) * ∑ i : τ, πT i * ∑ j : τ, (Q ^ t) i j * (R *ᵥ (1 : σ → ℝ)) j := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((t : ℝ) + 1) * (πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ)))) := rfl
  have htend_tail : Filter.Tendsto
      (fun N : ℕ ↦ ((N : ℝ) + 1) * (πT ⬝ᵥ ((Q ^ (N + 1)) *ᵥ (1 : τ → ℝ))))
      Filter.atTop (𝓝 0) := by
    have hsum_ij : Filter.Tendsto
        (fun N : ℕ ↦ ∑ i : τ, ∑ j : τ, πT i * (((N : ℝ) + 1) * (Q ^ (N + 1)) i j))
        Filter.atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ _ fun i _ ↦
        tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ by
          simpa using (tendsto_nat_mul_pow_entry_zero hρ i j).const_mul (πT i)
    refine hsum_ij.congr fun N ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsumm.hasSum_iff_tendsto_nat]
  have hpartial : Filter.Tendsto
      (fun N : ℕ ↦ ∑ t ∈ Finset.range (N + 1),
        ((t : ℝ) + 1) * (πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ)))))
      Filter.atTop (𝓝 (expectedHittingTime πT Q)) := by
    have hlim := ((hasSum_expectedHittingTime_of_perronRoot_lt_one hρ πT).tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).sub htend_tail
    rw [sub_zero] at hlim; refine hlim.congr fun N ↦ ?_
    simp_rw [hstep]; exact (abel_sum_diff (fun t ↦ πT ⬝ᵥ ((Q ^ t) *ᵥ (1 : τ → ℝ))) N).symm
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hpartial

/-- `tsum` form of `hasSum_step_mul_prob_eq_expectedHittingTime`. -/
theorem tsum_step_mul_prob_eq_expectedHittingTime {τ σ : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype σ] {Q : Matrix τ τ ℝ} {R : Matrix τ σ ℝ}
    (hρ : Q.perronRoot < 1) (hrow : Q *ᵥ (1 : τ → ℝ) + R *ᵥ (1 : σ → ℝ) = 1) (πT : τ → ℝ) :
    ∑' t : ℕ, ((t : ℝ) + 1) * (πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ)))) =
      expectedHittingTime πT Q :=
  (hasSum_step_mul_prob_eq_expectedHittingTime hρ hrow πT).tsum_eq

/-- Neumann series of `expectedHittingTime (transientInitVec π S) (transientSubmatrix P S)`. -/
theorem hasSum_hittingTime_transientSubmatrix (P : Matrix ι ι ℝ) (π : ι → ℝ) (S : Set ι)
    [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)] (hρ : (transientSubmatrix P S).perronRoot < 1) :
    HasSum (fun t : ℕ ↦ transientInitVec π S ⬝ᵥ (((transientSubmatrix P S) ^ t) *ᵥ (1 : ↥Sᶜ → ℝ)))
      (expectedHittingTime (transientInitVec π S) (transientSubmatrix P S)) :=
  hasSum_expectedHittingTime_of_perronRoot_lt_one hρ (transientInitVec π S)

end PartitionRestrictions

/-! ### 2. Bellman Fixed-Point Equivalences and Neumann Series -/

section CoreQuantities

variable {ι τ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype σ]

/-- Bellman fixed-point equivalence for reachability under `IsUnit (1 - Q)`. -/
theorem reachability_bellman_iff_of_isUnit {Q : Matrix τ τ ℝ}
    (hQ : IsUnit ((1 : Matrix τ τ ℝ) - Q)) (R : Matrix τ σ ℝ) (v : τ → ℝ) :
    (v = Q *ᵥ v + R *ᵥ (1 : σ → ℝ) ↔ ((1 : Matrix τ τ ℝ) - Q) *ᵥ v = R *ᵥ (1 : σ → ℝ)) ∧
      (((1 : Matrix τ τ ℝ) - Q) *ᵥ v = R *ᵥ (1 : σ → ℝ) ↔ v = reachabilityValueVec Q R) := by
  rw [reachabilityValueVec_def]
  exact ⟨fixedPoint_iff_one_sub_mulVec_eq Q (R *ᵥ 1) v,
    one_sub_mulVec_eq_iff_eq_inv_mulVec hQ (R *ᵥ 1) v⟩

/-- Bellman fixed-point equivalence for reachability when `Q` is uniformly strictly
row-substochastic. -/
theorem reachability_bellman_iff {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (R : Matrix τ σ ℝ) (v : τ → ℝ) :
    (v = Q *ᵥ v + R *ᵥ (1 : σ → ℝ) ↔ ((1 : Matrix τ τ ℝ) - Q) *ᵥ v = R *ᵥ (1 : σ → ℝ)) ∧
      (((1 : Matrix τ τ ℝ) - Q) *ᵥ v = R *ᵥ (1 : σ → ℝ) ↔ v = reachabilityValueVec Q R) :=
  reachability_bellman_iff_of_isUnit hQ.isUnit_one_sub R v

/-- Single-state reachability specialization for `πT = Pi.single i 1`. -/
@[simp] theorem reachabilityProb_single (Q : Matrix τ τ ℝ) (R : Matrix τ σ ℝ) (i : τ) :
    reachabilityProb (Pi.single i (1 : ℝ)) Q R = reachabilityValueVec Q R i := by
  rw [reachabilityProb_def]; simp

/-- If `1 - Q` is invertible and `Q *ᵥ 1 + R *ᵥ 1 = 1`, then `reachabilityValueVec Q R = 1`. -/
theorem reachabilityValueVec_eq_one_of_add_eq_one {Q : Matrix τ τ ℝ} {R : Matrix τ σ ℝ}
    (hQ : IsUnit ((1 : Matrix τ τ ℝ) - Q)) (hrow : Q *ᵥ (1 : τ → ℝ) + R *ᵥ (1 : σ → ℝ) = 1) :
    reachabilityValueVec Q R = 1 :=
  ((reachability_bellman_iff_of_isUnit hQ R 1).2.mp
    ((reachability_bellman_iff_of_isUnit hQ R 1).1.mp hrow.symm)).symm

/-- Under `Q *ᵥ 1 + R *ᵥ 1 = 1`, `reachabilityProb πT Q R = ∑ i, πT i`. -/
theorem reachabilityProb_eq_sum_of_add_eq_one (πT : τ → ℝ) {Q : Matrix τ τ ℝ} {R : Matrix τ σ ℝ}
    (hQ : IsUnit ((1 : Matrix τ τ ℝ) - Q)) (hrow : Q *ᵥ (1 : τ → ℝ) + R *ᵥ (1 : σ → ℝ) = 1) :
    reachabilityProb πT Q R = ∑ i, πT i := by
  rw [reachabilityProb_def, reachabilityValueVec_eq_one_of_add_eq_one hQ hrow]; simp [dotProduct]

/-- Under `IsUnit (1 - transientSubmatrix P S)`, `reachabilityValueVec` equals `1`. -/
theorem reachabilityValueVec_transientSubmatrix_eq_one {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (S : Set ι) [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)]
    [Fintype (↥S)] (hunit : IsUnit ((1 : Matrix (↥Sᶜ) (↥Sᶜ) ℝ) - transientSubmatrix P S)) :
    reachabilityValueVec (transientSubmatrix P S) (targetTransitionMatrix P S) = 1 :=
  reachabilityValueVec_eq_one_of_add_eq_one hunit
    (transientSubmatrix_mulVec_one_add_targetTransitionMatrix_mulVec_one hP S)

/-- Under `IsUnit (1 - transientSubmatrix P S)`, `reachabilityProb` equals `∑ t : ↥Sᶜ, π t.1`. -/
theorem reachabilityProb_transientSubmatrix_eq_sum {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (π : ι → ℝ) (S : Set ι) [Fintype (↥Sᶜ)]
    [DecidableEq (↥Sᶜ)] [Fintype (↥S)]
    (hunit : IsUnit ((1 : Matrix (↥Sᶜ) (↥Sᶜ) ℝ) - transientSubmatrix P S)) :
    reachabilityProb (transientInitVec π S) (transientSubmatrix P S)
      (targetTransitionMatrix P S) = ∑ t : ↥Sᶜ, π t.1 := by
  rw [reachabilityProb_eq_sum_of_add_eq_one _ hunit
    (transientSubmatrix_mulVec_one_add_targetTransitionMatrix_mulVec_one hP S)]
  simp only [transientInitVec_apply]

/-- When `π` starts outside `S` and `1 - transientSubmatrix P S` is invertible, reachability is
`1`. -/
theorem reachabilityProb_transientSubmatrix_eq_one {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {π : ι → ℝ}
    (hπ : π ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) {S : Set ι}
    [Fintype (↥Sᶜ)] [DecidableEq (↥Sᶜ)] [Fintype (↥S)] (hS : ∀ s ∈ S, π s = 0)
    (hunit : IsUnit ((1 : Matrix (↥Sᶜ) (↥Sᶜ) ℝ) - transientSubmatrix P S)) :
    reachabilityProb (transientInitVec π S) (transientSubmatrix P S)
      (targetTransitionMatrix P S) = 1 := by
  rw [reachabilityProb_transientSubmatrix_eq_sum hP π S hunit]
  simpa [transientInitVec_apply] using sum_transientInitVec_eq_one_of_eq_zero hπ hS

/-- Componentwise Neumann series expansion `∑_{t=0}^∞ (Q^t R 1)_i = ((I - Q)⁻¹ R 1)_i`
(Definition 3.1, `main.tex:189-192`). -/
theorem hasSum_reachabilityValueVec_apply {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (R : Matrix τ σ ℝ) (i : τ) :
    HasSum (fun t : ℕ ↦ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ))) i)
      (reachabilityValueVec Q R i) := by
  have hmat := hQ.hasSum_pow_inv_one_sub
  rw [reachabilityValueVec_def]
  simpa [Matrix.mulVec, dotProduct] using
    hasSum_sum fun j _ ↦ (Pi.hasSum.mp (Pi.hasSum.mp hmat i) j).mul_right ((R *ᵥ 1) j)

/-- Neumann series expansion `∑_{t=0}^∞ πTᵀ Q^t R 1 = πTᵀ (I - Q)⁻¹ R 1` of the reachability
probability (`main.tex:189-192`). -/
theorem hasSum_reachabilityProb {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (πT : τ → ℝ) (R : Matrix τ σ ℝ) :
    HasSum (fun t : ℕ ↦ πT ⬝ᵥ ((Q ^ t) *ᵥ (R *ᵥ (1 : σ → ℝ))))
      (reachabilityProb πT Q R) := by
  rw [reachabilityProb_def]
  simpa [dotProduct] using
    hasSum_sum fun i _ ↦ (hasSum_reachabilityValueVec_apply hQ R i).mul_left (πT i)

/-- Bellman fixed-point equivalence for expected hitting time under `IsUnit (1 - Q)`. -/
theorem hittingTime_bellman_iff_of_isUnit {Q : Matrix τ τ ℝ}
    (hQ : IsUnit ((1 : Matrix τ τ ℝ) - Q)) (v : τ → ℝ) :
    (v = Q *ᵥ v + (1 : τ → ℝ) ↔ ((1 : Matrix τ τ ℝ) - Q) *ᵥ v = (1 : τ → ℝ)) ∧
      (((1 : Matrix τ τ ℝ) - Q) *ᵥ v = (1 : τ → ℝ) ↔ v = hittingTimeValueVec Q) := by
  rw [hittingTimeValueVec_def]
  exact ⟨fixedPoint_iff_one_sub_mulVec_eq Q 1 v, one_sub_mulVec_eq_iff_eq_inv_mulVec hQ 1 v⟩

/-- Bellman fixed-point equivalence for expected hitting time when `Q` is uniformly strictly
row-substochastic. -/
theorem hittingTime_bellman_iff {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (v : τ → ℝ) :
    (v = Q *ᵥ v + (1 : τ → ℝ) ↔ ((1 : Matrix τ τ ℝ) - Q) *ᵥ v = (1 : τ → ℝ)) ∧
      (((1 : Matrix τ τ ℝ) - Q) *ᵥ v = (1 : τ → ℝ) ↔ v = hittingTimeValueVec Q) :=
  hittingTime_bellman_iff_of_isUnit hQ.isUnit_one_sub v

/-- Single-state expected hitting time specialization for `πT = Pi.single i 1`. -/
@[simp] theorem expectedHittingTime_single (Q : Matrix τ τ ℝ) (i : τ) :
    expectedHittingTime (Pi.single i (1 : ℝ)) Q = hittingTimeValueVec Q i := by
  rw [expectedHittingTime_def]; simp

/-- Neumann series expansion of `hittingTimeValueVec Q i`. -/
theorem hasSum_hittingTimeValueVec_apply {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (i : τ) :
    HasSum (fun t : ℕ ↦ ((Q ^ t) *ᵥ (1 : τ → ℝ)) i) (hittingTimeValueVec Q i) := by
  have hmat := hQ.hasSum_pow_inv_one_sub; rw [hittingTimeValueVec_def]
  simpa [Matrix.mulVec, dotProduct] using hasSum_sum fun j _ ↦ Pi.hasSum.mp (Pi.hasSum.mp hmat i) j

/-- Series expansion `∑_{t=0}^∞ πTᵀ Q^t 1 = πTᵀ (I - Q)⁻¹ 1` of the expected hitting time. -/
theorem hasSum_expectedHittingTime {Q : Matrix τ τ ℝ}
    (hQ : IsUniformStrictlyRowSubstochastic Q) (πT : τ → ℝ) :
    HasSum (fun t : ℕ ↦ πT ⬝ᵥ ((Q ^ t) *ᵥ (1 : τ → ℝ))) (expectedHittingTime πT Q) :=
  hasSum_expectedHittingTime_of_perronRoot_lt_one hQ.perronRoot_lt_one πT

/-- Componentwise Neumann series expansion `∑_{t=0}^∞ λ^t (P^t r)_i = ((I - λ P)⁻¹ r)_i`. -/
theorem hasSum_discountedValueVec_apply {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (r : ι → ℝ) (i : ι) :
    HasSum (fun t : ℕ ↦ lam ^ t * ((P ^ t) *ᵥ r) i) (discountedValueVec lam P r i) := by
  have hmat :=
    (isUniformStrictlyRowSubstochastic_smul_of_mem_rowStochastic hP hlam).hasSum_pow_inv_one_sub
  rw [discountedValueVec_def]
  simpa only [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum, smul_pow, Matrix.smul_apply,
    smul_eq_mul] using hasSum_sum fun j _ ↦ (Pi.hasSum.mp (Pi.hasSum.mp hmat i) j).mul_right (r j)

/-- The discounted reward series `∑_{t=0}^∞ λ^t πᵀ P^t r` converges to `πᵀ (I - λ P)⁻¹ r`. -/
theorem hasSum_discountedReward {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (π r : ι → ℝ) :
    HasSum (fun t : ℕ ↦ lam ^ t * (π ⬝ᵥ ((P ^ t) *ᵥ r))) (discountedReward lam π P r) := by
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasSum_discountedValueVec_apply hP hlam r i).mul_left (π i)
  have hterm : (fun t : ℕ ↦ ∑ i : ι, π i * (lam ^ t * ((P ^ t) *ᵥ r) i)) =
      fun t : ℕ ↦ lam ^ t * (π ⬝ᵥ ((P ^ t) *ᵥ r)) := by
    ext t; rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [discountedReward_def]; simpa only [hterm, dotProduct] using hsum

/-- Exact equality between the discounted reward series and resolvent form. -/
theorem discountedRewardSeries_eq_discountedReward {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (π r : ι → ℝ) : discountedRewardSeries lam π P r = discountedReward lam π P r := by
  rw [discountedRewardSeries_def]; exact (hasSum_discountedReward hP hlam π r).tsum_eq

/-- Bellman fixed-point equivalence for the discounted value function under
`IsUnit (1 - lam • P)`. -/
theorem discounted_bellman_iff_of_isUnit {lam : ℝ} {P : Matrix ι ι ℝ}
    (hP : IsUnit ((1 : Matrix ι ι ℝ) - lam • P)) (r v : ι → ℝ) :
    (v = lam • (P *ᵥ v) + r ↔ ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ v = r) ∧
      (((1 : Matrix ι ι ℝ) - lam • P) *ᵥ v = r ↔ v = discountedValueVec lam P r) := by
  rw [← Matrix.smul_mulVec lam P v, discountedValueVec_def]
  exact ⟨fixedPoint_iff_one_sub_mulVec_eq (lam • P) r v,
    one_sub_mulVec_eq_iff_eq_inv_mulVec hP r v⟩

/-- Bellman fixed-point equivalence for the discounted value function when `P` is row-stochastic and
`lam ∈ (0, 1)`. -/
theorem discounted_bellman_iff {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (r v : ι → ℝ) :
    (v = lam • (P *ᵥ v) + r ↔ ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ v = r) ∧
      (((1 : Matrix ι ι ℝ) - lam • P) *ᵥ v = r ↔ v = discountedValueVec lam P r) :=
  discounted_bellman_iff_of_isUnit (isUnit_one_sub_smul_of_mem_rowStochastic hP hlam) r v

/-- Single-state discounted reward specialization for `π = Pi.single i 1`. -/
@[simp] theorem discountedReward_single (lam : ℝ) (P : Matrix ι ι ℝ) (r : ι → ℝ) (i : ι) :
    discountedReward lam (Pi.single i (1 : ℝ)) P r = discountedValueVec lam P r i := by
  rw [discountedReward_def]; simp

end CoreQuantities

/-! ### 3. MILP-Representability Closures on `TauCeti.IsConvexPolyhedron` -/

section MILPRepresentable

section SetClosures

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Every convex polyhedron in the sense of `TauCeti.IsConvexPolyhedron` is MILP-representable. -/
theorem IsMILPRepresentableSet.of_isConvexPolyhedron {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) : IsMILPRepresentableSet P := by
  rw [isMILPRepresentableSet_def]; exact ⟨[P], fun _ h ↦ List.mem_singleton.mp h ▸ hP, by simp⟩

/-- The empty set is MILP-representable. -/
theorem isMILPRepresentableSet_empty : IsMILPRepresentableSet (∅ : Set E) := by
  rw [isMILPRepresentableSet_def]; exact ⟨[], by simp, by simp⟩

/-- The full ambient space `Set.univ` is MILP-representable. -/
theorem isMILPRepresentableSet_univ : IsMILPRepresentableSet (Set.univ : Set E) :=
  IsMILPRepresentableSet.of_isConvexPolyhedron TauCeti.isConvexPolyhedron_univ

/-- The union of two MILP-representable sets is MILP-representable. -/
theorem IsMILPRepresentableSet.union {S₁ S₂ : Set E}
    (h₁ : IsMILPRepresentableSet S₁) (h₂ : IsMILPRepresentableSet S₂) :
    IsMILPRepresentableSet (S₁ ∪ S₂) := by
  rw [isMILPRepresentableSet_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨L₁, hL₁, rfl⟩; rcases h₂ with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁ ++ L₂, fun P hP ↦ ?_, by ext x; simp [List.mem_append, or_and_right, exists_or]⟩
  rcases List.mem_append.mp hP with hP₁ | hP₂ <;> [exact hL₁ P hP₁; exact hL₂ P hP₂]

/-- The intersection of two MILP-representable sets is MILP-representable. -/
theorem IsMILPRepresentableSet.inter {S₁ S₂ : Set E}
    (h₁ : IsMILPRepresentableSet S₁) (h₂ : IsMILPRepresentableSet S₂) :
    IsMILPRepresentableSet (S₁ ∩ S₂) := by
  rw [isMILPRepresentableSet_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨L₁, hL₁, rfl⟩; rcases h₂ with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁.flatMap fun P₁ ↦ L₂.map fun P₂ ↦ P₁ ∩ P₂, fun P hP ↦ ?_, ?_⟩
  · rw [List.mem_flatMap] at hP; rcases hP with ⟨P₁, hP₁, hP⟩
    rw [List.mem_map] at hP; rcases hP with ⟨P₂, hP₂, rfl⟩; exact (hL₁ P₁ hP₁).inter (hL₂ P₂ hP₂)
  · ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, List.mem_flatMap,
      List.mem_map]
    exact ⟨fun ⟨⟨P₁, h1, x1⟩, ⟨P₂, h2, x2⟩⟩ ↦ ⟨P₁ ∩ P₂, ⟨P₁, h1, P₂, h2, rfl⟩, x1, x2⟩,
      fun ⟨_, ⟨P₁, h1, P₂, h2, rfl⟩, x1, x2⟩ ↦ ⟨⟨P₁, h1, x1⟩, ⟨P₂, h2, x2⟩⟩⟩

/-- The preimage of a MILP-representable set under a continuous affine map is MILP-representable. -/
theorem IsMILPRepresentableSet.preimage {u : Set F}
    (hu : IsMILPRepresentableSet u) (A : E →ᴬ[ℝ] F) : IsMILPRepresentableSet (A ⁻¹' u) := by
  rw [isMILPRepresentableSet_def] at hu ⊢
  rcases hu with ⟨L, hL, rfl⟩
  refine ⟨L.map fun P ↦ A ⁻¹' P, fun P hP ↦ ?_, by ext x; simp⟩
  rw [List.mem_map] at hP; rcases hP with ⟨P₀, hP₀, rfl⟩; exact (hL P₀ hP₀).preimage A

end SetClosures

/-- Every finite matrix halfspace polyhedron `A.halfspacePolyhedron b` is MILP-representable. -/
theorem isMILPRepresentableSet_halfspacePolyhedron {κ μ : Type*} [Finite κ] [Fintype μ]
    (A : Matrix κ μ ℝ) (b : κ → ℝ) : IsMILPRepresentableSet (A.halfspacePolyhedron b) :=
  IsMILPRepresentableSet.of_isConvexPolyhedron (isConvexPolyhedron_halfspacePolyhedron A b)

/-- Any box constraint set `{ x : μ → ℝ | xMin ≤ x ∧ x ≤ xMax }` is MILP-representable. -/
theorem isMILPRepresentableSet_box {μ : Type*} [Finite μ] (xMin xMax : μ → ℝ) :
    IsMILPRepresentableSet { x : μ → ℝ | xMin ≤ x ∧ x ≤ xMax } := by
  classical
  cases nonempty_fintype μ
  have heq : { x : μ → ℝ | xMin ≤ x ∧ x ≤ xMax } =
      (-(1 : Matrix μ μ ℝ)).halfspacePolyhedron (-xMin) ∩
        (1 : Matrix μ μ ℝ).halfspacePolyhedron xMax := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨fun i ↦ neg_le_neg (hlo i), hhi⟩,
      fun ⟨hlo, hhi⟩ ↦ ⟨fun i ↦ neg_le_neg_iff.mp (hlo i), hhi⟩⟩
  rw [heq]; exact (isMILPRepresentableSet_halfspacePolyhedron _ _).inter
    (isMILPRepresentableSet_halfspacePolyhedron _ _)

/-- Any singleton `{x₀}` in `μ → ℝ` is MILP-representable. -/
theorem isMILPRepresentableSet_singleton {μ : Type*} [Finite μ] (x₀ : μ → ℝ) :
    IsMILPRepresentableSet ({x₀} : Set (μ → ℝ)) := by
  have heq : ({x₀} : Set (μ → ℝ)) = { x : μ → ℝ | x₀ ≤ x ∧ x ≤ x₀ } := by
    ext x; simp [le_antisymm_iff, and_comm]
  rw [heq]; exact isMILPRepresentableSet_box x₀ x₀

/-- Every finite discrete set `(F : Set (μ → ℝ))` is MILP-representable. -/
theorem isMILPRepresentableSet_finset {μ : Type*} [Finite μ] (F : Finset (μ → ℝ)) :
    IsMILPRepresentableSet (F : Set (μ → ℝ)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isMILPRepresentableSet_empty
  | insert x₀ F _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]; exact (isMILPRepresentableSet_singleton x₀).union ih

private lemma isConvexPolyhedron_graph_affine {μ ℓ : Type*} [Fintype μ] [Finite ℓ]
    (A : Matrix ℓ μ ℝ) (b : ℓ → ℝ) :
    TauCeti.IsConvexPolyhedron { p : (μ → ℝ) × (ℓ → ℝ) | p.2 = A *ᵥ p.1 + b } := by
  classical
  cases nonempty_fintype ℓ
  let Ax : Matrix (ℓ ⊕ ℓ) μ ℝ := Sum.elim (-A) A
  let Ay : Matrix (ℓ ⊕ ℓ) ℓ ℝ := Sum.elim (1 : Matrix ℓ ℓ ℝ) (-(1 : Matrix ℓ ℓ ℝ))
  let rhs : ℓ ⊕ ℓ → ℝ := Sum.elim b (-b)
  have heq : { p : (μ → ℝ) × (ℓ → ℝ) | p.2 = A *ᵥ p.1 + b } =
      { p : (μ → ℝ) × (ℓ → ℝ) | Ax *ᵥ p.1 + Ay *ᵥ p.2 ≤ rhs } := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Ax, Ay, rhs]; refine ⟨?_, fun h ↦ ?_⟩
    · rintro rfl (i | i)
      · change ((-A) *ᵥ x) i + ((1 : Matrix ℓ ℓ ℝ) *ᵥ (A *ᵥ x + b)) i ≤ b i
        simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.add_apply]; linarith
      · change (A *ᵥ x) i + ((-(1 : Matrix ℓ ℓ ℝ)) *ᵥ (A *ᵥ x + b)) i ≤ (-b) i
        simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.add_apply]; linarith
    · ext i
      have h1 : ((-A) *ᵥ x) i + ((1 : Matrix ℓ ℓ ℝ) *ᵥ y) i ≤ b i := h (Sum.inl i)
      have h2 : (A *ᵥ x) i + ((-(1 : Matrix ℓ ℓ ℝ)) *ᵥ y) i ≤ (-b) i := h (Sum.inr i)
      simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.add_apply] at h1 h2 ⊢
      linarith
  rw [heq]; exact isConvexPolyhedron_jointHalfspace Ax Ay rhs

/-- Every affine function `x ↦ A *ᵥ x + b` is MILP-representable. -/
theorem isMILPRepresentableFun_affine {μ ℓ : Type*} [Fintype μ] [Finite ℓ]
    (A : Matrix ℓ μ ℝ) (b : ℓ → ℝ) : IsMILPRepresentableFun (fun x ↦ A *ᵥ x + b) := by
  rw [isMILPRepresentableFun_def]
  exact IsMILPRepresentableSet.of_isConvexPolyhedron (isConvexPolyhedron_graph_affine A b)

private noncomputable def reluCoordFst {ι : Type*} (i : ι) :
    ((ι → ℝ) × (ι → ℝ)) →ᴬ[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι →
    ℝ))).toContinuousAffineMap

private noncomputable def reluCoordSnd {ι : Type*} (i : ι) :
    ((ι → ℝ) × (ι → ℝ)) →ᴬ[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι →
    ℝ))).toContinuousAffineMap

private noncomputable def reluBranchIneq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι × Fin 3) : ((ι → ℝ) × (ι → ℝ)) →ᴬ[ℝ] ℝ :=
  match q.2 with
  | 0 => if q.1 ∈ s then -reluCoordFst q.1 else reluCoordFst q.1
  | 1 => if q.1 ∈ s then reluCoordSnd q.1 - reluCoordFst q.1 else reluCoordSnd q.1
  | 2 => if q.1 ∈ s then reluCoordFst q.1 - reluCoordSnd q.1 else -reluCoordSnd q.1

private def reluBranchPoly {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    Set ((ι → ℝ) × (ι → ℝ)) := { p | ∀ q : ι × Fin 3, reluBranchIneq s q p ≤ 0 }

private lemma mem_reluBranchPoly_iff {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ reluBranchPoly s ↔
      (∀ i ∈ s, 0 ≤ p.1 i ∧ p.2 i = p.1 i) ∧ (∀ i ∉ s, p.1 i ≤ 0 ∧ p.2 i = 0) := by
  have hf : ∀ i, reluCoordFst i p = p.1 i := fun _ ↦ rfl
  have hs : ∀ i, reluCoordSnd i p = p.2 i := fun _ ↦ rfl
  simp only [reluBranchPoly, Set.mem_ofPred_eq, reluBranchIneq]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · have h0 := h (i, 0); have h1 := h (i, 1); have h2 := h (i, 2)
    simp only [hi, ↓reduceIte, ContinuousAffineMap.neg_apply, ContinuousAffineMap.sub_apply,
      hf, hs] at h0 h1 h2; exact ⟨by linarith, by linarith⟩
  · have h0 := h (i, 0); have h1 := h (i, 1); have h2 := h (i, 2)
    simp only [hi, ↓reduceIte, ContinuousAffineMap.neg_apply, hf, hs] at h0 h1 h2
    exact ⟨h0, by linarith⟩
  · rintro ⟨hact, hinact⟩ ⟨i, k⟩
    fin_cases k <;> by_cases hi : i ∈ s <;> simp only [hi, ↓reduceIte,
      ContinuousAffineMap.neg_apply, ContinuousAffineMap.sub_apply, hf, hs]
    · linarith [(hact i hi).1]
    · exact (hinact i hi).1
    · linarith [(hact i hi).2]
    · exact le_of_eq (hinact i hi).2
    · linarith [(hact i hi).2]
    · linarith [(hinact i hi).2]

/-- Multi-dimensional ReLU activation `x ↦ fun i ↦ max (x i) 0` on `ι → ℝ` is MILP-representable. -/
theorem isMILPRepresentableFun_relu {ι : Type*} [Finite ι] :
    IsMILPRepresentableFun (fun x : ι → ℝ ↦ fun i : ι ↦ max (x i) 0) := by
  classical
  cases nonempty_fintype ι
  rw [isMILPRepresentableFun_def, isMILPRepresentableSet_def]
  refine ⟨(Finset.univ : Finset (Finset ι)).toList.map reluBranchPoly, fun P hP ↦ ?_, ?_⟩
  · rw [List.mem_map] at hP; rcases hP with ⟨s, _, rfl⟩
    exact TauCeti.isConvexPolyhedron_setOf_forall (reluBranchIneq s)
  · ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · let s₀ : Finset ι := Finset.univ.filter fun i ↦ 0 ≤ p.1 i
      refine ⟨reluBranchPoly s₀, ⟨s₀, rfl⟩, mem_reluBranchPoly_iff.mpr ⟨fun i hi ↦ ?_,
        fun i hi ↦ ?_⟩⟩
      · have hxi : 0 ≤ p.1 i := (Finset.mem_filter.mp hi).2
        exact ⟨hxi, by rw [congrFun hy i, max_eq_left hxi]⟩
      · have hxle : p.1 i ≤ 0 :=
          le_of_not_ge fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        exact ⟨hxle, by rw [congrFun hy i, max_eq_right hxle]⟩
    · rintro ⟨_, ⟨s, rfl⟩, hp⟩; obtain ⟨hact, hinact⟩ := mem_reluBranchPoly_iff.mp hp
      ext i; by_cases hi : i ∈ s
      · rw [max_eq_left (hact i hi).1, (hact i hi).2]
      · rw [max_eq_right (hinact i hi).1, (hinact i hi).2]

/-- One-dimensional ReLU activation on `Fin 1 → ℝ` is MILP-representable. -/
theorem isMILPRepresentableFun_relu_one :
    IsMILPRepresentableFun (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ max (x 0) 0) := by
  have h := isMILPRepresentableFun_relu (ι := Fin 1)
  have heq : (fun x : Fin 1 → ℝ ↦ fun i : Fin 1 ↦ max (x i) 0) =
      (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ max (x 0) 0) := by ext x i; fin_cases i; rfl
  rwa [heq] at h

/-- Any piecewise-affine function on a finite covering of polyhedra is MILP-representable. -/
theorem isMILPRepresentableFun_piecewiseAffine {μ ℓ ιp : Type*} [Fintype μ] [Finite ℓ]
    [Finite ιp] (f : (μ → ℝ) → (ℓ → ℝ))
    (R : ιp → Set (μ → ℝ)) (A : ιp → Matrix ℓ μ ℝ) (b : ιp → ℓ → ℝ)
    (hpoly : ∀ k, TauCeti.IsConvexPolyhedron (R k))
    (hcover : ∀ x : μ → ℝ, ∃ k, x ∈ R k)
    (heq : ∀ k, ∀ x ∈ R k, f x = A k *ᵥ x + b k) : IsMILPRepresentableFun f := by
  classical
  cases nonempty_fintype ιp
  let projX : ((μ → ℝ) × (ℓ → ℝ)) →ᴬ[ℝ] (μ → ℝ) :=
    (ContinuousLinearMap.fst ℝ (μ → ℝ) (ℓ → ℝ)).toContinuousAffineMap
  let G : ιp → Set ((μ → ℝ) × (ℓ → ℝ)) := fun k ↦
    (projX ⁻¹' R k) ∩ { p : (μ → ℝ) × (ℓ → ℝ) | p.2 = A k *ᵥ p.1 + b k }
  rw [isMILPRepresentableFun_def, isMILPRepresentableSet_def]
  refine ⟨(Finset.univ : Finset ιp).toList.map G, fun P hP ↦ ?_, ?_⟩
  · rw [List.mem_map] at hP; rcases hP with ⟨k, _, rfl⟩
    exact ((hpoly k).preimage projX).inter (isConvexPolyhedron_graph_affine (A k) (b k))
  · ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and, G]
    refine ⟨?_, ?_⟩
    · intro hp; obtain ⟨k, hxk⟩ := hcover p.1; exact ⟨_, ⟨k, rfl⟩, hxk, hp.trans (heq k p.1 hxk)⟩
    · rintro ⟨_, ⟨k, rfl⟩, hxk, hyk⟩; exact hyk.trans (heq k p.1 hxk).symm

private noncomputable def modelBlockProj {μ ιf : Type*} {ℓ : ιf → Type*} (i : ιf) :
    ((μ → ℝ) × ((Σ j : ιf, ℓ j) → ℝ)) →ᴬ[ℝ] ((μ → ℝ) × (ℓ i → ℝ)) :=
  ((ContinuousLinearMap.fst ℝ (μ → ℝ) ((Σ j : ιf, ℓ j) → ℝ)).prod
    ((ContinuousLinearMap.pi fun j : ℓ i ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Σ j : ιf, ℓ j ↦ ℝ) ⟨i, j⟩).comp
      (ContinuousLinearMap.snd ℝ (μ → ℝ) ((Σ j : ιf, ℓ j) → ℝ)))).toContinuousAffineMap

/-- Concatenating MILP-representable models `f i` yields a MILP-representable function. -/
theorem isMILPRepresentableFun_concatModelOutputs {μ ιf : Type*} {ℓ : ιf → Type*}
    [Finite ιf] (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ))
    (hf : ∀ i : ιf, IsMILPRepresentableFun (f i)) :
    IsMILPRepresentableFun (concatModelOutputs f) := by
  classical
  cases nonempty_fintype ιf
  have hgraph : { p : (μ → ℝ) × ((Σ j : ιf, ℓ j) → ℝ) | p.2 = concatModelOutputs f p.1 } =
      ⋂ i : ιf, (modelBlockProj i ⁻¹' { q : (μ → ℝ) × (ℓ i → ℝ) | q.2 = f i q.1 }) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact eq_concatModelOutputs_iff
  rw [isMILPRepresentableFun_def, hgraph]
  have hind : ∀ s : Finset ιf, IsMILPRepresentableSet
      (⋂ i ∈ s, (modelBlockProj i ⁻¹' { q : (μ → ℝ) × (ℓ i → ℝ) | q.2 = f i q.1 })) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isMILPRepresentableSet_univ
    | insert a s _ ih =>
      have hsplit : (⋂ i ∈ insert a s,
            (modelBlockProj i ⁻¹' { q : (μ → ℝ) × (ℓ i → ℝ) | q.2 = f i q.1 })) =
          (modelBlockProj a ⁻¹' { q : (μ → ℝ) × (ℓ a → ℝ) | q.2 = f a q.1 }) ∩
            (⋂ i ∈ s, (modelBlockProj i ⁻¹' { q : (μ → ℝ) × (ℓ i → ℝ) | q.2 = f i q.1 })) := by
        ext p; simp
      rw [hsplit]
      exact ((isMILPRepresentableFun_def (f a)).mp (hf a) |>.preimage (modelBlockProj a)).inter ih
  simpa using hind Finset.univ

/-- A function `f : (μ → ℝ) → (ℓ → ℝ)` is piecewise affine on polyhedra if there is a finite
covering of `μ → ℝ` by convex polyhedra `R k` on each of which `f` agrees with `A k *ᵥ x + b k`.
-/
def IsPiecewiseAffineOnPolyhedra {μ ℓ : Type*} [Fintype μ]
    (f : (μ → ℝ) → (ℓ → ℝ)) : Prop :=
  ∃ (n : ℕ) (R : Fin n → Set (μ → ℝ)) (A : Fin n → Matrix ℓ μ ℝ) (b : Fin n → ℓ → ℝ),
    (∀ k, TauCeti.IsConvexPolyhedron (R k)) ∧ (∀ x : μ → ℝ, ∃ k, x ∈ R k) ∧
      (∀ k, ∀ x ∈ R k, f x = A k *ᵥ x + b k)

/-- Definitional expansion of `IsPiecewiseAffineOnPolyhedra`. -/
theorem isPiecewiseAffineOnPolyhedra_def {μ ℓ : Type*} [Fintype μ]
    (f : (μ → ℝ) → (ℓ → ℝ)) :
    IsPiecewiseAffineOnPolyhedra f ↔
      ∃ (n : ℕ) (R : Fin n → Set (μ → ℝ)) (A : Fin n → Matrix ℓ μ ℝ) (b : Fin n → ℓ → ℝ),
        (∀ k, TauCeti.IsConvexPolyhedron (R k)) ∧ (∀ x : μ → ℝ, ∃ k, x ∈ R k) ∧
          (∀ k, ∀ x ∈ R k, f x = A k *ᵥ x + b k) := Iff.rfl

/-- Every function that is piecewise affine on finitely many convex polyhedra is
MILP-representable. -/
theorem IsPiecewiseAffineOnPolyhedra.isMILPRepresentableFun {μ ℓ : Type*} [Fintype μ] [Finite ℓ]
    {f : (μ → ℝ) → (ℓ → ℝ)} (hf : IsPiecewiseAffineOnPolyhedra f) :
    IsMILPRepresentableFun f := by
  rcases hf with ⟨n, R, A, b, hpoly, hcover, heq⟩
  exact isMILPRepresentableFun_piecewiseAffine f R A b hpoly hcover heq

/-- Every affine function `x ↦ A *ᵥ x + b` is piecewise affine on polyhedra. -/
theorem isPiecewiseAffineOnPolyhedra_affine {μ ℓ : Type*} [Fintype μ]
    (A : Matrix ℓ μ ℝ) (b : ℓ → ℝ) :
    IsPiecewiseAffineOnPolyhedra (fun x ↦ A *ᵥ x + b) :=
  ⟨1, fun _ ↦ Set.univ, fun _ ↦ A, fun _ ↦ b,
    fun _ ↦ TauCeti.isConvexPolyhedron_univ, fun _ ↦ ⟨0, Set.mem_univ _⟩, fun _ _ _ ↦ rfl⟩

/-- Multi-dimensional ReLU activation `x ↦ fun i ↦ max (x i) 0` is piecewise affine on the
orthant polyhedra indexed by active subsets `s : Finset (Fin (Fintype.card ι))`. -/
theorem isPiecewiseAffineOnPolyhedra_relu {ι : Type*} [Fintype ι] :
    IsPiecewiseAffineOnPolyhedra (fun x : ι → ℝ ↦ fun i : ι ↦ max (x i) 0) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let codeEquiv : Finset (Fin (Fintype.card ι)) ≃
      Fin (Fintype.card (Finset (Fin (Fintype.card ι)))) :=
    Fintype.equivFin (Finset (Fin (Fintype.card ι)))
  let R : Finset (Fin (Fintype.card ι)) → Set (ι → ℝ) := fun s ↦
    { x | (∀ i : ι, e i ∈ s → 0 ≤ x i) ∧ (∀ i : ι, e i ∉ s → x i ≤ 0) }
  let A : Finset (Fin (Fintype.card ι)) → Matrix ι ι ℝ := fun s ↦
    Matrix.diagonal (fun i ↦ if e i ∈ s then (1 : ℝ) else 0)
  let b : Finset (Fin (Fintype.card ι)) → ι → ℝ := fun _ ↦ 0
  let g : Finset (Fin (Fintype.card ι)) → ι → ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun s i ↦
    if e i ∈ s then -(ContinuousLinearMap.proj i).toContinuousAffineMap
    else (ContinuousLinearMap.proj i).toContinuousAffineMap
  have hpoly : ∀ s, TauCeti.IsConvexPolyhedron (R s) := fun s ↦ by
    have heq : R s = { x : ι → ℝ | ∀ i : ι, g s i x ≤ 0 } := by
      ext x
      simp only [R, Set.mem_ofPred_eq, g]
      refine ⟨fun ⟨hact, hinact⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · by_cases hi : e i ∈ s
        · simp only [hi, ↓reduceIte, ContinuousAffineMap.neg_apply]
          exact neg_nonpos.mpr (hact i hi)
        · simp only [hi, ↓reduceIte]; exact hinact i hi
      · have := h i; simp only [hi, ↓reduceIte, ContinuousAffineMap.neg_apply] at this
        exact neg_nonpos.mp this
      · have := h i; simp only [hi, ↓reduceIte] at this; exact this
    rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall (g s)
  refine ⟨Fintype.card (Finset (Fin (Fintype.card ι))),
      fun k ↦ R (codeEquiv.symm k), fun k ↦ A (codeEquiv.symm k), fun k ↦ b (codeEquiv.symm k),
      fun k ↦ hpoly (codeEquiv.symm k), fun x ↦ ?_, fun k x hx ↦ ?_⟩
  · let s₀ : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun j ↦ 0 ≤ x (e.symm j)
    refine ⟨codeEquiv s₀, ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hmem : 0 ≤ x (e.symm (e i)) := (Finset.mem_filter.mp hi).2
      simpa using hmem
    · have hle : x (e.symm (e i)) ≤ 0 :=
        le_of_not_ge fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ (e i), h⟩)
      simpa using hle
  · ext i
    simp only [A, b, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec_diagonal]
    by_cases hi : e i ∈ codeEquiv.symm k
    · simp [hi, max_eq_left (hx.1 i hi)]
    · simp [hi, max_eq_right (hx.2 i hi)]

/-- Composition of piecewise-affine-on-polyhedra functions is piecewise affine on polyhedra. -/
theorem IsPiecewiseAffineOnPolyhedra.comp {μ ν ℓ : Type*} [Fintype μ] [Fintype ν]
    {f : (μ → ℝ) → (ν → ℝ)} {g : (ν → ℝ) → (ℓ → ℝ)}
    (hg : IsPiecewiseAffineOnPolyhedra g) (hf : IsPiecewiseAffineOnPolyhedra f) :
    IsPiecewiseAffineOnPolyhedra (g ∘ f) := by
  classical
  rcases hf with ⟨nf, Rf, Af, bf, hpoly_f, hcov_f, heq_f⟩
  rcases hg with ⟨ng, Rg, Ag, bg, hpoly_g, hcov_g, heq_g⟩
  let idxEquiv : Fin nf × Fin ng ≃ Fin (Fintype.card (Fin nf × Fin ng)) :=
    Fintype.equivFin (Fin nf × Fin ng)
  let R' : Fin nf × Fin ng → Set (μ → ℝ) := fun km ↦
    Rf km.1 ∩ (fun x ↦ Af km.1 *ᵥ x + bf km.1) ⁻¹' Rg km.2
  let A' : Fin nf × Fin ng → Matrix ℓ μ ℝ := fun km ↦ Ag km.2 * Af km.1
  let b' : Fin nf × Fin ng → ℓ → ℝ := fun km ↦ Ag km.2 *ᵥ bf km.1 + bg km.2
  refine ⟨Fintype.card (Fin nf × Fin ng),
      fun p ↦ R' (idxEquiv.symm p), fun p ↦ A' (idxEquiv.symm p), fun p ↦ b' (idxEquiv.symm p),
      fun p ↦ ?_, fun x ↦ ?_, fun p x hx ↦ ?_⟩
  · dsimp only
    rcases idxEquiv.symm p with ⟨k, m⟩
    let T : (μ → ℝ) →ᴬ[ℝ] (ν → ℝ) :=
      { toFun := fun x ↦ Af k *ᵥ x + bf k
        linear := Af k |>.mulVecLin
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, Matrix.mulVecLin_apply, Matrix.mulVec_add]; abel
        cont := (continuous_const.matrix_mulVec continuous_id).add continuous_const }
    exact (hpoly_f k).inter ((hpoly_g m).preimage T)
  · obtain ⟨k, hxk⟩ := hcov_f x
    obtain ⟨m, hym⟩ := hcov_g (Af k *ᵥ x + bf k)
    refine ⟨idxEquiv (k, m), ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact ⟨hxk, hym⟩
  · obtain ⟨hxk, hym⟩ := hx
    simp only [Function.comp_apply, heq_f (idxEquiv.symm p).1 x hxk]
    rw [heq_g (idxEquiv.symm p).2 _ hym]
    simp only [A', b', Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel

/-- Any two-layer ReLU neural network `x ↦ W₂ *ᵥ (fun i ↦ max ((W₁ *ᵥ x + b₁) i) 0) + b₂`
is MILP-representable (for any universe-polymorphic hidden layer index type `ν : Type*`). -/
theorem isMILPRepresentableFun_twoLayerReLU {μ ν ℓ : Type*}
    [Fintype μ] [Fintype ν] [Finite ℓ]
    (W₁ : Matrix ν μ ℝ) (b₁ : ν → ℝ) (W₂ : Matrix ℓ ν ℝ) (b₂ : ℓ → ℝ) :
    IsMILPRepresentableFun
      (fun x : μ → ℝ ↦ W₂ *ᵥ (fun i : ν ↦ max ((W₁ *ᵥ x + b₁) i) 0) + b₂) := by
  have h1 : IsPiecewiseAffineOnPolyhedra (fun x : μ → ℝ ↦ W₁ *ᵥ x + b₁) :=
    isPiecewiseAffineOnPolyhedra_affine W₁ b₁
  have h2 : IsPiecewiseAffineOnPolyhedra (fun y : ν → ℝ ↦ fun i : ν ↦ max (y i) 0) :=
    isPiecewiseAffineOnPolyhedra_relu
  have h3 : IsPiecewiseAffineOnPolyhedra (fun y : ν → ℝ ↦ W₂ *ᵥ y + b₂) :=
    isPiecewiseAffineOnPolyhedra_affine W₂ b₂
  exact ((h3.comp h2).comp h1).isMILPRepresentableFun

end MILPRepresentable

/-! ### 4. Bilinear Program Properties and Structural Decomposition -/

section BilinearFormulations

section

variable {ι τ σ μ ιf κπ κP κr κQ κQR : Type*} {ℓ : ιf → Type*} [Fintype ιf] [∀ i, Fintype (ℓ i)]

/-- For any feasible assignment of `DiscountedRewardProgram`, `a.v = discountedValueVec ...`. -/
theorem IsDiscountedRewardFeasible.valueVec_eq [Fintype ι] [DecidableEq ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    {a : DiscountedRewardAssignment ι μ ιf ℓ} (hfeas : IsDiscountedRewardFeasible prog a)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1) : a.v = discountedValueVec prog.lam a.P a.r := by
  obtain ⟨hv, _, _, _, _, _, _, _, hP, _, _⟩ := isDiscountedRewardFeasible_iff.mp hfeas
  have hb := discounted_bellman_iff hP hlam a.r a.v; exact hb.2.mp (hb.1.mp hv)

/-- For any feasible assignment of `DiscountedRewardProgram`,
`a.π ⬝ᵥ a.v = discountedReward prog.lam a.π a.P a.r`. -/
theorem IsDiscountedRewardFeasible.objective_eq_discountedReward [Fintype ι] [DecidableEq ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    {a : DiscountedRewardAssignment ι μ ιf ℓ} (hfeas : IsDiscountedRewardFeasible prog a)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1) :
    a.π ⬝ᵥ a.v = discountedReward prog.lam a.π a.P a.r := by
  rw [hfeas.valueVec_eq hlam, discountedReward_def]

/-- For any feasible assignment of `DiscountedRewardProgram`, `a.π ⬝ᵥ a.v` equals the series. -/
theorem IsDiscountedRewardFeasible.objective_eq_discountedRewardSeries [Fintype ι] [DecidableEq ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr}
    {a : DiscountedRewardAssignment ι μ ιf ℓ} (hfeas : IsDiscountedRewardFeasible prog a)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1) :
    a.π ⬝ᵥ a.v = discountedRewardSeries prog.lam a.π a.P a.r := by
  obtain ⟨_, _, _, _, _, _, _, _, hP, _, _⟩ := isDiscountedRewardFeasible_iff.mp hfeas
  rw [hfeas.objective_eq_discountedReward hlam, discountedRewardSeries_eq_discountedReward hP hlam]

/-- A window-feasible discounted reward assignment has `discountedReward` in `[Wmin, Wmax]`. -/
theorem IsDiscountedRewardWindowFeasible.discountedReward_mem_Icc [Fintype ι] [DecidableEq ι]
    {prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr} {Wmin Wmax : EReal}
    {a : DiscountedRewardAssignment ι μ ιf ℓ}
    (hwin : IsDiscountedRewardWindowFeasible prog Wmin Wmax a)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1) :
    ((discountedReward prog.lam a.π a.P a.r : ℝ) : EReal) ∈ Set.Icc Wmin Wmax := by
  obtain ⟨hfeas, hwmin, hwmax⟩ := isDiscountedRewardWindowFeasible_iff.mp hwin
  rw [← hfeas.objective_eq_discountedReward hlam]; exact ⟨hwmin, hwmax⟩

/-- For any feasible assignment of `ReachabilityProgram`, `a.v = reachabilityValueVec a.Q a.R`. -/
theorem IsReachabilityFeasible.valueVec_eq [Fintype τ] [DecidableEq τ] [Fintype σ]
    {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} (hfeas : IsReachabilityFeasible prog a) :
    a.v = reachabilityValueVec a.Q a.R := by
  obtain ⟨hv, _, _, _, _, _, _, hQ, _, _, _⟩ := isReachabilityFeasible_iff.mp hfeas
  have hb := reachability_bellman_iff hQ a.R a.v; exact hb.2.mp (hb.1.mp hv)

/-- For any feasible assignment of `ReachabilityProgram`, `a.πT ⬝ᵥ a.v = reachabilityProb ...`. -/
theorem IsReachabilityFeasible.objective_eq_reachabilityProb [Fintype τ] [DecidableEq τ] [Fintype σ]
    {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR}
    {a : ReachabilityAssignment τ σ μ ιf ℓ} (hfeas : IsReachabilityFeasible prog a) :
    a.πT ⬝ᵥ a.v = reachabilityProb a.πT a.Q a.R := by
  rw [hfeas.valueVec_eq, reachabilityProb_def]

/-- A window-feasible reachability assignment has `reachabilityProb` in `[Wmin, Wmax]`. -/
theorem IsReachabilityWindowFeasible.reachabilityProb_mem_Icc [Fintype τ] [DecidableEq τ]
    [Fintype σ] {prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR} {Wmin Wmax : EReal}
    {a : ReachabilityAssignment τ σ μ ιf ℓ}
    (hwin : IsReachabilityWindowFeasible prog Wmin Wmax a) :
    ((reachabilityProb a.πT a.Q a.R : ℝ) : EReal) ∈ Set.Icc Wmin Wmax := by
  obtain ⟨hfeas, hwmin, hwmax⟩ := isReachabilityWindowFeasible_iff.mp hwin
  rw [← hfeas.objective_eq_reachabilityProb]; exact ⟨hwmin, hwmax⟩

/-- For any feasible assignment of `HittingTimeProgram`, `a.v = hittingTimeValueVec a.Q`. -/
theorem IsHittingTimeFeasible.valueVec_eq [Fintype τ] [DecidableEq τ]
    {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ}
    {a : HittingTimeAssignment τ μ ιf ℓ} (hfeas : IsHittingTimeFeasible prog a) :
    a.v = hittingTimeValueVec a.Q := by
  obtain ⟨hv, _, _, _, _, _, hQ, _, _⟩ := isHittingTimeFeasible_iff.mp hfeas
  have hb := hittingTime_bellman_iff hQ a.v; exact hb.2.mp (hb.1.mp hv)

/-- For any feasible assignment of `HittingTimeProgram`, `a.πT ⬝ᵥ a.v = expectedHittingTime ...`. -/
theorem IsHittingTimeFeasible.objective_eq_expectedHittingTime [Fintype τ] [DecidableEq τ]
    {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ}
    {a : HittingTimeAssignment τ μ ιf ℓ} (hfeas : IsHittingTimeFeasible prog a) :
    a.πT ⬝ᵥ a.v = expectedHittingTime a.πT a.Q := by
  rw [hfeas.valueVec_eq, expectedHittingTime_def]

/-- A window-feasible hitting-time assignment has `expectedHittingTime` in `[Wmin, Wmax]`. -/
theorem IsHittingTimeWindowFeasible.expectedHittingTime_mem_Icc [Fintype τ] [DecidableEq τ]
    {prog : HittingTimeProgram τ μ ιf ℓ κπ κQ} {Wmin Wmax : EReal}
    {a : HittingTimeAssignment τ μ ιf ℓ}
    (hwin : IsHittingTimeWindowFeasible prog Wmin Wmax a) :
    ((expectedHittingTime a.πT a.Q : ℝ) : EReal) ∈ Set.Icc Wmin Wmax := by
  obtain ⟨hfeas, hwmin, hwmax⟩ := isHittingTimeWindowFeasible_iff.mp hwin
  rw [← hfeas.objective_eq_expectedHittingTime]; exact ⟨hwmin, hwmax⟩

end

private noncomputable def mulVecCLM {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) : (β → ℝ) →L[ℝ] (α → ℝ) := M.mulVecLin.toContinuousLinearMap

private lemma isMILPRepresentableSet_setOf_clm_le {E κ : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite κ]
    (L : E →L[ℝ] (κ → ℝ)) (b : κ → ℝ) : IsMILPRepresentableSet { z : E | L z ≤ b } := by
  let g : κ → (E →ᴬ[ℝ] ℝ) := fun i ↦
    ((ContinuousLinearMap.proj i).comp L).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (b i)
  have heq : { z : E | L z ≤ b } = { z : E | ∀ i : κ, g i z ≤ 0 } := by ext z; simp [g, Pi.le_def]
  rw [heq]
  exact IsMILPRepresentableSet.of_isConvexPolyhedron (TauCeti.isConvexPolyhedron_setOf_forall g)

private lemma isMILPRepresentableSet_setOf_clm_eq {E κ : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite κ]
    (L : E →L[ℝ] (κ → ℝ)) (b : κ → ℝ) : IsMILPRepresentableSet { z : E | L z = b } := by
  have heq : { z : E | L z = b } = { z : E | L z ≤ b } ∩ { z : E | (-L) z ≤ -b } := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_apply, Pi.le_def, neg_le_neg_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ le_of_eq (congrFun h i), fun i ↦ le_of_eq (congrFun h i).symm⟩,
      fun ⟨h1, h2⟩ ↦ funext fun i ↦ le_antisymm (h1 i) (h2 i)⟩
  rw [heq]; exact (isMILPRepresentableSet_setOf_clm_le L b).inter
    (isMILPRepresentableSet_setOf_clm_le (-L) (-b))

private lemma isMILPRepresentableSet_concatModelOutputs_eq {E μ ιf : Type*} {ℓ : ιf → Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite ιf]
    (px : E →L[ℝ] (μ → ℝ)) (pθ : E →L[ℝ] ((Σ i, ℓ i) → ℝ))
    (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)) (hf : ∀ i : ιf, IsMILPRepresentableFun (f i)) :
    IsMILPRepresentableSet
      { z : E | ∀ i : ιf, (fun j ↦ pθ z ⟨i, j⟩) = f i (px z) } := by
  have heq : { z : E | ∀ i : ιf, (fun j ↦ pθ z ⟨i, j⟩) = f i (px z) } =
      (px.prod pθ).toContinuousAffineMap ⁻¹'
        { q : (μ → ℝ) × ((Σ i, ℓ i) → ℝ) | q.2 = concatModelOutputs f q.1 } := by
    ext z; exact eq_concatModelOutputs_iff.symm
  rw [heq]
  exact ((isMILPRepresentableFun_def (concatModelOutputs f)).mp
    (isMILPRepresentableFun_concatModelOutputs f hf)).preimage _

private lemma isMILPRepresentableSet_affineEq {E α β : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite α] [Fintype β]
    (py : E →L[ℝ] (α → ℝ)) (pθ : E →L[ℝ] (β → ℝ))
    (A : Matrix α β ℝ) (b : α → ℝ) :
    IsMILPRepresentableSet { z : E | py z = A *ᵥ pθ z + b } := by
  cases nonempty_fintype α
  convert isMILPRepresentableSet_setOf_clm_eq (py - (mulVecCLM A).comp pθ) b using 1
  ext z; simp [sub_eq_iff_eq_add', mulVecCLM]

private lemma isMILPRepresentableSet_linIneq {E κ α : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite κ] [Fintype α]
    (px : E →L[ℝ] (α → ℝ)) (C : Matrix κ α ℝ) (d : κ → ℝ) :
    IsMILPRepresentableSet { z : E | C *ᵥ px z ≤ d } := by
  cases nonempty_fintype κ
  convert isMILPRepresentableSet_setOf_clm_le ((mulVecCLM C).comp px) d using 1
  ext z; simp [mulVecCLM]

private lemma isMILPRepresentableSet_modelAffinePiX {E α μ ιf κπ : Type*} {ℓ : ιf → Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype α] [Finite κπ] [Fintype ιf] [∀ i, Fintype (ℓ i)]
    (pπ : E →L[ℝ] (α → ℝ)) (px : E →L[ℝ] (μ → ℝ)) (pθ : E →L[ℝ] ((Σ i, ℓ i) → ℝ))
    (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)) (hf : ∀ i : ιf, IsMILPRepresentableFun (f i))
    (Aπ : Matrix α (Σ i, ℓ i) ℝ) (bπ : α → ℝ)
    (Cπ : Matrix κπ α ℝ) (dπ : κπ → ℝ)
    (X : Set (μ → ℝ)) (hX : IsMILPRepresentableSet X) :
    IsMILPRepresentableSet
      { z : E | (∀ i : ιf, (fun j ↦ pθ z ⟨i, j⟩) = f i (px z)) ∧
        pπ z = Aπ *ᵥ pθ z + bπ ∧ Cπ *ᵥ pπ z ≤ dπ ∧ px z ∈ X } := by
  have h1 : IsMILPRepresentableSet { z : E | ∀ i : ιf, (fun j ↦ pθ z ⟨i, j⟩) = f i (px z) } :=
    isMILPRepresentableSet_concatModelOutputs_eq px pθ f hf
  have h2 : IsMILPRepresentableSet { z : E | pπ z = Aπ *ᵥ pθ z + bπ } :=
    isMILPRepresentableSet_affineEq pπ pθ Aπ bπ
  have h3 : IsMILPRepresentableSet { z : E | Cπ *ᵥ pπ z ≤ dπ } :=
    isMILPRepresentableSet_linIneq pπ Cπ dπ
  have h4 : IsMILPRepresentableSet { z : E | px z ∈ X } :=
    hX.preimage px.toContinuousAffineMap
  convert h1.inter (h2.inter (h3.inter h4)) using 1
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]

private lemma isMILPRepresentableSet_rectRowSubstochastic {E τ σ : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite τ] [Fintype σ]
    (pvec : E →L[ℝ] (τ × σ → ℝ)) (getM : E → Matrix τ σ ℝ)
    (hget : ∀ z : E, pvec z = vecMatrix (getM z)) (α : ℝ) :
    IsMILPRepresentableSet
      { z : E | (∀ i j, 0 ≤ getM z i j) ∧ ∀ i, ∑ j, getM z i j ≤ α } := by
  classical
  let L : E →L[ℝ] (τ → ℝ) :=
    ContinuousLinearMap.pi fun i : τ ↦ ∑ j : σ, (ContinuousLinearMap.proj (i, j)).comp pvec
  have heq : { z : E | (∀ i j, 0 ≤ getM z i j) ∧ ∀ i, ∑ j, getM z i j ≤ α } =
      { z : E | (-pvec) z ≤ 0 } ∩ { z : E | L z ≤ fun _ ↦ α } := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_apply, Pi.le_def,
      Pi.zero_apply, neg_nonpos, Prod.forall, ContinuousLinearMap.pi_apply,
      sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hget, vecMatrix_apply, L]
  rw [heq]
  exact (isMILPRepresentableSet_setOf_clm_le (-pvec) 0).inter
    (isMILPRepresentableSet_setOf_clm_le L (fun _ ↦ α))

private lemma isMILPRepresentableSet_substochasticVec {E τ : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Fintype τ]
    (pπ : E →L[ℝ] (τ → ℝ)) (getπ : E → τ → ℝ) (hget : ∀ z : E, pπ z = getπ z) :
    IsMILPRepresentableSet { z : E | IsSubstochasticVec (getπ z) } := by
  classical
  let L : E →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi fun _ : Unit ↦ ∑ i : τ, (ContinuousLinearMap.proj i).comp pπ
  have heq : { z : E | IsSubstochasticVec (getπ z) } =
      { z : E | (-pπ) z ≤ 0 } ∩ { z : E | L z ≤ 1 } := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isSubstochasticVec_iff,
      neg_apply, Pi.le_def, Pi.zero_apply, neg_nonpos,
      ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.one_apply,
      forall_const, hget, L]
  rw [heq]
  exact (isMILPRepresentableSet_setOf_clm_le (-pπ) 0).inter
    (isMILPRepresentableSet_setOf_clm_le L 1)

/-- Structural MILP decomposition of `DiscountedRewardProgram`: the linear-plus-MILP constraint
locus (all constraints of `IsDiscountedRewardFeasible` except `v = λ P v + r`) is
MILP-representable. -/
theorem isMILPRepresentableSet_discountedRewardLinearPart
    {ι μ ιf κπ κP κr : Type*} {ℓ : ιf → Type*} [Fintype ιf] [∀ i, Fintype (ℓ i)]
    [Fintype ι] [DecidableEq ι] [Finite κπ] [Finite κP] [Finite κr]
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hX : IsMILPRepresentableSet prog.X)
    (hf : ∀ i : ιf, IsMILPRepresentableFun (prog.f i)) :
    IsMILPRepresentableSet
      { z : (ι → ℝ) × Matrix ι ι ℝ × (ι → ℝ) × (ι → ℝ) × (μ → ℝ) × ((Σ i, ℓ i) → ℝ) |
        (∀ i : ιf, (fun j ↦ z.2.2.2.2.2 ⟨i, j⟩) = prog.f i z.2.2.2.2.1) ∧
          z.1 = prog.Aπ *ᵥ z.2.2.2.2.2 + prog.bπ ∧
          vecMatrix z.2.1 = prog.AP *ᵥ z.2.2.2.2.2 + prog.bP ∧
          z.2.2.1 = prog.Ar *ᵥ z.2.2.2.2.2 + prog.br ∧
          prog.Cπ *ᵥ z.1 ≤ prog.dπ ∧
          prog.CP *ᵥ vecMatrix z.2.1 ≤ prog.dP ∧
          prog.Cr *ᵥ z.2.2.1 ≤ prog.dr ∧
          z.2.1 ∈ Matrix.rowStochastic ℝ ι ∧
          z.1 ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) ∧
          z.2.2.2.2.1 ∈ prog.X } := by
  classical
  cases nonempty_fintype κπ; cases nonempty_fintype κP; cases nonempty_fintype κr
  let E := (ι → ℝ) × Matrix ι ι ℝ × (ι → ℝ) × (ι → ℝ) × (μ → ℝ) × ((Σ i, ℓ i) → ℝ)
  let pπ : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let pP : E →L[ℝ] Matrix ι ι ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pr : E →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let px : E →L[ℝ] (μ → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let pθ : E →L[ℝ] ((Σ i, ℓ i) → ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let pvecP : E →L[ℝ] (ι × ι → ℝ) :=
    (vecMatrixLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp pP
  have hpπ : ∀ z : E, pπ z = z.1 := fun _ ↦ rfl
  have hpx : ∀ z : E, px z = z.2.2.2.2.1 := fun _ ↦ rfl
  have hpθ : ∀ z : E, pθ z = z.2.2.2.2.2 := fun _ ↦ rfl
  have hpvec : ∀ z : E, pvecP z = vecMatrix z.2.1 := fun z ↦ vecMatrixLinearEquiv_apply z.2.1
  have hBase := isMILPRepresentableSet_modelAffinePiX pπ px pθ prog.f hf prog.Aπ prog.bπ
    prog.Cπ prog.dπ prog.X hX
  have hP_eq : IsMILPRepresentableSet { z : E | vecMatrix z.2.1 =
    prog.AP *ᵥ z.2.2.2.2.2 + prog.bP } := by
    convert isMILPRepresentableSet_affineEq pvecP pθ prog.AP prog.bP using 2
    simp [hpvec, hpθ]
  have hr_eq : IsMILPRepresentableSet { z : E | z.2.2.1 = prog.Ar *ᵥ z.2.2.2.2.2 + prog.br } :=
    isMILPRepresentableSet_affineEq pr pθ prog.Ar prog.br
  have hP_le : IsMILPRepresentableSet { z : E | prog.CP *ᵥ vecMatrix z.2.1 ≤ prog.dP } := by
    convert isMILPRepresentableSet_linIneq pvecP prog.CP prog.dP using 2
    simp [hpvec]
  have hr_le : IsMILPRepresentableSet { z : E | prog.Cr *ᵥ z.2.2.1 ≤ prog.dr } :=
    isMILPRepresentableSet_linIneq pr prog.Cr prog.dr
  have hStoch : IsMILPRepresentableSet { z : E | z.2.1 ∈ Matrix.rowStochastic ℝ ι } := by
    have heq : { z : E | z.2.1 ∈ Matrix.rowStochastic ℝ ι } = { z : E | (-pvecP) z ≤ 0 } ∩
        { z : E | (ContinuousLinearMap.pi fun i : ι ↦
          ∑ j : ι, (ContinuousLinearMap.proj (i, j)).comp pvecP) z = 1 } := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_apply, Pi.le_def,
        Pi.zero_apply, neg_nonpos, Prod.forall, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, funext_iff, Pi.one_apply,
        hpvec, vecMatrix_apply]
      refine ⟨fun h ↦ ⟨fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic h,
        fun i ↦ Matrix.sum_row_of_mem_rowStochastic h i⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      ext i; simpa [Matrix.mulVec, dotProduct] using h2 i
    rw [heq]; exact (isMILPRepresentableSet_setOf_clm_le (-pvecP) 0).inter
      (isMILPRepresentableSet_setOf_clm_eq _ 1)
  have hSimp : IsMILPRepresentableSet
      { z : E | z.1 ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) } := by
    have heq : { z : E | z.1 ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) } =
        { z : E | (-pπ) z ≤ 0 } ∩
        { z : E | (ContinuousLinearMap.pi fun _ : Unit ↦
          ∑ i : ι, (ContinuousLinearMap.proj i).comp pπ) z = 1 } := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
        Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, neg_apply, Pi.le_def,
        Pi.zero_apply, neg_nonpos, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, funext_iff, Pi.one_apply,
        forall_const, hpπ]
    rw [heq]; exact (isMILPRepresentableSet_setOf_clm_le (-pπ) 0).inter
      (isMILPRepresentableSet_setOf_clm_eq _ 1)
  convert hBase.inter
    (hP_eq.inter (hr_eq.inter (hP_le.inter (hr_le.inter (hStoch.inter hSimp))))) using 1
  ext z; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hpπ, hpx, hpθ]; tauto

/-- Every MILP-representable subset of a topological vector space is closed. -/
theorem IsMILPRepresentableSet.isClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} (hS : IsMILPRepresentableSet S) : IsClosed S := by
  rcases (isMILPRepresentableSet_def S).mp hS with ⟨L, hL, rfl⟩
  clear hS
  induction L with
  | nil => simp
  | cons P L ih =>
    have hsplit : (⋃ Q ∈ P :: L, Q) = P ∪ ⋃ Q ∈ L, Q := by ext x; simp
    rw [hsplit]
    exact (hL P List.mem_cons_self).isClosed.union
      (ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ))

/-- MILP-representability of the subproblem feasible set `{(x, θᵢ) | x ∈ X ∧ θᵢ = fᵢ(x)}` used
to compute componentwise bounds on `θ` (`main.tex:266-267`). -/
theorem isMILPRepresentableSet_thetaSubproblem {μ ιf : Type*} {ℓ : ιf → Type*}
    (X : Set (μ → ℝ)) (f : ∀ i : ιf, (μ → ℝ) → (ℓ i → ℝ)) (i : ιf)
    (hX : IsMILPRepresentableSet X) (hf : IsMILPRepresentableFun (f i)) :
    IsMILPRepresentableSet { p : (μ → ℝ) × (ℓ i → ℝ) | p.1 ∈ X ∧ p.2 = f i p.1 } := by
  have heq : { p : (μ → ℝ) × (ℓ i → ℝ) | p.1 ∈ X ∧ p.2 = f i p.1 } =
      ((ContinuousLinearMap.fst ℝ (μ → ℝ) (ℓ i → ℝ)).toContinuousAffineMap ⁻¹' X) ∩
        { p : (μ → ℝ) × (ℓ i → ℝ) | p.2 = f i p.1 } := by
    ext p; simp
  rw [heq]
  exact (hX.preimage _).inter ((isMILPRepresentableFun_def (f i)).mp hf)

/-- Structural MILP decomposition of `ReachabilityProgram` under uniform row-sum bound
`∑ j, Q i j ≤ α` (e.g., `α = 1 - ε` as in `main.tex:711`, or `α = 1` for the closed
row-substochastic relaxation of Appendix A.2): all constraints except the bilinear Bellman
equation `v = Q *ᵥ v + R *ᵥ 1` form a MILP-representable set. -/
theorem isMILPRepresentableSet_reachabilityLinearPart_uniform
    {τ σ μ ιf κπ κQR : Type*} {ℓ : ιf → Type*} [Fintype ιf] [∀ i, Fintype (ℓ i)]
    [Fintype τ] [Fintype σ] [Finite κπ] [Finite κQR]
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (hX : IsMILPRepresentableSet prog.X)
    (hf : ∀ i : ιf, IsMILPRepresentableFun (prog.f i))
    (α : ℝ) :
    IsMILPRepresentableSet
      { z : (τ → ℝ) × Matrix τ τ ℝ × Matrix τ σ ℝ × (τ → ℝ) × (μ → ℝ) ×
          ((Σ i, ℓ i) → ℝ) |
        (∀ i : ιf, (fun j ↦ z.2.2.2.2.2 ⟨i, j⟩) = prog.f i z.2.2.2.2.1) ∧
          z.1 = prog.Aπ *ᵥ z.2.2.2.2.2 + prog.bπ ∧
          vecMatrix z.2.1 = prog.AQ *ᵥ z.2.2.2.2.2 + prog.bQ ∧
          vecMatrix z.2.2.1 = prog.AR *ᵥ z.2.2.2.2.2 + prog.bR ∧
          prog.Cπ *ᵥ z.1 ≤ prog.dπ ∧
          prog.CQR *ᵥ Sum.elim (vecMatrix z.2.1) (vecMatrix z.2.2.1) ≤ prog.dQR ∧
          ((∀ i j, 0 ≤ z.2.1 i j) ∧ ∀ i, ∑ j, z.2.1 i j ≤ α) ∧
          IsRectRowSubstochastic z.2.2.1 ∧
          IsSubstochasticVec z.1 ∧
          z.2.2.2.2.1 ∈ prog.X } := by
  classical
  cases nonempty_fintype κπ; cases nonempty_fintype κQR
  let E := (τ → ℝ) × Matrix τ τ ℝ × Matrix τ σ ℝ × (τ → ℝ) × (μ → ℝ) × ((Σ i, ℓ i) → ℝ)
  let pπ : E →L[ℝ] (τ → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let pQ : E →L[ℝ] Matrix τ τ ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pR : E →L[ℝ] Matrix τ σ ℝ := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let px : E →L[ℝ] (μ → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let pθ : E →L[ℝ] ((Σ i, ℓ i) → ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let pvecQ : E →L[ℝ] (τ × τ → ℝ) :=
    (vecMatrixLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp pQ
  let pvecR : E →L[ℝ] (τ × σ → ℝ) :=
    (vecMatrixLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp pR
  let pvecQR : E →L[ℝ] (((τ × τ) ⊕ (τ × σ)) → ℝ) :=
    ContinuousLinearMap.pi fun q ↦ match q with
      | Sum.inl p => (ContinuousLinearMap.proj p).comp pvecQ
      | Sum.inr p => (ContinuousLinearMap.proj p).comp pvecR
  have hpπ : ∀ z : E, pπ z = z.1 := fun _ ↦ rfl
  have hpx : ∀ z : E, px z = z.2.2.2.2.1 := fun _ ↦ rfl
  have hpθ : ∀ z : E, pθ z = z.2.2.2.2.2 := fun _ ↦ rfl
  have hpvecQ : ∀ z : E, pvecQ z = vecMatrix z.2.1 := fun z ↦ vecMatrixLinearEquiv_apply z.2.1
  have hpvecR : ∀ z : E, pvecR z = vecMatrix z.2.2.1 := fun z ↦ vecMatrixLinearEquiv_apply z.2.2.1
  have hpvecQR : ∀ z : E, pvecQR z = Sum.elim (vecMatrix z.2.1) (vecMatrix z.2.2.1) := by
    intro z; ext q; rcases q with p | p <;> simp [pvecQR, hpvecQ, hpvecR]
  have hBase := isMILPRepresentableSet_modelAffinePiX pπ px pθ prog.f hf prog.Aπ prog.bπ
    prog.Cπ prog.dπ prog.X hX
  have hQ_eq : IsMILPRepresentableSet { z : E | vecMatrix z.2.1 =
    prog.AQ *ᵥ z.2.2.2.2.2 + prog.bQ } := by
    convert isMILPRepresentableSet_affineEq pvecQ pθ prog.AQ prog.bQ using 2
    simp [hpvecQ, hpθ]
  have hR_eq : IsMILPRepresentableSet { z : E | vecMatrix z.2.2.1 =
    prog.AR *ᵥ z.2.2.2.2.2 + prog.bR } := by
    convert isMILPRepresentableSet_affineEq pvecR pθ prog.AR prog.bR using 2
    simp [hpvecR, hpθ]
  have hQR_le : IsMILPRepresentableSet
      { z : E | prog.CQR *ᵥ Sum.elim (vecMatrix z.2.1) (vecMatrix z.2.2.1) ≤ prog.dQR } := by
    convert isMILPRepresentableSet_linIneq pvecQR prog.CQR prog.dQR using 2
    simp [hpvecQR]
  have hQsub : IsMILPRepresentableSet
      { z : E | (∀ i j, 0 ≤ z.2.1 i j) ∧ ∀ i, ∑ j, z.2.1 i j ≤ α } :=
    isMILPRepresentableSet_rectRowSubstochastic pvecQ (fun z ↦ z.2.1) hpvecQ α
  have hRsub : IsMILPRepresentableSet { z : E | IsRectRowSubstochastic z.2.2.1 } := by
    convert isMILPRepresentableSet_rectRowSubstochastic pvecR (fun z ↦ z.2.2.1) hpvecR 1 using 1
    ext z; simp only [Set.mem_ofPred_eq, isRectRowSubstochastic_iff]
  have hPi : IsMILPRepresentableSet { z : E | IsSubstochasticVec z.1 } :=
    isMILPRepresentableSet_substochasticVec pπ (fun z ↦ z.1) hpπ
  convert hBase.inter
    (hQ_eq.inter (hR_eq.inter (hQR_le.inter (hQsub.inter (hRsub.inter hPi))))) using 1
  ext z; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hpπ, hpx, hpθ]; tauto

/-- Structural MILP decomposition of `ReachabilityProgram` (Appendix A.2, `main.tex:525-542`,
with the closed row-substochastic constraint `Q.IsRowSubstochastic` replacing the non-closed
strict inequality `∑ j, Q i j < 1`): all constraints except `v = Q *ᵥ v + R *ᵥ 1` form a
MILP-representable set. -/
theorem isMILPRepresentableSet_reachabilityLinearPart
    {τ σ μ ιf κπ κQR : Type*} {ℓ : ιf → Type*} [Fintype ιf] [∀ i, Fintype (ℓ i)]
    [Fintype τ] [Fintype σ] [Finite κπ] [Finite κQR]
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (hX : IsMILPRepresentableSet prog.X)
    (hf : ∀ i : ιf, IsMILPRepresentableFun (prog.f i)) :
    IsMILPRepresentableSet
      { z : (τ → ℝ) × Matrix τ τ ℝ × Matrix τ σ ℝ × (τ → ℝ) × (μ → ℝ) ×
          ((Σ i, ℓ i) → ℝ) |
        (∀ i : ιf, (fun j ↦ z.2.2.2.2.2 ⟨i, j⟩) = prog.f i z.2.2.2.2.1) ∧
          z.1 = prog.Aπ *ᵥ z.2.2.2.2.2 + prog.bπ ∧
          vecMatrix z.2.1 = prog.AQ *ᵥ z.2.2.2.2.2 + prog.bQ ∧
          vecMatrix z.2.2.1 = prog.AR *ᵥ z.2.2.2.2.2 + prog.bR ∧
          prog.Cπ *ᵥ z.1 ≤ prog.dπ ∧
          prog.CQR *ᵥ Sum.elim (vecMatrix z.2.1) (vecMatrix z.2.2.1) ≤ prog.dQR ∧
          z.2.1.IsRowSubstochastic ∧
          IsRectRowSubstochastic z.2.2.1 ∧
          IsSubstochasticVec z.1 ∧
          z.2.2.2.2.1 ∈ prog.X } :=
  isMILPRepresentableSet_reachabilityLinearPart_uniform prog hX hf 1

/-- Structural MILP decomposition of `HittingTimeProgram` under uniform row-sum bound
`∑ j, Q i j ≤ α` (e.g., `α = 1 - ε` as in `main.tex:711`, or `α = 1` for the closed
row-substochastic relaxation of Appendix A.3): all constraints except the bilinear Bellman
equation `v = Q *ᵥ v + 1` form a MILP-representable set. -/
theorem isMILPRepresentableSet_hittingTimeLinearPart_uniform
    {τ μ ιf κπ κQ : Type*} {ℓ : ιf → Type*} [Fintype ιf] [∀ i, Fintype (ℓ i)]
    [Fintype τ] [Finite κπ] [Finite κQ]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (hX : IsMILPRepresentableSet prog.X)
    (hf : ∀ i : ιf, IsMILPRepresentableFun (prog.f i))
    (α : ℝ) :
    IsMILPRepresentableSet
      { z : (τ → ℝ) × Matrix τ τ ℝ × (τ → ℝ) × (μ → ℝ) × ((Σ i, ℓ i) → ℝ) |
        (∀ i : ιf, (fun j ↦ z.2.2.2.2 ⟨i, j⟩) = prog.f i z.2.2.2.1) ∧
          z.1 = prog.Aπ *ᵥ z.2.2.2.2 + prog.bπ ∧
          vecMatrix z.2.1 = prog.AQ *ᵥ z.2.2.2.2 + prog.bQ ∧
          prog.Cπ *ᵥ z.1 ≤ prog.dπ ∧
          prog.CQ *ᵥ vecMatrix z.2.1 ≤ prog.dQ ∧
          ((∀ i j, 0 ≤ z.2.1 i j) ∧ ∀ i, ∑ j, z.2.1 i j ≤ α) ∧
          IsSubstochasticVec z.1 ∧
          z.2.2.2.1 ∈ prog.X } := by
  classical
  cases nonempty_fintype κπ; cases nonempty_fintype κQ
  let E := (τ → ℝ) × Matrix τ τ ℝ × (τ → ℝ) × (μ → ℝ) × ((Σ i, ℓ i) → ℝ)
  let pπ : E →L[ℝ] (τ → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let pQ : E →L[ℝ] Matrix τ τ ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let px : E →L[ℝ] (μ → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let pθ : E →L[ℝ] ((Σ i, ℓ i) → ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let pvecQ : E →L[ℝ] (τ × τ → ℝ) :=
    (vecMatrixLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp pQ
  have hpπ : ∀ z : E, pπ z = z.1 := fun _ ↦ rfl
  have hpx : ∀ z : E, px z = z.2.2.2.1 := fun _ ↦ rfl
  have hpθ : ∀ z : E, pθ z = z.2.2.2.2 := fun _ ↦ rfl
  have hpvecQ : ∀ z : E, pvecQ z = vecMatrix z.2.1 := fun z ↦ vecMatrixLinearEquiv_apply z.2.1
  have hBase := isMILPRepresentableSet_modelAffinePiX pπ px pθ prog.f hf prog.Aπ prog.bπ
    prog.Cπ prog.dπ prog.X hX
  have hQ_eq : IsMILPRepresentableSet { z : E | vecMatrix z.2.1 =
    prog.AQ *ᵥ z.2.2.2.2 + prog.bQ } := by
    convert isMILPRepresentableSet_affineEq pvecQ pθ prog.AQ prog.bQ using 2
    simp [hpvecQ, hpθ]
  have hQ_le : IsMILPRepresentableSet { z : E | prog.CQ *ᵥ vecMatrix z.2.1 ≤ prog.dQ } := by
    convert isMILPRepresentableSet_linIneq pvecQ prog.CQ prog.dQ using 2
    simp [hpvecQ]
  have hQsub : IsMILPRepresentableSet
      { z : E | (∀ i j, 0 ≤ z.2.1 i j) ∧ ∀ i, ∑ j, z.2.1 i j ≤ α } :=
    isMILPRepresentableSet_rectRowSubstochastic pvecQ (fun z ↦ z.2.1) hpvecQ α
  have hPi : IsMILPRepresentableSet { z : E | IsSubstochasticVec z.1 } :=
    isMILPRepresentableSet_substochasticVec pπ (fun z ↦ z.1) hpπ
  convert hBase.inter (hQ_eq.inter (hQ_le.inter (hQsub.inter hPi))) using 1
  ext z; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hpπ, hpx, hpθ]; tauto

/-- Structural MILP decomposition of `HittingTimeProgram` (Appendix A.3, `main.tex:572-586`,
with the closed row-substochastic constraint `Q.IsRowSubstochastic` replacing the non-closed
strict inequality `∑ j, Q i j < 1`): all constraints except `v = Q *ᵥ v + 1` form a
MILP-representable set. -/
theorem isMILPRepresentableSet_hittingTimeLinearPart
    {τ μ ιf κπ κQ : Type*} {ℓ : ιf → Type*} [Fintype ιf] [∀ i, Fintype (ℓ i)]
    [Fintype τ] [Finite κπ] [Finite κQ]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (hX : IsMILPRepresentableSet prog.X)
    (hf : ∀ i : ιf, IsMILPRepresentableFun (prog.f i)) :
    IsMILPRepresentableSet
      { z : (τ → ℝ) × Matrix τ τ ℝ × (τ → ℝ) × (μ → ℝ) × ((Σ i, ℓ i) → ℝ) |
        (∀ i : ιf, (fun j ↦ z.2.2.2.2 ⟨i, j⟩) = prog.f i z.2.2.2.1) ∧
          z.1 = prog.Aπ *ᵥ z.2.2.2.2 + prog.bπ ∧
          vecMatrix z.2.1 = prog.AQ *ᵥ z.2.2.2.2 + prog.bQ ∧
          prog.Cπ *ᵥ z.1 ≤ prog.dπ ∧
          prog.CQ *ᵥ vecMatrix z.2.1 ≤ prog.dQ ∧
          z.2.1.IsRowSubstochastic ∧
          IsSubstochasticVec z.1 ∧
          z.2.2.2.1 ∈ prog.X } :=
  isMILPRepresentableSet_hittingTimeLinearPart_uniform prog hX hf 1

/-- The strict row-substochastic matrix locus `{Q | IsUniformStrictlyRowSubstochastic Q}` is
not MILP-representable (even on `Fin 1`), because every MILP-representable set is closed. -/
theorem not_isMILPRepresentableSet_strictRowSubstochastic :
    ¬ IsMILPRepresentableSet
      { Q : Matrix (Fin 1) (Fin 1) ℝ | IsUniformStrictlyRowSubstochastic Q } := by
  intro h
  have hclosed : IsClosed
      { Q : Matrix (Fin 1) (Fin 1) ℝ | IsUniformStrictlyRowSubstochastic Q } := h.isClosed
  let Qseq : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun n _ _ ↦ 1 - 1 / ((n : ℝ) + 2)
  let Qlim : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  have hmem : ∀ n : ℕ, Qseq n ∈
      { Q : Matrix (Fin 1) (Fin 1) ℝ | IsUniformStrictlyRowSubstochastic Q } := by
    intro n
    rw [Set.mem_ofPred_eq, isUniformStrictlyRowSubstochastic_iff]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
    refine ⟨fun _ _ ↦ sub_nonneg.mpr hle1, fun _ ↦ ?_⟩
    simp only [Qseq, Fin.sum_univ_one]
    linarith [one_div_pos.mpr hpos]
  have htend : Filter.Tendsto Qseq Filter.atTop (𝓝 Qlim) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2))
        Filter.atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    have htendPi : Filter.Tendsto
        (fun n : ℕ ↦ fun (_ _ : Fin 1) ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2))
        Filter.atTop (𝓝 fun (_ _ : Fin 1) ↦ (1 : ℝ)) := by
      rw [tendsto_pi_nhds]; intro _
      rw [tendsto_pi_nhds]; intro _
      simpa using hlim
    have hcont : Continuous (Matrix.of : (Fin 1 → Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) :=
      continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    exact hcont.continuousAt.tendsto.comp htendPi
  have hlim_mem := hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  rw [Set.mem_ofPred_eq, isUniformStrictlyRowSubstochastic_iff] at hlim_mem
  have hlt := hlim_mem.2 0
  simp [Qlim] at hlt

end BilinearFormulations

end Papers.arxiv_2501_15767
