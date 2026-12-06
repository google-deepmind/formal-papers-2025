module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability

/-!
# Pairwise Vector Fused LASSO Foundations

Canonical Euclidean block-vector carriers, pairwise vector fused LASSO (PVF-LASSO) and general
PVF-LASSO (GPVF-LASSO) objectives, contiguous category partitions, collapsing and within-group
contrast linear operators, subdifferential calculus, and subspace-geometry foundations for category
collapsing in regression with mixed predictors.

## Main declarations

- **Carriers and pairwise penalty**: `BlockVec`, `RespVec`, `orderedPairs`, `pairNorm`,
  `pairPenalty`, `convexOn_pairNorm`, `convexOn_pairPenalty`, `lipschitzWith_pairPenalty`.
- **Design, Gram operator, and objectives**: `blockEmbed`, `blockDesignOp`, `gramOp`,
  `pvfSmoothLoss`, `hasGradientAt_pvfSmoothLoss`, `pvfLinearObj`, `unweightedPvfObj`,
  `weightedPvfObj`, `gpvfObj`.
- **Contiguous partitions and operators**: `IsContiguousPartition`, `groupStart`, `groupMembers`,
  `groupIdx`, `activePairs`, `inactivePairs`, `collapseOp`, `blockContrastOp`, `contrastOp`.
- **Optimality, subdifferentials, and subspace geometry**: `proposition_kkt_on`, `proposition_kkt`,
  `activeSubdiffSet`, `sameGroupSubdiffSum`, `betweenSubgrad₀`, `betweenSubgrad`,
  `lemma_subdifferential_vecfuse`, `mem_subdifferential_pvfLinearObj_iff`,
  `isMinOn_pvfLinearObj_iff`, `mem_subdifferential_gpvfObj_iff`, `isMinOn_gpvfObj_iff`,
  `lemma_A_hat_gamma`, `lemma_remove_sets_vecfuse`, `lemma_orthogonal_vecfuse`,
  `range_contrastOp_eq_orthogonal`, `lemma_remove_vector_vecfuse`, `lemma_balls`,
  `closedBall_inter_orth_subset_sameGroupSubdiffSum`.

## Source correspondence

Formalizes Sections 2, 3.1, and 4 of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- Eqs. `(1)`, `(2)`, `(3)`, `(4)`, `(5)`, `(6)` (Section 2);
- Lemma 2.1, Proposition 2.1, Lemmas 2.2–2.6 (Section 2).
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_06542

/-! ### Private helpers -/

section PrivateHelpers
private lemma piLp_sum_apply {ι κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
    (s : Finset ι) (f : ι → PiLp 2 E) (k : κ) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t hat ih => simp [Finset.sum_insert hat, ih]
private lemma continuous_sum {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma sum_Ico_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {k n : ℕ} (hkn : k ≤ n) :
    ∑ a ∈ Finset.Ico k n, (f a - f (a + 1)) = f k - f n := by
  induction hkn with | refl => simp | @step m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; abel
private lemma mem_finset_sum_set_iff {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (A : ι → Set E) (z : E) :
    z ∈ ∑ i ∈ s, A i ↔ ∃ f : ι → E, (∀ i ∈ s, f i ∈ A i) ∧ ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simp [eq_comm]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Set.mem_add]; constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; obtain ⟨f, hf, rfl⟩ := (ih y).1 hy
      refine ⟨fun i ↦ if i = a then x else f i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hx
        · simp [show i ≠ a from fun h ↦ hat (h ▸ hit), hf i hit]
      · rw [Finset.sum_insert hat, ite_eq_left rfl]; congr 1
        exact Finset.sum_congr rfl fun i hit ↦ by simp [show i ≠ a from fun h ↦ hat (h ▸ hit)]
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f a, hf a (Finset.mem_insert_self a t), ∑ i ∈ t, f i,
        (ih _).2 ⟨f, fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), rfl⟩,
        (Finset.sum_insert hat).symm⟩
private lemma hasGradientAt_of_convex_unique_subgrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x g : E}
    (hd : HasGradientAt f g x) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x = {g} := by
  ext v; simp only [Set.mem_singleton_iff]; constructor
  · intro hv
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential (f := fun z ↦ (f z : EReal))
      hv (Eventually.of_forall fun z ↦ EReal.coe_ne_top (f z)) (by simpa using hd.differentiableAt)
    have hge : gradient f x = g := hd.gradient; simpa [← hge] using hgrad.symm
  · rintro rfl
    have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa only [Set.mem_univ, ite_true] using
        (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := f)).1 hf
    simpa [hd.gradient] using TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun z ↦ EReal.coe_ne_bot (f z)) (EReal.coe_ne_top (f x)) (by simpa using hd.differentiableAt)
private lemma subdifferential_add_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₁ f₂ : E → ℝ} (hf₁ : ConvexOn ℝ Set.univ f₁)
    (hf₂ : ConvexOn ℝ Set.univ f₂) {x g₁ : E} (hd₁ : HasGradientAt f₁ g₁ x)
    (hc₂ : ContinuousAt f₂ x) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) x =
      {g₁} + TauCeti.subdifferential (innerₗ E) (fun z ↦ (f₂ z : EReal)) x := by
  rw [show (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) = fun z ↦
    ((∑ b ∈ (Finset.univ : Finset Bool), (1 : ℝ) * (if b then f₁ z else f₂ z) : ℝ) : EReal) from by
    funext z; simp]
  have hsub := Optimization.subdifferential_innerₗ_finset_sum_mul
    (Finset.univ : Finset Bool) (p := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (f := fun b z ↦ if b then f₁ z else f₂ z) (fun b _ ↦ by cases b <;> simpa using ‹_›)
    (fun b _ ↦ by cases b; exacts [hc₂, hd₁.differentiableAt.continuousAt])
  have h1 := hasGradientAt_of_convex_unique_subgrad hf₁ hd₁
  rw [hsub]; ext u
  simp only [Set.mem_ofPred_eq, Set.mem_add, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    have ht : ξ true = g₁ := by simpa [h1] using hξ true (Finset.mem_univ true)
    exact ⟨ξ false, by simpa using hξ false (Finset.mem_univ false), by simp [ht]⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun b ↦ if b then g₁ else v, fun b _ ↦ ?_, by simp⟩
    cases b; exacts [by simpa using hv, by simp [h1]]

end PrivateHelpers

/-! ### 1. Canonical carriers and pairwise norms -/

section CarriersAndNorms

/-- Block parameter vector `(β₁, ..., β_m)` in `(ℝᵖ)ᵐ` equipped with the `L²` Hilbert structure. -/
abbrev BlockVec (m p : ℕ) := PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin p))

/-- Stacked response vector `(Y₁, ..., Y_m)` across `m` categories with `n_u` observations. -/
abbrev RespVec {m : ℕ} (n : Fin m → ℕ) := PiLp 2 (fun u : Fin m ↦ EuclideanSpace ℝ (Fin (n u)))

/-- Finset `{(i, j) | i < j}` of strictly ordered category pairs in `Fin m`. -/
@[expose] def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun q ↦ q.1 < q.2)
theorem orderedPairs_def (m : ℕ) :
    orderedPairs m = Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2) := by rfl
@[simp, grind =] theorem mem_orderedPairs {m : ℕ} {q : Fin m × Fin m} :
    q ∈ orderedPairs m ↔ q.1 < q.2 := by simp [orderedPairs_def]

/-- Pairwise Euclidean norm penalty term `‖β_i - β_j‖` for categories `i` and `j`. -/
noncomputable def pairNorm {m p : ℕ} (i j : Fin m) (β : BlockVec m p) : ℝ := ‖β i - β j‖
theorem pairNorm_def {m p : ℕ} (i j : Fin m) (β : BlockVec m p) :
    pairNorm i j β = ‖β i - β j‖ := by rfl
@[simp, grind =] theorem pairNorm_apply {m p : ℕ} (i j : Fin m) (β : BlockVec m p) :
    pairNorm i j β = ‖β i - β j‖ := by rfl
theorem pairNorm_nonneg {m p : ℕ} (i j : Fin m) (β : BlockVec m p) :
    0 ≤ pairNorm i j β := norm_nonneg _

/-- Global convexity of `pairNorm i j` on `BlockVec m p`. -/
theorem convexOn_pairNorm {m p : ℕ} (i j : Fin m) :
    ConvexOn ℝ Set.univ (pairNorm i j : BlockVec m p → ℝ) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb _ ↦ ?_⟩
  simp only [pairNorm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc ‖(a • β₁ i + b • β₂ i) - (a • β₁ j + b • β₂ j)‖
      = ‖a • (β₁ i - β₁ j) + b • (β₂ i - β₂ j)‖ := by congr 1; module
    _ ≤ ‖a • (β₁ i - β₁ j)‖ + ‖b • (β₂ i - β₂ j)‖ := norm_add_le _ _
    _ = a * ‖β₁ i - β₁ j‖ + b * ‖β₂ i - β₂ j‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
theorem continuous_pairNorm {m p : ℕ} (i j : Fin m) :
    Continuous (pairNorm i j : BlockVec m p → ℝ) :=
  ((PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ j)).norm
theorem lipschitzWith_pairNorm {m p : ℕ} (i j : Fin m) :
    LipschitzWith 2 (pairNorm i j : BlockVec m p → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun β₁ β₂ ↦ ?_
  have h1 : ‖(β₁ - β₂) i‖ ≤ ‖β₁ - β₂‖ := PiLp.norm_apply_le (p := 2) (β₁ - β₂) i
  have h2 : ‖(β₁ - β₂) j‖ ≤ ‖β₁ - β₂‖ := PiLp.norm_apply_le (p := 2) (β₁ - β₂) j
  rw [Real.dist_eq, dist_eq_norm, pairNorm_apply, pairNorm_apply]
  have hrev := abs_norm_sub_norm_le (β₁ i - β₁ j) (β₂ i - β₂ j)
  rw [show (β₁ i - β₁ j) - (β₂ i - β₂ j) = (β₁ - β₂) i - (β₁ - β₂) j from by
    simp only [PiLp.sub_apply]; abel] at hrev
  have htri : ‖(β₁ - β₂) i - (β₁ - β₂) j‖ ≤ ‖(β₁ - β₂) i‖ + ‖(β₁ - β₂) j‖ := norm_sub_le _ _
  norm_cast; linarith

/-- Pairwise vector fused LASSO penalty `∑_{i < j} λ_{ij} ‖β_i - β_j‖`. -/
noncomputable def pairPenalty {m p : ℕ} (lam : Fin m → Fin m → ℝ) (β : BlockVec m p) : ℝ :=
  ∑ q ∈ orderedPairs m, lam q.1 q.2 * pairNorm q.1 q.2 β
theorem pairPenalty_def {m p : ℕ} (lam : Fin m → Fin m → ℝ) (β : BlockVec m p) :
    pairPenalty lam β = ∑ q ∈ orderedPairs m, lam q.1 q.2 * pairNorm q.1 q.2 β := by rfl
theorem pairPenalty_nonneg {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (β : BlockVec m p) : 0 ≤ pairPenalty lam β :=
  Finset.sum_nonneg fun q hq ↦
    mul_nonneg (hlam q.1 q.2 (mem_orderedPairs.1 hq)) (pairNorm_nonneg q.1 q.2 β)

/-- Global convexity of `pairPenalty lam` when `0 ≤ lam i j` for `i < j`. -/
theorem convexOn_pairPenalty {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    ConvexOn ℝ Set.univ (pairPenalty lam : BlockVec m p → ℝ) :=
  Optimization.convexOn_finset_sum_mul convex_univ (orderedPairs m)
    (fun q hq ↦ hlam q.1 q.2 (mem_orderedPairs.1 hq)) (fun q _ ↦ convexOn_pairNorm q.1 q.2)
theorem continuous_pairPenalty {m p : ℕ} (lam : Fin m → Fin m → ℝ) :
    Continuous (pairPenalty lam : BlockVec m p → ℝ) :=
  continuous_sum (orderedPairs m) fun q _ ↦ continuous_const.mul (continuous_pairNorm q.1 q.2)

/-- Global Lipschitz bound for `pairPenalty lam` when `∀ i j, 0 ≤ lam i j`. -/
theorem lipschitzWith_pairPenalty {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) :
    LipschitzWith (∑ q ∈ orderedPairs m, 2 * ⟨lam q.1 q.2, hlam q.1 q.2⟩)
      (pairPenalty lam : BlockVec m p → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun β₁ β₂ ↦ ?_
  rw [Real.dist_eq, pairPenalty_def, pairPenalty_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [NNReal.coe_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hlam q.1 q.2), ← Real.dist_eq]
  have hco : ((2 * ⟨lam q.1 q.2, hlam q.1 q.2⟩ : ℝ≥0) : ℝ) = 2 * lam q.1 q.2 := rfl
  have hlip := (lipschitzWith_pairNorm q.1 q.2).dist_le_mul β₁ β₂
  norm_cast at hlip; rw [hco]; nlinarith [hlam q.1 q.2]

end CarriersAndNorms

/-! ### 2. Block design, Gram operator, and PVF / GPVF objectives -/

section DesignAndObjectives

/-- Canonical block embedding `E_i : ℝᵖ →ₗ[ℝ] (ℝᵖ)ᵐ` placing a vector in the `i`-th block. -/
noncomputable def blockEmbed {m p : ℕ} (i : Fin m) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] BlockVec m p where
  toFun v := PiLp.single 2 i v
  map_add' _ _ := PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
  map_smul' _ _ := PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
@[simp, grind =] theorem blockEmbed_apply_self {m p : ℕ} (i : Fin m)
    (v : EuclideanSpace ℝ (Fin p)) : blockEmbed i v i = v := by simp [blockEmbed]
theorem blockEmbed_apply_of_ne {m p : ℕ} {i j : Fin m} (hij : j ≠ i)
    (v : EuclideanSpace ℝ (Fin p)) : blockEmbed i v j = 0 := by simp [blockEmbed, hij]
@[simp, grind =] theorem norm_blockEmbed {m p : ℕ} (i : Fin m) (v : EuclideanSpace ℝ (Fin p)) :
    ‖blockEmbed i v‖ = ‖v‖ := by simp [blockEmbed]
@[simp, grind =] theorem inner_blockEmbed_left {m p : ℕ} (i : Fin m)
    (v : EuclideanSpace ℝ (Fin p)) (β : BlockVec m p) : ⟪blockEmbed i v, β⟫_ℝ = ⟪v, β i⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [blockEmbed_apply_of_ne hj]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
@[simp, grind =] theorem inner_blockEmbed_right {m p : ℕ} (i : Fin m) (β : BlockVec m p)
    (v : EuclideanSpace ℝ (Fin p)) : ⟪β, blockEmbed i v⟫_ℝ = ⟪β i, v⟫_ℝ := by
  rw [real_inner_comm, inner_blockEmbed_left, real_inner_comm]
@[simp, grind =] theorem adjoint_blockEmbed_apply {m p : ℕ} (i : Fin m) (β : BlockVec m p) :
    (blockEmbed i).adjoint β = β i := by
  refine ext_inner_right ℝ fun v ↦ ?_; rw [LinearMap.adjoint_inner_left, inner_blockEmbed_right]
theorem sum_blockEmbed {m p : ℕ} (β : BlockVec m p) : ∑ i : Fin m, blockEmbed i (β i) = β := by
  ext j k; rw [piLp_sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [blockEmbed_apply_of_ne hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Block-diagonal design linear operator `X : (ℝᵖ)ᵐ →ₗ[ℝ] RespVec n`. -/
noncomputable def blockDesignOp {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) : BlockVec m p →ₗ[ℝ] RespVec n where
  toFun β := WithLp.toLp 2 (fun u ↦ (X u).toEuclideanLin (β u))
  map_add' _ _ := PiLp.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := PiLp.ext fun _ ↦ by simp [map_smul]
@[simp, grind =] theorem blockDesignOp_apply {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (β : BlockVec m p) (u : Fin m) :
    blockDesignOp X β u = (X u).toEuclideanLin (β u) := by rfl
@[simp, grind =] theorem adjoint_blockDesignOp_apply {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (y : RespVec n) (u : Fin m) :
    (blockDesignOp X).adjoint y u = (X u).transpose.toEuclideanLin (y u) := by
  have h : (blockDesignOp X).adjoint y =
      WithLp.toLp 2 (fun v ↦ (X v).transpose.toEuclideanLin (y v)) := by
    refine ext_inner_right ℝ fun β ↦ ?_
    rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconj : Matrix.conjTranspose (X v) = (X v).transpose :=
      Matrix.conjTranspose_eq_transpose_of_trivial (X v)
    dsimp only; rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left, blockDesignOp_apply]
  exact congrArg (fun z : BlockVec m p ↦ z u) h

/-- Block Gram operator `(blockDesignOp X).adjoint ∘ₗ blockDesignOp X`. -/
noncomputable def gramOp {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) : BlockVec m p →ₗ[ℝ] BlockVec m p :=
  (blockDesignOp X).adjoint ∘ₗ blockDesignOp X
theorem gramOp_def {m p : ℕ} {n : Fin m → ℕ} (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) :
    gramOp X = (blockDesignOp X).adjoint ∘ₗ blockDesignOp X := by rfl
@[simp, grind =] theorem gramOp_apply {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (β : BlockVec m p) (u : Fin m) :
    gramOp X β u = ((X u).transpose * X u).toEuclideanLin (β u) := by
  rw [gramOp_def, LinearMap.comp_apply, adjoint_blockDesignOp_apply, blockDesignOp_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
theorem isSymmetric_gramOp {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) : (gramOp X).IsSymmetric :=
  LinearMap.isSymmetric_adjoint_comp_self (blockDesignOp X)
theorem inner_gramOp_self_nonneg {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (β : BlockVec m p) : 0 ≤ ⟪β, gramOp X β⟫_ℝ := by
  rw [gramOp_def, LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Weighted squared-error smooth loss `∑ u, w_u ‖Y_u - X_u β_u‖²`. -/
noncomputable def pvfSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ)
    (β : BlockVec m p) : ℝ := ∑ u : Fin m, w u * ‖Y u - (X u).toEuclideanLin (β u)‖ ^ 2
theorem pvfSmoothLoss_def {m p : ℕ} {n : Fin m → ℕ} (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (Y : RespVec n) (w : Fin m → ℝ) (β : BlockVec m p) :
    pvfSmoothLoss X Y w β = ∑ u : Fin m, w u * ‖Y u - (X u).toEuclideanLin (β u)‖ ^ 2 := by rfl
theorem convexOn_pvfSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {w : Fin m → ℝ}
    (hw : ∀ u, 0 ≤ w u) : ConvexOn ℝ Set.univ (pvfSmoothLoss X Y w) := by
  refine Optimization.convexOn_finset_sum_mul convex_univ Finset.univ (fun u _ ↦ hw u)
    fun u _ ↦ ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, map_add, map_smul, smul_eq_mul]
  let r₁ := Y u - (X u).toEuclideanLin (β₁ u); let r₂ := Y u - (X u).toEuclideanLin (β₂ u)
  have heq : Y u - (a • (X u).toEuclideanLin (β₁ u) + b • (X u).toEuclideanLin (β₂ u)) =
      a • r₁ + b • r₂ := by
    calc Y u - (a • _ + b • _) = (a + b) • Y u - (a • _ + b • _) := by rw [hab, one_smul]
      _ = a • r₁ + b • r₂ := by simp only [r₁, r₂]; module
  have hlin : ‖a • r₁ + b • r₂‖ ≤ a * ‖r₁‖ + b * ‖r₂‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • r₁ + b • r₂‖ ^ 2 ≤ (a * ‖r₁‖ + b * ‖r₂‖) ^ 2 := by
    nlinarith [norm_nonneg (a • r₁ + b • r₂)]
  have hdiff : a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 - (a * ‖r₁‖ + b * ‖r₂‖) ^ 2 =
      a * b * (‖r₁‖ - ‖r₂‖) ^ 2 := by
    calc a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2 - _ = (a + b) * (a * ‖r₁‖ ^ 2 + b * ‖r₂‖ ^ 2) - _ := by
          rw [hab, one_mul]
      _ = _ := by ring
  rw [heq]; nlinarith [mul_nonneg ha hb, sq_nonneg (‖r₁‖ - ‖r₂‖)]
theorem continuous_pvfSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ) :
    Continuous (pvfSmoothLoss X Y w) :=
  continuous_sum Finset.univ fun u _ ↦ continuous_const.mul ((continuous_const.sub
    (((X u).toEuclideanLin.continuous_of_finiteDimensional).comp
      (PiLp.continuous_apply 2 _ u))).norm.pow 2)

/-- Gradient of the weighted squared-error loss `pvfSmoothLoss X Y w`. -/
theorem hasGradientAt_pvfSmoothLoss {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ)
    (β : BlockVec m p) : HasGradientAt (pvfSmoothLoss X Y w) (WithLp.toLp 2 (fun u ↦
      (2 * w u) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β u) - Y u))) β := by
  have hterm : ∀ u : Fin m, HasFDerivAt
      (fun z : BlockVec m p ↦ w u * ‖Y u - (X u).toEuclideanLin (z u)‖ ^ 2)
      (InnerProductSpace.toDual ℝ (BlockVec m p) (blockEmbed u
        ((2 * w u) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β u) - Y u)))) β := by
    intro u
    let proj : BlockVec m p →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
      { toFun := fun z ↦ z u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let L : BlockVec m p →L[ℝ] EuclideanSpace ℝ (Fin (n u)) :=
      ((X u).toEuclideanLin ∘ₗ proj).toContinuousLinearMap
    have hsq := (((L.hasFDerivAt (x := β)).const_sub (Y u)).norm_sq).const_mul (w u)
    have hfn : (fun z : BlockVec m p ↦ w u * ‖Y u - (X u).toEuclideanLin (z u)‖ ^ 2) =
        fun z ↦ w u * ‖Y u - L z‖ ^ 2 := rfl
    rw [hfn]; refine hsq.congr_fderiv ?_; ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply]
    rw [inner_blockEmbed_left, real_inner_smul_left,
      ← Matrix.conjTranspose_eq_transpose_of_trivial (X u),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      show L β = (X u).toEuclideanLin (β u) from rfl,
      show L h = (X u).toEuclideanLin (h u) from rfl,
      ← neg_sub ((X u).toEuclideanLin (β u)) (Y u), inner_neg_left, inner_neg_right,
      neg_neg, real_inner_comm]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (pvfSmoothLoss X Y w)
      (∑ u : Fin m, InnerProductSpace.toDual ℝ (BlockVec m p) (blockEmbed u
        ((2 * w u) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β u) - Y u)))) β := by
    have hfn : pvfSmoothLoss X Y w =
        ∑ u : Fin m, fun z : BlockVec m p ↦ w u * ‖Y u - (X u).toEuclideanLin (z u)‖ ^ 2 := by
      funext z; simp [pvfSmoothLoss_def]
    rw [hfn]; exact HasFDerivAt.sum fun u _ ↦ hterm u
  convert hsum using 1; rw [← map_sum]; congr 1; ext u i
  rw [PiLp.toLp_apply, piLp_sum_apply, Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; simp [blockEmbed_apply_of_ne hvu.symm]
  · intro hu; exact (hu (Finset.mem_univ u)).elim
theorem hasGradientAt_pvfSmoothLoss_one {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    HasGradientAt (pvfSmoothLoss X Y (fun _ ↦ 1))
      (2 • (gramOp X β - (blockDesignOp X).adjoint Y)) β := by
  convert hasGradientAt_pvfSmoothLoss X Y (fun _ ↦ 1) β using 1; ext u i
  simp only [PiLp.smul_apply, PiLp.sub_apply, gramOp_apply, adjoint_blockDesignOp_apply,
    ← smul_eq_mul, smul_assoc]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]
theorem hasGradientAt_norm_sub_blockDesignOp_sq {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (β : BlockVec m p) :
    HasGradientAt (fun z ↦ ‖Y - blockDesignOp X z‖ ^ 2)
      (2 • (gramOp X β - (blockDesignOp X).adjoint Y)) β := by
  have heq : (fun z : BlockVec m p ↦ ‖Y - blockDesignOp X z‖ ^ 2) =
      pvfSmoothLoss X Y (fun _ ↦ 1) := by
    funext z; rw [pvfSmoothLoss_def, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [blockDesignOp_apply]
  rw [heq]; exact hasGradientAt_pvfSmoothLoss_one X Y β

/-- Pairwise vector fused LASSO linear regression objective with observation and pair weights. -/
noncomputable def pvfLinearObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ)
    (lam : Fin m → Fin m → ℝ) (β : BlockVec m p) : ℝ := pvfSmoothLoss X Y w β + pairPenalty lam β
theorem pvfLinearObj_def {m p : ℕ} {n : Fin m → ℕ} (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ)
    (Y : RespVec n) (w : Fin m → ℝ) (lam : Fin m → Fin m → ℝ) (β : BlockVec m p) :
    pvfLinearObj X Y w lam β =
      (∑ u : Fin m, w u * ‖Y u - (X u).toEuclideanLin (β u)‖ ^ 2) + pairPenalty lam β := by rfl

/-- Unweighted PVF-LASSO linear regression objective with constant tuning parameter `l`. -/
noncomputable def unweightedPvfObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ)
    (β : BlockVec m p) : ℝ := pvfLinearObj X Y (fun _ ↦ 1) (fun _ _ ↦ l) β
theorem unweightedPvfObj_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ) (β : BlockVec m p) :
    unweightedPvfObj X Y l β = pvfLinearObj X Y (fun _ ↦ 1) (fun _ _ ↦ l) β := by rfl
theorem unweightedPvfObj_eq_norm_sq_add {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ) (β : BlockVec m p) :
    unweightedPvfObj X Y l β = ‖Y - blockDesignOp X β‖ ^ 2 + pairPenalty (fun _ _ ↦ l) β := by
  rw [unweightedPvfObj_def, pvfLinearObj_def, PiLp.norm_sq_eq_of_L2]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by simp [blockDesignOp_apply]

/-- Weighted PVF-LASSO linear regression objective with category weights `w` and penalty `l`. -/
noncomputable def weightedPvfObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ) (l : ℝ)
    (β : BlockVec m p) : ℝ := pvfLinearObj X Y w (fun _ _ ↦ l) β
theorem weightedPvfObj_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ) (l : ℝ)
    (β : BlockVec m p) : weightedPvfObj X Y w l β = pvfLinearObj X Y w (fun _ _ ↦ l) β := by rfl

/-- General pairwise vector fused LASSO (GPVF-LASSO) objective `ρ(Y, X β) + pairPenalty lam β`. -/
noncomputable def gpvfObj {m p : ℕ} {n : Fin m → ℕ} (ρ : RespVec n → RespVec n → ℝ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (lam : Fin m → Fin m → ℝ) (β : BlockVec m p) : ℝ :=
  ρ Y (blockDesignOp X β) + pairPenalty lam β
theorem gpvfObj_def {m p : ℕ} {n : Fin m → ℕ} (ρ : RespVec n → RespVec n → ℝ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (lam : Fin m → Fin m → ℝ)
    (β : BlockVec m p) : gpvfObj ρ X Y lam β = ρ Y (blockDesignOp X β) + pairPenalty lam β := by rfl
theorem convexOn_pvfLinearObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {w : Fin m → ℝ}
    {lam : Fin m → Fin m → ℝ} (hw : ∀ u, 0 ≤ w u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    ConvexOn ℝ Set.univ (pvfLinearObj X Y w lam) :=
  (convexOn_pvfSmoothLoss X Y hw).add (convexOn_pairPenalty hlam)
theorem continuous_pvfLinearObj {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (w : Fin m → ℝ)
    (lam : Fin m → Fin m → ℝ) : Continuous (pvfLinearObj X Y w lam) :=
  (continuous_pvfSmoothLoss X Y w).add (continuous_pairPenalty lam)
theorem convexOn_gpvfObj {m p : ℕ} {n : Fin m → ℕ} {ρ : RespVec n → RespVec n → ℝ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {lam : Fin m → Fin m → ℝ}
    (hρ : ConvexOn ℝ Set.univ (fun η ↦ ρ Y η)) (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    ConvexOn ℝ Set.univ (gpvfObj ρ X Y lam) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := hρ.2 (Set.mem_univ (blockDesignOp X β₁)) (Set.mem_univ (blockDesignOp X β₂)) ha hb hab
  have h2 := (convexOn_pairPenalty (p := p) hlam).2 (Set.mem_univ β₁) (Set.mem_univ β₂) ha hb hab
  simp only [gpvfObj_def, map_add, map_smul, smul_eq_mul] at h1 h2 ⊢; linarith
theorem continuous_gpvfObj {m p : ℕ} {n : Fin m → ℕ} {ρ : RespVec n → RespVec n → ℝ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n)
    (lam : Fin m → Fin m → ℝ) (hρ : Continuous (fun η ↦ ρ Y η)) :
    Continuous (gpvfObj ρ X Y lam) :=
  (hρ.comp (blockDesignOp X).continuous_of_finiteDimensional).add (continuous_pairPenalty lam)

end DesignAndObjectives

/-! ### 3. Contiguous partitions, collapsing, and contrast operators -/

section PartitionsAndOperators

/-- Contiguous partition of `m` levels into `s` nonempty groups with the first `s₀` groups having
size `≥ 2` and the remaining `s - s₀` groups being singletons. -/
def IsContiguousPartition {m s : ℕ} (s₀ : ℕ) (sizes : Fin s → ℕ) : Prop :=
  (∀ u, 0 < sizes u) ∧ (∑ u, sizes u = m) ∧ s₀ ≤ s ∧
    ∀ u : Fin s, (u.val < s₀ → 2 ≤ sizes u) ∧ (s₀ ≤ u.val → sizes u = 1)
theorem isContiguousPartition_def {m s : ℕ} (s₀ : ℕ) (sizes : Fin s → ℕ) :
    IsContiguousPartition (m := m) s₀ sizes =
      ((∀ u, 0 < sizes u) ∧ (∑ u, sizes u = m) ∧ s₀ ≤ s ∧
        ∀ u : Fin s, (u.val < s₀ → 2 ≤ sizes u) ∧ (s₀ ≤ u.val → sizes u = 1)) := by rfl
theorem IsContiguousPartition.pos {m s s₀ : ℕ} {sizes : Fin s → ℕ}
    (h : IsContiguousPartition (m := m) s₀ sizes) (u : Fin s) : 0 < sizes u := h.1 u
theorem IsContiguousPartition.sum_eq {m s s₀ : ℕ} {sizes : Fin s → ℕ}
    (h : IsContiguousPartition (m := m) s₀ sizes) : ∑ u, sizes u = m := h.2.1
theorem IsContiguousPartition.le_m {m s s₀ : ℕ} {sizes : Fin s → ℕ}
    (h : IsContiguousPartition (m := m) s₀ sizes) : s ≤ m :=
  calc s = ∑ _ : Fin s, 1 := by simp
    _ ≤ ∑ u, sizes u := Finset.sum_le_sum fun u _ ↦ h.pos u
    _ = m := h.sum_eq
theorem IsContiguousPartition.sum_sub_one {m s s₀ : ℕ} {sizes : Fin s → ℕ}
    (h : IsContiguousPartition (m := m) s₀ sizes) : ∑ u : Fin s, (sizes u - 1) = m - s := by
  have h1 : (∑ u : Fin s, (sizes u - 1)) + s = ∑ u : Fin s, sizes u := by
    calc (∑ u : Fin s, (sizes u - 1)) + s
        = ∑ u : Fin s, ((sizes u - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
      _ = ∑ u : Fin s, sizes u := Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (h.pos u)
  have hsm := h.le_m; rw [h.sum_eq] at h1; omega

/-- Starting index `∑_{v < u} sizes v` of group `u` in `{0, ..., m - 1}`. -/
@[expose] def groupStart {s : ℕ} (sizes : Fin s → ℕ) (u : Fin s) : ℕ :=
  ∑ v ∈ Finset.univ.filter (· < u), sizes v
theorem groupStart_def {s : ℕ} (sizes : Fin s → ℕ) (u : Fin s) :
    groupStart sizes u = ∑ v ∈ Finset.univ.filter (· < u), sizes v := by rfl
theorem groupStart_zero {s : ℕ} (hs : 0 < s) (sizes : Fin s → ℕ) :
    groupStart sizes ⟨0, hs⟩ = 0 := by simp [groupStart_def, Fin.lt_def]
theorem groupStart_add_le_groupStart {s : ℕ} (sizes : Fin s → ℕ) {u v : Fin s} (huv : u < v) :
    groupStart sizes u + sizes u ≤ groupStart sizes v := by
  rw [groupStart_def, groupStart_def, add_comm, ← Finset.sum_insert (a := u) (by simp)]
  refine Finset.sum_le_sum_of_subset fun w hw ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with rfl | hwu; exacts [huv, lt_trans hwu huv]
theorem groupStart_add_sizes_le_sum {s : ℕ} (sizes : Fin s → ℕ) (u : Fin s) :
    groupStart sizes u + sizes u ≤ ∑ v : Fin s, sizes v := by
  rw [groupStart_def, add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem groupStart_succ {s : ℕ} (sizes : Fin s → ℕ) {u : Fin s} (hu : u.val + 1 < s) :
    groupStart sizes ⟨u.val + 1, hu⟩ = groupStart sizes u + sizes u := by
  rw [groupStart_def, groupStart_def, show Finset.univ.filter (· < (⟨u.val + 1, hu⟩ : Fin s)) =
    insert u (Finset.univ.filter (· < u)) from by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]

/-- Contiguous member set `V_u` of category indices belonging to group `u`. -/
@[expose] def groupMembers {m s : ℕ} (sizes : Fin s → ℕ) (u : Fin s) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦
    groupStart sizes u ≤ i.val ∧ i.val < groupStart sizes u + sizes u)
theorem groupMembers_def {m s : ℕ} (sizes : Fin s → ℕ) (u : Fin s) :
    groupMembers (m := m) sizes u = Finset.univ.filter (fun i : Fin m ↦
      groupStart sizes u ≤ i.val ∧ i.val < groupStart sizes u + sizes u) := by rfl
@[simp, grind =] theorem mem_groupMembers {m s : ℕ} (sizes : Fin s → ℕ) (u : Fin s) (i : Fin m) :
    i ∈ groupMembers sizes u ↔
      groupStart sizes u ≤ i.val ∧ i.val < groupStart sizes u + sizes u := by
  simp [groupMembers_def]
theorem disjoint_groupMembers {m s : ℕ} (sizes : Fin s → ℕ) {u v : Fin s} (huv : u ≠ v) :
    Disjoint (groupMembers (m := m) sizes u) (groupMembers (m := m) sizes v) := by
  rw [Finset.disjoint_left]; intro i hiu hiv; rw [mem_groupMembers] at hiu hiv
  rcases lt_or_gt_of_ne huv with hlt | hlt <;>
    have hle := groupStart_add_le_groupStart sizes hlt <;> omega
theorem card_groupMembers_eq {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    (u : Fin s) : (groupMembers (m := m) sizes u).card = sizes u := by
  have hle : groupStart sizes u + sizes u ≤ m := hsum ▸ groupStart_add_sizes_le_sum sizes u
  refine Finset.card_eq_of_bijective (fun a ha ↦ ⟨groupStart sizes u + a, by omega⟩)
    (fun i hi ↦ by rw [mem_groupMembers] at hi; exact ⟨i.val - groupStart sizes u, by omega,
      Fin.ext (by simp; omega)⟩)
    (fun a ha ↦ by rw [mem_groupMembers]; exact ⟨by simp, by simp; omega⟩)
    (fun a b _ _ h ↦ by have hv := congrArg Fin.val h; simp only at hv; omega)
theorem existsUnique_mem_groupMembers {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    (i : Fin m) : ∃! u : Fin s, i ∈ groupMembers sizes u := by
  have hs : 0 < s := by
    by_contra hs0; have hz : s = 0 := Nat.eq_zero_of_not_pos hs0; subst hz
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact Nat.not_lt_zero i.val (hsum ▸ i.isLt)
  let S := Finset.univ.filter (fun u : Fin s ↦ i.val < groupStart sizes u + sizes u)
  have hS_ne : S.Nonempty := by
    let uLast : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    refine ⟨uLast, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have huniv : insert uLast (Finset.univ.filter (· < uLast)) = Finset.univ := by
      ext v; have hv := v.isLt; simp [uLast, Fin.lt_def, Fin.ext_iff]; omega
    have hgs : groupStart sizes uLast + sizes uLast = m := by
      rw [groupStart_def, add_comm, ← Finset.sum_insert (by simp), huniv, hsum]
    have hi := i.isLt; omega
  let u := S.min' hS_ne
  have hu_hi : i.val < groupStart sizes u + sizes u :=
    (Finset.mem_filter.1 (Finset.min'_mem S hS_ne)).2
  have hu_lo : groupStart sizes u ≤ i.val := by
    by_cases hu0 : u.val = 0
    · rw [show u = ⟨0, hs⟩ from Fin.ext hu0, groupStart_zero hs sizes]; exact Nat.zero_le _
    · let uPrev : Fin s := ⟨u.val - 1, by omega⟩
      have hnot_mem : uPrev ∉ S :=
        fun h ↦ not_lt_of_ge (Finset.min'_le S uPrev h) (by change u.val - 1 < u.val; omega)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_mem
      rw [show u = ⟨uPrev.val + 1, by dsimp [uPrev]; omega⟩ from by ext; dsimp [uPrev]; omega,
        groupStart_succ]; exact hnot_mem
  refine ⟨u, (mem_groupMembers sizes u i).2 ⟨hu_lo, hu_hi⟩, fun v hv ↦ ?_⟩
  by_contra hvu; exact Finset.disjoint_left.1 (disjoint_groupMembers sizes hvu) hv
    ((mem_groupMembers sizes u i).2 ⟨hu_lo, hu_hi⟩)

/-- Unique group index `u : Fin s` containing `i : Fin m` under `∑ v, sizes v = m`. -/
noncomputable def groupIdx {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    (i : Fin m) : Fin s := Classical.choose (existsUnique_mem_groupMembers sizes hsum i)
theorem groupIdx_def {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m) (i : Fin m) :
    groupIdx sizes hsum i = Classical.choose (existsUnique_mem_groupMembers sizes hsum i) := by rfl
theorem mem_groupMembers_groupIdx {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    (i : Fin m) : i ∈ groupMembers sizes (groupIdx sizes hsum i) :=
  (Classical.choose_spec (existsUnique_mem_groupMembers sizes hsum i)).1
theorem mem_groupMembers_iff_groupIdx_eq {m s : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ v, sizes v = m) {u : Fin s} {i : Fin m} :
    i ∈ groupMembers sizes u ↔ groupIdx sizes hsum i = u := by
  have hspec := Classical.choose_spec (existsUnique_mem_groupMembers sizes hsum i)
  exact ⟨fun hi ↦ (hspec.2 u hi).symm, fun h ↦ h ▸ hspec.1⟩
theorem groupIdx_mk_groupStart {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    {u : Fin s} (hu : 0 < sizes u) : groupIdx sizes hsum ⟨groupStart sizes u, by
      have := groupStart_add_sizes_le_sum sizes u; omega⟩ = u := by
  rw [← mem_groupMembers_iff_groupIdx_eq, mem_groupMembers]; exact ⟨le_rfl, by simp [hu]⟩

/-- Active (between-group) ordered pairs `C₀`. -/
@[expose] def activePairs {m s : ℕ} (sizes : Fin s → ℕ) : Finset (Fin m × Fin m) :=
  (orderedPairs m).filter
    (fun q ↦ ¬ ∃ u : Fin s, q.1 ∈ groupMembers sizes u ∧ q.2 ∈ groupMembers sizes u)
theorem activePairs_def {m s : ℕ} (sizes : Fin s → ℕ) :
    activePairs (m := m) sizes = (orderedPairs m).filter
      (fun q ↦ ¬ ∃ u : Fin s, q.1 ∈ groupMembers sizes u ∧ q.2 ∈ groupMembers sizes u) := by rfl

/-- Inactive (within-group) ordered pairs `C₁`. -/
@[expose] def inactivePairs {m s : ℕ} (sizes : Fin s → ℕ) : Finset (Fin m × Fin m) :=
  (orderedPairs m).filter
    (fun q ↦ ∃ u : Fin s, q.1 ∈ groupMembers sizes u ∧ q.2 ∈ groupMembers sizes u)
theorem inactivePairs_def {m s : ℕ} (sizes : Fin s → ℕ) :
    inactivePairs (m := m) sizes = (orderedPairs m).filter
      (fun q ↦ ∃ u : Fin s, q.1 ∈ groupMembers sizes u ∧ q.2 ∈ groupMembers sizes u) := by rfl
@[simp, grind =] theorem mem_activePairs {m s : ℕ} (sizes : Fin s → ℕ) {q : Fin m × Fin m} :
    q ∈ activePairs sizes ↔ q ∈ orderedPairs m ∧
      ¬ ∃ u : Fin s, q.1 ∈ groupMembers sizes u ∧ q.2 ∈ groupMembers sizes u := by
  simp [activePairs_def]
@[simp, grind =] theorem mem_inactivePairs {m s : ℕ} (sizes : Fin s → ℕ) {q : Fin m × Fin m} :
    q ∈ inactivePairs sizes ↔ q ∈ orderedPairs m ∧
      ∃ u : Fin s, q.1 ∈ groupMembers sizes u ∧ q.2 ∈ groupMembers sizes u := by
  simp [inactivePairs_def]
theorem mem_inactivePairs_iff {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    {q : Fin m × Fin m} : q ∈ inactivePairs sizes ↔
      q ∈ orderedPairs m ∧ groupIdx sizes hsum q.1 = groupIdx sizes hsum q.2 := by
  rw [mem_inactivePairs]; refine and_congr_right fun _ ↦ ?_; constructor
  · rintro ⟨u, h1, h2⟩
    rw [mem_groupMembers_iff_groupIdx_eq sizes hsum] at h1 h2; exact h1.trans h2.symm
  · intro heq; exact ⟨groupIdx sizes hsum q.1, mem_groupMembers_groupIdx sizes hsum q.1,
      heq ▸ mem_groupMembers_groupIdx sizes hsum q.2⟩
theorem mem_activePairs_iff {m s : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    {q : Fin m × Fin m} : q ∈ activePairs sizes ↔
      q ∈ orderedPairs m ∧ groupIdx sizes hsum q.1 ≠ groupIdx sizes hsum q.2 := by
  have h := mem_inactivePairs_iff sizes hsum (q := q)
  rw [mem_inactivePairs] at h; rw [mem_activePairs]; constructor
  · rintro ⟨ho, hnot⟩; exact ⟨ho, fun heq ↦ hnot (h.2 ⟨ho, heq⟩).2⟩
  · rintro ⟨ho, hne⟩; exact ⟨ho, fun hex ↦ hne (h.1 ⟨ho, hex⟩).2⟩
theorem activePairs_union_inactivePairs {m s : ℕ} (sizes : Fin s → ℕ) :
    activePairs (m := m) sizes ∪ inactivePairs (m := m) sizes = orderedPairs m := by
  ext q; rw [Finset.mem_union, mem_activePairs, mem_inactivePairs]; tauto
theorem disjoint_activePairs_inactivePairs {m s : ℕ} (sizes : Fin s → ℕ) :
    Disjoint (activePairs (m := m) sizes) (inactivePairs (m := m) sizes) := by
  rw [Finset.disjoint_left]; intro q h1 h2
  exact ((mem_activePairs sizes).1 h1).2 ((mem_inactivePairs sizes).1 h2).2

/-- Collapsing linear map `A : BlockVec s p →ₗ[ℝ] BlockVec m p` replicating group parameters. -/
noncomputable def collapseOp {m s p : ℕ} (sizes : Fin s → ℕ) :
    BlockVec s p →ₗ[ℝ] BlockVec m p where
  toFun γ := WithLp.toLp 2 (fun i ↦ ∑ u : Fin s, if i ∈ groupMembers sizes u then γ u else 0)
  map_add' _ _ := PiLp.ext fun _ ↦ by
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' _ _ := PiLp.ext fun _ ↦ by
    simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
theorem collapseOp_def {m s p : ℕ} (sizes : Fin s → ℕ) (γ : BlockVec s p) (i : Fin m) :
    collapseOp sizes γ i = ∑ u : Fin s, if i ∈ groupMembers sizes u then γ u else 0 := by rfl
theorem collapseOp_apply {m s p : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ v, sizes v = m)
    (γ : BlockVec s p) (i : Fin m) : collapseOp sizes γ i = γ (groupIdx sizes hsum i) := by
  rw [collapseOp_def, Finset.sum_eq_single (groupIdx sizes hsum i)]
  · rw [ite_eq_left (mem_groupMembers_groupIdx sizes hsum i)]
  · intro u _ hu; simp [show i ∉ groupMembers sizes u from by
      rw [mem_groupMembers_iff_groupIdx_eq sizes hsum]; exact hu.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim
@[simp, grind =] theorem adjoint_collapseOp_apply {m s p : ℕ} (sizes : Fin s → ℕ)
    (β : BlockVec m p) (u : Fin s) :
    (collapseOp sizes).adjoint β u = ∑ i ∈ groupMembers sizes u, β i := by
  have h : (collapseOp sizes).adjoint β =
      WithLp.toLp 2 (fun v ↦ ∑ i ∈ groupMembers sizes v, β i) := by
    refine ext_inner_right ℝ fun γ ↦ ?_
    rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]; dsimp only
    simp_rw [sum_inner]
    have hre : ∀ v : Fin s, ∑ i ∈ groupMembers sizes v, ⟪β i, γ v⟫_ℝ =
        ∑ i : Fin m, if i ∈ groupMembers sizes v then ⟪β i, γ v⟫_ℝ else 0 := fun v ↦ by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    simp_rw [hre]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [collapseOp_def, inner_sum]; exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  exact congrArg (fun z : BlockVec s p ↦ z u) h
theorem adjoint_collapseOp_blockEmbed {m s p : ℕ} (sizes : Fin s → ℕ) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin p)) (u : Fin s) :
    (collapseOp sizes).adjoint (blockEmbed i v) u = if i ∈ groupMembers sizes u then v else 0 := by
  rw [adjoint_collapseOp_apply]; by_cases hi : i ∈ groupMembers sizes u
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact blockEmbed_apply_of_ne hji v
    · intro hnot; exact (hnot hi).elim
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    exact fun j hj ↦ blockEmbed_apply_of_ne (fun h ↦ hi (by subst h; exact hj)) v
theorem collapseOp_single {m s p : ℕ} (sizes : Fin s → ℕ) (k : Fin s)
    (v : EuclideanSpace ℝ (Fin p)) : collapseOp (m := m) sizes (PiLp.single 2 k v) =
      ∑ i ∈ groupMembers sizes k, blockEmbed i v := by
  ext x j
  rw [collapseOp_def, Finset.sum_eq_single k, PiLp.single_apply, piLp_sum_apply, piLp_sum_apply]
  · simp only [↓reduceIte]; by_cases hx : x ∈ groupMembers sizes k
    · rw [ite_eq_left hx, Finset.sum_eq_single x]
      · simp
      · intro i _ hix; exact (congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z j)
          (blockEmbed_apply_of_ne hix.symm v)).trans (by simp)
      · intro hnot; exact (hnot hx).elim
    · rw [ite_eq_right hx, Finset.sum_eq_zero]
      · simp
      · intro i hi; exact (congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z j)
          (blockEmbed_apply_of_ne (fun h ↦ hx (by subst h; exact hi)) v)).trans (by simp)
  · intro u _ huk; simp [huk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Within-group contrast operator `B_u` taking `sizes u - 1` adjacent differences on group `u`. -/
noncomputable def blockContrastOp {m s p : ℕ} (sizes : Fin s → ℕ) (u : Fin s) :
    PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] BlockVec m p :=
  if h : groupStart sizes u + sizes u ≤ m then
    { toFun := fun δ ↦ ∑ a : Fin (sizes u - 1),
        (blockEmbed ⟨groupStart sizes u + a.val, by omega⟩ (δ a) -
          blockEmbed ⟨groupStart sizes u + a.val + 1, by omega⟩ (δ a))
      map_add' := fun _ _ ↦ by
        simp only [PiLp.add_apply, map_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by abel
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum, smul_sub] }
  else 0
theorem blockContrastOp_def {m s p : ℕ} (sizes : Fin s → ℕ) (u : Fin s)
    (δ : PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p))) :
    blockContrastOp (m := m) sizes u δ =
      if h : groupStart sizes u + sizes u ≤ m then ∑ a : Fin (sizes u - 1),
        (blockEmbed ⟨groupStart sizes u + a.val, by omega⟩ (δ a) -
          blockEmbed ⟨groupStart sizes u + a.val + 1, by omega⟩ (δ a))
      else 0 := by
  by_cases h : groupStart sizes u + sizes u ≤ m <;> simp [blockContrastOp, h]
theorem blockContrastOp_apply {m s p : ℕ} (sizes : Fin s → ℕ) (u : Fin s)
    (h : groupStart sizes u + sizes u ≤ m)
    (δ : PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p))) :
    blockContrastOp (m := m) sizes u δ = ∑ a : Fin (sizes u - 1),
      (blockEmbed ⟨groupStart sizes u + a.val, by omega⟩ (δ a) -
        blockEmbed ⟨groupStart sizes u + a.val + 1, by omega⟩ (δ a)) := by
  rw [blockContrastOp_def, dite_eq_left h]

/-- Full within-group contrast operator `B` summing `blockContrastOp sizes u` for `u.val < s₀`. -/
noncomputable def contrastOp {m s p : ℕ} (s₀ : ℕ) (sizes : Fin s → ℕ) :
    PiLp 2 (fun u : Fin s ↦ PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p))) →ₗ[ℝ]
      BlockVec m p :=
  ∑ u : Fin s, if u.val < s₀ then blockContrastOp sizes u ∘ₗ
    { toFun := fun δ ↦ δ u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } else 0
theorem contrastOp_apply {m s p : ℕ} (s₀ : ℕ) (sizes : Fin s → ℕ) (δ : PiLp 2 fun u : Fin s ↦
      PiLp 2 fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p)) :
    contrastOp (m := m) s₀ sizes δ =
      ∑ u : Fin s, if u.val < s₀ then blockContrastOp sizes u (δ u) else 0 := by
  rw [contrastOp, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> rfl
theorem contrastOp_def {m s p : ℕ} (s₀ : ℕ) (sizes : Fin s → ℕ) (δ : PiLp 2 fun u : Fin s ↦
      PiLp 2 fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p)) :
    contrastOp (m := m) s₀ sizes δ =
      ∑ u : Fin s, if u.val < s₀ then blockContrastOp sizes u (δ u) else 0 :=
  contrastOp_apply s₀ sizes δ
theorem contrastOp_eq_sum_all {m s p s₀ : ℕ} {sizes : Fin s → ℕ}
    (hpart : IsContiguousPartition (m := m) s₀ sizes)
    (δ : PiLp 2 (fun u : Fin s ↦
      PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p)))) :
    contrastOp (m := m) s₀ sizes δ = ∑ u : Fin s, blockContrastOp sizes u (δ u) := by
  rw [contrastOp_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hu
  · rfl
  · have h1 : sizes u = 1 := (hpart.2.2.2 u).2 (not_lt.1 hu)
    rw [blockContrastOp_apply sizes u (hpart.sum_eq ▸ groupStart_add_sizes_le_sum sizes u)]
    exact (Finset.sum_eq_zero fun a _ ↦ absurd a.isLt (by omega)).symm

end PartitionsAndOperators

/-! ### 4. Optimality, subdifferentials, and subspace geometry -/

section SubdifferentialAndGeometry

/-- Constrained KKT first-order optimality on `S`. -/
theorem proposition_kkt_on {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {xHat : E} (hx : xHat ∈ S) :
    IsMinOn f S xHat ↔ (0 : E) ∈ Optimization.subdiffOn S f xHat :=
  Optimization.isMinOn_iff_zero_mem_subdiffOn hx

/-- Unconstrained KKT first-order optimality: `xHat` minimizes `f` iff `0 ∈ ∂f(xHat)`. -/
theorem proposition_kkt {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xHat : E} : IsMinOn f Set.univ xHat ↔
      (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xHat := by
  rw [Optimization.isMinOn_iff_zero_mem_subdiffOn (Set.mem_univ xHat), Optimization.subdiffOn_univ,
    Optimization.hilbertSubdiff_def]

/-- Inactive-pair subdifferential set `H_{ij} = { E_i α - E_j α | ‖α‖ ≤ 1 }`. -/
def activeSubdiffSet {m p : ℕ} (i j : Fin m) : Set (BlockVec m p) :=
  { blockEmbed i α - blockEmbed j α | (α : EuclideanSpace ℝ (Fin p)) (_ : ‖α‖ ≤ 1) }
theorem activeSubdiffSet_def {m p : ℕ} (i j : Fin m) : activeSubdiffSet (m := m) (p := p) i j =
    { blockEmbed i α - blockEmbed j α | (α : EuclideanSpace ℝ (Fin p)) (_ : ‖α‖ ≤ 1) } := by rfl
@[simp, grind =] theorem mem_activeSubdiffSet_iff {m p : ℕ} {i j : Fin m} {g : BlockVec m p} :
    g ∈ activeSubdiffSet i j ↔
      ∃ α : EuclideanSpace ℝ (Fin p), ‖α‖ ≤ 1 ∧ blockEmbed i α - blockEmbed j α = g := by
  simp [activeSubdiffSet_def]
theorem zero_mem_activeSubdiffSet {m p : ℕ} (i j : Fin m) :
    (0 : BlockVec m p) ∈ activeSubdiffSet i j :=
  mem_activeSubdiffSet_iff.2 ⟨0, by norm_num, by simp⟩

/-- Sum of within-group subdifferential sets `∑_{(i, j) ∈ C₁} H_{ij}`. -/
def sameGroupSubdiffSum {m s p : ℕ} (sizes : Fin s → ℕ) : Set (BlockVec m p) :=
  ∑ q ∈ inactivePairs sizes, activeSubdiffSet q.1 q.2
theorem sameGroupSubdiffSum_def {m s p : ℕ} (sizes : Fin s → ℕ) :
    sameGroupSubdiffSum (m := m) (p := p) sizes =
      ∑ q ∈ inactivePairs sizes, activeSubdiffSet q.1 q.2 := by rfl
theorem zero_mem_sameGroupSubdiffSum {m s p : ℕ} (sizes : Fin s → ℕ) :
    (0 : BlockVec m p) ∈ sameGroupSubdiffSum sizes := by
  rw [sameGroupSubdiffSum_def, mem_finset_sum_set_iff]
  exact ⟨fun _ ↦ 0, fun q _ ↦ zero_mem_activeSubdiffSet q.1 q.2, Finset.sum_const_zero⟩
theorem mem_sameGroupSubdiffSum_iff {m s p : ℕ} {sizes : Fin s → ℕ} {z : BlockVec m p} :
    z ∈ sameGroupSubdiffSum sizes ↔
      ∃ α : Fin m × Fin m → EuclideanSpace ℝ (Fin p),
        (∀ q ∈ inactivePairs sizes, ‖α q‖ ≤ 1) ∧
        ∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (α q) - blockEmbed q.2 (α q)) = z := by
  rw [sameGroupSubdiffSum_def, mem_finset_sum_set_iff]; constructor
  · rintro ⟨f, hf, rfl⟩
    choose α hα using fun q (hq : q ∈ inactivePairs sizes) ↦ mem_activeSubdiffSet_iff.1 (hf q hq)
    refine ⟨fun q ↦ if hq : q ∈ inactivePairs sizes then α q hq else 0,
      fun q hq ↦ by simp [hq, (hα q hq).1],
      Finset.sum_congr rfl fun q hq ↦ by simp [hq, (hα q hq).2]⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨fun q ↦ blockEmbed q.1 (α q) - blockEmbed q.2 (α q),
      fun q hq ↦ mem_activeSubdiffSet_iff.2 ⟨α q, hα q hq, rfl⟩, rfl⟩

/-- Between-group subgradient `v₀` of the pairwise penalty at an arbitrary `β₀ : BlockVec m p`. -/
noncomputable def betweenSubgrad₀ {m p : ℕ} (β₀ : BlockVec m p) : BlockVec m p :=
  ∑ q ∈ (orderedPairs m).filter (fun q ↦ β₀ q.1 ≠ β₀ q.2),
    (blockEmbed q.1 (‖β₀ q.1 - β₀ q.2‖⁻¹ • (β₀ q.1 - β₀ q.2)) -
      blockEmbed q.2 (‖β₀ q.1 - β₀ q.2‖⁻¹ • (β₀ q.1 - β₀ q.2)))
theorem betweenSubgrad₀_def {m p : ℕ} (β₀ : BlockVec m p) :
    betweenSubgrad₀ β₀ = ∑ q ∈ (orderedPairs m).filter (fun q ↦ β₀ q.1 ≠ β₀ q.2),
      (blockEmbed q.1 (‖β₀ q.1 - β₀ q.2‖⁻¹ • (β₀ q.1 - β₀ q.2)) -
        blockEmbed q.2 (‖β₀ q.1 - β₀ q.2‖⁻¹ • (β₀ q.1 - β₀ q.2))) := by rfl

/-- Between-group subgradient `v(A γ)` over `activePairs sizes` at `collapseOp sizes γ`. -/
noncomputable def betweenSubgrad {m s p : ℕ} (sizes : Fin s → ℕ) (γ : BlockVec s p) :
    BlockVec m p :=
  ∑ q ∈ activePairs sizes,
    (blockEmbed q.1 (‖collapseOp sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
        (collapseOp sizes γ q.1 - collapseOp sizes γ q.2)) -
      blockEmbed q.2 (‖collapseOp sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
        (collapseOp sizes γ q.1 - collapseOp sizes γ q.2)))
theorem betweenSubgrad_def {m s p : ℕ} (sizes : Fin s → ℕ) (γ : BlockVec s p) :
    betweenSubgrad (m := m) sizes γ = ∑ q ∈ activePairs sizes,
      (blockEmbed q.1 (‖collapseOp sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
          (collapseOp sizes γ q.1 - collapseOp sizes γ q.2)) -
        blockEmbed q.2 (‖collapseOp sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
          (collapseOp sizes γ q.1 - collapseOp sizes γ q.2))) := by rfl
theorem betweenSubgrad_eq_betweenSubgrad₀ {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ v, sizes v = m) {γ : BlockVec s p} (hγ : Pairwise (fun k l ↦ γ k ≠ γ l)) :
    betweenSubgrad (m := m) sizes γ = betweenSubgrad₀ (collapseOp (m := m) sizes γ) := by
  rw [betweenSubgrad_def, betweenSubgrad₀_def]; congr 1; ext q
  simp only [mem_activePairs_iff sizes hsum, Finset.mem_filter, collapseOp_apply sizes hsum]
  exact and_congr_right fun _ ↦
    ⟨fun hne h ↦ hne (by_contra fun hk ↦ hγ hk h), fun hne h ↦ hne (congrArg γ h)⟩
private lemma pairNorm_subdiff_le {m p : ℕ} {i j : Fin m} {β₀ g : BlockVec m p}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p)) (fun β ↦ (pairNorm i j β : EReal)) β₀)
    (h : BlockVec m p) : ‖β₀ i - β₀ j‖ + ⟪h, g⟫_ℝ ≤ ‖(β₀ i - β₀ j) + (h i - h j)‖ := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  have h' := hg (β₀ + h)
  rw [add_sub_cancel_left, innerₗ_apply_apply, pairNorm_apply, pairNorm_apply] at h'
  rwa [show (β₀ + h) i - (β₀ + h) j = (β₀ i - β₀ j) + (h i - h j) from by
    simp only [PiLp.add_apply]; abel] at h'
private lemma mem_subdiff_pairNorm_coord {m p : ℕ} {i j : Fin m} {β₀ g : BlockVec m p}
    (hij : i ≠ j)
    (hle : ∀ h : BlockVec m p, ‖β₀ i - β₀ j‖ + ⟪h, g⟫_ℝ ≤ ‖(β₀ i - β₀ j) + (h i - h j)‖) :
    (∀ k : Fin m, k ≠ i → k ≠ j → g k = 0) ∧ g j = -g i := by
  refine ⟨fun k hki hkj ↦ ?_, ?_⟩
  · have h1 := hle (blockEmbed k (g k))
    simp only [blockEmbed_apply_of_ne hki.symm, blockEmbed_apply_of_ne hkj.symm, sub_zero,
      add_zero, inner_blockEmbed_left, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (g k)]) (norm_nonneg _))
  · have h1 := hle (blockEmbed i (g i + g j) + blockEmbed j (g i + g j))
    have hin : ⟪blockEmbed i (g i + g j) + blockEmbed j (g i + g j), g⟫_ℝ = ‖g i + g j‖ ^ 2 := by
      rw [inner_add_left, inner_blockEmbed_left, inner_blockEmbed_left, ← inner_add_right,
        real_inner_self_eq_norm_sq]
    have hdiff : (blockEmbed i (g i + g j) + blockEmbed j (g i + g j)) i -
        (blockEmbed i (g i + g j) + blockEmbed j (g i + g j)) j = 0 := by
      simp [PiLp.add_apply, blockEmbed_apply_of_ne hij, blockEmbed_apply_of_ne hij.symm]
    rw [hin, hdiff, add_zero] at h1
    exact eq_neg_of_add_eq_zero_right
      (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (g i + g j)]) (norm_nonneg _)))

/-- Subdifferential of `pairNorm i j` at `β₀` when `β₀ i ≠ β₀ j`. -/
theorem lemma_subdifferential_vecfuse_ne {m p : ℕ} {i j : Fin m} {β₀ : BlockVec m p}
    (hne : β₀ i ≠ β₀ j) :
    TauCeti.subdifferential (innerₗ (BlockVec m p)) (fun β ↦ (pairNorm i j β : EReal)) β₀ =
      {blockEmbed i (‖β₀ i - β₀ j‖⁻¹ • (β₀ i - β₀ j)) -
        blockEmbed j (‖β₀ i - β₀ j‖⁻¹ • (β₀ i - β₀ j))} := by
  let d : EuclideanSpace ℝ (Fin p) := β₀ i - β₀ j
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let u : EuclideanSpace ℝ (Fin p) := ‖d‖⁻¹ • d
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd_pos.ne']
  have hud : ⟪u, d⟫_ℝ = ‖d‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hd_pos.ne', one_mul]
  let g₀ : BlockVec m p := blockEmbed i u - blockEmbed j u
  have hg₀_mem : g₀ ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
      (fun β ↦ (pairNorm i j β : EReal)) β₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro β
    rw [innerₗ_apply_apply, pairNorm_apply, pairNorm_apply]
    have hcs : ⟪u, β i - β j⟫_ℝ ≤ ‖β i - β j‖ :=
      (real_inner_le_norm _ _).trans_eq (by rw [hu_norm, one_mul])
    have hc1 : ⟪β i - β₀ i, u⟫_ℝ = ⟪u, β i - β₀ i⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪β j - β₀ j, u⟫_ℝ = ⟪u, β j - β₀ j⟫_ℝ := real_inner_comm _ _
    have hid : ⟪β - β₀, g₀⟫_ℝ = ⟪u, β i - β j⟫_ℝ - ⟪u, d⟫_ℝ := by
      simp only [g₀, inner_sub_right, inner_blockEmbed_right, PiLp.sub_apply, d]
      rw [hc1, hc2, inner_sub_right, inner_sub_right]; ring
    rw [hid, hud]; linarith
  ext g; rw [Set.mem_singleton_iff]; constructor
  · intro hg; have hle := pairNorm_subdiff_le hg; have hij : i ≠ j := fun h ↦ hne (congrArg β₀ h)
    obtain ⟨hzero, hgj⟩ := mem_subdiff_pairNorm_coord hij hle
    have hgi_ge : ‖d‖ ≤ ⟪d, g i⟫_ℝ := by
      have h1 := hle (-(blockEmbed i d))
      simp only [PiLp.neg_apply, blockEmbed_apply_self, blockEmbed_apply_of_ne hij.symm, neg_zero,
        sub_zero, d, add_neg_cancel, norm_zero, inner_neg_left, inner_blockEmbed_left] at h1
      linarith
    have hugi : 1 ≤ ⟪u, g i⟫_ℝ := by
      rw [← show ‖d‖⁻¹ * ⟪d, g i⟫_ℝ = ⟪u, g i⟫_ℝ from by rw [← real_inner_smul_left]]
      calc 1 = ‖d‖⁻¹ * ‖d‖ := (inv_mul_cancel₀ hd_pos.ne').symm
        _ ≤ ‖d‖⁻¹ * ⟪d, g i⟫_ℝ := mul_le_mul_of_nonneg_left hgi_ge (inv_nonneg.2 hd_pos.le)
    have hgi_le : ⟪u, g i⟫_ℝ ≤ 1 := by
      have h1 := hle (blockEmbed i u)
      have hnorm_du : ‖d + u‖ = ‖d‖ + 1 := by
        rw [show d + u = (1 + ‖d‖⁻¹) • d by simp [u, add_smul], norm_smul,
          Real.norm_of_nonneg (by positivity), add_mul, one_mul, inv_mul_cancel₀ hd_pos.ne']
      simp only [blockEmbed_apply_self, blockEmbed_apply_of_ne hij.symm, sub_zero,
        inner_blockEmbed_left] at h1
      change ‖d‖ + ⟪u, g i⟫_ℝ ≤ ‖d + u‖ at h1; linarith
    let v : EuclideanSpace ℝ (Fin p) := g i - u
    have huv : ⟪u, v⟫_ℝ = 0 := by
      simp only [v, inner_sub_right, show ⟪u, g i⟫_ℝ = 1 by linarith,
        real_inner_self_eq_norm_sq, hu_norm]; norm_num
    have hdv : ⟪d, v⟫_ℝ = 0 := by
      rw [show d = ‖d‖ • u by simp [u, smul_smul, hd_pos.ne'], real_inner_smul_left, huv, mul_zero]
    have hvgi : ⟪v, g i⟫_ℝ = ‖v‖ ^ 2 := by
      rw [show g i = u + v by simp [v], inner_add_right, (real_inner_comm u v).trans huv, zero_add,
        real_inner_self_eq_norm_sq]
    have hstep := hle (blockEmbed i (‖d‖ • v))
    simp only [blockEmbed_apply_self, blockEmbed_apply_of_ne hij.symm, sub_zero,
      inner_blockEmbed_left, real_inner_smul_left, hvgi] at hstep
    change ‖d‖ + ‖d‖ * ‖v‖ ^ 2 ≤ ‖d + ‖d‖ • v‖ at hstep
    have hpos_lhs : 0 ≤ ‖d‖ + ‖d‖ * ‖v‖ ^ 2 := by positivity
    have hsq1 : (‖d‖ + ‖d‖ * ‖v‖ ^ 2) ^ 2 ≤ ‖d + ‖d‖ • v‖ ^ 2 := by
      nlinarith [norm_nonneg (d + ‖d‖ • v)]
    have hsq2 : ‖d + ‖d‖ • v‖ ^ 2 = ‖d‖ ^ 2 + ‖d‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        hdv, (real_inner_comm d v).trans hdv, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]; ring
    have hv0 : ‖v‖ = 0 := by
      have hle0 : ‖v‖ ^ 2 + ‖v‖ ^ 4 ≤ 0 :=
        le_of_mul_le_mul_left (by nlinarith) (sq_pos_of_pos hd_pos)
      nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
    have hgi_eq : g i = u := sub_eq_zero.1 (norm_eq_zero.1 hv0)
    ext k r; simp only [PiLp.sub_apply]
    by_cases hki : k = i
    · subst hki; simp [blockEmbed_apply_of_ne hij, hgi_eq, u, d]
    · by_cases hkj : k = j
      · subst hkj; simp [blockEmbed_apply_of_ne hki, hgj, hgi_eq, u, d]
      · simp [blockEmbed_apply_of_ne hki, blockEmbed_apply_of_ne hkj, hzero k hki hkj]
  · rintro rfl; exact hg₀_mem

/-- Subdifferential of `pairNorm i j` at `β₀` when `β₀ i = β₀ j`. -/
theorem lemma_subdifferential_vecfuse_eq {m p : ℕ} {i j : Fin m} {β₀ : BlockVec m p}
    (heq : β₀ i = β₀ j) :
    TauCeti.subdifferential (innerₗ (BlockVec m p)) (fun β ↦ (pairNorm i j β : EReal)) β₀ =
      activeSubdiffSet i j := by
  ext g; rw [TauCeti.mem_subdifferential_coe_iff, mem_activeSubdiffSet_iff]; constructor
  · intro hg; rw [← TauCeti.mem_subdifferential_coe_iff] at hg
    have hle := pairNorm_subdiff_le hg
    by_cases hij : i = j
    · subst hij; refine ⟨0, by norm_num, ?_⟩; ext k r
      have h1 := hle (blockEmbed k (g k))
      simp only [sub_self, norm_zero, zero_add, add_zero, inner_blockEmbed_left,
        real_inner_self_eq_norm_sq] at h1
      simp [norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (g k)]) (norm_nonneg _))]
    · obtain ⟨hzero, hgj⟩ := mem_subdiff_pairNorm_coord hij hle
      have hnorm : ‖g i‖ ≤ 1 := by
        have h1 := hle (blockEmbed i (g i))
        simp only [heq, sub_self, norm_zero, zero_add, blockEmbed_apply_self,
          blockEmbed_apply_of_ne (Ne.symm hij), inner_blockEmbed_left,
          real_inner_self_eq_norm_sq] at h1
        rw [sub_zero] at h1
        rcases eq_or_lt_of_le (norm_nonneg (g i)) with h0 | hpos
        · rw [← h0]; norm_num
        · exact le_of_mul_le_mul_right (by linarith) hpos
      refine ⟨g i, hnorm, ?_⟩; ext k r; simp only [PiLp.sub_apply]
      by_cases hki : k = i
      · subst hki; simp [blockEmbed_apply_of_ne hij]
      · by_cases hkj : k = j
        · subst hkj; simp [blockEmbed_apply_of_ne hki, hgj]
        · simp [blockEmbed_apply_of_ne hki, blockEmbed_apply_of_ne hkj, hzero k hki hkj]
  · rintro ⟨α, hα, rfl⟩ β
    rw [innerₗ_apply_apply, pairNorm_apply, pairNorm_apply, heq, sub_self, norm_zero, zero_add]
    have hc1 : ⟪β i - β₀ i, α⟫_ℝ = ⟪α, β i - β₀ i⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪β j - β₀ j, α⟫_ℝ = ⟪α, β j - β₀ j⟫_ℝ := real_inner_comm _ _
    have hid : ⟪β - β₀, blockEmbed i α - blockEmbed j α⟫_ℝ = ⟪α, β i - β j⟫_ℝ := by
      simp only [inner_sub_right, inner_blockEmbed_right, PiLp.sub_apply]
      rw [hc1, hc2, inner_sub_right, inner_sub_right, heq]; ring
    rw [hid]; calc ⟪α, β i - β j⟫_ℝ ≤ ‖α‖ * ‖β i - β j‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖β i - β j‖ := mul_le_mul_of_nonneg_right hα (norm_nonneg _)
      _ = ‖β i - β j‖ := one_mul _

/-- Piecewise subdifferential of `pairNorm i j` at `β₀`. -/
theorem lemma_subdifferential_vecfuse {m p : ℕ} (i j : Fin m) (β₀ : BlockVec m p) :
    TauCeti.subdifferential (innerₗ (BlockVec m p)) (fun β ↦ (pairNorm i j β : EReal)) β₀ =
      if β₀ i = β₀ j then activeSubdiffSet i j
      else {blockEmbed i (‖β₀ i - β₀ j‖⁻¹ • (β₀ i - β₀ j)) -
        blockEmbed j (‖β₀ i - β₀ j‖⁻¹ • (β₀ i - β₀ j))} := by
  by_cases h : β₀ i = β₀ j
  · rw [ite_eq_left h]; exact lemma_subdifferential_vecfuse_eq h
  · rw [ite_eq_right h]; exact lemma_subdifferential_vecfuse_ne h
theorem mem_subdifferential_pairPenalty_iff {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {β₀ g : BlockVec m p} :
    g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
        (fun β ↦ (pairPenalty lam β : EReal)) β₀ ↔
      ∃ ξ : Fin m × Fin m → BlockVec m p,
        (∀ q ∈ orderedPairs m, ξ q ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
          (fun β ↦ (pairNorm q.1 q.2 β : EReal)) β₀) ∧
        g = ∑ q ∈ orderedPairs m, lam q.1 q.2 • ξ q := by
  have hsum : TauCeti.subdifferential (innerₗ (BlockVec m p))
      (fun β ↦ (pairPenalty lam β : EReal)) β₀ =
      {u : BlockVec m p | ∃ ξ : Fin m × Fin m → BlockVec m p,
        (∀ q ∈ orderedPairs m, ξ q ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
          (fun β ↦ (pairNorm q.1 q.2 β : EReal)) β₀) ∧
        u = ∑ q ∈ orderedPairs m, lam q.1 q.2 • ξ q} := by
    simpa [pairPenalty_def] using Optimization.subdifferential_innerₗ_finset_sum_mul
      (orderedPairs m) (fun q hq ↦ hlam q.1 q.2 (mem_orderedPairs.1 hq))
      (fun q _ ↦ convexOn_pairNorm q.1 q.2) (fun q _ ↦ (continuous_pairNorm q.1 q.2).continuousAt)
  rw [hsum]; rfl
theorem mem_subdifferential_pvfLinearObj_iff {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {w : Fin m → ℝ}
    {lam : Fin m → Fin m → ℝ} (hw : ∀ u, 0 ≤ w u) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {β₀ g : BlockVec m p} : g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
        (fun β ↦ (pvfLinearObj X Y w lam β : EReal)) β₀ ↔
      ∃ v ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
          (fun β ↦ (pairPenalty lam β : EReal)) β₀, g = WithLp.toLp 2 (fun u ↦
          (2 * w u) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (β₀ u) - Y u)) + v := by
  have hsub := subdifferential_add_of_hasGradientAt (convexOn_pvfSmoothLoss X Y hw)
    (convexOn_pairPenalty hlam) (hasGradientAt_pvfSmoothLoss X Y w β₀)
    (continuous_pairPenalty lam).continuousAt
  change g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
    (fun β ↦ ((pvfSmoothLoss X Y w β + pairPenalty lam β : ℝ) : EReal)) β₀ ↔ _
  rw [hsub, Set.mem_add]; simp only [Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, heq.symm⟩, fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, heq.symm⟩⟩
theorem isMinOn_pvfLinearObj_iff {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {w : Fin m → ℝ}
    {lam : Fin m → Fin m → ℝ} (hw : ∀ u, 0 ≤ w u) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {βHat : BlockVec m p} : IsMinOn (pvfLinearObj X Y w lam) Set.univ βHat ↔
      -WithLp.toLp 2 (fun u ↦
          (2 * w u) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (βHat u) - Y u)) ∈
        TauCeti.subdifferential (innerₗ (BlockVec m p))
          (fun β ↦ (pairPenalty lam β : EReal)) βHat := by
  rw [proposition_kkt, mem_subdifferential_pvfLinearObj_iff X Y hw hlam]
  exact ⟨fun ⟨v, hv, h0⟩ ↦ (eq_neg_of_add_eq_zero_right h0.symm) ▸ hv, fun h ↦ ⟨_, h, by simp⟩⟩
theorem isMinOn_unweightedPvfObj_iff {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l)
    {βHat : BlockVec m p} : IsMinOn (unweightedPvfObj X Y l) Set.univ βHat ↔
      -(2 • (gramOp X βHat - (blockDesignOp X).adjoint Y)) ∈
        TauCeti.subdifferential (innerₗ (BlockVec m p))
          (fun β ↦ (pairPenalty (fun _ _ ↦ l) β : EReal)) βHat := by
  have heq : -(2 • (gramOp X βHat - (blockDesignOp X).adjoint Y)) = -WithLp.toLp 2 (fun u ↦
      (2 * (1 : ℝ)) • (X u).transpose.toEuclideanLin ((X u).toEuclideanLin (βHat u) - Y u)) := by
    congr 1; ext u i; simp only [PiLp.smul_apply, PiLp.sub_apply, gramOp_apply,
      adjoint_blockDesignOp_apply, ← smul_eq_mul, smul_assoc]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]
  rw [show unweightedPvfObj X Y l = pvfLinearObj X Y (fun _ ↦ 1) (fun _ _ ↦ l) from rfl,
    isMinOn_pvfLinearObj_iff X Y (fun _ ↦ zero_le_one) (fun _ _ _ ↦ hl), ← heq]
theorem mem_subdifferential_gpvfObj_iff {m p : ℕ} {n : Fin m → ℕ} {ρ : RespVec n → RespVec n → ℝ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {lam : Fin m → Fin m → ℝ}
    (hρ_conv : ConvexOn ℝ Set.univ (fun η ↦ ρ Y η)) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {β₀ g : BlockVec m p} {gη : RespVec n}
    (hρ_grad : HasGradientAt (fun η ↦ ρ Y η) gη (blockDesignOp X β₀)) :
    g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p)) (fun β ↦ (gpvfObj ρ X Y lam β : EReal)) β₀ ↔
      ∃ v ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
          (fun β ↦ (pairPenalty lam β : EReal)) β₀, g = (blockDesignOp X).adjoint gη + v := by
  have hgrad : HasGradientAt (fun β : BlockVec m p ↦ ρ Y (blockDesignOp X β))
      ((blockDesignOp X).adjoint gη) β₀ := by
    have hd_eq : InnerProductSpace.toDual ℝ (BlockVec m p) ((blockDesignOp X).adjoint gη) =
        (InnerProductSpace.toDual ℝ (RespVec n) gη).comp
          (blockDesignOp X).toContinuousLinearMap := by
      ext h; change ⟪(blockDesignOp X).adjoint gη, h⟫_ℝ = ⟪gη, blockDesignOp X h⟫_ℝ
      exact LinearMap.adjoint_inner_left _ _ _
    rw [hasGradientAt_iff_hasFDerivAt, hd_eq]
    exact hρ_grad.hasFDerivAt.comp β₀ (blockDesignOp X).toContinuousLinearMap.hasFDerivAt
  have hconv : ConvexOn ℝ Set.univ (fun β : BlockVec m p ↦ ρ Y (blockDesignOp X β)) := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
    simpa [map_add, map_smul] using hρ_conv.2 (Set.mem_univ (blockDesignOp X β₁))
      (Set.mem_univ (blockDesignOp X β₂)) ha hb hab
  have hsub := subdifferential_add_of_hasGradientAt hconv (convexOn_pairPenalty hlam) hgrad
    (continuous_pairPenalty lam).continuousAt
  change g ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
    (fun β ↦ ((ρ Y (blockDesignOp X β) + pairPenalty lam β : ℝ) : EReal)) β₀ ↔ _
  rw [hsub, Set.mem_add]; simp only [Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, heq.symm⟩, fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, heq.symm⟩⟩
theorem isMinOn_gpvfObj_iff {m p : ℕ} {n : Fin m → ℕ} {ρ : RespVec n → RespVec n → ℝ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) {lam : Fin m → Fin m → ℝ}
    (hρ_conv : ConvexOn ℝ Set.univ (fun η ↦ ρ Y η))
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {βHat : BlockVec m p} {gη : RespVec n}
    (hρ_grad : HasGradientAt (fun η ↦ ρ Y η) gη (blockDesignOp X βHat)) :
    IsMinOn (gpvfObj ρ X Y lam) Set.univ βHat ↔
      -((blockDesignOp X).adjoint gη) ∈ TauCeti.subdifferential (innerₗ (BlockVec m p))
        (fun β ↦ (pairPenalty lam β : EReal)) βHat := by
  rw [proposition_kkt, mem_subdifferential_gpvfObj_iff X Y hρ_conv hlam hρ_grad]
  exact ⟨fun ⟨v, hv, h0⟩ ↦ (eq_neg_of_add_eq_zero_right h0.symm) ▸ hv, fun h ↦ ⟨_, h, by simp⟩⟩

/-- Equivalence between recovering the true partition and factoring through `collapseOp`. -/
theorem lemma_A_hat_gamma {m s p : ℕ} (sizes : Fin s → ℕ) (hpos : ∀ u, 0 < sizes u)
    (hsum : ∑ u, sizes u = m) {β₀ βHat : BlockVec m p} {γ₀ : BlockVec s p}
    (hβ₀ : β₀ = collapseOp sizes γ₀) (hγ₀ : Pairwise (fun k l ↦ γ₀ k ≠ γ₀ l)) :
    (∀ i j : Fin m, i < j → (βHat i = βHat j ↔ β₀ i = β₀ j)) ↔ ∃ γHat : BlockVec s p,
      βHat = collapseOp sizes γHat ∧ Pairwise (fun k l ↦ γHat k ≠ γHat l) := by
  have hidx_eq : ∀ i j : Fin m, β₀ i = β₀ j ↔ groupIdx sizes hsum i = groupIdx sizes hsum j := by
    intro i j; rw [hβ₀, collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
    exact ⟨fun h ↦ by_contra fun hne ↦ hγ₀ hne h, fun h ↦ congrArg γ₀ h⟩
  constructor
  · intro hrecover
    have hall : ∀ i j : Fin m, βHat i = βHat j ↔ β₀ i = β₀ j := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact hrecover i j hij
      · simp
      · have h := hrecover j i hij; exact ⟨fun e ↦ (h.1 e.symm).symm, fun e ↦ (h.2 e.symm).symm⟩
    let rep : Fin s → Fin m := fun u ↦ ⟨groupStart sizes u, by
      have := groupStart_add_sizes_le_sum sizes u; have := hpos u; rw [hsum] at *; omega⟩
    refine ⟨WithLp.toLp 2 (fun u ↦ βHat (rep u)), PiLp.ext fun i ↦ ?_, fun k l hkl heq ↦ ?_⟩
    · rw [collapseOp_apply sizes hsum]
      exact (hall i (rep (groupIdx sizes hsum i))).2
        ((hidx_eq _ _).2 (groupIdx_mk_groupStart sizes hsum (hpos _)).symm)
    · have h0 := (hall (rep k) (rep l)).1 heq
      rw [hidx_eq, groupIdx_mk_groupStart sizes hsum (hpos k),
        groupIdx_mk_groupStart sizes hsum (hpos l)] at h0; exact hkl h0
  · rintro ⟨γHat, rfl, hγHat⟩ i j _
    rw [hidx_eq, collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
    exact ⟨fun h ↦ by_contra fun hne ↦ hγHat hne h, fun h ↦ congrArg γHat h⟩

/-- Image of `sameGroupSubdiffSum sizes` under `(collapseOp sizes).adjoint` is `{0}`. -/
theorem lemma_remove_sets_vecfuse {m s p : ℕ} (sizes : Fin s → ℕ) :
    (collapseOp sizes).adjoint '' sameGroupSubdiffSum (m := m) (p := p) sizes = {0} := by
  ext y; rw [Set.mem_image, Set.mem_singleton_iff]; constructor
  · rintro ⟨z, hz, rfl⟩; obtain ⟨α, _, rfl⟩ := mem_sameGroupSubdiffSum_iff.1 hz
    rw [map_sum]; refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨u, hq1, hq2⟩ := ((mem_inactivePairs sizes).1 hq).2; ext v r
    rw [map_sub, PiLp.sub_apply, adjoint_collapseOp_blockEmbed, adjoint_collapseOp_blockEmbed]
    by_cases hvu : v = u
    · subst hvu; simp [hq1, hq2]
    · simp [Finset.disjoint_left.1 (disjoint_groupMembers (m := m) sizes (Ne.symm hvu)) hq1,
        Finset.disjoint_left.1 (disjoint_groupMembers (m := m) sizes (Ne.symm hvu)) hq2]
  · rintro rfl; exact ⟨0, zero_mem_sameGroupSubdiffSum sizes, map_zero _⟩
theorem lemma_orthogonal_vecfuse_block {m s p : ℕ} (sizes : Fin s → ℕ) (u : Fin s) :
    (collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ blockContrastOp sizes u = 0 := by
  ext δ v r; simp only [LinearMap.comp_apply, LinearMap.zero_apply, PiLp.zero_apply]
  by_cases hle : groupStart sizes u + sizes u ≤ m
  · rw [blockContrastOp_apply sizes u hle, map_sum, piLp_sum_apply, piLp_sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_; have ha := a.isLt
    have ha1 : (⟨groupStart sizes u + a.val, by omega⟩ : Fin m) ∈ groupMembers sizes u := by
      simp only [mem_groupMembers]; exact ⟨by omega, by omega⟩
    have ha2 : (⟨groupStart sizes u + a.val + 1, by omega⟩ : Fin m) ∈ groupMembers sizes u := by
      simp only [mem_groupMembers]; exact ⟨by omega, by omega⟩
    have hsub : ((collapseOp (m := m) sizes).adjoint
        (blockEmbed (m := m) ⟨groupStart sizes u + a.val, by omega⟩ (δ a) -
          blockEmbed (m := m) ⟨groupStart sizes u + a.val + 1, by omega⟩ (δ a)) v) = 0 := by
      rw [map_sub, PiLp.sub_apply, adjoint_collapseOp_blockEmbed, adjoint_collapseOp_blockEmbed]
      by_cases hvu : v = u
      · subst hvu; rw [ite_eq_left ha1, ite_eq_left ha2, sub_self]
      · rw [ite_eq_right (Finset.disjoint_left.1 (disjoint_groupMembers (m := m) sizes
          (Ne.symm hvu)) ha1), ite_eq_right (Finset.disjoint_left.1
          (disjoint_groupMembers (m := m) sizes (Ne.symm hvu)) ha2), sub_self]
    exact (congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z r) hsub).trans (by simp)
  · rw [blockContrastOp, dite_eq_right hle, LinearMap.zero_apply, map_zero]; simp

/-- Orthogonality `Aᵀ B = 0` between `collapseOp sizes` and `contrastOp s₀ sizes`. -/
theorem lemma_orthogonal_vecfuse {m s p : ℕ} (s₀ : ℕ) (sizes : Fin s → ℕ) :
    (collapseOp (m := m) (p := p) sizes).adjoint ∘ₗ contrastOp s₀ sizes = 0 := by
  ext δ v r; simp only [LinearMap.comp_apply, LinearMap.zero_apply, PiLp.zero_apply,
    contrastOp_apply, map_sum, piLp_sum_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_; split_ifs
  · simpa using congrArg (fun f ↦ f (δ u) v r) (lemma_orthogonal_vecfuse_block (m := m) sizes u)
  · simp
private lemma sum_fin_groupMembers {M : Type*} [AddCommMonoid M] {m s : ℕ} (sizes : Fin s → ℕ)
    (u : Fin s) (hle : groupStart sizes u + sizes u ≤ m) (idx : ℕ → Fin m)
    (hidx : ∀ {t : ℕ} (ht : t < sizes u), idx t = ⟨groupStart sizes u + t, by omega⟩)
    (f : Fin m → M) : ∑ b : Fin (sizes u), f (idx b.val) = ∑ j ∈ groupMembers sizes u, f j := by
  refine Finset.sum_bij (fun b _ ↦ idx b.val) (fun b _ ↦ ?_) (fun b₁ _ b₂ _ hb ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · have hb := b.isLt; rw [hidx hb]; simp only [mem_groupMembers]; exact ⟨by omega, by omega⟩
  · rw [hidx b₁.isLt, hidx b₂.isLt] at hb
    exact Fin.ext (by have hv := congrArg Fin.val hb; simp only at hv; omega)
  · rw [mem_groupMembers] at hj
    exact ⟨⟨j.val - groupStart sizes u, by omega⟩, Finset.mem_univ _,
      by rw [hidx (by omega)]; exact Fin.ext (by simp; omega)⟩
private lemma blockContrastOp_prefix_telescope {m s p : ℕ} (sizes : Fin s → ℕ) (u : Fin s)
    (hle : groupStart sizes u + sizes u ≤ m) (hpos : 0 < sizes u) (z : BlockVec m p)
    (hzu : ∑ j ∈ groupMembers sizes u, z j = 0) :
    blockContrastOp sizes u (WithLp.toLp 2 fun a : Fin (sizes u - 1) ↦
      ∑ b : Fin (a.val + 1), z ⟨groupStart sizes u + b.val, by omega⟩) =
      ∑ j ∈ groupMembers sizes u, blockEmbed j (z j) := by
  let idx : ℕ → Fin m := fun t ↦ if ht : t < sizes u then ⟨groupStart sizes u + t, by omega⟩
    else ⟨groupStart sizes u, by omega⟩
  have hidx_lt : ∀ {t : ℕ} (ht : t < sizes u), idx t = ⟨groupStart sizes u + t, by omega⟩ :=
    fun ht ↦ dite_eq_left ht
  rw [blockContrastOp_apply sizes u hle]
  have h1 : ∀ a : Fin (sizes u - 1),
      (blockEmbed (m := m) ⟨groupStart sizes u + a.val, by omega⟩
          (WithLp.toLp 2 (fun a : Fin (sizes u - 1) ↦
            ∑ b : Fin (a.val + 1), z ⟨groupStart sizes u + b.val, by omega⟩) a) -
        blockEmbed (m := m) ⟨groupStart sizes u + a.val + 1, by omega⟩
          (WithLp.toLp 2 (fun a : Fin (sizes u - 1) ↦
            ∑ b : Fin (a.val + 1), z ⟨groupStart sizes u + b.val, by omega⟩) a)) =
        ∑ b : Fin (sizes u), if b.val ≤ a.val then
          (blockEmbed (idx a.val) (z (idx b.val)) - blockEmbed (idx (a.val + 1)) (z (idx b.val)))
        else 0 := by
    intro a; have ha := a.isLt
    rw [PiLp.toLp_apply, map_sum, map_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter (p := fun b : Fin (sizes u) ↦ b.val ≤ a.val)]
    refine Finset.sum_bij (fun b _ ↦ ⟨b.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp; omega⟩)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb ↦ ⟨⟨b.val, by simp at hb; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun b _ ↦ ?_
    have hb := b.isLt
    rw [show (⟨groupStart sizes u + a.val, by omega⟩ : Fin m) = idx a.val from
          (hidx_lt (by omega)).symm,
      show (⟨groupStart sizes u + a.val + 1, by omega⟩ : Fin m) = idx (a.val + 1) from by
        rw [hidx_lt (by omega)]; ext; simp; omega,
      show (⟨groupStart sizes u + b.val, by omega⟩ : Fin m) = idx b.val from
        (hidx_lt (by omega)).symm]
  simp_rw [h1]; rw [Finset.sum_comm]
  have htele : ∀ b : Fin (sizes u), (∑ a : Fin (sizes u - 1), if b.val ≤ a.val then
        blockEmbed (idx a.val) (z (idx b.val)) - blockEmbed (idx (a.val + 1)) (z (idx b.val))
        else 0) = blockEmbed (idx b.val) (z (idx b.val)) -
        blockEmbed (idx (sizes u - 1)) (z (idx b.val)) := by
    intro b
    have hico : (∑ a : Fin (sizes u - 1), if b.val ≤ a.val then
        blockEmbed (idx a.val) (z (idx b.val)) - blockEmbed (idx (a.val + 1)) (z (idx b.val))
        else 0) = ∑ a ∈ Finset.Ico b.val (sizes u - 1),
          (blockEmbed (idx a) (z (idx b.val)) - blockEmbed (idx (a + 1)) (z (idx b.val))) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun a _ ↦ a.val) (fun a ha ↦ Finset.mem_Ico.2
        ⟨(Finset.mem_filter.1 ha).2, a.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_Ico.1 ha).2⟩, Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_Ico.1 ha).1⟩, rfl⟩) fun _ _ ↦ rfl
    rw [hico]; by_cases hbn : b.val ≤ sizes u - 1
    · exact sum_Ico_sub (fun t ↦ blockEmbed (idx t) (z (idx b.val))) hbn
    · simp [show b.val = sizes u - 1 by omega]
  simp_rw [htele, Finset.sum_sub_distrib, ← map_sum]
  rw [sum_fin_groupMembers sizes u hle idx hidx_lt z, hzu, map_zero, sub_zero]
  exact sum_fin_groupMembers sizes u hle idx hidx_lt (fun j ↦ blockEmbed j (z j))

/-- Exact equality `ker (collapseOp sizes).adjoint = range (contrastOp s₀ sizes)`. -/
theorem ker_adjoint_collapseOp_eq_range_contrastOp {m s p s₀ : ℕ} {sizes : Fin s → ℕ}
    (hpart : IsContiguousPartition (m := m) s₀ sizes) :
    LinearMap.ker (collapseOp (m := m) (p := p) sizes).adjoint =
      LinearMap.range (contrastOp s₀ sizes) := by
  refine le_antisymm ?_ fun z ⟨δ, hδ⟩ ↦ ?_
  · intro z hz; rw [LinearMap.mem_ker] at hz
    let δ : PiLp 2 (fun u : Fin s ↦
        PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p))) :=
      WithLp.toLp 2 (fun u ↦ WithLp.toLp 2 (fun a : Fin (sizes u - 1) ↦
        ∑ b : Fin (a.val + 1), z ⟨groupStart sizes u + b.val, by
          have := groupStart_add_sizes_le_sum sizes u; rw [hpart.sum_eq] at this; omega⟩))
    refine ⟨δ, ?_⟩; rw [contrastOp_eq_sum_all hpart]
    have htele : ∀ u : Fin s, blockContrastOp (m := m) sizes u (δ u) =
        ∑ j ∈ groupMembers sizes u, blockEmbed j (z j) := fun u ↦
      blockContrastOp_prefix_telescope sizes u
        (hpart.sum_eq ▸ groupStart_add_sizes_le_sum sizes u) (hpart.pos u) z
        (by simpa [adjoint_collapseOp_apply] using congrArg (fun w : BlockVec s p ↦ w u) hz)
    simp_rw [htele]; rw [← Finset.sum_biUnion (fun u _ v _ huv ↦ disjoint_groupMembers sizes huv)]
    have huniv : Finset.univ.biUnion (groupMembers (m := m) sizes) = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨groupIdx sizes hpart.sum_eq i, mem_groupMembers_groupIdx sizes hpart.sum_eq i⟩
    rw [huniv, sum_blockEmbed]
  · rw [LinearMap.mem_ker, ← hδ, ← LinearMap.comp_apply, lemma_orthogonal_vecfuse,
      LinearMap.zero_apply]

/-- Orthogonal characterization `LinearMap.range (contrastOp s₀ sizes) = (range (collapseOp))ᗮ`. -/
theorem range_contrastOp_eq_orthogonal {m s p s₀ : ℕ} {sizes : Fin s → ℕ}
    (hpart : IsContiguousPartition (m := m) s₀ sizes) :
    LinearMap.range (contrastOp (m := m) (p := p) s₀ sizes) =
      (LinearMap.range (collapseOp sizes))ᗮ := by
  rw [LinearMap.orthogonal_range]; exact (ker_adjoint_collapseOp_eq_range_contrastOp hpart).symm

/-- Between-group sum `∑_{(i, j) ∈ V_k × V_l} (E_i - E_j)` has range inside `range (collapseOp)`. -/
theorem lemma_remove_vector_vecfuse {m s p : ℕ} (sizes : Fin s → ℕ) (k l : Fin s) :
    LinearMap.range (∑ i ∈ groupMembers sizes k, ∑ j ∈ groupMembers sizes l,
      (blockEmbed (m := m) (p := p) i - blockEmbed j)) ≤ LinearMap.range (collapseOp sizes) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨PiLp.single 2 k (((groupMembers (m := m) sizes l).card : ℝ) • v) -
      PiLp.single 2 l (((groupMembers (m := m) sizes k).card : ℝ) • v), ?_⟩
  rw [map_sub, collapseOp_single, collapseOp_single]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Finset.sum_sub_distrib]
  have h1 : (∑ i ∈ groupMembers (m := m) sizes k, ∑ _ ∈ groupMembers (m := m) sizes l,
      blockEmbed (m := m) (p := p) i v) =
      ∑ i ∈ groupMembers (m := m) sizes k,
        blockEmbed i (((groupMembers (m := m) sizes l).card : ℝ) • v) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
  have h2 : (∑ _ ∈ groupMembers (m := m) sizes k, ∑ j ∈ groupMembers (m := m) sizes l,
      blockEmbed (m := m) (p := p) j v) =
      ∑ j ∈ groupMembers (m := m) sizes l,
        blockEmbed j (((groupMembers (m := m) sizes k).card : ℝ) • v) := by
    rw [Finset.sum_comm (s := groupMembers (m := m) sizes k) (t := groupMembers (m := m) sizes l)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
  rw [← h1, ← h2]

/-- Minkowski sum of closed zero-centered balls equals the closed ball of the sum of radii. -/
theorem finset_sum_closedBall_zero {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∑ i ∈ s, Metric.closedBall (0 : E) (r i) = Metric.closedBall (0 : E) (∑ i ∈ s, r i) := by
  ext x; rw [mem_finset_sum_set_iff, Metric.mem_closedBall, dist_zero_right]; constructor
  · rintro ⟨f, hf, rfl⟩
    exact (norm_sum_le s f).trans (Finset.sum_le_sum fun i hi ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hf i hi)
  · intro hx; by_cases hR0 : ∑ i ∈ s, r i = 0
    · have hx0 : x = 0 := norm_eq_zero.1 (le_antisymm (hx.trans_eq hR0) (norm_nonneg x))
      exact ⟨fun _ ↦ 0, fun i hi ↦ by simp [Metric.mem_closedBall, hr i hi], by simp [hx0]⟩
    · have hR_pos : 0 < ∑ i ∈ s, r i := lt_of_le_of_ne (Finset.sum_nonneg hr) (Ne.symm hR0)
      let R := ∑ i ∈ s, r i; refine ⟨fun i ↦ (r i / R) • x, fun i hi ↦ ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (hr i hi) hR_pos.le)]
        calc (r i / R) * ‖x‖ ≤ (r i / R) * R :=
              mul_le_mul_of_nonneg_left hx (div_nonneg (hr i hi) hR_pos.le)
          _ = r i := div_mul_cancel₀ (r i) hR0
      · rw [← Finset.sum_smul, ← Finset.sum_div, div_self hR0, one_smul]

/-- Minkowski sum of `k` closed zero-centered balls in `EuclideanSpace ℝ (Fin p)`. -/
theorem lemma_balls {k p : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ∑ i : Fin k, Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (r i) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) (∑ i : Fin k, r i) :=
  finset_sum_closedBall_zero Finset.univ fun i _ ↦ hr i
private lemma sum_inactivePairs_apply {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ v, sizes v = m) (g : Fin m × Fin m → EuclideanSpace ℝ (Fin p)) (k : Fin m) :
    (∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (g q) - blockEmbed q.2 (g q))) k =
      (∑ j ∈ (groupMembers sizes (groupIdx sizes hsum k)).filter (k < ·), g (k, j)) -
        (∑ i ∈ (groupMembers sizes (groupIdx sizes hsum k)).filter (· < k), g (i, k)) := by
  let u := groupIdx sizes hsum k
  have hku : k ∈ groupMembers sizes u := mem_groupMembers_groupIdx sizes hsum k
  rw [piLp_sum_apply]
  have hsplit : ∀ q ∈ inactivePairs sizes, (blockEmbed q.1 (g q) - blockEmbed q.2 (g q)) k =
      (if q.1 = k then g q else 0) - (if q.2 = k then g q else 0) := fun q _ ↦ by
    rw [PiLp.sub_apply]; congr 1
    · by_cases h1 : q.1 = k
      · simp [h1]
      · simp [h1, blockEmbed_apply_of_ne (Ne.symm h1)]
    · by_cases h2 : q.2 = k
      · simp [h2]
      · simp [h2, blockEmbed_apply_of_ne (Ne.symm h2)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter]
  congr 1
  · refine Finset.sum_bij (fun q _ ↦ q.2) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun q hq ↦ congrArg g (Prod.ext (Finset.mem_filter.1 hq).2 rfl))
    · obtain ⟨hq_in, hq1⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq_ord, hq_eq⟩ := (mem_inactivePairs_iff sizes hsum).1 hq_in
      exact Finset.mem_filter.2 ⟨(mem_groupMembers_iff_groupIdx_eq sizes hsum).2
        (hq_eq.symm.trans (hq1 ▸ rfl)), hq1 ▸ mem_orderedPairs.1 hq_ord⟩
    · exact Prod.ext ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm) h
    · obtain ⟨hju, hkj⟩ := Finset.mem_filter.1 hj
      exact ⟨(k, j), Finset.mem_filter.2 ⟨(mem_inactivePairs_iff sizes hsum).2
        ⟨mem_orderedPairs.2 hkj, ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hku).trans
          ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hju).symm⟩, rfl⟩, rfl⟩
  · refine Finset.sum_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun q hq ↦ congrArg g (Prod.ext rfl (Finset.mem_filter.1 hq).2))
    · obtain ⟨hq_in, hq2⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq_ord, hq_eq⟩ := (mem_inactivePairs_iff sizes hsum).1 hq_in
      exact Finset.mem_filter.2 ⟨(mem_groupMembers_iff_groupIdx_eq sizes hsum).2
        (hq_eq.trans (hq2 ▸ rfl)), hq2 ▸ mem_orderedPairs.1 hq_ord⟩
    · exact Prod.ext h ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm)
    · obtain ⟨hiu, hik⟩ := Finset.mem_filter.1 hi
      exact ⟨(i, k), Finset.mem_filter.2 ⟨(mem_inactivePairs_iff sizes hsum).2
        ⟨mem_orderedPairs.2 hik, ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hiu).trans
          ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hku).symm⟩, rfl⟩, rfl⟩

/-- Any `z ∈ ker (collapseOp sizes).adjoint` with `‖z‖ ≤ δ` lies in
`δ • sameGroupSubdiffSum sizes`. -/
theorem closedBall_inter_orth_subset_sameGroupSubdiffSum {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ v, sizes v = m) {δ : ℝ} (hδ : 0 ≤ δ) {z : BlockVec m p}
    (hadj : (collapseOp sizes).adjoint z = 0) (hz : ‖z‖ ≤ δ) :
    z ∈ δ • sameGroupSubdiffSum sizes := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [norm_eq_zero.1 (le_antisymm hz (norm_nonneg z))]
    exact ⟨0, zero_mem_sameGroupSubdiffSum sizes, smul_zero 0⟩
  · let α : Fin m × Fin m → EuclideanSpace ℝ (Fin p) := fun q ↦
      (δ * (sizes (groupIdx sizes hsum q.1) : ℝ))⁻¹ • (z q.1 - z q.2)
    refine ⟨∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (α q) - blockEmbed q.2 (α q)),
        mem_sameGroupSubdiffSum_iff.2 ⟨α, fun q hq ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨hq_ord, hq_eq⟩ := (mem_inactivePairs_iff sizes hsum).1 hq
      let u := groupIdx sizes hsum q.1
      have hsizes2 : 2 ≤ sizes u := by
        rw [← card_groupMembers_eq sizes hsum u]
        exact Finset.one_lt_card.2 ⟨q.1, mem_groupMembers_groupIdx sizes hsum q.1, q.2,
          (mem_groupMembers_iff_groupIdx_eq sizes hsum).2 hq_eq.symm,
          ne_of_lt (mem_orderedPairs.1 hq_ord)⟩
      have hsizes_pos : (0 : ℝ) < sizes u := by positivity
      have hdiff_norm : ‖z q.1 - z q.2‖ ≤ 2 * δ := (norm_sub_le _ _).trans (by
        linarith [(PiLp.norm_apply_le (p := 2) z q.1).trans hz,
          (PiLp.norm_apply_le (p := 2) z q.2).trans hz])
      have hpos_prod : 0 < δ * (sizes u : ℝ) := mul_pos hδ_pos hsizes_pos
      rw [show ‖α q‖ = (δ * (sizes u : ℝ))⁻¹ * ‖z q.1 - z q.2‖ by
        simp only [α, u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos_prod],
        inv_mul_le_one₀ hpos_prod]
      have h2r : (2 : ℝ) ≤ sizes u := by exact_mod_cast hsizes2
      nlinarith
    · dsimp only; rw [Finset.smul_sum]; ext k r
      have hmap : ∑ q ∈ inactivePairs sizes, δ • (blockEmbed q.1 (α q) - blockEmbed q.2 (α q)) =
          ∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (δ • α q) - blockEmbed q.2 (δ • α q)) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [smul_sub, ← map_smul, ← map_smul]
      rw [hmap, sum_inactivePairs_apply sizes hsum (fun q ↦ δ • α q) k]
      let u := groupIdx sizes hsum k
      have hsizes_pos : (0 : ℝ) < sizes u := by
        have hpos_card : 0 < (groupMembers (m := m) sizes u).card :=
          Finset.card_pos.2 ⟨k, mem_groupMembers_groupIdx sizes hsum k⟩
        rw [card_groupMembers_eq sizes hsum u] at hpos_card; exact_mod_cast hpos_card
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ (groupMembers sizes u).filter (k < ·)) ↦ show
          δ • α (k, j) = (sizes u : ℝ)⁻¹ • (z k - z j) by
            simp only [α, u, smul_smul]; congr 1; field_simp [hδ_pos.ne', hsizes_pos.ne']),
        Finset.sum_congr rfl (fun i (hi : i ∈ (groupMembers sizes u).filter (· < k)) ↦ show
          δ • α (i, k) = -((sizes u : ℝ)⁻¹ • (z k - z i)) by
            have hgi : groupIdx sizes hsum i = u :=
              (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 (Finset.mem_filter.1 hi).1
            simp only [α, hgi, smul_smul, ← smul_neg, neg_sub]; congr 1
            field_simp [hδ_pos.ne', hsizes_pos.ne']),
        Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      have hpart_sum : ∑ j ∈ groupMembers sizes u,
          ((if k < j then (sizes u : ℝ)⁻¹ • (z k - z j) else 0) +
            (if j < k then (sizes u : ℝ)⁻¹ • (z k - z j) else 0)) =
          ∑ j ∈ groupMembers sizes u, (sizes u : ℝ)⁻¹ • (z k - z j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rcases lt_trichotomy k j with h | rfl | h <;> simp [*, lt_asymm]
      have hzu : ∑ j ∈ groupMembers sizes u, z j = 0 := by
        simpa [adjoint_collapseOp_apply] using congrArg (fun w : BlockVec s p ↦ w u) hadj
      have hzk : ∑ j ∈ groupMembers sizes u, (sizes u : ℝ)⁻¹ • (z k - z j) = z k := by
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ, hzu, sub_zero, card_groupMembers_eq sizes hsum u,
          smul_smul, inv_mul_cancel₀ hsizes_pos.ne', one_smul]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x r) (hpart_sum.trans hzk)

end SubdifferentialAndGeometry

/-! ### 5. Non-vacuity benchmark witness -/

section BenchmarkWitness

/-- Non-degenerate 3-category, 2-group, `p = 2` partition witness showing joint consistency of
`IsContiguousPartition`, `collapseOp`, `contrastOp`, and `range_contrastOp_eq_orthogonal`. -/
theorem contiguousPartition_benchmark_witness :
    let sizes : Fin 2 → ℕ := ![2, 1]
    IsContiguousPartition (m := 3) 1 sizes ∧
      (collapseOp (m := 3) (p := 2) sizes).adjoint ∘ₗ contrastOp 1 sizes = 0 ∧
      LinearMap.range (contrastOp (m := 3) (p := 2) 1 sizes) =
        (LinearMap.range (collapseOp (m := 3) (p := 2) sizes))ᗮ := by
  intro sizes
  have hpart : IsContiguousPartition (m := 3) 1 sizes :=
    ⟨fun u ↦ by fin_cases u <;> decide, by decide, by decide, fun u ↦ by fin_cases u <;> decide⟩
  exact ⟨hpart, lemma_orthogonal_vecfuse 1 sizes, range_contrastOp_eq_orthogonal hpart⟩

end BenchmarkWitness

end Papers.arxiv_2511_06542
