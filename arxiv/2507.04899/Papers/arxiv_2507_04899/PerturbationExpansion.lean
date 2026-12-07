module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narutaka Ozawa, "Total sequences and the
   lower frame inequality", arXiv:2507.04899, https://arxiv.org/abs/2507.04899v2. Original
   paper copyright (c) 2025 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2507_04899.DyadicCauchySchwarz
public import Papers.arxiv_2507_04899.TailSubspaces

/-!
# Perturbation Operator and Rank-One SOT Expansion (`arXiv:2507.04899`)

Formalizes Ozawa's perturbation construction and Part 1 of the Main Theorem from
Narutaka Ozawa, *"Total sequences and the lower frame inequality"* (`arXiv:2507.04899`,
`lower_frame.tex`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2507_04899`.

## Main declarations

- `exists_approx_mem_span`, `approxSeq`, `approxSeq_mem_span`, `norm_sub_approxSeq_lt`:
  choice of finite-tail approximations `z_n ∈ \mathrm{span}\{v_k : k ≥ n / 2\}` with
  `‖u_n - z_n‖ < 3^{-n}`.
- `perturbationOp`, `norm_rankOne_sub_approxSeq_le`, `summable_norm_rankOne_sub_approxSeq`,
  `hasSum_perturbationOp`, `norm_perturbationOp_le_half`, `norm_perturbationOp_lt_one`,
  `isUnit_one_sub_perturbationOp`: absolute convergence of `T = ∑_n u_n (u_n - z_n)^*`,
  operator-norm bound `‖T‖ ≤ 1 / 2 < 1`, and invertibility of `id_H - T`.
- `oneSubPerturbationEquiv`, `dualFrameVec`, `oneSubPerturbationEquiv_apply`,
  `dualFrameVec_apply`, `hasSum_inner_approxSeq_smul_dualFrameVec`,
  `exists_rankOne_sot_sum_eq_id`: dual sequence `w_n = (id_H - T)^{-1} u_n` and the
  strong-operator-topology rank-one expansion `id_H = ∑_{n=1}^∞ w_n z_n^*`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_04899

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Approximation `z_n`, perturbation `T`, and invertibility of `id_H - T` -/

section PerturbationConstruction

/-- Existence of a finite-tail span approximation `z_n` within `3^{-n}` of `u_n`. -/
theorem exists_approx_mem_span {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) :
    ∃ z ∈ Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)}),
      ‖interleavedOrthoSeq 𝕜 v n - z‖ < ((3 : ℝ)⁻¹) ^ (n : ℕ) := by
  let m : ℕ+ := ⟨((n : ℕ) + 1) / 2, by have := n.pos; omega⟩
  have hu_mem : interleavedOrthoSeq 𝕜 v n ∈ tailSpan 𝕜 v m :=
    interleavedOrthoSeq_mem_tailSpan v n
  have hset : {k : ℕ+ | (m : ℕ) ≤ (k : ℕ)} = {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    exact (pnat_half_le_iff_div n k).symm
  rw [tailSpan_def, hset, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu_mem
  have hcl : interleavedOrthoSeq 𝕜 v n ∈
      @closure H PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)}) : Set H) := hu_mem
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨z, hz_mem, hz_dist⟩ := hcl (((3 : ℝ)⁻¹) ^ (n : ℕ)) (by positivity)
  exact ⟨z, hz_mem, by simpa only [dist_eq_norm] using hz_dist⟩

/-- Finite-tail linear-combination approximation `z_n ∈ \mathrm{span}\{v_k : k ≥ n / 2\}` with
`‖u_n - z_n‖ < 3^{-n}`. -/
def approxSeq (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) : H :=
  Classical.choose (exists_approx_mem_span (𝕜 := 𝕜) v n)

/-- The perturbation operator `T = ∑_{n=1}^∞ u_n (u_n - z_n)^*` in `H →L[𝕜] H`. -/
def perturbationOp (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) : H →L[𝕜] H :=
  ∑' n : ℕ+, rankOne 𝕜 (interleavedOrthoSeq 𝕜 v n)
    (interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Each `approxSeq 𝕜 v n` lies in `\mathrm{span}\{v_k : k ≥ n / 2\}`. -/
theorem approxSeq_mem_span (v : ℕ+ → H) (n : ℕ+) :
    approxSeq 𝕜 v n ∈ Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)}) :=
  (Classical.choose_spec (exists_approx_mem_span (𝕜 := 𝕜) v n)).1

/-- Each `approxSeq 𝕜 v n` satisfies `‖u_n - z_n‖ < 3^{-n}`. -/
theorem norm_sub_approxSeq_lt (v : ℕ+ → H) (n : ℕ+) :
    ‖interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n‖ < ((3 : ℝ)⁻¹) ^ (n : ℕ) :=
  (Classical.choose_spec (exists_approx_mem_span (𝕜 := 𝕜) v n)).2

/-- Each rank-one summand of `perturbationOp 𝕜 v` has norm at most `3^{-n}`. -/
theorem norm_rankOne_sub_approxSeq_le (v : ℕ+ → H) (n : ℕ+) :
    ‖rankOne 𝕜 (interleavedOrthoSeq 𝕜 v n)
      (interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n)‖ ≤ ((3 : ℝ)⁻¹) ^ (n : ℕ) := by
  rw [norm_rankOne]
  calc ‖interleavedOrthoSeq 𝕜 v n‖ * ‖interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n‖
      ≤ 1 * ‖interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n‖ :=
          mul_le_mul_of_nonneg_right (norm_interleavedOrthoSeq_le_one v n) (norm_nonneg _)
    _ = ‖interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n‖ := one_mul _
    _ ≤ ((3 : ℝ)⁻¹) ^ (n : ℕ) := (norm_sub_approxSeq_lt v n).le

/-- The rank-one series defining `perturbationOp 𝕜 v` is absolutely summable in `H →L[𝕜] H`. -/
theorem summable_norm_rankOne_sub_approxSeq (v : ℕ+ → H) :
    Summable fun n : ℕ+ ↦
      ‖rankOne 𝕜 (interleavedOrthoSeq 𝕜 v n)
        (interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n)‖ := by
  have hs3 : Summable fun n : ℕ+ ↦ ((3 : ℝ)⁻¹) ^ (n : ℕ) := by
    have h0 : Summable fun k : ℕ ↦ ((3 : ℝ)⁻¹) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    exact h0.comp_injective PNat.coe_injective
  exact hs3.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_rankOne_sub_approxSeq_le v)

/-- The rank-one series converges unconditionally in operator norm to `perturbationOp 𝕜 v`. -/
theorem hasSum_perturbationOp (v : ℕ+ → H) :
    HasSum (fun n : ℕ+ ↦
        rankOne 𝕜 (interleavedOrthoSeq 𝕜 v n)
          (interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n))
      (perturbationOp 𝕜 v) := by
  rw [perturbationOp]
  refine Summable.hasSum (Summable.of_norm ?_)
  exact summable_norm_rankOne_sub_approxSeq v

/-- The perturbation operator satisfies `‖perturbationOp 𝕜 v‖ ≤ 1 / 2`. -/
theorem norm_perturbationOp_le_half (v : ℕ+ → H) :
    ‖perturbationOp 𝕜 v‖ ≤ 1 / 2 := by
  have hs3 : Summable fun n : ℕ+ ↦ ((3 : ℝ)⁻¹) ^ (n : ℕ) := by
    have h0 : Summable fun k : ℕ ↦ ((3 : ℝ)⁻¹) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    exact h0.comp_injective PNat.coe_injective
  calc ‖perturbationOp 𝕜 v‖
      ≤ ∑' n : ℕ+, ‖rankOne 𝕜 (interleavedOrthoSeq 𝕜 v n)
          (interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n)‖ :=
          norm_tsum_le_tsum_norm (summable_norm_rankOne_sub_approxSeq v)
    _ ≤ ∑' n : ℕ+, ((3 : ℝ)⁻¹) ^ (n : ℕ) :=
          (summable_norm_rankOne_sub_approxSeq v).tsum_le_tsum
            (norm_rankOne_sub_approxSeq_le v) hs3
    _ = 1 / 2 := tsum_pnat_three_inv_pow

/-- The perturbation operator satisfies `‖perturbationOp 𝕜 v‖ < 1`. -/
theorem norm_perturbationOp_lt_one (v : ℕ+ → H) :
    ‖perturbationOp 𝕜 v‖ < 1 :=
  (norm_perturbationOp_le_half v).trans_lt (by norm_num)

/-- `id_H - perturbationOp 𝕜 v` is invertible in `H →L[𝕜] H`. -/
theorem isUnit_one_sub_perturbationOp (v : ℕ+ → H) :
    IsUnit (1 - perturbationOp 𝕜 v) :=
  isUnit_one_sub_of_norm_lt_one (norm_perturbationOp_lt_one v)

end PerturbationConstruction

/-! ### Dual sequence `w_n = (id_H - T)^{-1} u_n` and pointwise expansion -/

section DualFrameConstruction

/-- Continuous linear equivalence `(id_H - T) : H ≃L[𝕜] H`. -/
def oneSubPerturbationEquiv (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) : H ≃L[𝕜] H :=
  ContinuousLinearEquiv.ofUnit (isUnit_one_sub_perturbationOp (𝕜 := 𝕜) v).unit

/-- The dual sequence `w_n = (id_H - T)^{-1} u_n`. -/
def dualFrameVec (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) : H :=
  (oneSubPerturbationEquiv 𝕜 v).symm (interleavedOrthoSeq 𝕜 v n)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Evaluating `oneSubPerturbationEquiv 𝕜 v` equals `x - perturbationOp 𝕜 v x`. -/
@[simp]
theorem oneSubPerturbationEquiv_apply (v : ℕ+ → H) (x : H) :
    oneSubPerturbationEquiv 𝕜 v x = x - perturbationOp 𝕜 v x := by
  unfold oneSubPerturbationEquiv
  rfl

/-- Evaluating `dualFrameVec 𝕜 v n` equals `(oneSubPerturbationEquiv 𝕜 v).symm (u_n)`. -/
@[simp]
theorem dualFrameVec_apply (v : ℕ+ → H) (n : ℕ+) :
    dualFrameVec 𝕜 v n = (oneSubPerturbationEquiv 𝕜 v).symm (interleavedOrthoSeq 𝕜 v n) := by
  unfold dualFrameVec
  rfl

/-- Pointwise unconditional expansion `∑' n, ⟪z_n, x⟫ w_n = x` for every `x : H`. -/
theorem hasSum_inner_approxSeq_smul_dualFrameVec {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v)
    (x : H) :
    HasSum (fun n : ℕ+ ↦ ⟪approxSeq 𝕜 v n, x⟫_𝕜 • dualFrameVec 𝕜 v n) x := by
  have hu : HasSum (fun n : ℕ+ ↦
      ⟪interleavedOrthoSeq 𝕜 v n, x⟫_𝕜 • interleavedOrthoSeq 𝕜 v n) x :=
    hasSum_inner_smul_interleavedOrthoSeq hv x
  have hT_op : HasSum (fun n : ℕ+ ↦
      rankOne 𝕜 (interleavedOrthoSeq 𝕜 v n)
        (interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n))
      (perturbationOp 𝕜 v) :=
    hasSum_perturbationOp v
  have hT_apply : HasSum (fun n : ℕ+ ↦
      ⟪interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n, x⟫_𝕜 • interleavedOrthoSeq 𝕜 v n)
      (perturbationOp 𝕜 v x) := by
    let ev : (H →L[𝕜] H) →L[𝕜] H := ContinuousLinearMap.apply 𝕜 H x
    simpa only [ev, ContinuousLinearMap.apply_apply, rankOne_apply] using
      ev.hasSum hT_op
  have hsub := hu.sub hT_apply
  have hsub_eq :
      (fun n : ℕ+ ↦
        ⟪interleavedOrthoSeq 𝕜 v n, x⟫_𝕜 • interleavedOrthoSeq 𝕜 v n -
          ⟪interleavedOrthoSeq 𝕜 v n - approxSeq 𝕜 v n, x⟫_𝕜 • interleavedOrthoSeq 𝕜 v n) =
        fun n : ℕ+ ↦ ⟪approxSeq 𝕜 v n, x⟫_𝕜 • interleavedOrthoSeq 𝕜 v n := by
    ext n
    rw [← sub_smul, ← inner_sub_left, sub_sub_cancel]
  rw [hsub_eq] at hsub
  have hinv := ((oneSubPerturbationEquiv 𝕜 v).symm : H →L[𝕜] H).hasSum hsub
  have hinv_eq :
      (fun n : ℕ+ ↦ ((oneSubPerturbationEquiv 𝕜 v).symm : H →L[𝕜] H)
        (⟪approxSeq 𝕜 v n, x⟫_𝕜 • interleavedOrthoSeq 𝕜 v n)) =
        fun n : ℕ+ ↦ ⟪approxSeq 𝕜 v n, x⟫_𝕜 • dualFrameVec 𝕜 v n := by
    ext n
    rw [map_smul, ContinuousLinearEquiv.coe_coe, dualFrameVec_apply]
  rw [hinv_eq] at hinv
  have hx_eq :
      ((oneSubPerturbationEquiv 𝕜 v).symm : H →L[𝕜] H) (x - perturbationOp 𝕜 v x) = x := by
    rw [ContinuousLinearEquiv.coe_coe, ← oneSubPerturbationEquiv_apply v x]
    exact (oneSubPerturbationEquiv 𝕜 v).symm_apply_apply x
  rwa [hx_eq] at hinv

end DualFrameConstruction

/-! ### Part 1 of Main Theorem: Strong Operator Topology Rank-One Expansion -/

section MainTheoremPartOne

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Ozawa's Theorem (Part 1, Strong Operator Topology Rank-One Expansion)**:
For every total sequence `(v_n)_{n ≥ 1}` in a Hilbert space `H`, there exist sequences
`(w_n)_{n ≥ 1}` and `(z_n)_{n ≥ 1}` in `H` such that `z_n ∈ \mathrm{span}\{v_k : k ≥ n / 2\}`
for all `n ≥ 1` and `id_H = ∑_{n=1}^∞ w_n z_n^*` in the strong operator topology (both
unconditionally in `PointwiseConvergenceCLM` and as ordered partial sums). -/
theorem exists_rankOne_sot_sum_eq_id {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) :
    ∃ w z : ℕ+ → H,
      (∀ n : ℕ+, z n ∈ Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℝ) / 2 ≤ (k : ℝ)})) ∧
      HasSum (fun n : ℕ+ ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
            (rankOne 𝕜 (w n) (z n)))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
          (ContinuousLinearMap.id 𝕜 H)) ∧
      Tendsto (fun N : ℕ+ ↦ ∑ n ∈ Finset.Iic N,
          ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
            (rankOne 𝕜 (w n) (z n)))
        atTop
        (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
          (ContinuousLinearMap.id 𝕜 H))) := by
  refine ⟨dualFrameVec 𝕜 v, approxSeq 𝕜 v, approxSeq_mem_span v, ?_, ?_⟩
  · rw [hasSum_toPointwiseConvergenceCLM_rankOne_iff]
    intro x
    simpa only [ContinuousLinearMap.id_apply] using
      hasSum_inner_approxSeq_smul_dualFrameVec hv x
  · refine tendsto_sum_Iic_of_hasSum ?_
    rw [hasSum_toPointwiseConvergenceCLM_rankOne_iff]
    intro x
    simpa only [ContinuousLinearMap.id_apply] using
      hasSum_inner_approxSeq_smul_dualFrameVec hv x

end MainTheoremPartOne

end Papers.arxiv_2507_04899
