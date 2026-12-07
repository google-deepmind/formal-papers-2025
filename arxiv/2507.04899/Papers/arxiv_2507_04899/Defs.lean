module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narutaka Ozawa, "Total sequences and the
   lower frame inequality", arXiv:2507.04899, https://arxiv.org/abs/2507.04899v2. Original
   paper copyright (c) 2025 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Core Canonical-Carrier Bridges and Analytic Lemmas (`arXiv:2507.04899`)

Core canonical-carrier bridges and analytic estimates inside `namespace Papers.arxiv_2507_04899`
for Narutaka Ozawa, *"Total sequences and the lower frame inequality"* (`arXiv:2507.04899`,
`lower_frame.tex`).

Reuses the canonical `PaperLib` carriers `InnerProductSpace.IsTotalFamily` and
`InnerProductSpace.IsLowerSemiFrame` (from `PaperLib.Analysis.InnerProductSpace.SemiFrame`) and
the decreasing tail subspaces `InnerProductSpace.tailSpan`, `InnerProductSpace.tailInfty`, and
interleaved orthonormal sequence `InnerProductSpace.interleavedOrthoSeq` (from
`PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`).

## Main declarations

- Total-sequence characterizations on `ℕ+ → H`:
  `isTotalFamily_pnat_iff_topologicalClosure_eq_top`, `isTotalFamily_pnat_iff_orthogonal_eq_bot`,
  `eq_zero_of_forall_inner_eq_zero_of_isTotalFamily`.
- `IsLowerSemiFrame` `ℝ≥0∞` lower-frame inequality bridges:
  `enorm_inner_sqrt_smul_sq`, `enorm_inner_sqrt_smul_sq_eq_ofReal`,
  `isLowerSemiFrame_one_sqrt_smul_iff`, `isLowerSemiFrame_one_sqrt_smul_iff_ofReal`,
  `norm_sq_le_tsum_of_isLowerSemiFrame`.
- Strong operator topology rank-one series bridges in `PointwiseConvergenceCLM`:
  `hasSum_toPointwiseConvergenceCLM_rankOne_iff`, `tendsto_Iic_pnat_atTop`,
  `tendsto_sum_Iic_of_hasSum`.
- Index arithmetic and `ℝ≥0∞` norm-sum estimates:
  `pnat_half_le_iff`, `pnat_half_le_iff_div`, `ennreal_norm_le_tsum_enorm_of_hasSum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_04899

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Canonical `IsTotalFamily` characterizations on `ℕ+ → H` -/

section TotalSequence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A sequence `v : ℕ+ → H` is total (`InnerProductSpace.IsTotalFamily 𝕜 v`) iff the closure
of its linear span is `⊤`. -/
theorem isTotalFamily_pnat_iff_topologicalClosure_eq_top {v : ℕ+ → H} :
    IsTotalFamily 𝕜 v ↔ (Submodule.span 𝕜 (Set.range v)).topologicalClosure = ⊤ :=
  isTotalFamily_iff.trans Submodule.dense_iff_topologicalClosure_eq_top

/-- In a Hilbert space, `v : ℕ+ → H` is total iff `(Submodule.span 𝕜 (Set.range v))ᗮ = ⊥`. -/
theorem isTotalFamily_pnat_iff_orthogonal_eq_bot [CompleteSpace H] {v : ℕ+ → H} :
    IsTotalFamily 𝕜 v ↔ (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ :=
  isTotalFamily_pnat_iff_topologicalClosure_eq_top.trans Submodule.topologicalClosure_eq_top_iff

/-- Any vector orthogonal to all terms of a total sequence `v : ℕ+ → H` is zero. -/
theorem eq_zero_of_forall_inner_eq_zero_of_isTotalFamily {v : ℕ+ → H}
    (hv : IsTotalFamily 𝕜 v) {x : H} (hx : ∀ n : ℕ+, ⟪v n, x⟫_𝕜 = 0) : x = 0 := by
  refine hv.eq_zero_of_mem_orthogonal ?_
  rw [Submodule.mem_orthogonal]
  rintro u hu
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha ↦ by
    rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨n, rfl⟩
  exact hx n

end TotalSequence

/-! ### Canonical `IsLowerSemiFrame` bridges for `(λ_n^{1/2} v_n)` -/

section LowerFrameInequality

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Scaling a vector by `√r` (for `0 ≤ r`) multiplies the squared inner-product norm by `r`. -/
theorem enorm_inner_sqrt_smul_sq {r : ℝ} (hr : 0 ≤ r) (v x : H) :
    ‖⟪(√r : 𝕜) • v, x⟫_𝕜‖ₑ ^ 2 = ENNReal.ofReal r * ‖⟪v, x⟫_𝕜‖ₑ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, eNorm_mul, mul_pow]
  have hsq : ‖(√r : 𝕜)‖ₑ ^ 2 = ENNReal.ofReal r := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg r),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr]
  rw [hsq]

/-- Extended-norm squared inner product expressed via `ENNReal.ofReal`. -/
theorem enorm_inner_sqrt_smul_sq_eq_ofReal {r : ℝ} (hr : 0 ≤ r) (v x : H) :
    ‖⟪(√r : 𝕜) • v, x⟫_𝕜‖ₑ ^ 2 = ENNReal.ofReal (r * ‖⟪v, x⟫_𝕜‖ ^ 2) := by
  rw [enorm_inner_sqrt_smul_sq hr, ENNReal.ofReal_mul hr, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- Weighted lower frame inequality (`IsLowerSemiFrame 𝕜 (fun n ↦ √(lam n) • v n) 1`)
equivalence in `ℝ≥0∞`. -/
theorem isLowerSemiFrame_one_sqrt_smul_iff {v : ℕ+ → H} {lam : ℕ+ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) :
    IsLowerSemiFrame 𝕜 (fun n ↦ (√(lam n) : 𝕜) • v n) 1 ↔
      ∀ x : H,
        ‖x‖ₑ ^ 2 ≤ ∑' n : ℕ+, ENNReal.ofReal (lam n) * ‖⟪v n, x⟫_𝕜‖ₑ ^ 2 := by
  rw [isLowerSemiFrame_iff]
  simp only [zero_lt_one, one_mul, true_and]
  refine forall_congr' fun x ↦ ?_
  have hlhs : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
  have hrhs : (fun n : ℕ+ ↦ ENNReal.ofReal (‖⟪(√(lam n) : 𝕜) • v n, x⟫_𝕜‖ ^ 2)) =
      fun n : ℕ+ ↦ ENNReal.ofReal (lam n) * ‖⟪v n, x⟫_𝕜‖ₑ ^ 2 := by
    ext n
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_inner_sqrt_smul_sq (hlam n)]
  rw [hlhs, hrhs]

/-- Weighted lower frame inequality written directly with
`ENNReal.ofReal (lam n * ‖⟪v n, x⟫‖ ^ 2)`. -/
theorem isLowerSemiFrame_one_sqrt_smul_iff_ofReal {v : ℕ+ → H} {lam : ℕ+ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) :
    IsLowerSemiFrame 𝕜 (fun n ↦ (√(lam n) : 𝕜) • v n) 1 ↔
      ∀ x : H,
        ENNReal.ofReal (‖x‖ ^ 2) ≤ ∑' n : ℕ+, ENNReal.ofReal (lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2) := by
  rw [isLowerSemiFrame_one_sqrt_smul_iff hlam]
  refine forall_congr' fun x ↦ ?_
  have hlhs : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
  have hterm (n : ℕ+) : ENNReal.ofReal (lam n) * ‖⟪v n, x⟫_𝕜‖ₑ ^ 2 =
      ENNReal.ofReal (lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (hlam n), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlhs]
  simp_rw [hterm]

/-- When the weighted inner-product series is summable in `ℝ`, `IsLowerSemiFrame` specializes
to the real inequality `‖x‖ ^ 2 ≤ ∑' n, lam n * ‖⟪v n, x⟫‖ ^ 2`. -/
theorem norm_sq_le_tsum_of_isLowerSemiFrame {v : ℕ+ → H} {lam : ℕ+ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n)
    (hlfi : IsLowerSemiFrame 𝕜 (fun n ↦ (√(lam n) : 𝕜) • v n) 1)
    {x : H} (hs : Summable fun n : ℕ+ ↦ lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2) :
    ‖x‖ ^ 2 ≤ ∑' n : ℕ+, lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2 := by
  have hle := (isLowerSemiFrame_one_sqrt_smul_iff_ofReal hlam).mp hlfi x
  have hnn : ∀ n : ℕ+, 0 ≤ lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2 := fun n ↦
    mul_nonneg (hlam n) (sq_nonneg _)
  have hsum : ∑' n : ℕ+, ENNReal.ofReal (lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2) =
      ENNReal.ofReal (∑' n : ℕ+, lam n * ‖⟪v n, x⟫_𝕜‖ ^ 2) := by
    simpa only using (ENNReal.ofReal_tsum_of_nonneg hnn hs).symm
  rw [hsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp hle

end LowerFrameInequality

/-! ### Strong operator topology convergence of rank-one series -/

section SOTConvergence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Unconditional convergence of `∑' n, w_n z_n^* = T` in the strong operator topology
(`PointwiseConvergenceCLM`) holds iff `∑' n, ⟪z_n, x⟫ w_n = T x` unconditionally for every `x`. -/
theorem hasSum_toPointwiseConvergenceCLM_rankOne_iff (w z : ℕ+ → H) (T : H →L[𝕜] H) :
    HasSum (fun n : ℕ+ ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (rankOne 𝕜 (w n) (z n)))
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H T) ↔
      ∀ x : H, HasSum (fun n : ℕ+ ↦ ⟪z n, x⟫_𝕜 • w n) (T x) := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  refine forall_congr' fun x ↦ ?_
  have heq : ∀ s : Finset ℕ+,
      (∑ n ∈ s, ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H
        (rankOne 𝕜 (w n) (z n))) x = ∑ n ∈ s, ⟪z n, x⟫_𝕜 • w n := fun s ↦ by
    rw [← map_sum]
    change (∑ n ∈ s, rankOne 𝕜 (w n) (z n)) x = _
    simp only [sum_apply, rankOne_apply]
  simp_rw [heq]
  rfl

/-- `Finset.Iic : ℕ+ → Finset ℕ+` is cofinal in `Finset ℕ+`. -/
theorem tendsto_Iic_pnat_atTop :
    Tendsto (Finset.Iic : ℕ+ → Finset ℕ+) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  by_cases hs : s.Nonempty
  · refine ⟨s.sup' hs id, fun N hN k hk ↦ ?_⟩
    exact Finset.mem_Iic.mpr ((Finset.le_sup' id hk).trans hN)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact ⟨1, fun _ _ ↦ Finset.empty_subset _⟩

/-- Unconditional convergence of a `ℕ+`-indexed series implies convergence of the ordered
partial sums `∑ n ∈ Finset.Iic N, f n` as `N → ∞`. -/
theorem tendsto_sum_Iic_of_hasSum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ+ → α} {a : α} (hf : HasSum f a) :
    Tendsto (fun N : ℕ+ ↦ ∑ n ∈ Finset.Iic N, f n) atTop (𝓝 a) :=
  hf.comp tendsto_Iic_pnat_atTop

end SOTConvergence

/-! ### Index arithmetic and extended-norm sum bound -/

section IndexAndNorm

/-- On `ℕ+`, the real inequality `n / 2 ≤ k` is equivalent to `n ≤ 2 * k`. -/
theorem pnat_half_le_iff (n k : ℕ+) : (n : ℝ) / 2 ≤ (k : ℝ) ↔ (n : ℕ) ≤ 2 * (k : ℕ) := by
  constructor <;> intro h
  · exact_mod_cast (show (n : ℝ) ≤ 2 * (k : ℝ) by linarith)
  · have h' : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h
    linarith

/-- On `ℕ+`, `n / 2 ≤ k` is equivalent to `(n + 1) / 2 ≤ k` in `ℕ`. -/
theorem pnat_half_le_iff_div (n k : ℕ+) : (n : ℝ) / 2 ≤ (k : ℝ) ↔ ((n : ℕ) + 1) / 2 ≤ (k : ℕ) := by
  rw [pnat_half_le_iff]
  omega

/-- Extended norm bound `‖x‖ₑ ≤ ∑' n, ‖f n‖ₑ` from `HasSum f x` in any normed additive group. -/
theorem ennreal_norm_le_tsum_enorm_of_hasSum {E ι : Type*} [SeminormedAddCommGroup E]
    {f : ι → E} {x : E} (hf : HasSum f x) :
    ‖x‖ₑ ≤ ∑' i, ‖f i‖ₑ := by
  have hlim : Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, f i‖ₑ) atTop (𝓝 ‖x‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp hf
  refine le_of_tendsto hlim (Eventually.of_forall fun s ↦ ?_)
  exact (eNorm_sum_le s f).trans (sum_le_tsum s)

end IndexAndNorm

end Papers.arxiv_2507_04899
