module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.ActiveRayPairing

/-!
# Cutting-Plane Algorithm and Lagrangian Lower Bounds

Formalization of `paperv2.tex` (`arXiv:2511.05258`,
Section 3.2, `L747–776`):
- **Cutting-plane algorithm (`algo.dual`, `L747–776`)**: termination optimality
  `IsCPTerminationOptimal`, dual/primal Slater optimality consequences, separable-state cone
  generation `hermPsdtCone_generated_by_separableStates`, cut-generation progress
  `IsCPCutProgress`, Lagrangian lower bound `cpLowerBound`, and unconditional non-vacuity
  witnesses `witness_isCPTerminationOptimal` and `witness_isCPCutProgress`.

## Main declarations

- `Papers.arxiv_2511_05258.IsCPTerminationOptimal`,
  `Papers.arxiv_2511_05258.IsCPTerminationOptimal.relaxedDualOptVal_eq_dualOptVal_eq_primalOptVal`
  (dual/primal Slater optimality and `hermPsdtCone_generated_by_separableStates`).
- `Papers.arxiv_2511_05258.IsCPCutProgress`,
  `Papers.arxiv_2511_05258.IsCPCutProgress.relaxedDualFeasible_ssubset_and_optVal_le`,
  `Papers.arxiv_2511_05258.cpLowerBound`,
  `Papers.arxiv_2511_05258.cpLowerBound_le_primalOptVal`,
  `Papers.arxiv_2511_05258.witness_isCPTerminationOptimal`,
  `Papers.arxiv_2511_05258.witness_isCPCutProgress`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258`, Section 3.2):
- Algorithm 2 (`L747–776`): `IsCPTerminationOptimal`, `IsCPCutProgress`, `cpLowerBound`.
-/

public section

namespace Papers.arxiv_2511_05258

section OneDimHelpers

private lemma realId_one_ne_zero : realId (fun _ : Fin 1 ↦ 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun M : RealTensorSpace (fun _ : Fin 1 ↦ 1) ↦
    M.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)) h0
  simp [toMatrix_realId] at h

private lemma inner_realId_one_nonneg {z : RealTensorSpace (fun _ : Fin 1 ↦ 1)}
    (hz : z ∈ realPsdtCone (fun _ : Fin 1 ↦ 1)) :
    0 ≤ inner ℝ (realId (fun _ : Fin 1 ↦ 1)) z := by
  rw [inner_realId_left, Matrix.trace]
  exact Finset.sum_nonneg fun _ _ ↦ (realPsdtCone_le_psdCone _ hz).diag_nonneg

private lemma inner_realId_one_self :
    inner ℝ (realId (fun _ : Fin 1 ↦ 1)) (realId (fun _ : Fin 1 ↦ 1)) = 1 := by
  rw [inner_realId_left, toMatrix_realId, Matrix.trace_one, card_tensorIdx_eq, ambientDim_def]
  simp

private lemma realTensor_one_eq_smul (z : RealTensorSpace (fun _ : Fin 1 ↦ 1)) :
    z = (inner ℝ (realId (fun _ : Fin 1 ↦ 1)) z) • realId (fun _ : Fin 1 ↦ 1) := by
  ext σ τ
  have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
  have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
  subst hσ hτ
  rw [inner_realId_left, Matrix.trace]
  simp [toMatrix_realId]

end OneDimHelpers

/-! ### Cutting-plane algorithm (`algo.dual`, `L747–776`) -/

section CuttingPlane

variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Termination-with-optimality predicate for `algo.dual` (`paperv2.tex` `L764–765`). -/
def IsCPTerminationOptimal (P : ConicTensorProgram Z H) (𝒞 : Finset H) (B : Set H)
    (yStar : H) (z : Z) (b_under : ℝ) : Prop :=
  (𝒞 : Set H) ⊆ (P.coneT : Set H) ∧ yStar ∈ P.relaxedDualFeasible 𝒞 ∧
    P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal) ∧
    z ∈ P.dualRelaxedPrimalFeasible 𝒞 ∧ inner ℝ P.cost z = inner ℝ (-P.offset) yStar ∧
    (∀ w ∈ P.coneT, ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ B, w = t • y) ∧
    0 ≤ b_under ∧ ∀ y ∈ B, b_under ≤ inner ℝ yStar y

lemma isCPTerminationOptimal_def (P : ConicTensorProgram Z H) (𝒞 : Finset H) (B : Set H)
    (yStar : H) (z : Z) (b_under : ℝ) :
    IsCPTerminationOptimal P 𝒞 B yStar z b_under =
      ((𝒞 : Set H) ⊆ (P.coneT : Set H) ∧ yStar ∈ P.relaxedDualFeasible 𝒞 ∧
        P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal) ∧
        z ∈ P.dualRelaxedPrimalFeasible 𝒞 ∧ inner ℝ P.cost z = inner ℝ (-P.offset) yStar ∧
        (∀ w ∈ P.coneT, ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ B, w = t • y) ∧
        0 ≤ b_under ∧ ∀ y ∈ B, b_under ≤ inner ℝ yStar y) := by rfl

@[simp, grind =] lemma isCPTerminationOptimal_iff {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    {B : Set H} {yStar : H} {z : Z} {b_under : ℝ} :
    IsCPTerminationOptimal P 𝒞 B yStar z b_under ↔
      (𝒞 : Set H) ⊆ (P.coneT : Set H) ∧ yStar ∈ P.relaxedDualFeasible 𝒞 ∧
        P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal) ∧
        z ∈ P.dualRelaxedPrimalFeasible 𝒞 ∧ inner ℝ P.cost z = inner ℝ (-P.offset) yStar ∧
        (∀ w ∈ P.coneT, ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ B, w = t • y) ∧
        0 ≤ b_under ∧ ∀ y ∈ B, b_under ≤ inner ℝ yStar y := by rfl

theorem IsCPTerminationOptimal.mem_innerDual_coneT {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    {B : Set H} {yStar : H} {z : Z} {b_under : ℝ}
    (h : IsCPTerminationOptimal P 𝒞 B yStar z b_under) :
    yStar ∈ ProperCone.innerDual (P.coneT : Set H) := by
  rw [ProperCone.mem_innerDual]; intro w hw
  obtain ⟨t, ht, y, hyB, rfl⟩ := h.2.2.2.2.2.1 w hw
  rw [real_inner_comm, inner_smul_right]
  exact mul_nonneg ht (h.2.2.2.2.2.2.1.trans (h.2.2.2.2.2.2.2 y hyB))

theorem IsCPTerminationOptimal.mem_dualFeasible {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    {B : Set H} {yStar : H} {z : Z} {b_under : ℝ}
    (h : IsCPTerminationOptimal P 𝒞 B yStar z b_under) : yStar ∈ P.dualFeasible := by
  rw [ConicTensorProgram.mem_dualFeasible_iff]
  exact ⟨h.mem_innerDual_coneT, (ConicTensorProgram.mem_relaxedDualFeasible_iff.mp h.2.1).2⟩

theorem IsCPTerminationOptimal.isDualOptimal {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    {B : Set H} {yStar : H} {z : Z} {b_under : ℝ}
    (h : IsCPTerminationOptimal P 𝒞 B yStar z b_under) : P.IsDualOptimal yStar := by
  rw [ConicTensorProgram.isDualOptimal_iff]
  refine ⟨h.mem_dualFeasible, fun y' hy' ↦ EReal.coe_le_coe_iff.mp ?_⟩
  exact (P.le_dualOptVal_of_dualFeasible hy').trans
    ((P.dualOptVal_le_relaxedDualOptVal h.1).trans_eq h.2.2.1)

theorem IsCPTerminationOptimal.isPrimalOptimal {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    {B : Set H} {yStar : H} {z : Z} {b_under : ℝ}
    (h : IsCPTerminationOptimal P 𝒞 B yStar z b_under) : P.IsPrimalOptimal z := by
  obtain ⟨hzZ, lam, hlam, heq⟩ :=
    ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff.mp h.2.2.2.1
  have hzP : z ∈ P.primalFeasible := ConicTensorProgram.mem_primalFeasible_iff.mpr
    ⟨hzZ, heq ▸ Submodule.sum_mem P.coneT.toPointedCone
      fun p _ ↦ P.coneT.smul_mem (h.1 p.2) (hlam p)⟩
  rw [ConicTensorProgram.isPrimalOptimal_iff]
  exact ⟨hzP, fun z' hz' ↦ h.2.2.2.2.1 ▸ P.weak_duality_of_mem hz' h.mem_dualFeasible⟩

theorem IsCPTerminationOptimal.relaxedDualOptVal_eq_dualOptVal_eq_primalOptVal
    {P : ConicTensorProgram Z H} {𝒞 : Finset H} {B : Set H} {yStar : H} {z : Z} {b_under : ℝ}
    (h : IsCPTerminationOptimal P 𝒞 B yStar z b_under) :
    P.relaxedDualOptVal 𝒞 = P.dualOptVal ∧ P.dualOptVal = P.primalOptVal := by
  have hrel : P.relaxedDualOptVal 𝒞 = P.dualOptVal := le_antisymm
    (h.2.2.1.symm ▸ P.le_dualOptVal_of_dualFeasible h.mem_dualFeasible)
    (P.dualOptVal_le_relaxedDualOptVal h.1)
  have hzP := (ConicTensorProgram.isPrimalOptimal_iff.mp h.isPrimalOptimal).1
  have hpr : P.dualOptVal = P.primalOptVal := le_antisymm P.dualOptVal_le_primalOptVal
    ((P.primalOptVal_le_of_primalFeasible hzP).trans
      ((by rw [h.2.2.2.2.1] : (inner ℝ P.cost z : EReal) = (inner ℝ (-P.offset) yStar : EReal)) ▸
        P.le_dualOptVal_of_dualFeasible h.mem_dualFeasible))
  exact ⟨hrel, hpr⟩

/-- Dual-Slater optimality for `(RelDSDTO)` when `yStar ∈ ProperCone.innerDual P.coneT`. -/
theorem relaxedDualOptVal_eq_dualOptVal_eq_primalOptVal_of_hasDualSlater
    {P : ConicTensorProgram Z H} {𝒞 : Finset H} {yStar : H}
    (h𝒞 : (𝒞 : Set H) ⊆ (P.coneT : Set H))
    (hy_feas : yStar ∈ P.relaxedDualFeasible 𝒞)
    (hy_opt : P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal))
    (hy_dualT : yStar ∈ ProperCone.innerDual (P.coneT : Set H)) (hD : P.HasDualSlater) :
    yStar ∈ P.dualFeasible ∧ P.relaxedDualOptVal 𝒞 = P.dualOptVal ∧
      P.dualOptVal = P.primalOptVal := by
  have hyD : yStar ∈ P.dualFeasible := ConicTensorProgram.mem_dualFeasible_iff.mpr
    ⟨hy_dualT, (ConicTensorProgram.mem_relaxedDualFeasible_iff.mp hy_feas).2⟩
  exact ⟨hyD, le_antisymm (hy_opt.symm ▸ P.le_dualOptVal_of_dualFeasible hyD)
    (P.dualOptVal_le_relaxedDualOptVal h𝒞), hD.dualOptVal_eq_primalOptVal⟩

/-- Primal-Slater optimality in finite dimensions when `yStar ∈ ProperCone.innerDual P.coneT`. -/
theorem relaxedDualOptVal_eq_dualOptVal_eq_primalOptVal_of_hasPrimalSlater
    [FiniteDimensional ℝ H] {P : ConicTensorProgram Z H} {𝒞 : Finset H} {yStar : H}
    (h𝒞 : (𝒞 : Set H) ⊆ (P.coneT : Set H))
    (hy_feas : yStar ∈ P.relaxedDualFeasible 𝒞)
    (hy_opt : P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal))
    (hy_dualT : yStar ∈ ProperCone.innerDual (P.coneT : Set H)) (hP : P.HasPrimalSlater) :
    yStar ∈ P.dualFeasible ∧ P.relaxedDualOptVal 𝒞 = P.dualOptVal ∧
      P.dualOptVal = P.primalOptVal := by
  have hyD : yStar ∈ P.dualFeasible := ConicTensorProgram.mem_dualFeasible_iff.mpr
    ⟨hy_dualT, (ConicTensorProgram.mem_relaxedDualFeasible_iff.mp hy_feas).2⟩
  exact ⟨hyD, le_antisymm (hy_opt.symm ▸ P.le_dualOptVal_of_dualFeasible hyD)
    (P.dualOptVal_le_relaxedDualOptVal h𝒞), hP.dualOptVal_eq_primalOptVal⟩

/-- Every element of `hermPsdtCone d` is a nonnegative scalar multiple of a separable state in
`separableStates d` whenever all subsystem dimensions are positive. -/
theorem hermPsdtCone_generated_by_separableStates {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ k, 0 < d k) {w : HermTensorSpace d} (hw : w ∈ hermPsdtCone d) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ separableStates d, w = t • y := by
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨0, le_rfl, maximallyMixedState d, maximallyMixedState_mem_separableStates hd,
      (zero_smul ℝ _).symm⟩
  · have htr_pos : 0 < (w.toMatrix.trace).re := by
      by_contra hle; push Not at hle
      have hid := hermId_mem_interior_hermPsdtCone d
      rw [ProperCone.mem_interior_iff_forall_innerDual_pos] at hid
      have hpos := hid w (hermPsdtCone_le_innerDual d hw) hw0
      rw [inner_hermId_left] at hpos; linarith
    have htr_im : (w.toMatrix.trace).im = 0 := by
      have hst : star w.toMatrix.trace = w.toMatrix.trace := by
        rw [← Matrix.trace_conjTranspose, w.isHermitian_toMatrix.eq]
      have him := congrArg Complex.im hst
      simp only [RCLike.star_def, Complex.conj_im] at him; linarith
    let t : ℝ := (w.toMatrix.trace).re
    have htr_c : w.toMatrix.trace = (t : ℂ) := Complex.ext rfl htr_im
    refine ⟨t, htr_pos.le, t⁻¹ • w, ⟨(hermPsdtCone d).smul_mem hw (inv_nonneg.mpr htr_pos.le), ?_⟩,
      by rw [smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]⟩
    rw [map_smul, Matrix.trace_smul, htr_c, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]

/-- Cut-generation progress predicate of `algo.dual` (`paperv2.tex` `L767–768`). -/
def IsCPCutProgress (P : ConicTensorProgram Z H) (𝒞 : Finset H) (yStar : H)
    (b_over : ℝ) (p' : H) : Prop :=
  yStar ∈ P.relaxedDualFeasible 𝒞 ∧ IsExtremeRay P.coneT p' ∧
    b_over < 0 ∧ inner ℝ yStar p' ≤ b_over

lemma isCPCutProgress_def (P : ConicTensorProgram Z H) (𝒞 : Finset H) (yStar : H)
    (b_over : ℝ) (p' : H) :
    IsCPCutProgress P 𝒞 yStar b_over p' =
      (yStar ∈ P.relaxedDualFeasible 𝒞 ∧ IsExtremeRay P.coneT p' ∧
        b_over < 0 ∧ inner ℝ yStar p' ≤ b_over) := by rfl

@[simp, grind =] lemma isCPCutProgress_iff {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    {yStar : H} {b_over : ℝ} {p' : H} :
    IsCPCutProgress P 𝒞 yStar b_over p' ↔
      yStar ∈ P.relaxedDualFeasible 𝒞 ∧ IsExtremeRay P.coneT p' ∧
        b_over < 0 ∧ inner ℝ yStar p' ≤ b_over := by rfl

theorem IsCPCutProgress.notMem {P : ConicTensorProgram Z H} {𝒞 : Finset H} {yStar : H}
    {b_over : ℝ} {p' : H} (h : IsCPCutProgress P 𝒞 yStar b_over p') : p' ∉ 𝒞 := by
  intro hp'
  have hge := (ConicTensorProgram.mem_relaxedDualFeasible_iff.mp h.1).1 p' hp'
  linarith [h.2.2.1, h.2.2.2]

theorem IsCPCutProgress.notMem_relaxedDualFeasible_insert [DecidableEq H]
    {P : ConicTensorProgram Z H} {𝒞 : Finset H} {yStar : H} {b_over : ℝ} {p' : H}
    (h : IsCPCutProgress P 𝒞 yStar b_over p') :
    yStar ∉ P.relaxedDualFeasible (insert p' 𝒞) := by
  intro hy
  have hge := (ConicTensorProgram.mem_relaxedDualFeasible_iff.mp hy).1 p'
    (Finset.mem_insert_self p' 𝒞)
  linarith [h.2.2.1, h.2.2.2]

theorem IsCPCutProgress.relaxedDualFeasible_ssubset_and_optVal_le [DecidableEq H]
    {P : ConicTensorProgram Z H} {𝒞 : Finset H} {yStar : H} {b_over : ℝ} {p' : H}
    (h : IsCPCutProgress P 𝒞 yStar b_over p') :
    p' ∈ P.coneT ∧ p' ∉ 𝒞 ∧
      P.relaxedDualFeasible (insert p' 𝒞) ⊂ P.relaxedDualFeasible 𝒞 ∧
      P.relaxedDualOptVal (insert p' 𝒞) ≤ P.relaxedDualOptVal 𝒞 := by
  refine ⟨h.2.1.2.1, h.notMem, Set.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩,
    P.relaxedDualOptVal_antitone (Finset.subset_insert p' 𝒞)⟩
  · rw [ConicTensorProgram.mem_relaxedDualFeasible_iff] at hy ⊢
    exact ⟨fun p hp ↦ hy.1 p (Finset.mem_insert_of_mem hp), hy.2⟩
  · exact h.notMem_relaxedDualFeasible_insert (heq.symm ▸ h.1)

/-- Lagrangian lower bound `lb_relax = ub_relax + b_under` maintained in `algo.dual` (`L763`). -/
noncomputable def cpLowerBound (P : ConicTensorProgram Z H) (𝒞 : Finset H) (b_under : ℝ) :
    EReal := P.relaxedDualOptVal 𝒞 + (b_under : EReal)

lemma cpLowerBound_def (P : ConicTensorProgram Z H) (𝒞 : Finset H) (b_under : ℝ) :
    cpLowerBound P 𝒞 b_under = P.relaxedDualOptVal 𝒞 + (b_under : EReal) := by rfl

/-- Soundness of `cpLowerBound` via
`relaxedDualOptVal_add_le_primalOptVal_of_normalized_lower_bound`. -/
theorem cpLowerBound_le_primalOptVal {P : ConicTensorProgram Z H} {𝒞 : Finset H} {B : Set H}
    {yStar : H} {b_under : ℝ} (hy_feas : yStar ∈ P.relaxedDualFeasible 𝒞)
    (hy_opt : P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal))
    (hlm : ∀ y ∈ B, b_under ≤ inner ℝ yStar y)
    (hnorm : (∀ z ∈ P.primalFeasible, P.linMap z + P.offset ∈ B) ∨ ((∀ z ∈ P.primalFeasible,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ B, P.linMap z + P.offset = t • y) ∧ b_under ≤ 0)) :
    cpLowerBound P 𝒞 b_under ≤ P.primalOptVal :=
  P.relaxedDualOptVal_add_le_primalOptVal_of_normalized_lower_bound hy_feas hy_opt hlm hnorm

/-- Unconditional non-degenerate witness for `IsCPTerminationOptimal` on `RealTensorSpace ![1]`
with `yStar = z = realId`, `𝒞 = B = {realId}`, and `b_under = 1`. -/
theorem witness_isCPTerminationOptimal :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, .id ℝ _, -(realId d), realId d⟩
    IsCPTerminationOptimal P {realId d} {realId d} (realId d) (realId d) 1 ∧
      realId d ≠ 0 ∧ (0 : ℝ) < 1 := by
  intro d P
  have hy_feas : realId d ∈ P.relaxedDualFeasible {realId d} := by
    rw [ConicTensorProgram.mem_relaxedDualFeasible_iff]
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hp, inner_realId_one_self]; exact zero_le_one
    · dsimp [P]
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, neg_add_cancel]
      exact (ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d))).zero_mem
  have hrel_opt : P.relaxedDualOptVal {realId d} = (inner ℝ (-P.offset) (realId d) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ConicTensorProgram.relaxedDualOptVal_def, sSup_le_iff, Set.forall_mem_image]
      intro yStar hyStar
      rw [ConicTensorProgram.mem_relaxedDualFeasible_iff] at hyStar
      have hd : -yStar + realId d ∈ ProperCone.innerDual (realPsdtCone d : Set _) := by
        simpa [P, ContinuousLinearMap.adjoint_id] using hyStar.2
      have hge := ProperCone.mem_innerDual.mp hd (realId_mem_realPsdtCone d)
      rw [inner_add_right, inner_neg_right] at hge
      exact EReal.coe_le_coe_iff.mpr (by dsimp [P]; rw [neg_neg]; linarith)
    · rw [ConicTensorProgram.relaxedDualOptVal_def]
      exact le_sSup ⟨realId d, hy_feas, rfl⟩
  have hz_feas : realId d ∈ P.dualRelaxedPrimalFeasible {realId d} := by
    rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
    refine ⟨realId_mem_realPsdtCone d, fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
    simp [P]
  refine ⟨?_, realId_one_ne_zero, one_pos⟩
  rw [isCPTerminationOptimal_iff]
  refine ⟨by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact realId_mem_realPsdtCone d,
    hy_feas, hrel_opt, hz_feas, by simp [P],
    fun w hw ↦ ⟨inner ℝ (realId d) w, inner_realId_one_nonneg hw, realId d, rfl,
      realTensor_one_eq_smul w⟩,
    zero_le_one, fun y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy, inner_realId_one_self]

/-- Unconditional non-degenerate witness for `IsCPCutProgress` on 2×2 real symmetric tensors
`RealTensorSpace ![2]` with `𝒞 = {e₀e₀ᵀ}`, `yStar = e₀e₀ᵀ - e₁e₁ᵀ`, `b_over = -1`, and
violating extreme ray `p' = e₁e₁ᵀ`. -/
theorem witness_isCPCutProgress :
    let d : Fin 1 → ℕ := fun _ ↦ 2
    let p₀ : RealTensorSpace d :=
      realProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 2) 1)
    let p₁ : RealTensorSpace d :=
      realProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (1 : Fin 2) 1)
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, .id ℝ _, -(realId d), realId d⟩
    IsCPCutProgress P {p₀} (p₀ - p₁) (-1) p₁ ∧
      ({p₀} : Finset (RealTensorSpace d)).Nonempty ∧ p₀ - p₁ ≠ 0 := by
  intro d p₀ p₁ P
  have hp00 : inner ℝ p₀ p₀ = 1 := by
    rw [inner_realProdTensor_realProdTensor]; simp
  have hp10 : inner ℝ p₁ p₀ = 0 := by
    rw [inner_realProdTensor_realProdTensor]; simp [EuclideanSpace.inner_single_left]
  have hp01 : inner ℝ p₀ p₁ = 0 := by rw [real_inner_comm]; exact hp10
  have hp11 : inner ℝ p₁ p₁ = 1 := by
    rw [inner_realProdTensor_realProdTensor]; simp
  have hid : realId d = p₀ + p₁ := by
    ext σ τ
    simp only [toMatrix_realId, map_add, Matrix.add_apply, p₀, p₁, toMatrix_realProdTensor_apply,
      Fin.prod_univ_one, PiLp.ofLp_single, Pi.single_apply]
    have hiff : (σ = τ) ↔ (σ 0 = τ 0) :=
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun k ↦ by rw [Fin.eq_zero k]; exact h⟩
    simp only [Matrix.one_apply, hiff]
    generalize σ 0 = a; generalize τ 0 = b
    fin_cases a <;> fin_cases b <;> simp
  have hy_feas : p₀ - p₁ ∈ P.relaxedDualFeasible {p₀} := by
    rw [ConicTensorProgram.mem_relaxedDualFeasible_iff]
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hp, inner_sub_left, hp00, hp10]; norm_num
    · dsimp [P]
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hid]
      have hsub : -(p₀ - p₁) + (p₀ + p₁) = (2 : ℝ) • p₁ := by module
      rw [hsub]
      exact realPsdtCone_le_innerDual d
        ((realPsdtCone d).smul_mem (realProdTensor_mem_realPsdtCone _) (by norm_num))
  have hext : IsExtremeRay (realPsdtCone d) p₁ := by
    refine isExtremeRay_realProdTensor fun k hk ↦ ?_
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hk
    simp at h1
  have hinner : inner ℝ (p₀ - p₁) p₁ = -1 := by
    rw [inner_sub_left, hp01, hp11]; norm_num
  refine ⟨?_, Finset.singleton_nonempty p₀, fun h0 ↦ ?_⟩
  · rw [isCPCutProgress_iff]
    exact ⟨hy_feas, hext, by norm_num, hinner.le⟩
  · rw [h0, inner_zero_left] at hinner; norm_num at hinner

end CuttingPlane

attribute [nolint defsWithUnderscore]
  IsCPTerminationOptimal IsCPCutProgress cpLowerBound

end Papers.arxiv_2511_05258
