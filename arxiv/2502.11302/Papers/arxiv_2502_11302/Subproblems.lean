module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2502_11302.Assumptions

/-!
# Algorithm Parameters, Normal Trust-Region Step, and Perturbed Newton System

Formalizes `AlgoParams`, the normal trust-region step (`(12)`,
`(25)`, `(26)`), the block Hessian matrix (`(13)`),
and the perturbed Newton KKT system (`(14)`) for `arxiv-2502.11302`.

## Main declarations

- Parameters: `AlgoParams`, `AlgoParams.InRange`, `AlgoParams.standard`,
  `AlgoParams.standard_inRange`, `exists_algoParams_inRange`, `exists_not_algoParams_inRange`.
- Normal step: `IsNormalTRStep`, `existsUnique_isNormalTRStep`, `normalTRStep`,
  `isNormalTRStep_zero_iff`, `IsNormalTRStep.cauchy_decrease`, `IsNormalTRStep.progress_pos_iff`.
- Tangential & Newton system: `hessianBlock`, `kktMatrix`, `IsPerturbedNewtonSol`, `tangStep`,
  `isUnit_kktMatrix_iff_existsUnique_sol`, `hasFullRowRank_of_existsUnique_kkt`,
  `IsPerturbedNewtonSol.tangStep_eq_zero_iff`.

## Source correspondence

* `body.tex`, Section 3:
  `Algorithm 1`, `Eq. (12)`, `Eq. (13)`, `Eq. (14)`, `Eq. (25)`,
  `Eq. (26)`.

## Formalization notes

None.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Algorithm Parameters (`Algorithm 1`) -/

section AlgoParameters

/-- Prescribed hyperparameters `(τ_{-1}, ω, σ, δ_τ, η_s, η_φ, ζ)` (`Algorithm 1`). -/
structure AlgoParams where
  /-- Initial merit parameter upper threshold `τ_{-1} > 0`. -/
  tauNegOne : ℝ
  /-- Normal-step trust-region radius factor `ω > 0`. -/
  omega : ℝ
  /-- Model-reduction fraction `σ ∈ (0, 1)`. -/
  sigma : ℝ
  /-- Merit-parameter contraction factor `δ_τ ∈ (0, 1)`. -/
  deltaTau : ℝ
  /-- Fraction-to-the-boundary parameter `η_s ∈ (0, 1)`. -/
  etaS : ℝ
  /-- Sufficient-decrease (Armijo) slope factor `η_φ ∈ (0, 1)`. -/
  etaPhi : ℝ
  /-- Positive Armijo noise-relaxation margin `ζ > 0`. -/
  zeta : ℝ

/-- Admissible open-interval range conditions on algorithm parameters. -/
@[expose] def AlgoParams.InRange (p : AlgoParams) : Prop :=
  0 < p.tauNegOne ∧ 0 < p.omega ∧ (0 < p.sigma ∧ p.sigma < 1) ∧
    (0 < p.deltaTau ∧ p.deltaTau < 1) ∧ (0 < p.etaS ∧ p.etaS < 1) ∧
    (0 < p.etaPhi ∧ p.etaPhi < 1) ∧ 0 < p.zeta

theorem AlgoParams.inRange_iff (p : AlgoParams) :
    p.InRange ↔ 0 < p.tauNegOne ∧ 0 < p.omega ∧ (0 < p.sigma ∧ p.sigma < 1) ∧
      (0 < p.deltaTau ∧ p.deltaTau < 1) ∧ (0 < p.etaS ∧ p.etaS < 1) ∧
      (0 < p.etaPhi ∧ p.etaPhi < 1) ∧ 0 < p.zeta := by rfl

namespace AlgoParams.InRange
theorem tauNegOne_pos {p : AlgoParams} (h : p.InRange) : 0 < p.tauNegOne := h.1
theorem omega_pos {p : AlgoParams} (h : p.InRange) : 0 < p.omega := h.2.1
theorem sigma_pos {p : AlgoParams} (h : p.InRange) : 0 < p.sigma := h.2.2.1.1
theorem sigma_lt_one {p : AlgoParams} (h : p.InRange) : p.sigma < 1 := h.2.2.1.2
theorem deltaTau_pos {p : AlgoParams} (h : p.InRange) : 0 < p.deltaTau := h.2.2.2.1.1
theorem deltaTau_lt_one {p : AlgoParams} (h : p.InRange) : p.deltaTau < 1 := h.2.2.2.1.2
theorem etaS_pos {p : AlgoParams} (h : p.InRange) : 0 < p.etaS := h.2.2.2.2.1.1
theorem etaS_lt_one {p : AlgoParams} (h : p.InRange) : p.etaS < 1 := h.2.2.2.2.1.2
theorem etaPhi_pos {p : AlgoParams} (h : p.InRange) : 0 < p.etaPhi := h.2.2.2.2.2.1.1
theorem etaPhi_lt_one {p : AlgoParams} (h : p.InRange) : p.etaPhi < 1 := h.2.2.2.2.2.1.2
theorem zeta_pos {p : AlgoParams} (h : p.InRange) : 0 < p.zeta := h.2.2.2.2.2.2
end AlgoParams.InRange

/-- Concrete default choice of admissible algorithm parameters. -/
@[expose] def AlgoParams.standard : AlgoParams where
  tauNegOne := 1; omega := 1; sigma := 1 / 2; deltaTau := 1 / 2
  etaS := 1 / 2; etaPhi := 1 / 2; zeta := 1 / 10

theorem AlgoParams.standard_inRange : AlgoParams.standard.InRange := by
  rw [AlgoParams.inRange_iff]; norm_num [AlgoParams.standard]

theorem exists_algoParams_inRange : ∃ p : AlgoParams, p.InRange :=
  ⟨AlgoParams.standard, AlgoParams.standard_inRange⟩
theorem exists_not_algoParams_inRange : ∃ p : AlgoParams, ¬ p.InRange :=
  ⟨⟨0, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 10⟩, fun h ↦ lt_irrefl 0 h.1⟩

end AlgoParameters

/-! ### 2. Normal Trust-Region Step (`Eq. (12)`, `Eq. (25)`, `Eq. (26)`) -/

section NormalTRStep

variable {n q : ℕ}

/-- Optimality predicate for `(12)`: `v ∈ range(Jᵀ)`, `‖v‖ ≤ ω ‖Jᵀ c‖`,
and `v` minimizes `1/2 ‖c + J w‖^2` over that feasible set. -/
@[expose] def IsNormalTRStep (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (c : EuclideanSpace ℝ (Fin q))
    (ω : ℝ) (v : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : Prop :=
  v ∈ LinearMap.range Jᵀ.toEuclideanLin ∧ ‖v‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ ∧
    ∀ w ∈ LinearMap.range Jᵀ.toEuclideanLin, ‖w‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ →
      (1 / 2 : ℝ) * ‖c + J.toEuclideanLin v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖c + J.toEuclideanLin w‖ ^ 2

theorem isNormalTRStep_def (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (c : EuclideanSpace ℝ (Fin q))
    (ω : ℝ) (v : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    IsNormalTRStep J c ω v ↔
      v ∈ LinearMap.range Jᵀ.toEuclideanLin ∧ ‖v‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ ∧
        ∀ w ∈ LinearMap.range Jᵀ.toEuclideanLin, ‖w‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ →
          (1 / 2 : ℝ) * ‖c + J.toEuclideanLin v‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖c + J.toEuclideanLin w‖ ^ 2 := by rfl

theorem IsNormalTRStep.mem_range {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (h : IsNormalTRStep J c ω v) : v ∈ LinearMap.range Jᵀ.toEuclideanLin := h.1

theorem IsNormalTRStep.norm_le {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (h : IsNormalTRStep J c ω v) : ‖v‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ := h.2.1

theorem IsNormalTRStep.obj_le {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (h : IsNormalTRStep J c ω v) {w : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hw_mem : w ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (hw_norm : ‖w‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖) :
    (1 / 2 : ℝ) * ‖c + J.toEuclideanLin v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖c + J.toEuclideanLin w‖ ^ 2 := h.2.2 w hw_mem hw_norm

private lemma inner_toEuclideanLin_eq_transpose {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ p)
    (y : EuclideanSpace ℝ m) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma inner_eq_transpose_toEuclideanLin {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ p) : ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, real_inner_comm]

theorem IsNormalTRStep.unique {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v₁ v₂ : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (h₁ : IsNormalTRStep J c ω v₁) (h₂ : IsNormalTRStep J c ω v₂) : v₁ = v₂ := by
  let mid : EuclideanSpace ℝ (Fin n ⊕ Fin q) := (1 / 2 : ℝ) • (v₁ + v₂)
  have hmid_norm : ‖mid‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ := by
    have h1 := (norm_add_le v₁ v₂).trans (add_le_add h₁.norm_le h₂.norm_le)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  have hobj_eq : ‖c + J.toEuclideanLin v₁‖ ^ 2 = ‖c + J.toEuclideanLin v₂‖ ^ 2 := by
    linarith [h₁.obj_le h₂.mem_range h₂.norm_le, h₂.obj_le h₁.mem_range h₁.norm_le]
  have hobj_mid : ‖c + J.toEuclideanLin v₁‖ ^ 2 ≤ ‖c + J.toEuclideanLin mid‖ ^ 2 := by
    linarith [h₁.obj_le (Submodule.smul_mem _ _ (Submodule.add_mem _ h₁.mem_range h₂.mem_range))
      hmid_norm]
  let a₁ := c + J.toEuclideanLin v₁; let a₂ := c + J.toEuclideanLin v₂
  have ha_add : a₁ + a₂ = (2 : ℝ) • (c + J.toEuclideanLin mid) := by
    simp only [a₁, a₂, mid, map_smul, map_add, smul_add]; ext i; simp; ring
  have hnorm_add : ‖a₁ + a₂‖ ^ 2 = 4 * ‖c + J.toEuclideanLin mid‖ ^ 2 := by
    rw [ha_add, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; norm_num
  have hJdiff : ‖J.toEuclideanLin (v₁ - v₂)‖ ^ 2 ≤ 0 := by
    rw [← show a₁ - a₂ = J.toEuclideanLin (v₁ - v₂) from by simp only [a₁, a₂, map_sub]; abel]
    nlinarith [parallelogram_law_with_norm ℝ a₁ a₂, hobj_eq, hobj_mid, hnorm_add]
  have hJzero : J.toEuclideanLin (v₁ - v₂) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hJdiff (sq_nonneg _)))
  obtain ⟨t, ht⟩ := Submodule.sub_mem _ h₁.mem_range h₂.mem_range
  have hnorm_diff : ‖v₁ - v₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => rhs; rw [← ht]
    rw [← inner_toEuclideanLin_eq_transpose, hJzero, inner_zero_left]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))

theorem existsUnique_isNormalTRStep (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (c : EuclideanSpace ℝ (Fin q)) {ω : ℝ} (hω : 0 ≤ ω) :
    ∃! v : EuclideanSpace ℝ (Fin n ⊕ Fin q), IsNormalTRStep J c ω v := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (ω * ‖Jᵀ.toEuclideanLin c‖)
  have hK : IsCompact (B ∩ LinearMap.range Jᵀ.toEuclideanLin) :=
    (isCompact_closedBall 0 _).inter_right (Submodule.isClosed_of_finiteDimensional _)
  have h0 : (0 : EuclideanSpace ℝ (Fin n ⊕ Fin q)) ∈ B ∩ LinearMap.range Jᵀ.toEuclideanLin :=
    ⟨Metric.mem_closedBall_self (mul_nonneg hω (norm_nonneg _)), Submodule.zero_mem _⟩
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin n ⊕ Fin q) ↦
      (1 / 2 : ℝ) * ‖c + J.toEuclideanLin w‖ ^ 2 := by
    have hL := LinearMap.continuous_of_finiteDimensional J.toEuclideanLin; fun_prop
  obtain ⟨v, hv_mem, hv_min⟩ := hK.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  have hv_spec : IsNormalTRStep J c ω v := ⟨hv_mem.2,
    by simpa [B, Metric.mem_closedBall, dist_zero_right] using hv_mem.1, fun w hw_mem hw_norm ↦
      hv_min ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw_norm, hw_mem⟩⟩
  exact ⟨v, hv_spec, fun v' hv' ↦ hv'.unique hv_spec⟩

/-- Canonical unique solution of `(12)` (defaulting to `0` if `ω < 0`). -/
noncomputable def normalTRStep (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (ω : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  if hω : 0 ≤ ω then Classical.choose (existsUnique_isNormalTRStep J c hω).exists else 0

theorem normalTRStep_spec (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (c : EuclideanSpace ℝ (Fin q)) {ω : ℝ} (hω : 0 ≤ ω) :
    IsNormalTRStep J c ω (normalTRStep J c ω) := by
  dsimp only [normalTRStep]; split_ifs
  exact Classical.choose_spec (existsUnique_isNormalTRStep J c hω).exists

theorem eq_normalTRStep_of_isNormalTRStep {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} (hω : 0 ≤ ω)
    {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hv : IsNormalTRStep J c ω v) :
    v = normalTRStep J c ω := hv.unique (normalTRStep_spec J c hω)

theorem IsNormalTRStep.eq_zero_of_transpose_mulVec_eq_zero
    {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ}
    {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hv : IsNormalTRStep J c ω v)
    (hc : Jᵀ.toEuclideanLin c = 0) : v = 0 := by
  have hle := hv.norm_le; rw [hc, norm_zero, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

theorem isNormalTRStep_zero_iff {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} (hω : 0 < ω) :
    IsNormalTRStep J c ω 0 ↔ Jᵀ.toEuclideanLin c = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hc ↦ ⟨Submodule.zero_mem _, by simp [hc], fun w _ hw ↦ ?_⟩⟩
  · by_contra hc_ne
    let g := Jᵀ.toEuclideanLin c; let a := ‖J.toEuclideanLin g‖ ^ 2
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
    let t := min ω (‖g‖ ^ 2 / (a + 1))
    have ht_pos : 0 < t := lt_min hω (div_pos hg_pos (by positivity))
    have hw_norm : ‖(-t) • g‖ ≤ ω * ‖g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    have hobj := h0.obj_le ⟨(-t) • c, by simp [g]⟩ hw_norm
    have hinner : ⟪c, (-t) • J.toEuclideanLin g⟫_ℝ = -t * ‖g‖ ^ 2 := by
      rw [inner_smul_right, inner_eq_transpose_toEuclideanLin, real_inner_self_eq_norm_sq]
    have hexpand : ‖c + J.toEuclideanLin ((-t) • g)‖ ^ 2 =
        ‖c‖ ^ 2 - 2 * t * ‖g‖ ^ 2 + t ^ 2 * a := by
      rw [map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ht_pos.le, mul_pow, hinner]; simp only [a]; ring
    rw [show c + J.toEuclideanLin 0 = c by simp, hexpand] at hobj
    have hdiv : ‖g‖ ^ 2 ≤ (1 / 2 : ℝ) * t * a := by nlinarith [ht_pos]
    have h1 : (1 / 2 : ℝ) * t * a ≤ (1 / 2 : ℝ) * (‖g‖ ^ 2 / (a + 1)) * a := by
      nlinarith [min_le_right ω (‖g‖ ^ 2 / (a + 1)), sq_nonneg ‖J.toEuclideanLin g‖]
    have hfrac : a / (a + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one a)
    have h2 : (1 / 2 : ℝ) * (‖g‖ ^ 2 / (a + 1)) * a < ‖g‖ ^ 2 := by
      nlinarith [hg_pos, show (1 / 2 : ℝ) * (‖g‖ ^ 2 / (a + 1)) * a =
        (1 / 2 : ℝ) * (a / (a + 1)) * ‖g‖ ^ 2 by ring]
    linarith
  · rw [hc, norm_zero, mul_zero] at hw; rw [norm_eq_zero.mp (le_antisymm hw (norm_nonneg _))]

theorem IsNormalTRStep.ne_zero_of_transpose_mulVec_ne_zero
    {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ}
    {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hω : 0 < ω) (hv : IsNormalTRStep J c ω v)
    (hc : Jᵀ.toEuclideanLin c ≠ 0) : v ≠ 0 := fun hv0 ↦
  hc ((isNormalTRStep_zero_iff hω).mp (hv0 ▸ hv))

theorem IsNormalTRStep.progress_nonneg {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hω : 0 ≤ ω) (hv : IsNormalTRStep J c ω v) : 0 ≤ ‖c‖ - ‖c + J.toEuclideanLin v‖ := by
  have hobj := hv.obj_le (Submodule.zero_mem _) (by simp [mul_nonneg hω (norm_nonneg _)])
  simp only [map_zero, add_zero] at hobj
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))

theorem IsNormalTRStep.cauchy_decrease {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hω : 0 < ω) (hv : IsNormalTRStep J c ω v) :
    ∃ αHat ∈ Set.Icc 0 ω,
      IsMinOn (fun α : ℝ ↦ (1 / 2 : ℝ) * ‖c + J.toEuclideanLin (α • -(Jᵀ.toEuclideanLin c))‖ ^ 2)
        (Set.Icc 0 ω) αHat ∧
      0 ≤ ‖c‖ - ‖c + J.toEuclideanLin (αHat • -(Jᵀ.toEuclideanLin c))‖ ∧
      ‖c‖ - ‖c + J.toEuclideanLin (αHat • -(Jᵀ.toEuclideanLin c))‖ ≤
        ‖c‖ - ‖c + J.toEuclideanLin v‖ ∧
      -prelimBound (‖J.toEuclideanLin (Jᵀ.toEuclideanLin c)‖ ^ 2)
        (‖Jᵀ.toEuclideanLin c‖ ^ 2) ω ≤ ‖c‖ * (‖c‖ - ‖c + J.toEuclideanLin v‖) := by
  let vHat := -(Jᵀ.toEuclideanLin c)
  let a := ‖J.toEuclideanLin (Jᵀ.toEuclideanLin c)‖ ^ 2; let b := ‖Jᵀ.toEuclideanLin c‖ ^ 2
  have hquad : ∀ α : ℝ, (1 / 2 : ℝ) * ‖c + J.toEuclideanLin (α • vHat)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖c‖ ^ 2 + prelimQuad a b α := fun α ↦ by
    have hi : ⟪c, (-α) • J.toEuclideanLin (Jᵀ.toEuclideanLin c)⟫_ℝ = -α * b := by
      rw [inner_smul_right, inner_eq_transpose_toEuclideanLin, real_inner_self_eq_norm_sq]
    rw [show J.toEuclideanLin (α • vHat) = (-α) • J.toEuclideanLin (Jᵀ.toEuclideanLin c) by
      simp [vHat], norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, hi,
      prelimQuad_def]; simp only [a]; ring
  obtain ⟨αHat, hα_mem, hα_min, hα_bnd⟩ := exists_isMinOn_prelimQuad_le a (sq_nonneg _) hω
  have hmin_obj : IsMinOn (fun α : ℝ ↦ (1 / 2 : ℝ) * ‖c + J.toEuclideanLin (α • vHat)‖ ^ 2)
      (Set.Icc 0 ω) αHat := fun α hα ↦ by
    change (1 / 2 : ℝ) * ‖c + J.toEuclideanLin (αHat • vHat)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖c + J.toEuclideanLin (α • vHat)‖ ^ 2
    rw [hquad αHat, hquad α]; exact add_le_add le_rfl (hα_min hα)
  have hw_norm : ‖αHat • vHat‖ ≤ ω * ‖Jᵀ.toEuclideanLin c‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα_mem.1, norm_neg]
    exact mul_le_mul_of_nonneg_right hα_mem.2 (norm_nonneg _)
  have hv_hat := hv.obj_le ⟨(-αHat) • c, by simp [vHat, smul_neg]⟩ hw_norm
  have hhat_zero : (1 / 2 : ℝ) * ‖c + J.toEuclideanLin (αHat • vHat)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖c‖ ^ 2 := by
    simpa [Set.mem_ofPred_eq] using hmin_obj ⟨le_rfl, hω.le⟩
  have hnv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith :
    ‖c + J.toEuclideanLin v‖ ^ 2 ≤ ‖c + J.toEuclideanLin (αHat • vHat)‖ ^ 2)
  have hnc := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith :
    ‖c + J.toEuclideanLin (αHat • vHat)‖ ^ 2 ≤ ‖c‖ ^ 2)
  exact ⟨αHat, hα_mem, hmin_obj, by linarith, by linarith,
    (by linarith [hquad αHat, hα_bnd, hv_hat] :
      -prelimBound a b ω ≤ (1 / 2 : ℝ) * (‖c‖ ^ 2 - ‖c + J.toEuclideanLin v‖ ^ 2)).trans
      (by linarith [sq_nonneg (‖c‖ - ‖c + J.toEuclideanLin v‖)])⟩

theorem IsNormalTRStep.progress_pos_iff {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} (hω : 0 < ω)
    {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hv : IsNormalTRStep J c ω v) :
    0 < ‖c‖ - ‖c + J.toEuclideanLin v‖ ↔ Jᵀ.toEuclideanLin c ≠ 0 := by
  refine ⟨fun hpos hc0 ↦ ?_, fun hc_ne ↦ ?_⟩
  · rw [hv.eq_zero_of_transpose_mulVec_eq_zero hc0, map_zero, add_zero, sub_self] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨_, _, _, _, _, hpb⟩ := hv.cauchy_decrease hω
    let a := ‖J.toEuclideanLin (Jᵀ.toEuclideanLin c)‖ ^ 2; let b := ‖Jᵀ.toEuclideanLin c‖ ^ 2
    have hb_pos : 0 < b := sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
    have hneg_pb_pos : 0 < -prelimBound a b ω := by
      rw [prelimBound_def]; split_ifs with ha
      · nlinarith [hb_pos, hω]
      · nlinarith [hb_pos, lt_min (div_pos hb_pos (abs_pos.mpr ha)) hω]
    rcases mul_pos_iff.mp (hneg_pb_pos.trans_le hpb) with ⟨_, h2⟩ | ⟨hc_neg, _⟩
    exacts [h2, False.elim ((norm_nonneg c).not_gt hc_neg)]

end NormalTRStep

/-! ### 3. Hessian Block `Eq. (13)` and Perturbed Newton System `Eq. (14)` -/

section PerturbedNewton

variable {n q : ℕ}

/-- Block-diagonal Hessian approximation `W = [[H, 0], [0, Σ]]` (`(13)`). -/
def hessianBlock (H : Matrix (Fin n) (Fin n) ℝ) (SigmaMat : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ := Matrix.fromBlocks H 0 0 SigmaMat

theorem hessianBlock_def (H : Matrix (Fin n) (Fin n) ℝ) (SigmaMat : Matrix (Fin q) (Fin q) ℝ) :
    hessianBlock H SigmaMat = Matrix.fromBlocks H 0 0 SigmaMat := by rfl

theorem isSymm_hessianBlock {H : Matrix (Fin n) (Fin n) ℝ} {SigmaMat : Matrix (Fin q) (Fin q) ℝ}
    (hH : H.IsSymm) (hS : SigmaMat.IsSymm) : (hessianBlock H SigmaMat).IsSymm := by
  simp only [hessianBlock_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hH.eq, hS.eq,
    Matrix.transpose_zero]

private lemma dotProduct_hessianBlock {H : Matrix (Fin n) (Fin n) ℝ}
    {SigmaMat : Matrix (Fin q) (Fin q) ℝ} (x : Fin n ⊕ Fin q → ℝ) :
    star x ⬝ᵥ hessianBlock H SigmaMat *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ H *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ SigmaMat *ᵥ (x ∘ Sum.inr) := by
  simp only [hessianBlock_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    dotProduct, Fintype.sum_sum_type, star_trivial, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private lemma isHermitian_hessianBlock {H : Matrix (Fin n) (Fin n) ℝ}
    {SigmaMat : Matrix (Fin q) (Fin q) ℝ} (hH : H.IsHermitian) (hS : SigmaMat.IsHermitian) :
    (hessianBlock H SigmaMat).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_hessianBlock hH.isSymm hS.isSymm

theorem posDef_hessianBlock {H : Matrix (Fin n) (Fin n) ℝ} {SigmaMat : Matrix (Fin q) (Fin q) ℝ}
    (hH : H.PosDef) (hS : SigmaMat.PosDef) : (hessianBlock H SigmaMat).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_hessianBlock hH.isHermitian hS.isHermitian) fun x hx ↦ ?_
  rw [dotProduct_hessianBlock]; by_cases hx1 : x ∘ Sum.inl = 0
  · simpa [hx1] using hS.dotProduct_mulVec_pos fun h ↦
      hx (funext fun k ↦ by rcases k with i | j; exacts [congrFun hx1 i, congrFun h j])
  · linarith [hH.dotProduct_mulVec_pos hx1, hS.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)]

theorem posSemidef_hessianBlock {H : Matrix (Fin n) (Fin n) ℝ}
    {SigmaMat : Matrix (Fin q) (Fin q) ℝ} (hH : H.PosSemidef) (hS : SigmaMat.PosSemidef) :
    (hessianBlock H SigmaMat).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_hessianBlock hH.isHermitian hS.isHermitian) fun x ↦ by
      rw [dotProduct_hessianBlock]
      exact add_nonneg (hH.dotProduct_mulVec_nonneg _) (hS.dotProduct_mulVec_nonneg _)

/-- Symmetric KKT saddle-point matrix `[[W, Jᵀ], [J, 0]]` in `(14)`. -/
def kktMatrix (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) :
    Matrix ((Fin n ⊕ Fin q) ⊕ Fin q) ((Fin n ⊕ Fin q) ⊕ Fin q) ℝ := Matrix.fromBlocks W Jᵀ J 0

theorem kktMatrix_def (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : kktMatrix W J = Matrix.fromBlocks W Jᵀ J 0 := by rfl

theorem isSymm_kktMatrix {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hW : W.IsSymm)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) : (kktMatrix W J).IsSymm := by
  rw [kktMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hW.eq, Matrix.transpose_transpose,
    Matrix.transpose_zero]

/-- Solution predicate for `(14)`: `W d + Jᵀ y = -g` and `J d = J v`. -/
@[expose] def IsPerturbedNewtonSol (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (g v d : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (y : EuclideanSpace ℝ (Fin q)) : Prop :=
  W.toEuclideanLin d + Jᵀ.toEuclideanLin y = -g ∧ J.toEuclideanLin d = J.toEuclideanLin v

theorem isPerturbedNewtonSol_def (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) (g v d : EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (y : EuclideanSpace ℝ (Fin q)) : IsPerturbedNewtonSol W J g v d y ↔
      W.toEuclideanLin d + Jᵀ.toEuclideanLin y = -g ∧ J.toEuclideanLin d = J.toEuclideanLin v :=
  by rfl

theorem isPerturbedNewtonSol_iff_kktMatrix_mulVec
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ)
    (g v d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (y : EuclideanSpace ℝ (Fin q)) :
    IsPerturbedNewtonSol W J g v d y ↔
      kktMatrix W J *ᵥ Sum.elim d.ofLp y.ofLp =
        Sum.elim (-g).ofLp (J.toEuclideanLin v).ofLp := by
  rw [isPerturbedNewtonSol_def, kktMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨WithLp.ofLp_injective 2 ?_, WithLp.ofLp_injective 2 ?_⟩⟩
  · congr 1
    · ext i; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin q) ↦ z.ofLp i) h1
    · ext j; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin q) ↦ z.ofLp j) h2
  exacts [by ext i; simpa using congrFun h (Sum.inl i),
    by ext j; simpa using congrFun h (Sum.inr j)]

/-- Tangential step `u = d - v`. -/
def tangStep (d v : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin n ⊕ Fin q) := d - v
theorem tangStep_def (d v : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : tangStep d v = d - v := by rfl
theorem IsPerturbedNewtonSol.J_tangStep_eq_zero
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {g v d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {y : EuclideanSpace ℝ (Fin q)}
    (hsol : IsPerturbedNewtonSol W J g v d y) : J.toEuclideanLin (tangStep d v) = 0 := by
  rw [tangStep_def, map_sub, hsol.2, sub_self]

theorem isUnit_kktMatrix_iff_existsUnique_sol
    (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ) :
    IsUnit (kktMatrix W J) ↔
      ∀ rhs : (Fin n ⊕ Fin q) ⊕ Fin q → ℝ, ∃! p, kktMatrix W J *ᵥ p = rhs := by
  refine ⟨fun ⟨M, hM⟩ rhs ↦ ⟨(↑M⁻¹ : Matrix _ _ ℝ) *ᵥ rhs, ?_, fun p hp ↦ ?_⟩, fun huniq ↦ ?_⟩
  · dsimp only; rw [← hM, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · rw [← hp, ← hM, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_injective_iff_isUnit]; intro p₁ p₂ hp
    obtain ⟨_, _, hp_uniq⟩ := huniq (kktMatrix W J *ᵥ p₁)
    exact (hp_uniq p₁ rfl).trans (hp_uniq p₂ hp.symm).symm

theorem hasFullRowRank_of_existsUnique_kkt
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {b : (Fin n ⊕ Fin q) ⊕ Fin q → ℝ} (huniq : ∃! p, kktMatrix W J *ᵥ p = b) :
    IsUnit (kktMatrix W J) ∧ J.HasFullRowRank := by
  have hinj : Function.Injective (kktMatrix W J).mulVec := by
    obtain ⟨p₀, hp₀, hp_uniq⟩ := huniq; intro p₁ p₂ hp
    have hdiff : kktMatrix W J *ᵥ (p₀ + (p₁ - p₂)) = b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, hp, sub_self, add_zero, hp₀]
    exact sub_eq_zero.mp (add_left_cancel ((hp_uniq _ hdiff).trans (add_zero p₀).symm))
  refine ⟨Matrix.mulVec_injective_iff_isUnit.mp hinj, ?_⟩
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]; intro y₁ y₂ hy
  have hsub : Jᵀ *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
  have hkkt : kktMatrix W J *ᵥ Sum.elim 0 (y₁ - y₂) = kktMatrix W J *ᵥ 0 := by
    ext (i | j) <;> simp [kktMatrix_def, Matrix.fromBlocks_mulVec, hsub]
  exact sub_eq_zero.mp (funext fun j ↦ congrFun (hinj hkkt) (Sum.inr j))

theorem IsPerturbedNewtonSol.tangStep_eq_zero_iff
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {g d : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {y : EuclideanSpace ℝ (Fin q)}
    (hsol : IsPerturbedNewtonSol W J g 0 d y)
    (hspd : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin p = 0 → p ≠ 0 → 0 < ⟪p, W.toEuclideanLin p⟫_ℝ) :
    (tangStep d 0 = 0 ↔ g + Jᵀ.toEuclideanLin y = 0) ∧
      ⟪tangStep d 0, W.toEuclideanLin (tangStep d 0)⟫_ℝ = -⟪g, tangStep d 0⟫_ℝ := by
  have hu : tangStep d 0 = d := by rw [tangStep_def, sub_zero]
  have hJd : J.toEuclideanLin d = 0 := by simpa only [map_zero] using hsol.2
  have h1 : W.toEuclideanLin d = -(g + Jᵀ.toEuclideanLin y) := eq_neg_of_add_eq_zero_left
    (by rw [add_left_comm, hsol.1, add_neg_cancel])
  have hinner : ⟪d, W.toEuclideanLin d⟫_ℝ = -⟪g, d⟫_ℝ := by
    have h2 : ⟪d, Jᵀ.toEuclideanLin y⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, Matrix.transpose_transpose,
        hJd, inner_zero_right]
    rw [h1, inner_neg_right, inner_add_right, h2, add_zero, real_inner_comm]
  rw [hu]; refine ⟨⟨fun hd0 ↦ ?_, fun hdual ↦ ?_⟩, hinner⟩
  · have h := hsol.1; rw [hd0, map_zero, zero_add] at h; rw [h, add_neg_cancel]
  · have hWd : W.toEuclideanLin d = 0 := by
      have h := hsol.1; rw [eq_neg_of_add_eq_zero_right hdual] at h
      exact add_right_cancel (h.trans (zero_add (-g)).symm)
    by_contra hd_ne; exact lt_irrefl 0 (by simpa [hWd] using hspd d hJd hd_ne)

end PerturbedNewton

end

end Papers.arxiv_2502_11302
