module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kehan Long, Jorge Cortés, Nikolay Atanasov,
   "Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov
   Functions", arXiv:2505.10947 (v4), https://arxiv.org/abs/2505.10947. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10947.LQRStabilityLMI

/-!
# Scalar Discounted LQR Benchmark and Multi-Step LMI Improvement

Formalization of Examples 3.3 and 4.7 from *Certifying Stability of Reinforcement Learning Policies
using Generalized Lyapunov Functions* (`arXiv:2505.10947v4`), proved under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers:

- The scalar LQR system $x_{k+1} = 2 x_k + u_k$, $\ell(x, u) = x^2 + u^2$, exact discounted and
  undiscounted DARE solutions, optimal gain formula, and exact Schur-stability threshold
  $\gamma^\star = 1 / 3$.
- Exact feasibility threshold $(\sqrt{5} + 1) / 4 \in (0.8090, 0.80902)$ for the classical one-step
  LMI condition.
- Joint non-vacuity witness for `classical_stability_LMI_of_stabilizable_detectable` at
  $\gamma = 9/10$.
- Explicit two-step generalized Lyapunov LMI certificate at $\gamma = 77 / 100 < 0.8090$ with
  weights $\sigma = (0, 2)$, strictly improving on the one-step LMI threshold.

## Main declarations

- `Papers.arxiv_2505_10947.scalarA`, `scalarB`, `scalarC`, `scalarR`
- `Papers.arxiv_2505_10947.scalarUndiscountedP`, `scalarDiscountedP`
- `Papers.arxiv_2505_10947.scalar_lqr_stabilizable`, `scalar_lqr_detectable`
- `Papers.arxiv_2505_10947.scalar_lqr_discounted_dare`, `scalar_lqr_undiscounted_dare`
- `Papers.arxiv_2505_10947.scalar_lqr_gain_eq`, `scalar_lqr_schurStable_iff`
- `Papers.arxiv_2505_10947.scalar_lqr_oneStepLMI_threshold_bounds`
- `Papers.arxiv_2505_10947.scalar_lqr_oneStepLMI_threshold_iff`
- `Papers.arxiv_2505_10947.scalar_lqr_classical_stability_LMI_witness`
- `Papers.arxiv_2505_10947.scalar_lqr_twoStepLMI_improves_oneStep`

## Source correspondence

Compiled source `main.tex` (`arXiv:2505.10947v4`):
- Example 3.3 (`main.tex:331-338`) and Example 4.7 (`main.tex:441-445`):
  `scalarA`, `scalarB`, `scalarC`, `scalarR`, `scalarUndiscountedP`, `scalarDiscountedP`,
  `scalar_lqr_stabilizable`, `scalar_lqr_detectable`, `scalar_lqr_discounted_dare`,
  `scalar_lqr_undiscounted_dare`, `scalar_lqr_gain_eq`, `scalar_lqr_schurStable_iff`,
  `scalar_lqr_oneStepLMI_threshold_bounds`, `scalar_lqr_oneStepLMI_threshold_iff`,
  `scalar_lqr_classical_stability_LMI_witness`, `scalar_lqr_twoStepLMI_improves_oneStep`.

## Formalization Notes

None on the scalar benchmark statements themselves once the discounted ARE, gain, and joint
multi-step LMI are formulated consistently; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology
open scoped Matrix

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_dotProduct_mulVec_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) : S.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv

/-! ### Scalar LQR benchmark and multi-step LMI improvement -/

section ScalarBenchmark

/-- State matrix $A = [2]$ of the scalar LQR benchmark $x_{k+1} = 2 x_k + u_k$. -/
def scalarA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2

/-- Input matrix $B = [1]$ of the scalar LQR benchmark $x_{k+1} = 2 x_k + u_k$. -/
def scalarB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Output matrix $C = [1]$ ($Q = C^\top C = [1]$) of the scalar LQR benchmark. -/
def scalarC : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Control-weight matrix $R = [1]$ of the scalar LQR benchmark. -/
def scalarR : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Exact stabilizing undiscounted DARE solution $P_1 = (2 + \sqrt{5}) I_1$ of the scalar LQR
benchmark. -/
noncomputable def scalarUndiscountedP : Matrix (Fin 1) (Fin 1) ℝ := (2 + Real.sqrt 5) • 1

/-- Exact stabilizing discounted DARE solution
$P_\gamma = \frac{5\gamma - 1 + \sqrt{(5\gamma - 1)^2 + 4\gamma}}{2\gamma} I_1$ of the scalar
LQR benchmark. -/
noncomputable def scalarDiscountedP (γ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ((5 * γ - 1 + Real.sqrt ((5 * γ - 1) ^ 2 + 4 * γ)) / (2 * γ)) • 1

/-- Definitional identity `scalarA = 2 • 1`. -/
theorem scalarA_eq : scalarA = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [scalarA]

/-- Definitional identity `scalarB = 1`. -/
theorem scalarB_eq : scalarB = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [scalarB]

/-- Definitional identity `scalarC = 1`. -/
theorem scalarC_eq : scalarC = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional identity `scalarR = 1`. -/
theorem scalarR_eq : scalarR = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional identity `scalarCᵀ * scalarC = 1`. -/
theorem scalarC_sq_eq : scalarCᵀ * scalarC = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  simp [scalarC_eq]

/-- Definitional unfolding of `scalarUndiscountedP`. -/
theorem scalarUndiscountedP_def :
    scalarUndiscountedP = (2 + Real.sqrt 5) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional unfolding of `scalarDiscountedP`. -/
theorem scalarDiscountedP_def (γ : ℝ) :
    scalarDiscountedP γ =
      ((5 * γ - 1 + Real.sqrt ((5 * γ - 1) ^ 2 + 4 * γ)) / (2 * γ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

private lemma isSymm_scalarQ : (scalarCᵀ * scalarC).IsSymm := by
  rw [scalarC_sq_eq]; exact Matrix.isSymm_one
private lemma isSymm_scalarR : scalarR.IsSymm := by
  rw [scalarR_eq]; exact Matrix.isSymm_one

private lemma fin1_smul_one_inv {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul])

private lemma fin1_dotProduct_smul_self (c : ℝ) (x : Fin 1 → ℝ) :
    x ⬝ᵥ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x) = c * (x 0 * x 0) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; simp [dotProduct]

private lemma fin1_posDef_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  posDef_of_isSymm_of_forall_dotProduct_mulVec_pos (Matrix.isSymm_one.smul c) fun x hx ↦ by
    rw [fin1_dotProduct_smul_self]
    exact mul_pos hc (mul_self_pos.mpr fun h0 ↦ hx (by ext i; fin_cases i; exact h0))

private lemma fin1_posSemidef_smul_one {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
  posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (Matrix.isSymm_one.smul c) fun x ↦ by
    rw [fin1_dotProduct_smul_self]; exact mul_nonneg hc (mul_self_nonneg (x 0))

private lemma fin1_isSchurStable_smul_one_iff {r : ℝ} :
    (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSchurStable ↔ |r| < 1 := by
  refine ⟨fun h ↦ ?_, Matrix.isSchurStable_smul_one⟩
  by_contra hge; push Not at hge
  have h00 : Tendsto (fun k : ℕ ↦ |(((r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0)|)
      atTop (𝓝 0) := by
    have hpi := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp h)) 0)) 0
    simpa using hpi.abs
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto h00 (Filter.Eventually.of_forall fun k ↦ by
    simp only [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      abs_pow]
    exact one_le_pow₀ hge)
  linarith

private lemma scalar_hessian_smul_one (γ p : ℝ) :
    scalarR + γ • (scalarBᵀ * (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * scalarB) =
      (1 + γ * p) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [scalarR, scalarB_eq]; ext i j; fin_cases i; fin_cases j; simp

private lemma scalar_discountedLqrGain_smul_one {γ p : ℝ} (hγ : 0 ≤ γ) (h1gp : 1 + γ * p ≠ 0) :
    discountedLqrGain γ scalarA scalarB scalarR (p • 1) =
      (-2 * γ * p / (1 + γ * p)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [discountedLqrGain_eq hγ, scalar_hessian_smul_one, fin1_smul_one_inv h1gp, scalarA_eq,
    scalarB_eq]; ext i j; fin_cases i; fin_cases j; simp; field_simp

private lemma scalar_discountedClosedLoop_smul_one {γ p : ℝ} (hγ : 0 ≤ γ) (h1gp : 1 + γ * p ≠ 0) :
    discountedClosedLoop γ scalarA scalarB scalarR (p • 1) =
      (2 / (1 + γ * p)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [discountedClosedLoop_def, scalar_discountedLqrGain_smul_one hγ h1gp, scalarA_eq, scalarB_eq]
  ext i j; fin_cases i; fin_cases j; simp; field_simp; ring

private lemma scalar_discountedRiccatiStep_smul_one {γ p : ℝ} (hγ : 0 ≤ γ) (h1gp : 1 + γ * p ≠ 0) :
    discountedRiccatiStep γ scalarA scalarB (scalarCᵀ * scalarC) scalarR (p • 1) =
      (1 + 4 * γ * p - 4 * γ ^ 2 * p ^ 2 / (1 + γ * p)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [discountedRiccatiStep_eq hγ, scalar_hessian_smul_one, fin1_smul_one_inv h1gp, scalarA_eq,
    scalarB_eq, scalarC_sq_eq]; ext i j; fin_cases i; fin_cases j; simp; field_simp; ring

private lemma scalarDisc_pos {γ : ℝ} (hγ : 0 < γ) : 0 < (5 * γ - 1) ^ 2 + 4 * γ := by positivity

private lemma scalarS_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < 5 * γ - 1 + Real.sqrt ((5 * γ - 1) ^ 2 + 4 * γ) := by
  have habs : |5 * γ - 1| < Real.sqrt ((5 * γ - 1) ^ 2 + 4 * γ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_le_abs (5 * γ - 1)]

/-- Stabilizability of `(scalarA, scalarB)`. -/
theorem scalar_lqr_stabilizable : scalarA.IsStabilizable scalarB := by
  rw [Matrix.isStabilizable_iff]; refine ⟨(2 : ℝ) • 1, ?_⟩
  rw [scalarA_eq, scalarB_eq, Matrix.one_mul, sub_self]; exact Matrix.isSchurStable_zero

/-- Detectability of `(scalarA, scalarC)`. -/
theorem scalar_lqr_detectable : scalarA.IsDetectable scalarC := by
  rw [Matrix.isDetectable_iff]; refine ⟨(2 : ℝ) • 1, ?_⟩
  rw [scalarA_eq, scalarC, Matrix.mul_one, sub_self]; exact Matrix.isSchurStable_zero

/-- For every $\gamma \in (0, 1]$, `scalarDiscountedP γ` is the stabilizing discounted DARE
solution of the scalar LQR benchmark. -/
theorem scalar_lqr_discounted_dare {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    IsStabilizingDiscountedDARE γ scalarA scalarB (scalarCᵀ * scalarC) scalarR
      (scalarDiscountedP γ) := by
  have hγ0 : 0 < γ := hγ.1
  let d : ℝ := (5 * γ - 1) ^ 2 + 4 * γ
  let s : ℝ := 5 * γ - 1 + Real.sqrt d
  let pγ : ℝ := s / (2 * γ)
  have hd_pos : 0 < d := scalarDisc_pos hγ0
  have hpγ_pos : 0 < pγ := div_pos (scalarS_pos hγ0) (by linarith)
  have hpγ_quad : γ * pγ ^ 2 - (5 * γ - 1) * pγ - 1 = 0 := by
    have hsp : 2 * γ * pγ = s := mul_div_cancel₀ s (by linarith)
    have hsq2 : (2 * γ * pγ - (5 * γ - 1)) ^ 2 = d := by
      rw [show 2 * γ * pγ - (5 * γ - 1) = Real.sqrt d by dsimp only [s] at hsp; linarith,
        Real.sq_sqrt hd_pos.le]
    dsimp only [d] at hsq2
    have hfac : 4 * γ * (γ * pγ ^ 2 - (5 * γ - 1) * pγ - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have h1gp_pos : 0 < 1 + γ * pγ := by positivity
  rw [isStabilizingDiscountedDARE_iff]
  refine ⟨(fin1_posDef_smul_one hpγ_pos).posSemidef, ?_, ?_⟩
  · change discountedRiccatiStep γ scalarA scalarB (scalarCᵀ * scalarC) scalarR (pγ • 1) = pγ • 1
    rw [scalar_discountedRiccatiStep_smul_one hγ0.le h1gp_pos.ne']
    congr 1; have hne : 1 + γ * pγ ≠ 0 := h1gp_pos.ne'; field_simp; nlinarith
  · change (Real.sqrt γ • discountedClosedLoop γ scalarA scalarB scalarR (pγ • 1)).IsSchurStable
    rw [scalar_discountedClosedLoop_smul_one hγ0.le h1gp_pos.ne', smul_smul,
      fin1_isSchurStable_smul_one_iff]
    have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    rw [mul_div_assoc', abs_of_pos (div_pos (by positivity) h1gp_pos), div_lt_one h1gp_pos]
    have hgp : γ * pγ = s / 2 := by dsimp only [pγ]; have hγ_ne : γ ≠ 0 := hγ0.ne'; field_simp
    have hge_2sqrt : 2 * Real.sqrt γ ≤ Real.sqrt d := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt γ)]
      exact Real.sqrt_le_sqrt (by
        rw [mul_pow, Real.sq_sqrt hγ0.le]; dsimp only [d]; nlinarith [sq_nonneg (5 * γ - 1)])
    have hlin : 2 * Real.sqrt γ < 5 * γ + 1 := by
      nlinarith [sq_nonneg (Real.sqrt γ - 1), Real.sq_sqrt hγ0.le, hγ0]
    rw [hgp]; dsimp only [s]; linarith

/-- `scalarUndiscountedP` is the stabilizing undiscounted DARE solution of the scalar benchmark. -/
theorem scalar_lqr_undiscounted_dare :
    Matrix.IsStabilizingDARE scalarA scalarB (scalarCᵀ * scalarC) scalarR scalarUndiscountedP := by
  have hd := scalar_lqr_discounted_dare (γ := 1) ⟨zero_lt_one, le_rfl⟩
  rw [isStabilizingDiscountedDARE_def, Real.sqrt_one, one_smul, one_smul] at hd
  have hP1 : scalarDiscountedP 1 = scalarUndiscountedP := by
    rw [scalarDiscountedP, scalarUndiscountedP]; congr 1
    have h20 : ((5 * (1 : ℝ) - 1) ^ 2 + 4 * 1) = (2 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h20, Real.sqrt_sq (by positivity)]; ring
  rwa [hP1] at hd

/-- **Optimal Discounted Feedback Gain Formula for the Scalar Benchmark**: the scalar optimal
discounted gain equals $-2 \bigl(1 + 2(5\gamma - 1 + \sqrt{(5\gamma - 1)^2 + 4\gamma})^{-1}
\bigr)^{-1}$ for all $\gamma > 0$. -/
theorem scalar_lqr_gain_eq {γ : ℝ} (hγ : 0 < γ) :
    discountedLqrGain γ scalarA scalarB scalarR (scalarDiscountedP γ) 0 0 =
      -2 * (1 + 2 * (5 * γ - 1 + Real.sqrt ((5 * γ - 1) ^ 2 + 4 * γ))⁻¹)⁻¹ := by
  let s : ℝ := 5 * γ - 1 + Real.sqrt ((5 * γ - 1) ^ 2 + 4 * γ)
  let pγ : ℝ := s / (2 * γ)
  have hs_pos : 0 < s := scalarS_pos hγ
  have hpγ_pos : 0 < pγ := div_pos hs_pos (by linarith)
  have h1gp_pos : 0 < 1 + γ * pγ := by positivity
  change discountedLqrGain γ scalarA scalarB scalarR (pγ • 1) 0 0 = -2 * (1 + 2 * s⁻¹)⁻¹
  rw [scalar_discountedLqrGain_smul_one hγ.le h1gp_pos.ne']
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hgp : γ * pγ = s / 2 := by dsimp only [pγ]; have hγ_ne : γ ≠ 0 := hγ.ne'; field_simp
  rw [show -2 * γ * pγ = -(2 * (γ * pγ)) by ring, hgp]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h1s2 : 1 + s / 2 ≠ 0 := by linarith
  have h12s : 1 + 2 * s⁻¹ ≠ 0 := by positivity
  field_simp; ring

/-- **True Stability Threshold of the Scalar Benchmark** ($\gamma^\star = 1/3$): for
$\gamma \in (0, 1)$, the optimal discounted closed-loop matrix is Schur stable iff
$1 / 3 < \gamma$. -/
theorem scalar_lqr_schurStable_iff {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (discountedClosedLoop γ scalarA scalarB scalarR (scalarDiscountedP γ)).IsSchurStable ↔
      (1 : ℝ) / 3 < γ := by
  have hγ0 : 0 < γ := hγ.1
  let d : ℝ := (5 * γ - 1) ^ 2 + 4 * γ
  let s : ℝ := 5 * γ - 1 + Real.sqrt d
  let pγ : ℝ := s / (2 * γ)
  have hd_pos : 0 < d := scalarDisc_pos hγ0
  have hpγ_pos : 0 < pγ := div_pos (scalarS_pos hγ0) (by linarith)
  have h1gp_pos : 0 < 1 + γ * pγ := by positivity
  have hgp : γ * pγ = s / 2 := by dsimp only [pγ]; have hγ_ne : γ ≠ 0 := hγ0.ne'; field_simp
  change (discountedClosedLoop γ scalarA scalarB scalarR (pγ • 1)).IsSchurStable ↔ (1 : ℝ) / 3 < γ
  rw [scalar_discountedClosedLoop_smul_one hγ0.le h1gp_pos.ne', fin1_isSchurStable_smul_one_iff,
    abs_of_pos (div_pos two_pos h1gp_pos), div_lt_one h1gp_pos, hgp]
  dsimp only [s]
  constructor
  · intro hlt
    by_cases h35 : 3 - 5 * γ ≤ 0
    · linarith
    · push Not at h35
      have h1 := mul_lt_mul'' (by linarith : 3 - 5 * γ < Real.sqrt d) (by linarith) h35.le h35.le
      rw [← sq, ← sq, Real.sq_sqrt hd_pos.le] at h1; dsimp only [d] at h1; nlinarith
  · intro hgt
    by_cases h35 : 3 - 5 * γ ≤ 0
    · linarith [Real.sqrt_pos.mpr hd_pos]
    · push Not at h35
      have habs := sq_lt_sq.mp (show (3 - 5 * γ) ^ 2 < Real.sqrt d ^ 2 by
        rw [Real.sq_sqrt hd_pos.le]; dsimp only [d]; nlinarith)
      rw [abs_of_pos h35, abs_of_pos (Real.sqrt_pos.mpr hd_pos)] at habs; linarith

/-- Numerical enclosure $0.8090 < (\sqrt{5} + 1) / 4 < 0.80902$ of the one-step LMI threshold. -/
theorem scalar_lqr_oneStepLMI_threshold_bounds :
    (8090 : ℝ) / 10000 < (Real.sqrt 5 + 1) / 4 ∧
      (Real.sqrt 5 + 1) / 4 < (80902 : ℝ) / 100000 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have habs := sq_lt_sq.mp (show ((2236 : ℝ) / 1000) ^ 2 < Real.sqrt 5 ^ 2 by rw [hsq5]; norm_num)
    rw [abs_of_pos (by norm_num), abs_of_pos hpos] at habs; linarith
  · have habs := sq_lt_sq.mp (show Real.sqrt 5 ^ 2 < ((223608 : ℝ) / 100000) ^ 2 by
      rw [hsq5]; norm_num)
    rw [abs_of_pos hpos, abs_of_pos (by norm_num)] at habs; linarith

/-- **Exact One-Step LMI Feasibility Threshold for the Scalar Benchmark**: for $\gamma \in (0, 1)$,
the classical one-step LMI conditions are feasible iff $(\sqrt{5} + 1) / 4 < \gamma$. -/
theorem scalar_lqr_oneStepLMI_threshold_iff {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ (S₀ S₁ : Matrix (Fin 1) (Fin 1) ℝ) (ϖ α : ℝ),
        S₀.PosDef ∧ S₁.PosDef ∧ 0 < ϖ ∧ 0 < α ∧
          (-(oneStepLMI scalarA scalarB (scalarCᵀ * scalarC) scalarR S₀ S₁ ϖ)).PosSemidef ∧
          (S₁ - α • scalarUndiscountedP).PosSemidef ∧ ϖ / (ϖ + α) < γ) ↔
      (Real.sqrt 5 + 1) / 4 < γ := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let p₁ : ℝ := 2 + Real.sqrt 5
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hratio_eq : p₁ / (p₁ + 1) = (Real.sqrt 5 + 1) / 4 := by
    have hp1_ne : p₁ + 1 ≠ 0 := by linarith
    dsimp only [p₁]; field_simp; nlinarith
  constructor
  · rintro ⟨S₀, S₁, ϖ, α, hS₀, hS₁, hϖ, hα, hlmi, hcomp, hγ_gt⟩
    let e : Fin 1 → ℝ := fun _ ↦ 1
    have hs₀_pos : 0 < S₀ 0 0 := by
      have he_ne : e ≠ 0 :=
        fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [e] using congrFun h0 (0 : Fin 1))
      simpa [e, dotProduct, Matrix.mulVec] using posDef_quad_pos hS₀ he_ne
    have htop := (posSemidef_neg_oneStepLMI_iff isSymm_scalarQ isSymm_scalarR
      hS₀.isHermitian.isSymm hS₁.isHermitian.isSymm).mp hlmi e 0
    have htop_eval : 3 * S₀ 0 0 + S₁ 0 0 - ϖ ≤ 0 := by
      simp [e, scalarA, scalarB, scalarC_sq_eq, scalarR, Matrix.mulVec, dotProduct] at htop
      linarith
    have hcomp_eval : α * p₁ ≤ S₁ 0 0 := by
      have hc := posSemidef_quad_nonneg hcomp e
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg, scalarUndiscountedP, fin1_dotProduct_smul_self] at hc
      have he1 : e ⬝ᵥ (S₁ *ᵥ e) = S₁ 0 0 := by simp [e, Matrix.mulVec, dotProduct]
      rw [he1, show e 0 = 1 from rfl, mul_one, mul_one] at hc; exact hc
    have hfrac : p₁ / (p₁ + 1) < ϖ / (ϖ + α) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [← hratio_eq]; exact lt_trans hfrac hγ_gt
  · intro hγ_th
    rw [← hratio_eq] at hγ_th
    have hgap : 0 < p₁ + 1 - p₁ / γ := by
      have h1 : p₁ < γ * (p₁ + 1) := (div_lt_iff₀ (by positivity)).mp hγ_th
      linarith [(div_lt_iff₀ hγ.1).mpr (show p₁ < (p₁ + 1) * γ by linarith)]
    let ε : ℝ := (1 / 16) * min 1 (p₁ + 1 - p₁ / γ)
    have hε_pos : 0 < ε := mul_pos (by norm_num) (lt_min zero_lt_one hgap)
    have hε_le : ε ≤ 1 / 16 := by dsimp only [ε]; linarith [min_le_left (1 : ℝ) (p₁ + 1 - p₁ / γ)]
    have h8ε_lt : 8 * ε < p₁ + 1 - p₁ / γ := by
      dsimp only [ε]; linarith [min_le_right (1 : ℝ) (p₁ + 1 - p₁ / γ)]
    let s₁ : ℝ := 1 - 8 * ε
    have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; linarith
    let α : ℝ := s₁ / p₁
    refine ⟨ε • 1, s₁ • 1, 1, α, fin1_posDef_smul_one hε_pos, fin1_posDef_smul_one hs₁_pos,
      zero_lt_one, div_pos hs₁_pos hp₁_pos, ?_, ?_, ?_⟩
    · rw [posSemidef_neg_oneStepLMI_iff isSymm_scalarQ isSymm_scalarR
        (Matrix.isSymm_one.smul ε) (Matrix.isSymm_one.smul s₁)]
      intro x u; simp [scalarA, scalarB, scalarC_sq_eq, scalarR, Matrix.mulVec, dotProduct]
      dsimp only [s₁]; nlinarith [sq_nonneg (x 0), sq_nonneg (2 * x 0 - u 0), sq_nonneg (u 0)]
    · rw [show (s₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) - α • scalarUndiscountedP = 0 by
        rw [scalarUndiscountedP, smul_smul, div_mul_cancel₀ s₁ hp₁_pos.ne', sub_self]]
      exact Matrix.PosSemidef.zero
    · have hα_pos : 0 < α := div_pos hs₁_pos hp₁_pos
      rw [div_lt_iff₀ (by positivity : 0 < 1 + α)]
      have h1α : 1 + α = (p₁ + 1 - 8 * ε) / p₁ := by
        dsimp only [α, s₁]; have hp₁_ne : p₁ ≠ 0 := hp₁_pos.ne'; field_simp; ring
      have hmul : p₁ < γ * (p₁ + 1 - 8 * ε) := by
        have h := (div_lt_iff₀ hγ.1).mp (by linarith : p₁ / γ < p₁ + 1 - 8 * ε); linarith
      rw [h1α, ← mul_div_assoc, lt_div_iff₀ hp₁_pos, one_mul]; exact hmul

/-- **Joint Non-Vacuity Witness for Classical One-Step LMI Certification**: at $\gamma = 9 / 10$,
all hypotheses of `classical_stability_LMI_of_stabilizable_detectable` are jointly satisfied on the
scalar LQR benchmark, certifying classical Lyapunov, Schur, and global exponential stability. -/
theorem scalar_lqr_classical_stability_LMI_witness :
    let γ : ℝ := 9 / 10
    ∃ (S₀ S₁ : Matrix (Fin 1) (Fin 1) ℝ) (ϖ α : ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧ 0 < ϖ ∧ 0 < α ∧
        (-(oneStepLMI scalarA scalarB (scalarCᵀ * scalarC) scalarR S₀ S₁ ϖ)).PosSemidef ∧
        (S₁ - α • scalarUndiscountedP).PosSemidef ∧ ϖ / (ϖ + α) < γ ∧
        let F := discountedClosedLoop γ scalarA scalarB scalarR (scalarDiscountedP γ)
        let V : (Fin 1 → ℝ) → ℝ :=
          fun x ↦ x ⬝ᵥ (scalarDiscountedP γ *ᵥ x) + (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x))
        (∃! P : Matrix (Fin 1) (Fin 1) ℝ,
            IsStabilizingDiscountedDARE γ scalarA scalarB (scalarCᵀ * scalarC) scalarR P) ∧
          IsLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ V ∧
          F.IsSchurStable ∧
          IsDiscreteGloballyExponentiallyStable (fun x : Fin 1 → ℝ ↦ F *ᵥ x) 0 := by
  intro γ
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [γ], by norm_num [γ]⟩
  have hγ_th : (Real.sqrt 5 + 1) / 4 < γ := by
    linarith [scalar_lqr_oneStepLMI_threshold_bounds.2]
  obtain ⟨S₀, S₁, ϖ, α, hS₀, hS₁, hϖ, hα, hlmi, hcomp, hγ_gt⟩ :=
    (scalar_lqr_oneStepLMI_threshold_iff hγ_mem).mpr hγ_th
  refine ⟨S₀, S₁, ϖ, α, hS₀, hS₁, hϖ, hα, hlmi, hcomp, hγ_gt, ?_⟩
  exact classical_stability_LMI_of_stabilizable_detectable
    scalar_lqr_stabilizable scalar_lqr_detectable
    (by simpa [scalarR] using fin1_posDef_smul_one zero_lt_one)
    hγ_mem scalar_lqr_undiscounted_dare
    (scalar_lqr_discounted_dare ⟨hγ_mem.1, hγ_mem.2.le⟩)
    hS₀ hS₁ hϖ hα hlmi hcomp hγ_gt

/-- **Two-Step Generalized Lyapunov LMI Strictly Improves One-Step LMI**: with $M = 2$ and
$\sigma = [0, 2]$ at $\gamma = 77 / 100 < 0.8090 < (\sqrt{5} + 1) / 4$, the one-step LMI is
infeasible whereas $S_0 = \frac{1}{1000} I_1$, $S_1 = \frac{149}{50} I_1$, $\varpi = 1$,
$\alpha = \frac{7}{10}$ satisfy the two-step LMI and certify generalized Lyapunov stability. -/
theorem scalar_lqr_twoStepLMI_improves_oneStep :
    let γ : ℝ := 77 / 100
    let σ : Fin 2 → ℝ := ![0, 2]
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 1000 : ℝ) • 1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (149 / 50 : ℝ) • 1
    let ϖ : ℝ := 1
    let α : ℝ := 7 / 10
    let F := discountedClosedLoop γ scalarA scalarB scalarR (scalarDiscountedP γ)
    let V : (Fin 1 → ℝ) → ℝ :=
      fun x ↦ x ⬝ᵥ (scalarDiscountedP γ *ᵥ x) + (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x))
    γ < (8090 : ℝ) / 10000 ∧
      ¬ (∃ (T₀ T₁ : Matrix (Fin 1) (Fin 1) ℝ) (w a : ℝ),
          T₀.PosDef ∧ T₁.PosDef ∧ 0 < w ∧ 0 < a ∧
            (-(oneStepLMI scalarA scalarB (scalarCᵀ * scalarC) scalarR T₀ T₁ w)).PosSemidef ∧
            (T₁ - a • scalarUndiscountedP).PosSemidef ∧ w / (w + a) < γ) ∧
      (-(multiStepLMI scalarA scalarB (scalarCᵀ * scalarC) scalarR S₀ S₁ ϖ 2 σ)).PosSemidef ∧
      (S₁ - α • scalarUndiscountedP).PosSemidef ∧
      (∑ i : Fin 2, σ i * γ⁻¹ ^ (i.1 + 1)) / (2 : ℝ) < 1 + α / ϖ ∧
      IsGeneralizedLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ 2 (fun _ ↦ σ) V ∧
      F.IsSchurStable := by
  intro γ σ S₀ S₁ ϖ α F V
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [γ], by norm_num [γ]⟩
  have hno_1step : ¬ (∃ (T₀ T₁ : Matrix (Fin 1) (Fin 1) ℝ) (w a : ℝ),
      T₀.PosDef ∧ T₁.PosDef ∧ 0 < w ∧ 0 < a ∧
        (-(oneStepLMI scalarA scalarB (scalarCᵀ * scalarC) scalarR T₀ T₁ w)).PosSemidef ∧
        (T₁ - a • scalarUndiscountedP).PosSemidef ∧ w / (w + a) < γ) := by
    rw [scalar_lqr_oneStepLMI_threshold_iff hγ_mem]
    linarith [scalar_lqr_oneStepLMI_threshold_bounds.1]
  have hlmi2 :
      (-(multiStepLMI scalarA scalarB (scalarCᵀ * scalarC) scalarR S₀ S₁ ϖ 2 σ)).PosSemidef := by
    rw [posSemidef_neg_multiStepLMI_iff isSymm_scalarQ isSymm_scalarR
      (Matrix.isSymm_one.smul (1 / 1000 : ℝ)) (Matrix.isSymm_one.smul (149 / 50 : ℝ))]
    intro x₀ u; rw [multiStepRolloutQuad_def]
    have hw0 : classicalLyapunovWeight 2 σ 0 = 1 := by
      rw [classicalLyapunovWeight_apply]
      rw [show (Finset.univ.filter fun i : Fin 2 ↦ (0 : Fin 2) ≤ i) = Finset.univ by decide]
      simp [σ, Fin.sum_univ_two]
    have hw1 : classicalLyapunovWeight 2 σ 1 = 1 := by
      rw [classicalLyapunovWeight_apply]
      rw [show (Finset.univ.filter fun i : Fin 2 ↦ (1 : Fin 2) ≤ i) = {1} by decide]; simp [σ]
    have ht0 : Matrix.controlTrajectory scalarA scalarB x₀ (extendFiniteControl 2 u) 0 = x₀ := by
      simp
    have ht1 : Matrix.controlTrajectory scalarA scalarB x₀ (extendFiniteControl 2 u) 1 =
        fun _ ↦ 2 * x₀ 0 + u 0 0 := by
      rw [Matrix.controlTrajectory_succ, ht0, extendFiniteControl_of_lt u (by decide : 0 < 2)]
      ext i; fin_cases i; simp [scalarA, scalarB, Matrix.mulVec, dotProduct]
    have ht2 : Matrix.controlTrajectory scalarA scalarB x₀ (extendFiniteControl 2 u) 2 =
        fun _ ↦ 4 * x₀ 0 + 2 * u 0 0 + u 1 0 := by
      rw [Matrix.controlTrajectory_succ, ht1, extendFiniteControl_of_lt u (by decide : 1 < 2)]
      ext i; fin_cases i; simp [scalarA, scalarB, Matrix.mulVec, dotProduct]; ring
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hw0, hw1, ht0, ht1, ht2, σ,
      scalarC_sq_eq, scalarR, Matrix.cons_val_zero, Matrix.cons_val_one,
      fin1_dotProduct_smul_self, Matrix.one_mulVec]
    have hdot : ∀ v : Fin 1 → ℝ, v ⬝ᵥ v = v 0 * v 0 := fun v ↦ by simp [dotProduct]
    simp only [hdot]; dsimp only [ϖ]
    nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 0 + u 0 0), sq_nonneg (u 1 0),
      sq_nonneg (2 * x₀ 0 - 2 * (x₀ 0 + u 0 0)), sq_nonneg (2 * x₀ 0 - u 1 0),
      sq_nonneg (2 * (x₀ 0 + u 0 0) - u 1 0)]
  have hcomp2 : (S₁ - α • scalarUndiscountedP).PosSemidef := by
    rw [show S₁ - α • scalarUndiscountedP =
        ((149 / 50 - (7 / 10) * (2 + Real.sqrt 5)) : ℝ) • 1 by
      dsimp only [S₁, α, scalarUndiscountedP]; rw [smul_smul, sub_smul]]
    refine fin1_posSemidef_smul_one ?_
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have habs := sq_le_sq.mp (show (35 * Real.sqrt 5) ^ 2 ≤ 79 ^ 2 by nlinarith)
    have hpos5 : 0 < 35 * Real.sqrt 5 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    rw [abs_of_pos hpos5, abs_of_pos (by norm_num)] at habs; linarith
  have hγ_cond2 : (∑ i : Fin 2, σ i * γ⁻¹ ^ (i.1 + 1)) / (2 : ℝ) < 1 + α / ϖ := by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, σ, γ, α, ϖ,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hσ_nn : ∀ i : Fin 2, 0 ≤ σ i := by intro i; fin_cases i <;> norm_num [σ]
  have hσ_sum : ((2 : ℕ) : ℝ) ≤ ∑ i : Fin 2, σ i := by simp [Fin.sum_univ_two, σ]
  have hQ_psd : (scalarCᵀ * scalarC).PosSemidef := by
    rw [scalarC_sq_eq]; simpa using (fin1_posDef_smul_one zero_lt_one).posSemidef
  have hR_pos : scalarR.PosDef := by simpa [scalarR] using fin1_posDef_smul_one zero_lt_one
  have hgen := generalized_stability_LMI_repaired hQ_psd hR_pos hγ_mem
    scalar_lqr_undiscounted_dare (scalar_lqr_discounted_dare ⟨hγ_mem.1, hγ_mem.2.le⟩)
    (fin1_posDef_smul_one (by norm_num : (0 : ℝ) < 1 / 1000))
    (fin1_posDef_smul_one (by norm_num : (0 : ℝ) < 149 / 50))
    zero_lt_one (by norm_num : (0 : ℝ) < 7 / 10) (by decide : 0 < 2) hσ_nn hσ_sum
    hlmi2 hcomp2 hγ_cond2
  exact ⟨by norm_num [γ], hno_1step, hlmi2, hcomp2, hγ_cond2, hgen.1, hgen.2.1⟩

end ScalarBenchmark

end Papers.arxiv_2505_10947
