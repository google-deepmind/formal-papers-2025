module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adwait Datar, Nihat Ay, "Convergence
   Properties of Natural Gradient Descent for Minimizing KL Divergence", arXiv:2504.19259 (v2),
   https://arxiv.org/abs/2504.19259. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2504_19259.DiscreteGradient
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
/-!
# Robustness of Natural and Euclidean Gradient Descent to Multiplicative and Additive Noise

Noise robustness of linearized discrete-time Euclidean (`η`-, `θ`-coordinate) and Fisher–Rao
natural gradient descent on `openSimplex n` from `arXiv:2504.19259v2` under standard Lean axioms
(`Discrete-time_analsyis.tex` lines 74–124, `proofs.tex` lines 212–301): relative deterministic
noise (`quadRelPerturbedTraj`, `tendsto_quadRelPerturbedTraj_of_opNorm_lt`,
`destabilizingPerturbation`, `thm_robustness`) and additive i.i.d. random noise
(`IsZeroMeanUnitCovIID`, `quadAddNoiseTraj`, `secondMomentMatrix_quadAddNoiseTraj_succ`,
`tendsto_secondMomentMatrix_quadAddNoiseTraj`, `sigmaEta`, `sigmaTheta`,
`thm_robustness_additive`, `thm8_k_zero_counterexample` at `k = 0` repaired for `k ≥ 1`, and
`joint_discrete_robustness_nonvacuity`).
-/
public section
namespace Papers.arxiv_2504_19259
open Filter InnerProductSpace Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped ENNReal Gradient Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
  Topology
local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "Δ[" m "]" => Fin (m + 1) → ℝ
local notation "𝗠[" m "]" => Matrix (Fin m) (Fin m) ℝ
local notation "S[" m "]" => openSimplex m
private lemma ofLp_toEuclideanLin {n : ℕ} (M : 𝗠[n]) (v : 𝔼[n]) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl
private lemma norm_toEuclideanLin_le {n : ℕ} (M : 𝗠[n]) (v : 𝔼[n]) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]; exact (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
private lemma norm_pow_toEuclideanLin_le {n : ℕ} (M : 𝗠[n]) (k : ℕ) (v : 𝔼[n]) :
    ‖(M ^ k).toEuclideanLin v‖ ≤ ‖M‖ ^ k * ‖v‖ := by
  induction k with | zero => simp | succ k ih =>
    rw [show (M ^ (k + 1)).toEuclideanLin v = M.toEuclideanLin ((M ^ k).toEuclideanLin v) from
      WithLp.ofLp_injective 2 (by simp [pow_succ']), pow_succ', mul_assoc]
    exact (norm_toEuclideanLin_le M _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg M))
private lemma pow_mulVec_smul_self {n : ℕ} {M : 𝗠[n]} {u : Fin n → ℝ} {c : ℝ}
    (hu : M *ᵥ u = c • u) (k : ℕ) : (M ^ k) *ᵥ u = c ^ k • u := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu, smul_smul, pow_succ]
private lemma dotProduct_ofLp_eq_one {n : ℕ} {v : 𝔼[n]} (hv : ‖v‖ = 1) :
    v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have h := real_inner_self_eq_norm_mul_norm v
  rwa [hv, mul_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
private lemma vecMulVec_toEuclideanLin {n : ℕ} {u v : 𝔼[n]} (w : 𝔼[n]) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  rw [real_inner_comm]; ext i; simp only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; ring
private lemma l2_opNorm_vecMulVec_unit {n : ℕ} {u : 𝔼[n]} (hu : ‖u‖ = 1) :
    ‖Matrix.vecMulVec u.ofLp u.ofLp‖ = 1 := by
  set P : 𝗠[n] := Matrix.vecMulVec u.ofLp u.ofLp; rw [Matrix.l2_opNorm_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
  · change ‖P.toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [vecMulVec_toEuclideanLin, norm_smul, hu, mul_one, one_mul, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm u v).trans_eq (by rw [hu, one_mul])
  · have hact := (toEuclideanCLM (𝕜 := ℝ) P).le_opNorm u
    change ‖P.toEuclideanLin u‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) P‖ * ‖u‖ at hact
    rwa [vecMulVec_toEuclideanLin, real_inner_self_eq_norm_mul_norm, hu, one_mul, one_smul, hu,
      mul_one] at hact

/-! ### 1. Relative Deterministic Noise and Multiplicative Stability Margin -/
section RelativeDeterministicNoise
variable {n : ℕ}
/-- Single quadratic gradient-descent step perturbed by multiplicative relative noise `I + Δ`. -/
noncomputable def quadRelPerturbedStep (Q Δ : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x : 𝔼[n]) : 𝔼[n] :=
  x - α • ((1 + Δ) * Q).toEuclideanLin (x - xStar)
theorem quadRelPerturbedStep_def (Q Δ : 𝗠[n]) (xStar α) :
    quadRelPerturbedStep Q Δ xStar α = fun x ↦ x - α • ((1 + Δ) * Q).toEuclideanLin (x - xStar) :=
  by rfl
@[simp, grind =] theorem quadRelPerturbedStep_apply (Q Δ : 𝗠[n]) (xStar α x) :
    quadRelPerturbedStep Q Δ xStar α x =
      x - α • ((1 + Δ) * Q).toEuclideanLin (x - xStar) := by rfl
/-- Discrete-time trajectory of `x(k + 1) = x(k) - α (I + Δ(k)) Q (x(k) - x*)` from `x₀`. -/
noncomputable def quadRelPerturbedTraj (Q : 𝗠[n]) (Δ : ℕ → 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ)
    (x₀ : 𝔼[n]) (k : ℕ) : 𝔼[n] :=
  Nat.rec x₀ (fun j x ↦ quadRelPerturbedStep Q (Δ j) xStar α x) k
@[simp, grind =] theorem quadRelPerturbedTraj_zero (Q : 𝗠[n]) (Δ xStar α x₀) :
    quadRelPerturbedTraj Q Δ xStar α x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem quadRelPerturbedTraj_succ (Q : 𝗠[n]) (Δ xStar α x₀ k) :
    quadRelPerturbedTraj Q Δ xStar α x₀ (k + 1) =
      quadRelPerturbedStep Q (Δ k) xStar α (quadRelPerturbedTraj Q Δ xStar α x₀ k) := by rfl
theorem quadRelPerturbedTraj_sub_xStar_succ (Q : 𝗠[n]) (Δ : ℕ → 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ)
    (x₀ : 𝔼[n]) (k : ℕ) : quadRelPerturbedTraj Q Δ xStar α x₀ (k + 1) - xStar =
      ((1 : 𝗠[n]) - α • ((1 + Δ k) * Q)).toEuclideanLin
        (quadRelPerturbedTraj Q Δ xStar α x₀ k - xStar) := by
  ext i; simp only [quadRelPerturbedTraj_succ, quadRelPerturbedStep_apply, WithLp.ofLp_sub,
    WithLp.ofLp_smul, ofLp_toEuclideanLin, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma quadRelPerturbedTraj_const_sub_xStar (Q D : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n])
    (k : ℕ) : quadRelPerturbedTraj Q (fun _ ↦ D) xStar α x₀ k - xStar =
      (((1 : 𝗠[n]) - α • ((1 + D) * Q)) ^ k).toEuclideanLin (x₀ - xStar) := by
  induction k with | zero => ext i; simp | succ k ih =>
    rw [quadRelPerturbedTraj_sub_xStar_succ, ih]
    exact WithLp.ofLp_injective 2 (by simp [pow_succ'])
/-- Optimal noise-free step size for linearized natural gradient descent (`Q = I`). -/
noncomputable def natGradOptimalStep (m : ℕ) [NeZero m] : ℝ :=
  optimalQuadStep (Matrix.PosDef.one : (1 : 𝗠[m]).PosDef)
theorem natGradOptimalStep_def (m : ℕ) [NeZero m] :
    natGradOptimalStep m = optimalQuadStep (Matrix.PosDef.one : (1 : 𝗠[m]).PosDef) := by rfl
@[simp, grind =] theorem natGradOptimalStep_eq_one {m : ℕ} [NeZero m] :
    natGradOptimalStep m = 1 := optimalQuadStep_one
variable [NeZero n]
/-- Optimal noise-free step size `2 / (λ_min(∇²φ(η_q)) + λ_max(∇²φ(η_q)))` in `η`-coordinates. -/
noncomputable def etaOptimalStep {q : Δ[n]} (hq : q ∈ S[n]) : ℝ :=
  optimalQuadStep (posDef_hessianMat_varphi (phiM_mem_etaDomain hq))
theorem etaOptimalStep_def {q : Δ[n]} (hq : q ∈ S[n]) : etaOptimalStep hq =
    optimalQuadStep (posDef_hessianMat_varphi (phiM_mem_etaDomain hq)) := by rfl
/-- Optimal noise-free step size `2 / (λ_min(∇²ψ(θ_q)) + λ_max(∇²ψ(θ_q)))` in `θ`-coordinates. -/
noncomputable def thetaOptimalStep (q : Δ[n]) : ℝ :=
  optimalQuadStep (posDef_hessianMat_psi (phiE q))
theorem thetaOptimalStep_def (q : Δ[n]) :
    thetaOptimalStep q = optimalQuadStep (posDef_hessianMat_psi (phiE q)) := by rfl
/-- Multiplicatively perturbed `η`-coordinate linearized gradient trajectory from `φ_m(p₀)`. -/
noncomputable def etaRelPerturbedTraj {q : Δ[n]} (hq : q ∈ S[n]) (Δ : ℕ → 𝗠[n]) (p₀ : Δ[n]) :
    ℕ → 𝔼[n] :=
  quadRelPerturbedTraj (hessianMat varphi (phiM q)) Δ (phiM q) (etaOptimalStep hq) (phiM p₀)
@[simp, grind =] theorem etaRelPerturbedTraj_apply {q : Δ[n]} (hq : q ∈ S[n]) (Δ p₀ k) :
    etaRelPerturbedTraj hq Δ p₀ k = quadRelPerturbedTraj (hessianMat varphi (phiM q)) Δ (phiM q)
      (etaOptimalStep hq) (phiM p₀) k := by rfl
/-- Multiplicatively perturbed `θ`-coordinate linearized gradient trajectory from `φ_e(p₀)`. -/
noncomputable def thetaRelPerturbedTraj (q : Δ[n]) (Δ : ℕ → 𝗠[n]) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  quadRelPerturbedTraj (hessianMat psi (phiE q)) Δ (phiE q) (thetaOptimalStep q) (phiE p₀)
@[simp, grind =] theorem thetaRelPerturbedTraj_apply (q : Δ[n]) (Δ p₀ k) :
    thetaRelPerturbedTraj q Δ p₀ k = quadRelPerturbedTraj (hessianMat psi (phiE q)) Δ (phiE q)
      (thetaOptimalStep q) (phiE p₀) k := by rfl
/-- Multiplicatively perturbed natural gradient trajectory in `η`-coordinates from `φ_m(p₀)`. -/
noncomputable def natGradRelPerturbedTrajEta (q : Δ[n]) (Δ : ℕ → 𝗠[n]) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  quadRelPerturbedTraj 1 Δ (phiM q) (natGradOptimalStep n) (phiM p₀)
@[simp, grind =] theorem natGradRelPerturbedTrajEta_apply (q : Δ[n]) (Δ p₀ k) :
    natGradRelPerturbedTrajEta q Δ p₀ k =
      quadRelPerturbedTraj 1 Δ (phiM q) (natGradOptimalStep n) (phiM p₀) k := by rfl
/-- Contraction and stability of `quadRelPerturbedTraj` whenever `‖Δ(k)‖₂ < 1 / cond(Q) - ε`. -/
theorem tendsto_quadRelPerturbedTraj_of_opNorm_lt {Q : 𝗠[n]} (hQ : Q.PosDef) (xStar x₀ : 𝔼[n])
    {Δ : ℕ → 𝗠[n]} {ε : ℝ} (hε : 0 < ε) (hΔ : ∀ k, ‖Δ k‖ < 1 / Q.l2CondNumber - ε) :
    1 - 2 * ε * Q.l2CondNumber / (Q.l2CondNumber + 1) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, ‖quadRelPerturbedTraj Q Δ xStar (optimalQuadStep hQ) x₀ k - xStar‖ ≤
        (1 - 2 * ε * Q.l2CondNumber / (Q.l2CondNumber + 1)) ^ k * ‖x₀ - xStar‖) ∧
      Tendsto (fun k ↦ ‖quadRelPerturbedTraj Q Δ xStar (optimalQuadStep hQ) x₀ k - xStar‖)
        atTop (𝓝 0) := by
  set κ := Q.l2CondNumber; set ρ := 1 - 2 * ε * κ / (κ + 1)
  have hκ₁ : 1 ≤ κ := PosDef.one_le_l2CondNumber hQ
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ₁; have hκ_add : 0 < κ + 1 := by linarith
  have hεκ : ε * κ < 1 := (lt_div_iff₀ hκ_pos).mp (by linarith [norm_nonneg (Δ 0), hΔ 0])
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one hκ_add).mpr (by linarith)),
    sub_lt_self 1 (div_pos (by positivity) hκ_add)⟩
  have hbound (k : ℕ) : ‖quadRelPerturbedTraj Q Δ xStar (optimalQuadStep hQ) x₀ k - xStar‖ ≤
      ρ ^ k * ‖x₀ - xStar‖ := by
    induction k with | zero => simp | succ k ih =>
      set ek := quadRelPerturbedTraj Q Δ xStar (optimalQuadStep hQ) x₀ k - xStar
      have hdecomp : ((1 : 𝗠[n]) - optimalQuadStep hQ • ((1 + Δ k) * Q)).toEuclideanLin ek =
          (1 - optimalQuadStep hQ • Q).toEuclideanLin ek -
            (Δ k).toEuclideanLin ((optimalQuadStep hQ • Q).toEuclideanLin ek) := by
        ext i; simp only [WithLp.ofLp_sub, ofLp_toEuclideanLin, Matrix.sub_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mul, Matrix.one_mul,
          Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have htri := (norm_sub_le _ _).trans (add_le_add
        (norm_toEuclideanLin_le (1 - optimalQuadStep hQ • Q) ek) ((norm_toEuclideanLin_le (Δ k) _
          ).trans (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (optimalQuadStep hQ • Q) ek)
            (norm_nonneg (Δ k)))))
      rw [← hdecomp, PosDef.l2_opNorm_one_sub_optimalQuadStep_smul hQ,
        PosDef.l2_opNorm_optimalQuadStep_smul hQ] at htri
      have hm := mul_le_mul_of_nonneg_right (hΔ k).le
        (div_nonneg (mul_nonneg zero_le_two hκ_pos.le) hκ_add.le)
      have hid : (κ - 1) / (κ + 1) + (1 / κ - ε) * (2 * κ / (κ + 1)) = ρ := by
        dsimp only [ρ]; field_simp [hκ_pos.ne', hκ_add.ne']; ring
      rw [quadRelPerturbedTraj_sub_xStar_succ, pow_succ', mul_assoc]
      exact (htri.trans (by nlinarith [norm_nonneg ek])).trans
        (mul_le_mul_of_nonneg_left ih hρ_mem.1.le)
  refine ⟨hρ_mem, hbound, squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const ‖x₀ - xStar‖
/-- Robust global stability of natural gradient descent under `‖Δ(k)‖₂ < 1 - ε`. -/
theorem thm_robustness_natGrad_stable (q p₀ : Δ[n]) {Δ : ℕ → 𝗠[n]} {ε : ℝ} (hε : 0 < ε)
    (hΔ : ∀ k, ‖Δ k‖ < 1 - ε) :
    Tendsto (fun k ↦ ‖natGradRelPerturbedTrajEta q Δ p₀ k - phiM q‖) atTop (𝓝 0) := by
  have hΔ' (k : ℕ) : ‖Δ k‖ < 1 / (1 : 𝗠[n]).l2CondNumber - ε := by
    simpa [Matrix.l2CondNumber_one] using hΔ k
  simpa [natGradRelPerturbedTrajEta_apply, natGradOptimalStep_def] using
    (tendsto_quadRelPerturbedTraj_of_opNorm_lt Matrix.PosDef.one (phiM q) (phiM p₀) hε hΔ').2.2
/-- Unit eigenvector of a positive-definite matrix `Q` attaining `λ_max(Q)`. -/
noncomputable def maxEigenvector {Q : 𝗠[n]} (hQ : Q.PosDef) : 𝔼[n] :=
  hQ.isHermitian.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨0, Fintype.card_pos⟩)
@[simp] theorem norm_maxEigenvector {Q : 𝗠[n]} (hQ : Q.PosDef) : ‖maxEigenvector hQ‖ = 1 :=
  hQ.isHermitian.eigenvectorBasis.norm_eq_one _
theorem mulVec_maxEigenvector {Q : 𝗠[n]} (hQ : Q.PosDef) :
    Q *ᵥ (maxEigenvector hQ).ofLp = hQ.isHermitian.maxEigenvalue • (maxEigenvector hQ).ofLp := by
  rw [maxEigenvector, hQ.isHermitian.mulVec_eigenvectorBasis,
    hQ.isHermitian.eigenvalues_apply_equivOfCardEq, Matrix.IsHermitian.maxEigenvalue_def]
private lemma one_sub_optimalQuadStep_mulVec_maxEigenvector {Q : 𝗠[n]} (hQ : Q.PosDef) :
    ((1 : 𝗠[n]) - optimalQuadStep hQ • Q) *ᵥ (maxEigenvector hQ).ofLp =
      (-((Q.l2CondNumber - 1) / (Q.l2CondNumber + 1))) • (maxEigenvector hQ).ofLp := by
  have hμ := hQ.minEigenvalue_pos
  have hsum : 0 < hQ.isHermitian.minEigenvalue + hQ.isHermitian.maxEigenvalue := by
    linarith [hQ.isHermitian.minEigenvalue_le_maxEigenvalue]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_maxEigenvector hQ]
  have hs : 1 - optimalQuadStep hQ * hQ.isHermitian.maxEigenvalue =
      -((Q.l2CondNumber - 1) / (Q.l2CondNumber + 1)) := by
    rw [optimalQuadStep_def, PosDef.l2CondNumber_eq_div hQ, div_sub_one hμ.ne',
      div_add_one hμ.ne', div_div_div_cancel_right₀ hμ.ne', add_comm hQ.isHermitian.maxEigenvalue]
    field_simp [hsum.ne']; ring
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [← hs]; ring
/-- Rank-one relative perturbation `(1 / cond(Q)) u_max u_maxᵀ` placing an eigenvalue at `-1`. -/
noncomputable def destabilizingPerturbation {Q : 𝗠[n]} (hQ : Q.PosDef) : 𝗠[n] :=
  (1 / Q.l2CondNumber) • Matrix.vecMulVec (maxEigenvector hQ).ofLp (maxEigenvector hQ).ofLp
theorem destabilizingPerturbation_def {Q : 𝗠[n]} (hQ : Q.PosDef) :
    destabilizingPerturbation hQ =
      (1 / Q.l2CondNumber) • Matrix.vecMulVec (maxEigenvector hQ).ofLp (maxEigenvector hQ).ofLp :=
  by rfl
theorem l2_opNorm_destabilizingPerturbation {Q : 𝗠[n]} (hQ : Q.PosDef) :
    ‖destabilizingPerturbation hQ‖ = 1 / Q.l2CondNumber := by
  have hκ : 0 < Q.l2CondNumber := zero_lt_one.trans_le (PosDef.one_le_l2CondNumber hQ)
  rw [destabilizingPerturbation_def, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hκ),
    l2_opNorm_vecMulVec_unit (norm_maxEigenvector hQ), mul_one]
theorem mulVec_destabilizingPerturbation {Q : 𝗠[n]} (hQ : Q.PosDef) :
    ((1 : 𝗠[n]) - optimalQuadStep hQ • ((1 + destabilizingPerturbation hQ) * Q)) *ᵥ
      (maxEigenvector hQ).ofLp = -(maxEigenvector hQ).ofLp := by
  have hμ := hQ.minEigenvalue_pos
  have hL := hμ.trans_le hQ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsum : 0 < hQ.isHermitian.minEigenvalue + hQ.isHermitian.maxEigenvalue := by linarith
  have hsum' : hQ.isHermitian.maxEigenvalue + hQ.isHermitian.minEigenvalue ≠ 0 := by linarith
  have hPu : Matrix.vecMulVec (maxEigenvector hQ).ofLp (maxEigenvector hQ).ofLp *ᵥ
      (maxEigenvector hQ).ofLp = (maxEigenvector hQ).ofLp := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc,
      ← Finset.mul_sum]
    simpa [dotProduct] using
      congrArg ((maxEigenvector hQ).ofLp i * ·) (dotProduct_ofLp_eq_one (norm_maxEigenvector hQ))
  rw [Matrix.add_mul, Matrix.one_mul, smul_add, ← sub_sub, Matrix.sub_mulVec,
    one_sub_optimalQuadStep_mulVec_maxEigenvector hQ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_maxEigenvector hQ, Matrix.mulVec_smul, destabilizingPerturbation_def,
    Matrix.smul_mulVec, hPu, PosDef.l2CondNumber_eq_div hQ, optimalQuadStep_def]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp [hμ.ne', hL.ne', hsum.ne', hsum']; ring
theorem not_isSchurStable_destabilizingPerturbation {Q : 𝗠[n]} (hQ : Q.PosDef) :
    ¬ ((1 : 𝗠[n]) - optimalQuadStep hQ •
      ((1 + destabilizingPerturbation hQ) * Q)).IsSchurStable := fun hS ↦ by
  obtain ⟨C, _, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hS
  have hm1 : ((1 : 𝗠[n]) - optimalQuadStep hQ • ((1 + destabilizingPerturbation hQ) * Q)) *ᵥ
      (maxEigenvector hQ).ofLp = (-1 : ℝ) • (maxEigenvector hQ).ofLp := by
    simpa using mulVec_destabilizingPerturbation hQ
  have h1 (k : ℕ) : 1 ≤ C * γ ^ k := by
    have hk := hbound k (maxEigenvector hQ).ofLp
    rwa [pow_mulVec_smul_self hm1 k, WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul,
      norm_maxEigenvector hQ, mul_one, mul_one, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow] at hk
  linarith [ge_of_tendsto' (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C) h1]
theorem not_tendsto_quadRelPerturbedTraj_destabilizingPerturbation {Q : 𝗠[n]} (hQ : Q.PosDef)
    (xStar : 𝔼[n]) {s : ℝ} (hs : s ≠ 0) :
    ¬ Tendsto (fun k ↦ ‖quadRelPerturbedTraj Q (fun _ ↦ destabilizingPerturbation hQ) xStar
      (optimalQuadStep hQ) (xStar + s • maxEigenvector hQ) k - xStar‖) atTop (𝓝 0) := by
  intro hlim; set M : 𝗠[n] := 1 - optimalQuadStep hQ • ((1 + destabilizingPerturbation hQ) * Q)
  have hm1 : M *ᵥ (maxEigenvector hQ).ofLp = (-1 : ℝ) • (maxEigenvector hQ).ofLp := by
    simpa [M] using mulVec_destabilizingPerturbation hQ
  have hpow (k : ℕ) : (M ^ k).toEuclideanLin (maxEigenvector hQ) =
      (-1 : ℝ) ^ k • maxEigenvector hQ := WithLp.ofLp_injective 2 (pow_mulVec_smul_self hm1 k)
  have hnorm (k : ℕ) : ‖quadRelPerturbedTraj Q (fun _ ↦ destabilizingPerturbation hQ) xStar
      (optimalQuadStep hQ) (xStar + s • maxEigenvector hQ) k - xStar‖ = |s| := by
    rw [quadRelPerturbedTraj_const_sub_xStar, add_sub_cancel_left, map_smul, hpow k, smul_smul,
      norm_smul, norm_maxEigenvector hQ, mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, mul_one]
  exact (abs_pos.mpr hs).ne'
    (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hnorm k).symm) hlim)
/-- Time-invariant perturbations of norm `1 / κ` destabilizing `η`- and `θ`-gradient descent. -/
theorem thm_robustness_destabilize {q : Δ[n]} (hq : q ∈ S[n]) :
    let H_η := hessianMat varphi (phiM q); let H_θ := hessianMat psi (phiE q)
    let κ := H_η.l2CondNumber
    ∃ Δ_η Δ_θ : 𝗠[n], ‖Δ_η‖ = 1 / κ ∧ ‖Δ_θ‖ = 1 / κ ∧
      ¬ ((1 : 𝗠[n]) - etaOptimalStep hq • ((1 + Δ_η) * H_η)).IsSchurStable ∧
      ¬ ((1 : 𝗠[n]) - thetaOptimalStep q • ((1 + Δ_θ) * H_θ)).IsSchurStable ∧
      (∃ p_η ∈ S[n], ¬ Tendsto (fun k ↦ ‖etaRelPerturbedTraj hq (fun _ ↦ Δ_η) p_η k - phiM q‖)
        atTop (𝓝 0)) ∧
      ∃ p_θ ∈ S[n], ¬ Tendsto (fun k ↦ ‖thetaRelPerturbedTraj q (fun _ ↦ Δ_θ) p_θ k - phiE q‖)
        atTop (𝓝 0) := by
  intro H_η H_θ κ; set hQ_η := posDef_hessianMat_varphi (phiM_mem_etaDomain hq)
  set hQ_θ := posDef_hessianMat_psi (phiE q)
  refine ⟨destabilizingPerturbation hQ_η, destabilizingPerturbation hQ_θ,
    l2_opNorm_destabilizingPerturbation hQ_η, (l2_opNorm_destabilizingPerturbation hQ_θ).trans
      (congrArg (1 / ·) (l2CondNumber_hessianMat_varphi_eq_psi hq).symm),
    not_isSchurStable_destabilizingPerturbation hQ_η,
    not_isSchurStable_destabilizingPerturbation hQ_θ, ?_, ?_⟩
  · obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_etaDomain n) (phiM q) (phiM_mem_etaDomain hq)
    have hs_pos : 0 < r / 2 := half_pos hr_pos
    have hball : phiM q + (r / 2) • maxEigenvector hQ_η ∈ Metric.ball (phiM q) r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_maxEigenvector hQ_η, mul_one,
        Real.norm_eq_abs, abs_of_pos hs_pos]; exact half_lt_self hr_pos
    refine ⟨phiMInv (phiM q + (r / 2) • maxEigenvector hQ_η),
      phiMInv_mem_openSimplex (hr_sub hball), ?_⟩
    simpa only [etaRelPerturbedTraj_apply, etaOptimalStep_def, phiM_phiMInv] using
      not_tendsto_quadRelPerturbedTraj_destabilizingPerturbation hQ_η (phiM q) hs_pos.ne'
  · refine ⟨phiEInv (phiE q + (1 : ℝ) • maxEigenvector hQ_θ), phiEInv_mem_openSimplex _, ?_⟩
    simpa only [thetaRelPerturbedTraj_apply, thetaOptimalStep_def, phiE_phiEInv] using
      not_tendsto_quadRelPerturbedTraj_destabilizingPerturbation hQ_θ (phiE q) one_ne_zero
/-- Combined relative-noise robustness theorem contrasting `1` vs `1 / κ` stability thresholds. -/
theorem thm_robustness {q : Δ[n]} (hq : q ∈ S[n]) :
    let H_η := hessianMat varphi (phiM q); let H_θ := hessianMat psi (phiE q)
    let κ := H_η.l2CondNumber
    (∀ p₀ ∈ S[n], ∀ (Δ : ℕ → 𝗠[n]) {ε : ℝ}, 0 < ε → (∀ k, ‖Δ k‖ < 1 - ε) →
      Tendsto (fun k ↦ ‖natGradRelPerturbedTrajEta q Δ p₀ k - phiM q‖) atTop (𝓝 0)) ∧
    ∃ Δ_η Δ_θ : 𝗠[n], ‖Δ_η‖ = 1 / κ ∧ ‖Δ_θ‖ = 1 / κ ∧
      ¬ ((1 : 𝗠[n]) - etaOptimalStep hq • ((1 + Δ_η) * H_η)).IsSchurStable ∧
      ¬ ((1 : 𝗠[n]) - thetaOptimalStep q • ((1 + Δ_θ) * H_θ)).IsSchurStable ∧
      (∃ p_η ∈ S[n], ¬ Tendsto (fun k ↦ ‖etaRelPerturbedTraj hq (fun _ ↦ Δ_η) p_η k - phiM q‖)
        atTop (𝓝 0)) ∧
      ∃ p_θ ∈ S[n], ¬ Tendsto (fun k ↦ ‖thetaRelPerturbedTraj q (fun _ ↦ Δ_θ) p_θ k - phiE q‖)
        atTop (𝓝 0) :=
  ⟨fun p₀ _ _ _ hε hΔ ↦ thm_robustness_natGrad_stable q p₀ hε hΔ, thm_robustness_destabilize hq⟩
end RelativeDeterministicNoise

/-! ### 2. Additive Random Noise, Lyapunov Covariance Recursion, and Stein Steady State -/
/-- Mutually independent, identically distributed, `L²`, zero-mean, unit-covariance process. -/
def IsZeroMeanUnitCovIID {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (δ : ℕ → Ω → 𝔼[n]) : Prop :=
  iIndepFun δ μ ∧ (∀ k, IdentDistrib (δ k) (δ 0) μ μ) ∧ (∀ k, MemLp (δ k) 2 μ) ∧
    (∀ k, ∫ ω, δ k ω ∂μ = 0) ∧ (∀ k, secondMomentMatrix μ (δ k) = 1)
theorem isZeroMeanUnitCovIID_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (δ : ℕ → Ω → 𝔼[n]) : IsZeroMeanUnitCovIID μ δ =
      (iIndepFun δ μ ∧ (∀ k, IdentDistrib (δ k) (δ 0) μ μ) ∧ (∀ k, MemLp (δ k) 2 μ) ∧
        (∀ k, ∫ ω, δ k ω ∂μ = 0) ∧ (∀ k, secondMomentMatrix μ (δ k) = 1)) := by rfl
@[simp, grind =] theorem isZeroMeanUnitCovIID_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {δ : ℕ → Ω → 𝔼[n]} : IsZeroMeanUnitCovIID μ δ ↔
      iIndepFun δ μ ∧ (∀ k, IdentDistrib (δ k) (δ 0) μ μ) ∧ (∀ k, MemLp (δ k) 2 μ) ∧
        (∀ k, ∫ ω, δ k ω ∂μ = 0) ∧ (∀ k, secondMomentMatrix μ (δ k) = 1) := Iff.rfl
section AdditiveNoiseDynamics
variable {Ω : Type*} {n : ℕ}
/-- Random trajectory of `x(k + 1) = x(k) - α Q (x(k) - x*) + δ(k)` from deterministic `x₀`. -/
noncomputable def quadAddNoiseTraj (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n])
    (δ : ℕ → Ω → 𝔼[n]) (k : ℕ) (ω : Ω) : 𝔼[n] :=
  Nat.rec (fun _ : Ω ↦ x₀) (fun j x ω' ↦ x ω' - α • Q.toEuclideanLin (x ω' - xStar) + δ j ω') k ω
@[simp, grind =] theorem quadAddNoiseTraj_zero (Q : 𝗠[n]) (xStar α x₀) (δ : ℕ → Ω → 𝔼[n]) (ω) :
    quadAddNoiseTraj Q xStar α x₀ δ 0 ω = x₀ := by rfl
@[simp, grind =] theorem quadAddNoiseTraj_succ (Q : 𝗠[n]) (xStar α x₀) (δ : ℕ → Ω → 𝔼[n]) (k ω) :
    quadAddNoiseTraj Q xStar α x₀ δ (k + 1) ω = quadAddNoiseTraj Q xStar α x₀ δ k ω -
      α • Q.toEuclideanLin (quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar) + δ k ω := by rfl
theorem quadAddNoiseTraj_sub_xStar_succ (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n])
    (δ : ℕ → Ω → 𝔼[n]) (k : ℕ) (ω : Ω) : quadAddNoiseTraj Q xStar α x₀ δ (k + 1) ω - xStar =
      ((1 : 𝗠[n]) - α • Q).toEuclideanLin (quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar) +
        δ k ω := by
  ext i; simp only [quadAddNoiseTraj_succ, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    ofLp_toEuclideanLin, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma quadAddNoiseTraj_sub_xStar_closedForm (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n])
    (δ : ℕ → Ω → 𝔼[n]) (k : ℕ) (ω : Ω) :
    let M : 𝗠[n] := 1 - α • Q
    quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar = (M ^ k).toEuclideanLin (x₀ - xStar) +
      ∑ j ∈ Finset.range k, (M ^ (k - 1 - j)).toEuclideanLin (δ j ω) := by
  intro M; induction k with | zero => simp | succ k ih =>
    have hmul (r : ℕ) (v : 𝔼[n]) : M.toEuclideanLin ((M ^ r).toEuclideanLin v) =
        (M ^ (r + 1)).toEuclideanLin v := WithLp.ofLp_injective 2 (by simp [pow_succ'])
    rw [quadAddNoiseTraj_sub_xStar_succ, ih, map_add, hmul k, map_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    rw [show (1 : 𝗠[n]).toEuclideanLin (δ k ω) = δ k ω from
      WithLp.ofLp_injective 2 (Matrix.one_mulVec _), ← add_assoc]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hmul, show k - 1 - j + 1 = k - j by have := Finset.mem_range.mp hj; omega]
variable [NeZero n]
/-- Additive-noise `η`-coordinate linearized gradient trajectory starting from `φ_m(p₀)`. -/
noncomputable def etaAddNoiseTraj {q : Δ[n]} (hq : q ∈ S[n]) (p₀ : Δ[n]) (δ : ℕ → Ω → 𝔼[n]) :
    ℕ → Ω → 𝔼[n] :=
  quadAddNoiseTraj (hessianMat varphi (phiM q)) (phiM q) (etaOptimalStep hq) (phiM p₀) δ
@[simp, grind =] theorem etaAddNoiseTraj_apply {q : Δ[n]} (hq : q ∈ S[n]) (p₀) (δ : ℕ → Ω → 𝔼[n])
    (k ω) : etaAddNoiseTraj hq p₀ δ k ω = quadAddNoiseTraj (hessianMat varphi (phiM q)) (phiM q)
      (etaOptimalStep hq) (phiM p₀) δ k ω := by rfl
/-- Additive-noise `θ`-coordinate linearized gradient trajectory starting from `φ_e(p₀)`. -/
noncomputable def thetaAddNoiseTraj (q p₀ : Δ[n]) (δ : ℕ → Ω → 𝔼[n]) : ℕ → Ω → 𝔼[n] :=
  quadAddNoiseTraj (hessianMat psi (phiE q)) (phiE q) (thetaOptimalStep q) (phiE p₀) δ
@[simp, grind =] theorem thetaAddNoiseTraj_apply (q p₀ : Δ[n]) (δ : ℕ → Ω → 𝔼[n]) (k ω) :
    thetaAddNoiseTraj q p₀ δ k ω = quadAddNoiseTraj (hessianMat psi (phiE q)) (phiE q)
      (thetaOptimalStep q) (phiE p₀) δ k ω := by rfl
/-- Additive-noise natural gradient trajectory in `η`-coordinates starting from `φ_m(p₀)`. -/
noncomputable def natGradAddNoiseTrajEta (q p₀ : Δ[n]) (δ : ℕ → Ω → 𝔼[n]) : ℕ → Ω → 𝔼[n] :=
  quadAddNoiseTraj 1 (phiM q) (natGradOptimalStep n) (phiM p₀) δ
@[simp, grind =] theorem natGradAddNoiseTrajEta_apply (q p₀ : Δ[n]) (δ : ℕ → Ω → 𝔼[n]) (k ω) :
    natGradAddNoiseTrajEta q p₀ δ k ω =
      quadAddNoiseTraj 1 (phiM q) (natGradOptimalStep n) (phiM p₀) δ k ω := by rfl
end AdditiveNoiseDynamics

section SecondMomentAndStein
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
private lemma memLp_coord {X : Ω → 𝔼[n]} (hX : MemLp X 2 μ) (i : Fin n) :
    MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX
private lemma indepFun_quadAddNoiseTraj_sub_xStar (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n])
    {δ : ℕ → Ω → 𝔼[n]} (hind : iIndepFun δ μ) (hmem : ∀ j, MemLp (δ j) 2 μ) (k : ℕ) :
    (fun ω ↦ quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar) ⟂ᵢ[μ] δ k := by
  set M : 𝗠[n] := 1 - α • Q
  have hfin := hind.indepFun_finset₀ (Finset.range k) {k} (by simp) fun i ↦
    (hmem i).aestronglyMeasurable.aemeasurable
  let φ : (Finset.range k → 𝔼[n]) → 𝔼[n] := fun z ↦ (M ^ k).toEuclideanLin (x₀ - xStar) +
    ∑ j : Finset.range k, (M ^ (k - 1 - j.1)).toEuclideanLin.toContinuousLinearMap (z j)
  refine (hfin.comp (Continuous.measurable (by fun_prop : Continuous φ))
      (measurable_pi_apply (a := ⟨k, Finset.mem_singleton_self k⟩))).congr
    (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_def, φ]; rw [quadAddNoiseTraj_sub_xStar_closedForm]
  congr 1; rw [← Finset.sum_attach (Finset.range k)]; rfl
private lemma secondMomentMatrix_toEuclideanLin {X : Ω → 𝔼[n]} (hX : MemLp X 2 μ) (M : 𝗠[n]) :
    secondMomentMatrix μ (fun ω ↦ M.toEuclideanLin (X ω)) = M * secondMomentMatrix μ X * Mᵀ := by
  ext i j; have hpt (ω : Ω) : (M.toEuclideanLin (X ω)) i * (M.toEuclideanLin (X ω)) j =
      ∑ p : Fin n × Fin n, M i p.1 * M j p.2 * (X ω p.1 * X ω p.2) := by
    change (M *ᵥ (X ω).ofLp) i * (M *ᵥ (X ω).ofLp) j = _
    simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [secondMomentMatrix_apply, integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _
    fun p _ ↦ ((memLp_coord hX p.1).integrable_mul (memLp_coord hX p.2)).const_mul _]
  simp only [integral_const_mul, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply,
    secondMomentMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem isSchurStable_one_sub_optimalQuadStep_smul [NeZero n] {Q : 𝗠[n]} (hQ : Q.PosDef) :
    ((1 : 𝗠[n]) - optimalQuadStep hQ • Q).IsSchurStable := by
  have hκ : 1 ≤ Q.l2CondNumber := PosDef.one_le_l2CondNumber hQ
  refine Matrix.isSchurStable_iff.mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
  rw [PosDef.l2_opNorm_one_sub_optimalQuadStep_smul hQ]
  exact (div_lt_one (by linarith)).mpr (by linarith)
private lemma hasSum_optimal_geometric [NeZero n] {Q : 𝗠[n]} (hQ : Q.PosDef) :
    HasSum (fun k : ℕ ↦ (((Q.l2CondNumber - 1) / (Q.l2CondNumber + 1)) ^ 2) ^ k)
      ((Q.l2CondNumber + 1) ^ 2 / (4 * Q.l2CondNumber)) := by
  set κ := Q.l2CondNumber; set r := (κ - 1) / (κ + 1)
  have hκ₁ : 1 ≤ κ := PosDef.one_le_l2CondNumber hQ
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ₁; have hκ_add : 0 < κ + 1 := by linarith
  have hr1 : r < 1 := (div_lt_one hκ_add).mpr (by linarith)
  have hinv : (1 - r ^ 2)⁻¹ = (κ + 1) ^ 2 / (4 * κ) := inv_eq_of_mul_eq_one_right (by
    dsimp only [r]; field_simp [hκ_pos.ne', hκ_add.ne']; ring)
  exact hinv ▸ hasSum_geometric_of_lt_one (sq_nonneg r)
    (by nlinarith [div_nonneg (by linarith : 0 ≤ κ - 1) hκ_add.le])
theorem steinSeries_one_sub_optimalQuadStep_smul_fin_two {Q : 𝗠[2]} (hQ : Q.PosDef) :
    Matrix.steinSeries ((1 : 𝗠[2]) - optimalQuadStep hQ • Q) 1 =
      ((Q.l2CondNumber + 1) ^ 2 / (4 * Q.l2CondNumber)) • 1 := by
  set α := optimalQuadStep hQ; set M : 𝗠[2] := 1 - α • Q
  set μ₀ := hQ.isHermitian.minEigenvalue; set L₀ := hQ.isHermitian.maxEigenvalue
  set r := (Q.l2CondNumber - 1) / (Q.l2CondNumber + 1); have hμ₀ := hQ.minEigenvalue_pos
  have hsum : 0 < μ₀ + L₀ := by linarith [hQ.isHermitian.minEigenvalue_le_maxEigenvalue]
  have hMsymm : M.IsSymm :=
    Matrix.isSymm_one.sub ((Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).smul α)
  have hQtr : Q.trace = L₀ + μ₀ := by simpa using hQ.isHermitian.add_eigenvalues_fin_two.symm
  have hQdet : Q.det = L₀ * μ₀ := by simpa using hQ.isHermitian.mul_eigenvalues_fin_two.symm
  have hch : M ^ 2 = M.trace • M - M.det • (1 : 𝗠[2]) := by
    ext i j; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring
  have hMtr : M.trace = 0 := by
    rw [show M.trace = 2 - α * Q.trace by simp [M, Matrix.trace_fin_two], hQtr,
      show α = 2 / (μ₀ + L₀) from optimalQuadStep_def hQ]
    field_simp [hsum.ne', (by linarith : L₀ + μ₀ ≠ 0)]; ring
  have hMdet : M.det = -(r ^ 2) := by
    have hr_eq : r = (L₀ - μ₀) / (μ₀ + L₀) := by
      dsimp only [r]; rw [PosDef.l2CondNumber_eq_div hQ, div_sub_one hμ₀.ne', div_add_one hμ₀.ne',
        div_div_div_cancel_right₀ hμ₀.ne', add_comm L₀ μ₀]
    rw [show M.det = 1 - α * Q.trace + α ^ 2 * Q.det by
        simp only [M, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
          zero_ne_one, one_ne_zero]; ring,
      hQtr, hQdet, hr_eq, show α = 2 / (μ₀ + L₀) from optimalQuadStep_def hQ]
    field_simp [hsum.ne']; ring
  exact ((isSchurStable_one_sub_optimalQuadStep_smul hQ).hasSum_steinSeries 1).unique
    (((hasSum_optimal_geometric hQ).smul_const (1 : 𝗠[2])).congr_fun fun k ↦ by
      rw [hMsymm.eq, Matrix.mul_one, ← pow_add, ← two_mul, pow_mul, hch, hMtr, hMdet, zero_smul,
        neg_smul, zero_sub, neg_neg, smul_pow, one_pow])
variable [IsProbabilityMeasure μ]
private lemma memLp_quadAddNoiseTraj_sub_xStar (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n])
    {δ : ℕ → Ω → 𝔼[n]} (hδ : ∀ j, MemLp (δ j) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar) 2 μ := by
  induction k with | zero => simpa using memLp_const (x₀ - xStar) | succ k ih =>
    rw [funext (quadAddNoiseTraj_sub_xStar_succ Q xStar α x₀ δ k)]
    exact (((1 : 𝗠[n]) - α • Q).toEuclideanLin.toContinuousLinearMap.comp_memLp' ih).add (hδ k)
/-- Exact discrete Lyapunov recursion `P(k + 1) = (I - α Q) P(k) (I - α Q) + I` for the error
second-moment matrix under zero-mean unit-covariance i.i.d. additive noise. -/
theorem secondMomentMatrix_quadAddNoiseTraj_succ {Q : 𝗠[n]} (hQ : Q.IsSymm) (xStar : 𝔼[n]) (α : ℝ)
    (x₀ : 𝔼[n]) {δ : ℕ → Ω → 𝔼[n]} (hδ : IsZeroMeanUnitCovIID μ δ) (k : ℕ) :
    secondMomentMatrix μ (fun ω ↦ quadAddNoiseTraj Q xStar α x₀ δ (k + 1) ω - xStar) =
      ((1 : 𝗠[n]) - α • Q) *
        secondMomentMatrix μ (fun ω ↦ quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar) *
        ((1 : 𝗠[n]) - α • Q) + 1 := by
  obtain ⟨hind, -, hmem, hmean, hcov⟩ := hδ
  set M : 𝗠[n] := 1 - α • Q; have hMsymm : M.IsSymm := Matrix.isSymm_one.sub (hQ.smul α)
  have hek := memLp_quadAddNoiseTraj_sub_xStar Q xStar α x₀ hmem k
  set u : Ω → 𝔼[n] := fun ω ↦ M.toEuclideanLin (quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar)
  have hu : MemLp u 2 μ := M.toEuclideanLin.toContinuousLinearMap.comp_memLp' hek
  have huv : u ⟂ᵢ[μ] δ k := (indepFun_quadAddNoiseTraj_sub_xStar Q xStar α x₀ hind hmem k).comp
    M.toEuclideanLin.toContinuousLinearMap.measurable measurable_id
  have hcross (a b : Fin n) : ∫ ω, u ω a * δ k ω b ∂μ = 0 := by
    have hm0 : ∫ ω, δ k ω b ∂μ = 0 := by
      simpa [hmean k] using
        ((EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm ((hmem k).integrable one_le_two))
    simpa [Function.comp_def, hm0] using (huv.comp (EuclideanSpace.proj (𝕜 := ℝ) a).measurable
      (EuclideanSpace.proj (𝕜 := ℝ) b).measurable).integral_fun_mul_eq_mul_integral
      (memLp_coord hu a).aestronglyMeasurable (memLp_coord (hmem k) b).aestronglyMeasurable
  have hi {f g : Ω → 𝔼[n]} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : Fin n) :
      Integrable (fun ω ↦ f ω a * g ω b) μ := (memLp_coord hf a).integrable_mul (memLp_coord hg b)
  have hsum_eq : secondMomentMatrix μ (fun ω ↦ u ω + δ k ω) =
      secondMomentMatrix μ u + secondMomentMatrix μ (δ k) := by
    ext i j; have hpt (ω : Ω) : (u ω + δ k ω) i * (u ω + δ k ω) j =
        (u ω i * u ω j + δ k ω i * δ k ω j) + (u ω i * δ k ω j + δ k ω i * u ω j) := by
      change (u ω i + δ k ω i) * (u ω j + δ k ω j) = _; ring
    rw [secondMomentMatrix_apply, Matrix.add_apply, secondMomentMatrix_apply,
      secondMomentMatrix_apply, integral_congr_ae (Eventually.of_forall hpt),
      integral_add (f := fun ω ↦ u ω i * u ω j + δ k ω i * δ k ω j)
        (g := fun ω ↦ u ω i * δ k ω j + δ k ω i * u ω j)
        ((hi hu hu i j).add (hi (hmem k) (hmem k) i j))
        ((hi hu (hmem k) i j).add (hi (hmem k) hu i j)),
      integral_add (f := fun ω ↦ u ω i * u ω j) (hi hu hu i j) (hi (hmem k) (hmem k) i j),
      integral_add (f := fun ω ↦ u ω i * δ k ω j) (hi hu (hmem k) i j) (hi (hmem k) hu i j),
      hcross i j, show ∫ ω, δ k ω i * u ω j ∂μ = 0 by simpa only [mul_comm] using hcross j i,
      add_zero, add_zero]
  rw [funext (quadAddNoiseTraj_sub_xStar_succ Q xStar α x₀ δ k), hsum_eq,
    secondMomentMatrix_toEuclideanLin hek M, hMsymm.eq, hcov k]
/-- Schur stability, positive-definite Stein steady-state solution, covariance convergence,
Loewner spectral upper bound, and maximum-eigenvalue tightness for `quadAddNoiseTraj`. -/
theorem tendsto_secondMomentMatrix_quadAddNoiseTraj [NeZero n] {Q : 𝗠[n]} (hQ : Q.PosDef)
    (xStar x₀ : 𝔼[n]) {δ : ℕ → Ω → 𝔼[n]} (hδ : IsZeroMeanUnitCovIID μ δ) :
    let α := optimalQuadStep hQ; let M : 𝗠[n] := 1 - α • Q
    let P_inf : 𝗠[n] := Matrix.steinSeries M 1
    let c := (Q.l2CondNumber + 1) ^ 2 / (4 * Q.l2CondNumber)
    M.IsSchurStable ∧ P_inf = M * P_inf * M + 1 ∧ P_inf.PosDef ∧
      Tendsto (fun k ↦ secondMomentMatrix μ
        (fun ω ↦ quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar)) atTop (𝓝 P_inf) ∧
      (c • (1 : 𝗠[n]) - P_inf).PosSemidef ∧
      (isSchurStable_one_sub_optimalQuadStep_smul hQ
        |>.posDef_steinSeries Matrix.PosDef.one).isHermitian.maxEigenvalue = c := by
  intro α M P_inf c; have hQsymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hMsymm : M.IsSymm := Matrix.isSymm_one.sub (hQsymm.smul α)
  have hS : M.IsSchurStable := isSchurStable_one_sub_optimalQuadStep_smul hQ
  have hP_eq : P_inf = M * P_inf * M + 1 := by
    have hst := hS.steinLinearMap_steinSeries 1
    rw [Matrix.steinLinearMap_apply, hMsymm.eq] at hst; exact eq_add_of_sub_eq' hst
  have hP_pd : P_inf.PosDef := hS.posDef_steinSeries Matrix.PosDef.one
  set P : ℕ → 𝗠[n] := fun k ↦
    secondMomentMatrix μ (fun ω ↦ quadAddNoiseTraj Q xStar α x₀ δ k ω - xStar)
  have hdiff (k : ℕ) : P k - P_inf = (M ^ k) * (P 0 - P_inf) * (M ^ k) := by
    induction k with | zero => simp | succ k ih =>
      have hrec := secondMomentMatrix_quadAddNoiseTraj_succ hQsymm xStar α x₀ hδ k
      have hstep : P (k + 1) - P_inf = M * (P k - P_inf) * M := by
        rw [show P (k + 1) = M * P k * M + 1 from hrec, congrArg ((M * P k * M + 1) - ·) hP_eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [hstep, ih]; nth_rw 1 [pow_succ' M k]; rw [pow_succ M k]; simp only [Matrix.mul_assoc]
  have hM0 := Matrix.isSchurStable_iff.mp hS
  have hlimP : Tendsto P atTop (𝓝 P_inf) := by
    simpa only [add_zero, add_sub_cancel] using (tendsto_const_nhds (x := P_inf)).add
      ((by simpa using (hM0.mul_const (P 0 - P_inf)).mul hM0 :
        Tendsto (fun k ↦ (M ^ k) * (P 0 - P_inf) * (M ^ k)) atTop (𝓝 0)).congr
          fun k ↦ (hdiff k).symm)
  set r := (Q.l2CondNumber - 1) / (Q.l2CondNumber + 1)
  have hpsd_lim : (c • (1 : 𝗠[n]) - P_inf).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul c).sub (hS.isSymm_steinSeries Matrix.isSymm_one))) fun x ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hx_sq (y : Fin n → ℝ) : ‖(WithLp.toLp 2 y : 𝔼[n])‖ ^ 2 = y ⬝ᵥ y := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
    have hquad (k : ℕ) : x ⬝ᵥ (((Mᵀ ^ k) * 1 * (M ^ k)) *ᵥ x) =
        ‖(M ^ k).toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
      rw [hMsymm.eq, Matrix.mul_one, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ←
        Matrix.mulVec_transpose, Matrix.transpose_pow, hMsymm.eq, ← hx_sq]; rfl
    have hcont : Continuous (fun A : 𝗠[n] ↦ x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    have hsum1 :
        HasSum (fun k : ℕ ↦ x ⬝ᵥ (((Mᵀ ^ k) * 1 * (M ^ k)) *ᵥ x)) (x ⬝ᵥ (P_inf *ᵥ x)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ (hquad k).symm ▸ sq_nonneg _]
      exact ((hcont.tendsto P_inf).comp (hS.hasSum_steinSeries 1).tendsto_sum_nat).congr
        fun N ↦ by simp only [Function.comp_def, Matrix.sum_mulVec, dotProduct_sum]
    refine hasSum_le (fun k ↦ ?_) hsum1 ((hasSum_optimal_geometric hQ).mul_right (x ⬝ᵥ x))
    have hle := (PosDef.l2_opNorm_one_sub_optimalQuadStep_smul hQ) ▸
      norm_pow_toEuclideanLin_le M k (WithLp.toLp 2 x)
    calc x ⬝ᵥ (((Mᵀ ^ k) * 1 * (M ^ k)) *ᵥ x)
        ≤ (r ^ k * ‖WithLp.toLp 2 x‖) ^ 2 := hquad k ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (r ^ 2) ^ k * (x ⬝ᵥ x) := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hx_sq]
  refine ⟨hS, hP_eq, hP_pd, hlimP, hpsd_lim, le_antisymm ?_ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hP_pd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hnn := hpsd_lim.dotProduct_mulVec_nonneg (hP_pd.isHermitian.eigenvectorBasis i₀).ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hP_pd.isHermitian.mulVec_eigenvectorBasis i₀, hi₀, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_ofLp_eq_one
      (hP_pd.isHermitian.eigenvectorBasis.norm_eq_one i₀), mul_one, mul_one] at hnn; linarith
  · set u := (maxEigenvector hQ).ofLp
    have hku (k : ℕ) : ((Mᵀ ^ k) * 1 * (M ^ k)) *ᵥ u = ((r ^ 2) ^ k) • u := by
      rw [hMsymm.eq, Matrix.mul_one, ← pow_add, ← two_mul,
        pow_mulVec_smul_self (one_sub_optimalQuadStep_mulVec_maxEigenvector hQ), pow_mul, neg_sq]
    have hPu : P_inf *ᵥ u = c • u := tendsto_nhds_unique
      (((by fun_prop : Continuous (fun A : 𝗠[n] ↦ A *ᵥ u)).tendsto P_inf).comp
        (hS.hasSum_steinSeries 1).tendsto_sum_nat |>.congr fun N ↦ by
          simp only [Function.comp_def, Matrix.sum_mulVec, hku]; rfl)
      (((hasSum_optimal_geometric hQ).smul_const u).tendsto_sum_nat)
    have hray := hP_pd.isHermitian.dotProduct_le_maxEigenvalue_mul u
    rwa [hPu, dotProduct_smul, smul_eq_mul, dotProduct_ofLp_eq_one (norm_maxEigenvector hQ),
      mul_one, mul_one] at hray
section CoordinateAdditiveRobustness
variable [NeZero n]
/-- Steady-state error covariance matrix `Σ_η` of `η`-coordinate gradient descent. -/
noncomputable def sigmaEta {q : Δ[n]} (hq : q ∈ S[n]) : 𝗠[n] :=
  Matrix.steinSeries ((1 : 𝗠[n]) - etaOptimalStep hq • hessianMat varphi (phiM q)) 1
theorem sigmaEta_def {q : Δ[n]} (hq : q ∈ S[n]) : sigmaEta hq =
    Matrix.steinSeries ((1 : 𝗠[n]) - etaOptimalStep hq • hessianMat varphi (phiM q)) 1 := by rfl
theorem posDef_sigmaEta {q : Δ[n]} (hq : q ∈ S[n]) : (sigmaEta hq).PosDef :=
  (isSchurStable_one_sub_optimalQuadStep_smul
    (posDef_hessianMat_varphi (phiM_mem_etaDomain hq))).posDef_steinSeries Matrix.PosDef.one
/-- Steady-state error covariance matrix `Σ_θ` of `θ`-coordinate gradient descent. -/
noncomputable def sigmaTheta (q : Δ[n]) : 𝗠[n] :=
  Matrix.steinSeries ((1 : 𝗠[n]) - thetaOptimalStep q • hessianMat psi (phiE q)) 1
theorem sigmaTheta_def (q : Δ[n]) : sigmaTheta q =
    Matrix.steinSeries ((1 : 𝗠[n]) - thetaOptimalStep q • hessianMat psi (phiE q)) 1 := by rfl
theorem posDef_sigmaTheta (q : Δ[n]) : (sigmaTheta q).PosDef :=
  (isSchurStable_one_sub_optimalQuadStep_smul (posDef_hessianMat_psi (phiE q))).posDef_steinSeries
    Matrix.PosDef.one
/-- Repaired additive-noise robustness theorem: steady-state covariance limits, tight Loewner
bounds `((κ + 1)² / (4 κ)) I`, `k = 0` outer product, and `P(k) = I` for all `k ≥ 1`. -/
theorem thm_robustness_additive {q : Δ[n]} (hq : q ∈ S[n]) (p₀ : Δ[n]) {δ : ℕ → Ω → 𝔼[n]}
    (hδ : IsZeroMeanUnitCovIID μ δ) :
    let κ := (hessianMat varphi (phiM q)).l2CondNumber; let c := (κ + 1) ^ 2 / (4 * κ)
    Tendsto (fun k ↦ secondMomentMatrix μ (fun ω ↦ etaAddNoiseTraj hq p₀ δ k ω - phiM q))
        atTop (𝓝 (sigmaEta hq)) ∧
      (c • (1 : 𝗠[n]) - sigmaEta hq).PosSemidef ∧
      Tendsto (fun k ↦ secondMomentMatrix μ (fun ω ↦ thetaAddNoiseTraj q p₀ δ k ω - phiE q))
        atTop (𝓝 (sigmaTheta q)) ∧
      (c • (1 : 𝗠[n]) - sigmaTheta q).PosSemidef ∧
      secondMomentMatrix μ (fun ω ↦ natGradAddNoiseTrajEta q p₀ δ 0 ω - phiM q) =
        Matrix.vecMulVec (phiM p₀ - phiM q).ofLp (phiM p₀ - phiM q).ofLp ∧
      (∀ k ≥ 1, secondMomentMatrix μ (fun ω ↦ natGradAddNoiseTrajEta q p₀ δ k ω - phiM q) = 1) ∧
      (posDef_sigmaEta hq).isHermitian.maxEigenvalue = c ∧
      (posDef_sigmaTheta q).isHermitian.maxEigenvalue = c := by
  intro κ c
  have hη := tendsto_secondMomentMatrix_quadAddNoiseTraj
    (posDef_hessianMat_varphi (phiM_mem_etaDomain hq)) (phiM q) (phiM p₀) hδ
  have hθ := tendsto_secondMomentMatrix_quadAddNoiseTraj
    (posDef_hessianMat_psi (phiE q)) (phiE q) (phiE p₀) hδ
  have hc_θ : ((hessianMat psi (phiE q)).l2CondNumber + 1) ^ 2 /
      (4 * (hessianMat psi (phiE q)).l2CondNumber) = c := by
    rw [(l2CondNumber_hessianMat_varphi_eq_psi hq).symm]
  refine ⟨hη.2.2.2.1, hη.2.2.2.2.1, hθ.2.2.2.1, hc_θ ▸ hθ.2.2.2.2.1, ?_, ?_, hη.2.2.2.2.2,
    hθ.2.2.2.2.2.trans hc_θ⟩
  · ext i j; simp only [secondMomentMatrix_apply, natGradAddNoiseTrajEta_apply,
      quadAddNoiseTraj_zero, integral_const, probReal_univ, one_smul, Matrix.vecMulVec_apply]
  · rintro (_ | m) hk; · omega
    rw [show (fun ω ↦ natGradAddNoiseTrajEta q p₀ δ (m + 1) ω - phiM q) = δ m by
      ext ω i; simp [natGradAddNoiseTrajEta_apply], hδ.2.2.2.2 m]
end CoordinateAdditiveRobustness
end SecondMomentAndStein

/-! ### 3. Exact `n = 2` Equalities, Gaussian IID Witness, Counterexample, and Non-Vacuity -/
theorem sigmaEta_eq_smul_one_fin_two {q : Δ[2]} (hq : q ∈ S[2]) :
    let κ := (hessianMat varphi (phiM q)).l2CondNumber
    sigmaEta hq = ((κ + 1) ^ 2 / (4 * κ)) • (1 : 𝗠[2]) :=
  steinSeries_one_sub_optimalQuadStep_smul_fin_two
    (posDef_hessianMat_varphi (phiM_mem_etaDomain hq))
theorem sigmaTheta_eq_smul_one_fin_two {q : Δ[2]} (hq : q ∈ S[2]) :
    let κ := (hessianMat varphi (phiM q)).l2CondNumber
    sigmaTheta q = ((κ + 1) ^ 2 / (4 * κ)) • (1 : 𝗠[2]) := by
  intro κ; rw [sigmaTheta_def, thetaOptimalStep_def,
    steinSeries_one_sub_optimalQuadStep_smul_fin_two (posDef_hessianMat_psi (phiE q)),
    ← l2CondNumber_hessianMat_varphi_eq_psi hq]
/-- Countable product probability measure of standard multivariate Gaussians on `ℕ → 𝔼[n]`. -/
noncomputable def stdGaussianIIDMeasure (n : ℕ) : Measure (ℕ → 𝔼[n]) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussian 𝔼[n])
theorem stdGaussianIIDMeasure_def (n : ℕ) :
    stdGaussianIIDMeasure n = Measure.infinitePi (fun _ : ℕ ↦ stdGaussian 𝔼[n]) := by rfl
instance instIsProbabilityMeasureStdGaussianIIDMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussianIIDMeasure n) := by
  rw [stdGaussianIIDMeasure_def]; infer_instance
/-- Coordinate evaluation sequence `ω ↦ ω k` realizing an i.i.d. Gaussian noise process. -/
def stdGaussianIIDSeq (n : ℕ) (k : ℕ) (ω : ℕ → 𝔼[n]) : 𝔼[n] := ω k
@[simp, grind =] theorem stdGaussianIIDSeq_apply (n : ℕ) (k : ℕ) (ω : ℕ → 𝔼[n]) :
    stdGaussianIIDSeq n k ω = ω k := by rfl
/-- The coordinate sequence on `stdGaussianIIDMeasure n` satisfies `IsZeroMeanUnitCovIID`. -/
theorem isZeroMeanUnitCovIID_stdGaussian (n : ℕ) :
    IsZeroMeanUnitCovIID (stdGaussianIIDMeasure n) (stdGaussianIIDSeq n) := by
  have hmeas (k : ℕ) : Measurable (stdGaussianIIDSeq n k) := measurable_pi_apply k
  have hmap (k : ℕ) : (stdGaussianIIDMeasure n).map (stdGaussianIIDSeq n k) = stdGaussian 𝔼[n] :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdGaussian 𝔼[n]) k
  have hmem (k : ℕ) : MemLp (stdGaussianIIDSeq n k) 2 (stdGaussianIIDMeasure n) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hmeas k).aemeasurable).mp
      (by rw [hmap k]; exact IsGaussian.memLp_two_id)
  have hmean (k : ℕ) : ∫ ω, stdGaussianIIDSeq n k ω ∂stdGaussianIIDMeasure n = 0 := by
    have hm := integral_map (hmeas k).aemeasurable
      (aestronglyMeasurable_id (μ := (stdGaussianIIDMeasure n).map (stdGaussianIIDSeq n k)))
    dsimp only [id_eq] at hm; rw [hmap k, integral_id_stdGaussian] at hm; exact hm.symm
  have hcov_γ : TauCeti.covMatrix (stdGaussian 𝔼[n]) = 1 := by
    rw [← multivariateGaussian_zero_one]; ext i j; rw [TauCeti.covMatrix_apply]
    exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j
  refine ⟨iIndepFun_infinitePi (P := fun _ : ℕ ↦ stdGaussian 𝔼[n]) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id),
    fun k ↦ ⟨(hmeas k).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap k, hmap 0]⟩,
    hmem, hmean, fun k ↦ ?_⟩
  rw [secondMomentMatrix_eq_covMatrix_add_outer (hmem k), hmap k, hcov_γ, hmean k]; ext i j; simp
/-- Counterexample on `openSimplex 2` at `k = 0`: under the genuine i.i.d. standard Gaussian
process, `E[(η_ng(0) - η_q)(η_ng(0) - η_q)ᵀ] ≠ I` for every `q, p₀ ∈ openSimplex 2`. -/
theorem thm8_k_zero_counterexample :
    let μ := stdGaussianIIDMeasure 2; let δ := stdGaussianIIDSeq 2
    IsZeroMeanUnitCovIID μ δ ∧ ∀ q ∈ S[2], ∀ p₀ ∈ S[2],
      secondMomentMatrix μ (fun ω ↦ natGradAddNoiseTrajEta q p₀ δ 0 ω - phiM q) ≠ 1 := by
  refine ⟨isZeroMeanUnitCovIID_stdGaussian 2, fun q hq p₀ _ heq ↦ ?_⟩
  have hdet := congrArg Matrix.det (heq ▸
    (thm_robustness_additive hq p₀ (isZeroMeanUnitCovIID_stdGaussian 2)).2.2.2.2.1)
  simp only [Matrix.det_one, Matrix.det_fin_two, Matrix.vecMulVec_apply] at hdet
  linarith [show (1 : ℝ) = 0 by linear_combination hdet]
/-- Joint intended-domain non-vacuity witness on `openSimplex 2` simultaneously inhabiting all
hypotheses and conclusions of the relative-noise and additive-noise robustness theorems. -/
theorem joint_discrete_robustness_nonvacuity :
    let q := lemma6CounterDist; let p₀ := uniformDist 2
    let μ := stdGaussianIIDMeasure 2; let δ := stdGaussianIIDSeq 2
    ∃ hq : q ∈ S[2], p₀ ∈ S[2] ∧ p₀ ≠ q ∧ IsZeroMeanUnitCovIID μ δ ∧
      1 < (hessianMat varphi (phiM q)).l2CondNumber ∧
      Tendsto (fun k ↦
        ‖natGradRelPerturbedTrajEta q (fun _ ↦ (1 / 2 : ℝ) • (1 : 𝗠[2])) p₀ k - phiM q‖)
        atTop (𝓝 0) ∧
      (∃ Δ_η : 𝗠[2], ‖Δ_η‖ = 1 / (hessianMat varphi (phiM q)).l2CondNumber ∧
        ∃ p_η ∈ S[2], ¬ Tendsto (fun k ↦ ‖etaRelPerturbedTraj hq (fun _ ↦ Δ_η) p_η k - phiM q‖)
          atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ secondMomentMatrix μ (fun ω ↦ etaAddNoiseTraj hq p₀ δ k ω - phiM q))
        atTop (𝓝 (sigmaEta hq)) ∧
      sigmaEta hq = (((hessianMat varphi (phiM q)).l2CondNumber + 1) ^ 2 /
        (4 * (hessianMat varphi (phiM q)).l2CondNumber)) • (1 : 𝗠[2]) ∧
      (∀ k ≥ 1, secondMomentMatrix μ (fun ω ↦ natGradAddNoiseTrajEta q p₀ δ k ω - phiM q) = 1) ∧
      secondMomentMatrix μ (fun ω ↦ natGradAddNoiseTrajEta q p₀ δ 0 ω - phiM q) ≠ 1 := by
  intro q p₀ μ δ; have hq : q ∈ S[2] := lemma6CounterDist_mem_openSimplex
  have hp₀ : p₀ ∈ S[2] := uniformDist_mem_openSimplex 2
  have hne : p₀ ≠ q := fun h ↦ by
    have h0 := congrFun h 0
    simp only [p₀, q, uniformDist_apply, lemma6CounterDist_def] at h0; norm_num at h0
  have hnorm_half : ∀ _ : ℕ, ‖(1 / 2 : ℝ) • (1 : 𝗠[2])‖ < 1 - (1 / 4 : ℝ) := fun _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_one]; norm_num
  obtain ⟨Δ_η, -, hΔ_η, -, -, -, hp_η, -⟩ := thm_robustness_destabilize hq
  have hadd := thm_robustness_additive hq p₀ (isZeroMeanUnitCovIID_stdGaussian 2)
  exact ⟨hq, hp₀, hne, isZeroMeanUnitCovIID_stdGaussian 2,
    one_lt_l2CondNumber_hessianMat_lossLq (by decide) hq,
    thm_robustness_natGrad_stable q p₀ (by norm_num) hnorm_half,
    ⟨Δ_η, hΔ_η, hp_η⟩, hadd.1, sigmaEta_eq_smul_one_fin_two hq, hadd.2.2.2.2.2.1,
    (thm8_k_zero_counterexample).2 q hq p₀ hp₀⟩
end Papers.arxiv_2504_19259
