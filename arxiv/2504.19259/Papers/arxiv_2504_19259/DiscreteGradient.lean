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
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2504_19259.DivergenceAndHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
/-!
# Discrete-Time Natural and Euclidean Gradient Descent, Quadratic Rates, and Hessian Conditioning

Discrete-time nonlinear, empirical, stochastic, and linearized gradient dynamics for minimizing KL
divergence on `openSimplex n` from `arXiv:2504.19259v2` under standard Lean axioms
(`Discrete-time_analsyis.tex`, `tmlr.tex`, `proofs.tex`): nonlinear/empirical/SGD updates
(`etaGDTraj`, `thetaGDTraj`, `natGradTrajEta`), linearized quadratic dynamics and `θ`-coordinate
linearization (`quadGDTraj`, `hasFDerivAt_natGradLqTheta_phiE`, `affine_map_quadGDTraj_one`),
spectral rates (`thm_nesterov_convex_quadratics`, `convergesDiscreteRate_natGradLinTrajEta`,
`PosDef.l2CondNumber_eq_div`, `PosDef.one_le_l2CondNumber`), and
Hessian conditioning (`etaSorted`, `kappaQ`, `lemma6_counterexample`, `lem_hessian_cond_number`).

Source discrepancies (`arXiv:2504.19259v2`, Lemma 6, `Discrete-time_analsyis.tex:54–60` &
`proofs.tex:207`): since
`t ↦ 1 / t` reverses order on `(0, 1)`, Weyl's rank-one bound on `∇²φ(η_q)` gives
`λ_min(∇²φ(η_q)) ≤ 1 / etaSecondMax` rather than `1 / etaSecondMin` (`lemma6_counterexample` at
`![1 / 7, 3 / 7, 3 / 7] ∈ openSimplex 2`; repaired in `lem_hessian_cond_number`).
-/
public section
namespace Papers.arxiv_2504_19259
open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology
local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "Δ[" m "]" => Fin (m + 1) → ℝ
local notation "𝗠[" m "]" => Matrix (Fin m) (Fin m) ℝ
local notation "S[" m "]" => openSimplex m
local notation "E[" m "]" => etaDomain m
local notation "Sample[" N ", " m "]" => Fin N → Fin (m + 1)
local notation "Batch[" M ", " m "]" => ℕ → Fin M → Fin (m + 1)
private noncomputable def coordCLM {n : ℕ} (i : Fin n) : 𝔼[n] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
@[simp] private lemma coordCLM_apply {n : ℕ} (i : Fin n) (w : 𝔼[n]) :
    coordCLM i w = w.ofLp i := rfl
private lemma ofLp_toEuclideanLin {n : ℕ} (M : 𝗠[n]) (v : 𝔼[n]) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl
private lemma inner_toEuclideanLin_symm {n : ℕ} {M : 𝗠[n]} (hM : M.IsSymm) (u v : 𝔼[n]) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin,
    Matrix.dotProduct_mulVec]; rw [← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

/-! ### 1. Nonlinear, Empirical, Mini-Batch SGD, and Linearized Discrete-Time Dynamics -/
section DiscreteDynamics
variable {n : ℕ}
/-- Single discrete-time Euclidean gradient descent step `η - α ∇L_q(η)` in `η`-coordinates. -/
noncomputable def etaGDStep (q : Δ[n]) (α : ℝ) (η : 𝔼[n]) : 𝔼[n] := η - α • ∇ (lossLqEta q) η
theorem etaGDStep_def (q : Δ[n]) (α) : etaGDStep q α = fun η ↦ η - α • ∇ (lossLqEta q) η := by rfl
@[simp, grind =] theorem etaGDStep_apply (q : Δ[n]) (α η) :
    etaGDStep q α η = η - α • ∇ (lossLqEta q) η := by rfl
theorem etaGDStep_eq_add_hessianMat {q : Δ[n]} {η : 𝔼[n]} (hq : q ∈ S[n]) (hη : η ∈ E[n])
    (α : ℝ) : etaGDStep q α η = η + α • (hessianMat varphi η).toEuclideanLin (phiM q - η) := by
  rw [etaGDStep_apply, gradient_lossLqEta hq hη, smul_neg, sub_neg_eq_add]
/-- Discrete-time Euclidean gradient descent trajectory in `η`-coordinates from `φ_m(p₀)`. -/
noncomputable def etaGDTraj (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) (k : ℕ) : 𝔼[n] :=
  (etaGDStep q α)^[k] (phiM p₀)
theorem etaGDTraj_def (q : Δ[n]) (α p₀ k) :
    etaGDTraj q α p₀ k = (etaGDStep q α)^[k] (phiM p₀) := by rfl
@[simp, grind =] theorem etaGDTraj_zero (q : Δ[n]) (α p₀) : etaGDTraj q α p₀ 0 = phiM p₀ := by rfl
@[simp, grind =] theorem etaGDTraj_succ (q : Δ[n]) (α p₀ k) :
    etaGDTraj q α p₀ (k + 1) = etaGDStep q α (etaGDTraj q α p₀ k) :=
  Function.iterate_succ_apply' _ k _
/-- Single discrete-time Euclidean gradient descent step `θ - α ∇L_q(θ)` in `θ`-coordinates. -/
noncomputable def thetaGDStep (q : Δ[n]) (α : ℝ) (θ : 𝔼[n]) : 𝔼[n] := θ - α • ∇ (lossLqTheta q) θ
theorem thetaGDStep_def (q : Δ[n]) (α) :
    thetaGDStep q α = fun θ ↦ θ - α • ∇ (lossLqTheta q) θ := by rfl
@[simp, grind =] theorem thetaGDStep_apply (q : Δ[n]) (α θ) :
    thetaGDStep q α θ = θ - α • ∇ (lossLqTheta q) θ := by rfl
theorem thetaGDStep_eq {q : Δ[n]} (hq : q ∈ S[n]) (α : ℝ) (θ : 𝔼[n]) :
    thetaGDStep q α θ = θ - α • ∇ psi θ + α • ∇ psi (phiE q) := by
  rw [thetaGDStep_apply, gradient_lossLqTheta hq θ]; module
/-- Discrete-time Euclidean gradient descent trajectory in `θ`-coordinates from `φ_e(p₀)`. -/
noncomputable def thetaGDTraj (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) (k : ℕ) : 𝔼[n] :=
  (thetaGDStep q α)^[k] (phiE p₀)
theorem thetaGDTraj_def (q : Δ[n]) (α p₀ k) :
    thetaGDTraj q α p₀ k = (thetaGDStep q α)^[k] (phiE p₀) := by rfl
@[simp, grind =] theorem thetaGDTraj_zero (q : Δ[n]) (α p₀) :
    thetaGDTraj q α p₀ 0 = phiE p₀ := by rfl
@[simp, grind =] theorem thetaGDTraj_succ (q : Δ[n]) (α p₀ k) :
    thetaGDTraj q α p₀ (k + 1) = thetaGDStep q α (thetaGDTraj q α p₀ k) :=
  Function.iterate_succ_apply' _ k _
/-- Single discrete-time natural gradient descent step `η - α grad L_q(η)` in `η`-coordinates. -/
noncomputable def natGradStepEta (q : Δ[n]) (α : ℝ) (η : 𝔼[n]) : 𝔼[n] := η - α • natGradLqEta q η
theorem natGradStepEta_def (q : Δ[n]) (α) :
    natGradStepEta q α = fun η ↦ η - α • natGradLqEta q η := by rfl
@[simp, grind =] theorem natGradStepEta_apply (q : Δ[n]) (α η) :
    natGradStepEta q α η = η - α • natGradLqEta q η := by rfl
theorem natGradStepEta_eq_affine {q : Δ[n]} {η : 𝔼[n]} (hq : q ∈ S[n]) (hη : η ∈ E[n]) (α : ℝ) :
    natGradStepEta q α η = (1 - α) • η + α • phiM q := by
  rw [natGradStepEta_apply, natGradLqEta_eq_sub hq hη]; module
/-- Discrete-time natural gradient descent trajectory in `η`-coordinates starting at `φ_m(p₀)`. -/
noncomputable def natGradTrajEta (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) (k : ℕ) : 𝔼[n] :=
  (natGradStepEta q α)^[k] (phiM p₀)
theorem natGradTrajEta_def (q : Δ[n]) (α p₀ k) :
    natGradTrajEta q α p₀ k = (natGradStepEta q α)^[k] (phiM p₀) := by rfl
@[simp, grind =] theorem natGradTrajEta_zero (q : Δ[n]) (α p₀) :
    natGradTrajEta q α p₀ 0 = phiM p₀ := by rfl
@[simp, grind =] theorem natGradTrajEta_succ (q : Δ[n]) (α p₀ k) :
    natGradTrajEta q α p₀ (k + 1) = natGradStepEta q α (natGradTrajEta q α p₀ k) :=
  Function.iterate_succ_apply' _ k _
private lemma natGradTrajEta_mem_and_eq {q p₀ : Δ[n]} {α : ℝ} (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n])
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : natGradTrajEta q α p₀ k ∈ E[n] ∧
      natGradTrajEta q α p₀ k = phiM q + (1 - α) ^ k • (phiM p₀ - phiM q) := by
  induction k with | zero => simp [phiM_mem_etaDomain hp₀] | succ k ih =>
    rw [natGradTrajEta_succ, natGradStepEta_eq_affine hq ih.1]
    exact ⟨convex_etaDomain n ih.1 (phiM_mem_etaDomain hq) (sub_nonneg.mpr hα.2) hα.1
      (sub_add_cancel 1 α), by rw [ih.2, pow_succ']; module⟩
theorem natGradTrajEta_mem_etaDomain {q p₀ : Δ[n]} {α : ℝ} (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n])
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : natGradTrajEta q α p₀ k ∈ E[n] :=
  (natGradTrajEta_mem_and_eq hq hp₀ hα k).1
/-- Closed-form formula `φ_m(q) + (1 - α)^k (φ_m(p₀) - φ_m(q))` for `natGradTrajEta`. -/
theorem natGradTrajEta_eq_closedForm {q p₀ : Δ[n]} {α : ℝ} (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n])
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    natGradTrajEta q α p₀ k = phiM q + (1 - α) ^ k • (phiM p₀ - phiM q) :=
  (natGradTrajEta_mem_and_eq hq hp₀ hα k).2
/-- Empirical full-batch Euclidean gradient descent trajectory in `η`-coordinates. -/
noncomputable def empiricalEtaGDTraj {N : ℕ} (D : Sample[N, n]) (α : ℝ) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  etaGDTraj (empiricalDist D) α p₀
theorem empiricalEtaGDTraj_def {N : ℕ} (D : Sample[N, n]) (α p₀) :
    empiricalEtaGDTraj D α p₀ = etaGDTraj (empiricalDist D) α p₀ := by rfl
@[simp, grind =] theorem empiricalEtaGDTraj_apply {N : ℕ} (D : Sample[N, n]) (α p₀ k) :
    empiricalEtaGDTraj D α p₀ k = etaGDTraj (empiricalDist D) α p₀ k := by rfl
/-- Empirical full-batch Euclidean gradient descent trajectory in `θ`-coordinates. -/
noncomputable def empiricalThetaGDTraj {N : ℕ} (D : Sample[N, n]) (α : ℝ) (p₀ : Δ[n]) :
    ℕ → 𝔼[n] := thetaGDTraj (empiricalDist D) α p₀
theorem empiricalThetaGDTraj_def {N : ℕ} (D : Sample[N, n]) (α p₀) :
    empiricalThetaGDTraj D α p₀ = thetaGDTraj (empiricalDist D) α p₀ := by rfl
@[simp, grind =] theorem empiricalThetaGDTraj_apply {N : ℕ} (D : Sample[N, n]) (α p₀ k) :
    empiricalThetaGDTraj D α p₀ k = thetaGDTraj (empiricalDist D) α p₀ k := by rfl
/-- Empirical full-batch natural gradient descent trajectory in `η`-coordinates. -/
noncomputable def empiricalNatGradTrajEta {N : ℕ} (D : Sample[N, n]) (α : ℝ) (p₀ : Δ[n]) :
    ℕ → 𝔼[n] := natGradTrajEta (empiricalDist D) α p₀
theorem empiricalNatGradTrajEta_def {N : ℕ} (D : Sample[N, n]) (α p₀) :
    empiricalNatGradTrajEta D α p₀ = natGradTrajEta (empiricalDist D) α p₀ := by rfl
@[simp, grind =] theorem empiricalNatGradTrajEta_apply {N : ℕ} (D : Sample[N, n]) (α p₀ k) :
    empiricalNatGradTrajEta D α p₀ k = natGradTrajEta (empiricalDist D) α p₀ k := by rfl
theorem empiricalNatGradTrajEta_eq_closedForm {N : ℕ} {D : Sample[N, n]} (hN : N ≠ 0)
    (hsurj : Function.Surjective D) {p₀ : Δ[n]} (hp₀ : p₀ ∈ S[n]) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : empiricalNatGradTrajEta D α p₀ k =
      phiM (empiricalDist D) + (1 - α) ^ k • (phiM p₀ - phiM (empiricalDist D)) :=
  natGradTrajEta_eq_closedForm (empiricalDist_mem_openSimplex hN hsurj) hp₀ hα k
/-- Robbins–Monro decaying learning-rate schedule `α * (a / (k + a))` for mini-batch SGD. -/
noncomputable def sgdStepRate (α a : ℝ) (k : ℕ) : ℝ := α * (a / ((k : ℝ) + a))
theorem sgdStepRate_def (α a : ℝ) :
    sgdStepRate α a = fun k : ℕ ↦ α * (a / ((k : ℝ) + a)) := by rfl
@[simp, grind =] theorem sgdStepRate_apply (α a : ℝ) (k : ℕ) :
    sgdStepRate α a k = α * (a / ((k : ℝ) + a)) := by rfl
theorem sgdStepRate_pos {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (k : ℕ) : 0 < sgdStepRate α a k :=
  mul_pos hα (div_pos ha (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha))
theorem not_summable_sgdStepRate {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ¬ Summable (sgdStepRate α a) := by
  intro hsum; let m : ℕ := ⌈a⌉₊; have hm : a ≤ (m : ℝ) := Nat.le_ceil a
  have hle (k : ℕ) : (α * a) * ((k + m : ℕ) : ℝ)⁻¹ ≤ sgdStepRate α a k := by
    rw [sgdStepRate_apply, mul_div_assoc', div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha) (by push_cast; linarith))
      (mul_pos hα ha).le
  exact Real.not_summable_natCast_inv <| (_root_.summable_nat_add_iff m).mp <|
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum).mul_left (α * a)⁻¹).congr
      fun _ ↦ inv_mul_cancel_left₀ (mul_pos hα ha).ne' _
theorem summable_sq_sgdStepRate (α : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ ↦ (sgdStepRate α a k) ^ 2) := by
  rw [← _root_.summable_nat_add_iff 1]; refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ ?_) (((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
      ((α * a) ^ 2)).comp_injective (add_left_injective 1))
  dsimp only [Function.comp_def]; rw [sgdStepRate_apply, mul_div_assoc', div_pow, mul_one_div]
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hk 2)
    (pow_le_pow_left₀ hk.le (by push_cast; linarith) 2)
/-- Mini-batch SGD trajectory in `η`-coordinates driven by empirical mini-batches `B k`. -/
noncomputable def sgdEtaTraj {M : ℕ} (B : Batch[M, n]) (α a : ℝ) (p₀ : Δ[n]) (k : ℕ) : 𝔼[n] :=
  Nat.rec (phiM p₀) (fun j x ↦ etaGDStep (empiricalDist (B j)) (sgdStepRate α a j) x) k
@[simp, grind =] theorem sgdEtaTraj_zero {M : ℕ} (B : Batch[M, n]) (α a p₀) :
    sgdEtaTraj B α a p₀ 0 = phiM p₀ := by rfl
@[simp, grind =] theorem sgdEtaTraj_succ {M : ℕ} (B : Batch[M, n]) (α a p₀ k) :
    sgdEtaTraj B α a p₀ (k + 1) =
      etaGDStep (empiricalDist (B k)) (sgdStepRate α a k) (sgdEtaTraj B α a p₀ k) := by rfl
/-- Mini-batch SGD trajectory in `θ`-coordinates driven by empirical mini-batches `B k`. -/
noncomputable def sgdThetaTraj {M : ℕ} (B : Batch[M, n]) (α a : ℝ) (p₀ : Δ[n]) (k : ℕ) : 𝔼[n] :=
  Nat.rec (phiE p₀) (fun j x ↦ thetaGDStep (empiricalDist (B j)) (sgdStepRate α a j) x) k
@[simp, grind =] theorem sgdThetaTraj_zero {M : ℕ} (B : Batch[M, n]) (α a p₀) :
    sgdThetaTraj B α a p₀ 0 = phiE p₀ := by rfl
@[simp, grind =] theorem sgdThetaTraj_succ {M : ℕ} (B : Batch[M, n]) (α a p₀ k) :
    sgdThetaTraj B α a p₀ (k + 1) =
      thetaGDStep (empiricalDist (B k)) (sgdStepRate α a k) (sgdThetaTraj B α a p₀ k) := by rfl
/-- Mini-batch stochastic natural gradient trajectory in `η`-coordinates. -/
noncomputable def sgdNatGradTrajEta {M : ℕ} (B : Batch[M, n]) (α a : ℝ) (p₀ : Δ[n]) (k : ℕ) :
    𝔼[n] :=
  Nat.rec (phiM p₀) (fun j x ↦ natGradStepEta (empiricalDist (B j)) (sgdStepRate α a j) x) k
@[simp, grind =] theorem sgdNatGradTrajEta_zero {M : ℕ} (B : Batch[M, n]) (α a p₀) :
    sgdNatGradTrajEta B α a p₀ 0 = phiM p₀ := by rfl
@[simp, grind =] theorem sgdNatGradTrajEta_succ {M : ℕ} (B : Batch[M, n]) (α a p₀ k) :
    sgdNatGradTrajEta B α a p₀ (k + 1) =
      natGradStepEta (empiricalDist (B k)) (sgdStepRate α a k) (sgdNatGradTrajEta B α a p₀ k) := by
  rfl
/-- Quadratic objective `(1 / 2) ⟪x - x*, Q (x - x*)⟫` centered at `xStar`. -/
noncomputable def quadObj (Q : 𝗠[n]) (xStar x : 𝔼[n]) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫_ℝ
theorem quadObj_def (Q : 𝗠[n]) (xStar x) :
    quadObj Q xStar x = (1 / 2 : ℝ) * ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫_ℝ := by rfl
@[simp, grind =] theorem quadObj_self (Q : 𝗠[n]) (xStar : 𝔼[n]) :
    quadObj Q xStar xStar = 0 := by simp [quadObj_def]
theorem quadObj_nonneg {Q : 𝗠[n]} (hQ : Q.PosSemidef) (xStar x : 𝔼[n]) :
    0 ≤ quadObj Q xStar x := by
  have hd := hQ.re_dotProduct_nonneg (x - xStar).ofLp; rw [star_trivial, RCLike.re_to_real] at hd
  rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin,
    dotProduct_comm]; exact mul_nonneg (by norm_num) hd
theorem quadObj_pos_of_ne {Q : 𝗠[n]} (hQ : Q.PosDef) {xStar x : 𝔼[n]} (hx : x ≠ xStar) :
    0 < quadObj Q xStar x := by
  have hne : (x - xStar).ofLp ≠ 0 := fun h0 ↦ hx (sub_eq_zero.mp ((WithLp.ofLp_eq_zero _).mp h0))
  have hd := hQ.re_dotProduct_pos hne; rw [star_trivial, RCLike.re_to_real] at hd
  rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin,
    dotProduct_comm]; exact mul_pos (by norm_num) hd
theorem hasGradientAt_quadObj {Q : 𝗠[n]} (hQ : Q.IsSymm) (xStar x : 𝔼[n]) :
    HasGradientAt (quadObj Q xStar) (Q.toEuclideanLin (x - xStar)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; let L := Q.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun y : 𝔼[n] ↦ y - xStar) (ContinuousLinearMap.id ℝ 𝔼[n]) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const xStar
  have hlin : HasFDerivAt (fun y : 𝔼[n] ↦ Q.toEuclideanLin (y - xStar)) L x := by
    simpa [L, Function.comp_def] using L.hasFDerivAt.comp x hsub
  refine (((hsub.inner ℝ hlin).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall (quadObj_def Q xStar))).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply, smul_eq_mul, L,
    LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_symm hQ (x - xStar) v, real_inner_comm v]; ring
theorem gradient_quadObj {Q : 𝗠[n]} (hQ : Q.IsSymm) (xStar x : 𝔼[n]) :
    ∇ (quadObj Q xStar) x = Q.toEuclideanLin (x - xStar) :=
  (hasGradientAt_quadObj hQ xStar x).gradient
/-- Linearized gradient descent update `(I - α Q) x + α Q x*`. -/
noncomputable def quadGDStep (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x : 𝔼[n]) : 𝔼[n] :=
  (1 - α • Q).toEuclideanLin x + α • Q.toEuclideanLin xStar
theorem quadGDStep_def (Q : 𝗠[n]) (xStar α) :
    quadGDStep Q xStar α = fun x ↦ (1 - α • Q).toEuclideanLin x + α • Q.toEuclideanLin xStar := by
  rfl
@[simp, grind =] theorem quadGDStep_apply (Q : 𝗠[n]) (xStar α x) :
    quadGDStep Q xStar α x = (1 - α • Q).toEuclideanLin x + α • Q.toEuclideanLin xStar := by rfl
theorem quadGDStep_eq_sub (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x : 𝔼[n]) :
    quadGDStep Q xStar α x = x - α • Q.toEuclideanLin (x - xStar) := by
  ext i; simp only [quadGDStep_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    ofLp_toEuclideanLin, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem quadGDStep_eq_sub_gradient {Q : 𝗠[n]} (hQ : Q.IsSymm) (xStar : 𝔼[n]) (α : ℝ) (x : 𝔼[n]) :
    quadGDStep Q xStar α x = x - α • ∇ (quadObj Q xStar) x := by
  rw [quadGDStep_eq_sub, gradient_quadObj hQ]
/-- Trajectory of linearized gradient descent `x(k + 1) = (I - α Q) x(k) + α Q x*`. -/
noncomputable def quadGDTraj (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n]) (k : ℕ) : 𝔼[n] :=
  (quadGDStep Q xStar α)^[k] x₀
theorem quadGDTraj_def (Q : 𝗠[n]) (xStar α x₀ k) :
    quadGDTraj Q xStar α x₀ k = (quadGDStep Q xStar α)^[k] x₀ := by rfl
@[simp, grind =] theorem quadGDTraj_zero (Q : 𝗠[n]) (xStar α x₀) :
    quadGDTraj Q xStar α x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem quadGDTraj_succ (Q : 𝗠[n]) (xStar α x₀ k) :
    quadGDTraj Q xStar α x₀ (k + 1) = quadGDStep Q xStar α (quadGDTraj Q xStar α x₀ k) :=
  Function.iterate_succ_apply' _ k _
theorem quadGDTraj_sub_xStar (Q : 𝗠[n]) (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n]) (k : ℕ) :
    quadGDTraj Q xStar α x₀ k - xStar = ((1 - α • Q) ^ k).toEuclideanLin (x₀ - xStar) := by
  induction k with | zero => ext i; simp | succ k ih =>
    have hstep (x : 𝔼[n]) : quadGDStep Q xStar α x - xStar =
        (1 - α • Q).toEuclideanLin (x - xStar) := by
      ext i; simp only [quadGDStep_eq_sub, WithLp.ofLp_sub, WithLp.ofLp_smul, ofLp_toEuclideanLin,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [quadGDTraj_succ, hstep, ih]; ext i; simp [pow_succ']
theorem quadGDTraj_one_eq (xStar : 𝔼[n]) (α : ℝ) (x₀ : 𝔼[n]) (k : ℕ) :
    quadGDTraj 1 xStar α x₀ k = xStar + (1 - α) ^ k • (x₀ - xStar) := by
  have herr := quadGDTraj_sub_xStar (1 : 𝗠[n]) xStar α x₀ k
  have h1 : (1 : 𝗠[n]) - α • 1 = (1 - α) • 1 := by ext i j; by_cases h : i = j <;> simp [h]
  rw [eq_add_of_sub_eq' herr, h1, smul_pow, one_pow]; ext i; simp
/-- Linearized discrete-time `η`-gradient trajectory around `φ_m(q)`. -/
noncomputable def etaLinTraj (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  quadGDTraj (hessianMat varphi (phiM q)) (phiM q) α (phiM p₀)
theorem etaLinTraj_def (q : Δ[n]) (α p₀) :
    etaLinTraj q α p₀ = quadGDTraj (hessianMat varphi (phiM q)) (phiM q) α (phiM p₀) := by rfl
@[simp, grind =] theorem etaLinTraj_apply (q : Δ[n]) (α p₀ k) :
    etaLinTraj q α p₀ k = quadGDTraj (hessianMat varphi (phiM q)) (phiM q) α (phiM p₀) k := by rfl
/-- Linearized discrete-time `θ`-gradient trajectory around `φ_e(q)`. -/
noncomputable def thetaLinTraj (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  quadGDTraj (hessianMat psi (phiE q)) (phiE q) α (phiE p₀)
theorem thetaLinTraj_def (q : Δ[n]) (α p₀) :
    thetaLinTraj q α p₀ = quadGDTraj (hessianMat psi (phiE q)) (phiE q) α (phiE p₀) := by rfl
@[simp, grind =] theorem thetaLinTraj_apply (q : Δ[n]) (α p₀ k) :
    thetaLinTraj q α p₀ k = quadGDTraj (hessianMat psi (phiE q)) (phiE q) α (phiE p₀) k := by rfl
/-- Linearized discrete-time natural gradient trajectory in `η`-coordinates (`Q = 1`). -/
noncomputable def natGradLinTrajEta (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  quadGDTraj 1 (phiM q) α (phiM p₀)
theorem natGradLinTrajEta_def (q : Δ[n]) (α p₀) :
    natGradLinTrajEta q α p₀ = quadGDTraj 1 (phiM q) α (phiM p₀) := by rfl
@[simp, grind =] theorem natGradLinTrajEta_apply (q : Δ[n]) (α p₀ k) :
    natGradLinTrajEta q α p₀ k = quadGDTraj 1 (phiM q) α (phiM p₀) k := by rfl
theorem natGradTrajEta_eq_natGradLinTrajEta {q p₀ : Δ[n]} {α : ℝ} (hq : q ∈ S[n])
    (hp₀ : p₀ ∈ S[n]) (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    natGradTrajEta q α p₀ k = natGradLinTrajEta q α p₀ k := by
  rw [natGradTrajEta_eq_closedForm hq hp₀ hα k, natGradLinTrajEta_apply, quadGDTraj_one_eq]
/-- Linearized discrete-time natural gradient trajectory in `θ`-coordinates (`Q = 1`). -/
noncomputable def natGradLinTrajTheta (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) : ℕ → 𝔼[n] :=
  quadGDTraj 1 (phiE q) α (phiE p₀)
theorem natGradLinTrajTheta_def (q : Δ[n]) (α p₀) :
    natGradLinTrajTheta q α p₀ = quadGDTraj 1 (phiE q) α (phiE p₀) := by rfl
@[simp, grind =] theorem natGradLinTrajTheta_apply (q : Δ[n]) (α p₀ k) :
    natGradLinTrajTheta q α p₀ k = quadGDTraj 1 (phiE q) α (phiE p₀) k := by rfl
@[simp, grind =] theorem natGradLqTheta_phiE_self {q : Δ[n]} (hq : q ∈ S[n]) :
    natGradLqTheta q (phiE q) = 0 := by
  rw [natGradLqTheta_def, gradient_lossLqTheta hq, sub_self, map_zero]
/-- Fréchet derivative of `natGradLqTheta q` at `φ_e(q)` is `id`. -/
theorem hasFDerivAt_natGradLqTheta_phiE {q : Δ[n]} (hq : q ∈ S[n]) :
    HasFDerivAt (natGradLqTheta q) (ContinuousLinearMap.id ℝ 𝔼[n]) (phiE q) := by
  set θ₀ := phiE q
  have hdpsi : HasFDerivAt (∇ psi) (hessianMat psi θ₀).toEuclideanLin.toContinuousLinearMap θ₀ :=
    (contDiff_psi.contDiffAt.of_le (by norm_num)).hasStrictFDerivAt_gradient.hasFDerivAt
      |>.congr_fderiv (by ext v i; simpa [ofLp_toEuclideanLin] using
        (congrArg (· i) (hessianMat_mulVec psi θ₀ v)).symm)
  have hgc (k : Fin n) : DifferentiableAt ℝ (fun θ : 𝔼[n] ↦ (∇ psi θ).ofLp k) θ₀ :=
    (coordCLM k).differentiableAt.comp θ₀ hdpsi.differentiableAt
  have hlast_d : DifferentiableAt ℝ (fun θ : 𝔼[n] ↦ etaLast (∇ psi θ)) θ₀ := by
    simp only [etaLast_def]
    exact (differentiableAt_const 1).sub (DifferentiableAt.fun_sum fun k _ ↦ hgc k)
  have hM_diff (i j : Fin n) :
      DifferentiableAt ℝ (fun θ : 𝔼[n] ↦ varphiHessForm (∇ psi θ) i j) θ₀ := by
    simp only [varphiHessForm_apply]; refine DifferentiableAt.add ?_
      (hlast_d.inv (etaLast_pos (gradient_psi_mem_etaDomain θ₀)).ne')
    split_ifs with hij
    · exact (hgc i).inv ((mem_etaDomain_iff.mp (gradient_psi_mem_etaDomain θ₀)).1 i).ne'
    · exact differentiableAt_const 0
  have hd_coord (j : Fin n) : HasFDerivAt (fun θ : 𝔼[n] ↦ (∇ psi θ - ∇ psi θ₀).ofLp j)
      ((coordCLM j).comp (hessianMat psi θ₀).toEuclideanLin.toContinuousLinearMap) θ₀ :=
    (coordCLM j).hasFDerivAt.comp θ₀ (hdpsi.sub_const (∇ psi θ₀))
  have hcoord (i : Fin n) : HasFDerivAt
      (fun θ : 𝔼[n] ↦ ∑ j : Fin n, varphiHessForm (∇ psi θ) i j * (∇ psi θ - ∇ psi θ₀).ofLp j)
      (coordCLM i) θ₀ := by
    refine ((HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hM_diff i j).hasFDerivAt.mul (hd_coord j)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply, Pi.mul_apply])).congr_fderiv
      ?_
    ext v; simp only [sub_self, WithLp.ofLp_zero, Pi.zero_apply, zero_smul, add_zero, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, coordCLM_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin]
    have hmul := congrArg (fun M : 𝗠[n] ↦ (M *ᵥ v.ofLp) i)
      (hessianMat_varphi_mul_hessianMat_psi θ₀)
    rw [hessianMat_varphi (gradient_psi_mem_etaDomain θ₀), ← Matrix.mulVec_mulVec,
      Matrix.one_mulVec] at hmul; simpa [Matrix.mulVec, dotProduct] using hmul
  have heq (θ : 𝔼[n]) : natGradLqTheta q θ = WithLp.toLp 2 fun i : Fin n ↦
      ∑ j : Fin n, varphiHessForm (∇ psi θ) i j * (∇ psi θ - ∇ psi θ₀).ofLp j := by
    ext i; have hinv : (hessianMat psi θ)⁻¹ = varphiHessForm (∇ psi θ) :=
      hessianMat_varphi (gradient_psi_mem_etaDomain θ) ▸
        Matrix.inv_eq_right_inv (hessianMat_psi_mul_hessianMat_varphi θ)
    rw [natGradLqTheta_def, gradient_lossLqTheta hq θ, hinv, ofLp_toEuclideanLin, Matrix.mulVec,
      dotProduct]
  exact (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp θ₀
    (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq (Eventually.of_forall heq)).congr_fderiv
    (by ext v i; rfl)
/-- Affine coordinate invariance of linearized natural gradient descent (`Q = 1`). -/
theorem affine_map_quadGDTraj_one (A : 𝗠[n]) (b xStar x₀ : 𝔼[n]) (α : ℝ) (k : ℕ) :
    let T := fun x : 𝔼[n] ↦ A.toEuclideanLin x + b
    T (quadGDTraj 1 xStar α x₀ k) = quadGDTraj 1 (T xStar) α (T x₀) k := by
  intro T; dsimp only [T]; rw [quadGDTraj_one_eq, quadGDTraj_one_eq, map_add, map_smul, map_sub]
  module
theorem quadObj_natGradLinTrajEta (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) (k : ℕ) :
    quadObj 1 (phiM q) (natGradLinTrajEta q α p₀ k) =
      ((1 - α) ^ 2) ^ k * quadObj 1 (phiM q) (phiM p₀) := by
  have hone (v : 𝔼[n]) : (1 : 𝗠[n]).toEuclideanLin v = v :=
    WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
  rw [quadObj_def, quadObj_def, natGradLinTrajEta_apply, quadGDTraj_one_eq, add_sub_cancel_left,
    hone, hone, real_inner_smul_left, real_inner_smul_right, sq, mul_pow]; ring
theorem norm_natGradLinTrajEta_sub_phiM (q : Δ[n]) (α : ℝ) (p₀ : Δ[n]) (k : ℕ) :
    ‖natGradLinTrajEta q α p₀ k - phiM q‖ = |1 - α| ^ k * ‖phiM p₀ - phiM q‖ := by
  rw [natGradLinTrajEta_apply, quadGDTraj_one_eq, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_pow]
theorem natGradLinTrajEta_one_succ (q p₀ : Δ[n]) (k : ℕ) :
    natGradLinTrajEta q 1 p₀ (k + 1) = phiM q := by simp
end DiscreteDynamics

/-! ### 2. Spectral Step Sizes, Condition Numbers, and Convex-Quadratic Convergence Rates -/
/-- Discrete-time exponential convergence of `u` to `uStar` at rate `ρ ∈ [0, 1)`. -/
def ConvergesDiscreteRate (u : ℕ → ℝ) (uStar ρ : ℝ) : Prop :=
  ρ ∈ Set.Ico 0 1 ∧ ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, |u k - uStar| ≤ c * ρ ^ k
theorem convergesDiscreteRate_def (u : ℕ → ℝ) (uStar ρ : ℝ) : ConvergesDiscreteRate u uStar ρ =
    (ρ ∈ Set.Ico 0 1 ∧ ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, |u k - uStar| ≤ c * ρ ^ k) := by rfl
@[simp, grind =] theorem convergesDiscreteRate_iff {u : ℕ → ℝ} {uStar ρ : ℝ} :
    ConvergesDiscreteRate u uStar ρ ↔
      ρ ∈ Set.Ico 0 1 ∧ ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, |u k - uStar| ≤ c * ρ ^ k := Iff.rfl
private lemma convergesDiscreteRate_zero_of_bound {u : ℕ → ℝ} {c₀ ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 1)
    (hc₀ : 0 ≤ c₀) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ ρ ^ k * c₀) : ConvergesDiscreteRate u 0 ρ :=
  ⟨hρ, c₀ + 1, by linarith, 0, fun k _ ↦ by
    rw [sub_zero, abs_of_nonneg (hu k).1, mul_comm (c₀ + 1)]
    exact (hu k).2.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ.1 k))⟩

section QuadraticRates
variable {n : ℕ} {Q : 𝗠[n]}
private lemma apply_one_sub_smul_pow_eigenvectorBasis (hQ : Q.PosDef) (α : ℝ) (k : ℕ)
    (i : Fin n) : ((1 - α • Q) ^ k).toEuclideanLin (hQ.isHermitian.eigenvectorBasis i) =
      (1 - α * hQ.isHermitian.eigenvalues i) ^ k • hQ.isHermitian.eigenvectorBasis i := by
  have h1 : (1 - α • Q).toEuclideanLin (hQ.isHermitian.eigenvectorBasis i) =
      (1 - α * hQ.isHermitian.eigenvalues i) • hQ.isHermitian.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2; rw [ofLp_toEuclideanLin, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hQ.isHermitian.mulVec_eigenvectorBasis i, WithLp.ofLp_smul]
    ext j; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  induction k with | zero => simp | succ k ih =>
    have hmul (v : 𝔼[n]) : ((1 - α • Q) ^ (k + 1)).toEuclideanLin v =
        (1 - α • Q).toEuclideanLin (((1 - α • Q) ^ k).toEuclideanLin v) :=
      WithLp.ofLp_injective 2 (by simp [pow_succ'])
    rw [hmul, ih, map_smul, h1, smul_smul, ← pow_succ]
private lemma isSymm_one_sub_smul_pow (hQ : Q.PosDef) (α : ℝ) (k : ℕ) :
    (((1 : 𝗠[n]) - α • Q) ^ k).IsSymm := by
  have hs : ((1 : 𝗠[n]) - α • Q).IsSymm :=
    Matrix.isSymm_one.sub ((Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).smul α)
  induction k with | zero => exact Matrix.isSymm_one | succ k ih =>
    change (((1 : 𝗠[n]) - α • Q) ^ (k + 1))ᵀ = _
    conv_lhs => rw [pow_succ, Matrix.transpose_mul, hs.eq, ih.eq, ← pow_succ']
private lemma quadObj_quadGDTraj_eq_sum (hQ : Q.PosDef) (α : ℝ) (xStar x₀ : 𝔼[n]) (k : ℕ) :
    let b := hQ.isHermitian.eigenvectorBasis
    quadObj Q xStar (quadGDTraj Q xStar α x₀ k) = (1 / 2 : ℝ) * ∑ i : Fin n,
      hQ.isHermitian.eigenvalues i * ((1 - α * hQ.isHermitian.eigenvalues i) ^ 2) ^ k *
        ⟪b i, x₀ - xStar⟫_ℝ ^ 2 := by
  intro b; set e₀ := x₀ - xStar; set ek := ((1 - α • Q) ^ k).toEuclideanLin e₀
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hQb (i : Fin n) : Q.toEuclideanLin (b i) = hQ.isHermitian.eigenvalues i • b i :=
    WithLp.ofLp_injective 2 (hQ.isHermitian.mulVec_eigenvectorBasis i)
  have hek (i : Fin n) :
      ⟪b i, ek⟫_ℝ = (1 - α * hQ.isHermitian.eigenvalues i) ^ k * ⟪b i, e₀⟫_ℝ := by
    rw [show ⟪b i, ek⟫_ℝ = ⟪((1 - α • Q) ^ k).toEuclideanLin (b i), e₀⟫_ℝ from
      inner_toEuclideanLin_symm (isSymm_one_sub_smul_pow hQ α k) (b i) e₀,
      apply_one_sub_smul_pow_eigenvectorBasis hQ α k i, real_inner_smul_left]
  rw [quadObj_def, quadGDTraj_sub_xStar, ← b.sum_inner_mul_inner ek (Q.toEuclideanLin ek)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (b i) ek, inner_toEuclideanLin_symm hQsymm (b i) ek, hQb i,
    real_inner_smul_left, hek i, sq (1 - α * hQ.isHermitian.eigenvalues i), mul_pow]; ring
private lemma quadObj_quadGDTraj_le_of_eig_bound (hQ : Q.PosDef) {α ρ : ℝ}
    (heig : ∀ i : Fin n, (1 - α * hQ.isHermitian.eigenvalues i) ^ 2 ≤ ρ) (xStar x₀ : 𝔼[n])
    (k : ℕ) : quadObj Q xStar (quadGDTraj Q xStar α x₀ k) ≤ ρ ^ k * quadObj Q xStar x₀ := by
  have hk := quadObj_quadGDTraj_eq_sum hQ α xStar x₀ k
  have h0 := quadObj_quadGDTraj_eq_sum hQ α xStar x₀ 0
  simp only [quadGDTraj_zero, pow_zero, mul_one] at h0
  rw [hk, h0, show ρ ^ k * ((1 / 2 : ℝ) * ∑ i : Fin n, hQ.isHermitian.eigenvalues i *
        ⟪hQ.isHermitian.eigenvectorBasis i, x₀ - xStar⟫_ℝ ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ρ ^ k * (hQ.isHermitian.eigenvalues i *
        ⟪hQ.isHermitian.eigenvectorBasis i, x₀ - xStar⟫_ℝ ^ 2) by rw [← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  have hw := mul_nonneg (hQ.eigenvalues_pos i).le
    (sq_nonneg ⟪hQ.isHermitian.eigenvectorBasis i, x₀ - xStar⟫_ℝ)
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) (heig i) k]

variable [NeZero n]
/-- Standard quadratic gradient-descent step size `1 / λ_max(Q)` for positive-definite `Q`. -/
noncomputable def standardQuadStep (hQ : Q.PosDef) : ℝ := 1 / hQ.isHermitian.maxEigenvalue
theorem standardQuadStep_def (hQ : Q.PosDef) :
    standardQuadStep hQ = 1 / hQ.isHermitian.maxEigenvalue := by rfl
/-- Optimal quadratic gradient-descent step size `2 / (λ_min(Q) + λ_max(Q))` for `Q.PosDef`. -/
noncomputable def optimalQuadStep (hQ : Q.PosDef) : ℝ :=
  2 / (hQ.isHermitian.minEigenvalue + hQ.isHermitian.maxEigenvalue)
theorem optimalQuadStep_def (hQ : Q.PosDef) : optimalQuadStep hQ =
    2 / (hQ.isHermitian.minEigenvalue + hQ.isHermitian.maxEigenvalue) := by rfl
theorem PosDef.l2CondNumber_eq_div (hQ : Q.PosDef) :
    Q.l2CondNumber = hQ.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def, hQ.l2_opNorm_mul_l2_opNorm_inv]
theorem PosDef.one_le_l2CondNumber (hQ : Q.PosDef) : 1 ≤ Q.l2CondNumber :=
  Matrix.one_le_l2CondNumber hQ.isUnit
private lemma optimalQuadStep_rate_identities (hQ : Q.PosDef) :
    let μ := hQ.isHermitian.minEigenvalue; let L := hQ.isHermitian.maxEigenvalue
    (L - μ) / (μ + L) = (Q.l2CondNumber - 1) / (Q.l2CondNumber + 1) ∧
      1 - 2 / (Q.l2CondNumber + 1) = (L - μ) / (μ + L) ∧
      ∀ i, |1 - optimalQuadStep hQ * hQ.isHermitian.eigenvalues i| ≤ (L - μ) / (μ + L) := by
  intro μ L; have hμ : 0 < μ := hQ.minEigenvalue_pos
  have hsum : 0 < μ + L := by linarith [hQ.isHermitian.minEigenvalue_le_maxEigenvalue]
  refine ⟨by rw [PosDef.l2CondNumber_eq_div hQ, div_sub_one hμ.ne', div_add_one hμ.ne',
      div_div_div_cancel_right₀ hμ.ne', add_comm L μ],
    by rw [PosDef.l2CondNumber_eq_div hQ, div_add_one hμ.ne', div_div_eq_mul_div, add_comm L μ]
       field_simp [hsum.ne']; ring, fun i ↦ ?_⟩
  have hlo := hQ.isHermitian.minEigenvalue_le_eigenvalues i
  have hhi := hQ.isHermitian.eigenvalues_le_maxEigenvalue i
  rw [optimalQuadStep_def, show 1 - 2 / (μ + L) * hQ.isHermitian.eigenvalues i =
      (μ + L - 2 * hQ.isHermitian.eigenvalues i) / (μ + L) by field_simp [hsum.ne'],
    abs_div, abs_of_pos hsum]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hsum.le
theorem PosDef.l2_opNorm_one_sub_optimalQuadStep_smul (hQ : Q.PosDef) :
    ‖(1 : 𝗠[n]) - optimalQuadStep hQ • Q‖ = (Q.l2CondNumber - 1) / (Q.l2CondNumber + 1) := by
  set μ := hQ.isHermitian.minEigenvalue; set L := hQ.isHermitian.maxEigenvalue
  set b := hQ.isHermitian.eigenvectorBasis; set r := (L - μ) / (μ + L)
  have hμL : μ ≤ L := hQ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsum : 0 < μ + L := by linarith [hQ.minEigenvalue_pos]
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hμL) hsum.le
  obtain ⟨hr_eq, -, heig⟩ := optimalQuadStep_rate_identities hQ
  rw [← hr_eq, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hr₀ fun x ↦ ?_) ?_
  · have hsq : ‖((1 : 𝗠[n]) - optimalQuadStep hQ • Q).toEuclideanLin x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
      rw [← b.sum_sq_inner_right, mul_pow, ← b.sum_sq_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ⟪b i, ((1 - optimalQuadStep hQ • Q) ^ 1).toEuclideanLin x⟫_ℝ =
          (1 - optimalQuadStep hQ * hQ.isHermitian.eigenvalues i) * ⟪b i, x⟫_ℝ := by
        rw [inner_toEuclideanLin_symm (isSymm_one_sub_smul_pow hQ (optimalQuadStep hQ) 1) (b i) x,
          apply_one_sub_smul_pow_eigenvectorBasis hQ (optimalQuadStep hQ) 1 i, pow_one,
          real_inner_smul_left]
      rw [pow_one] at hcoord; rw [hcoord, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_nonneg hr₀]; exact heig i))
        (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hr₀ (norm_nonneg x))).2
  · obtain ⟨i₀, hi₀⟩ := hQ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hact := (toEuclideanCLM (𝕜 := ℝ) ((1 : 𝗠[n]) - optimalQuadStep hQ • Q)).le_opNorm (b i₀)
    have hbi₀ := apply_one_sub_smul_pow_eigenvectorBasis hQ (optimalQuadStep hQ) 1 i₀
    rw [pow_one, pow_one, hi₀] at hbi₀; rw [b.norm_eq_one i₀, mul_one] at hact
    change ‖((1 : 𝗠[n]) - optimalQuadStep hQ • Q).toEuclideanLin (b i₀)‖ ≤ _ at hact
    rwa [hbi₀, norm_smul, b.norm_eq_one i₀, mul_one, Real.norm_eq_abs, optimalQuadStep_def,
      show 1 - 2 / (μ + L) * L = -r by dsimp only [r]; field_simp [hsum.ne']; ring,
      abs_neg, abs_of_nonneg hr₀] at hact
theorem PosDef.l2_opNorm_optimalQuadStep_smul (hQ : Q.PosDef) :
    ‖optimalQuadStep hQ • Q‖ = 2 * Q.l2CondNumber / (Q.l2CondNumber + 1) := by
  have hμ : 0 < hQ.isHermitian.minEigenvalue := hQ.minEigenvalue_pos
  have hsum : 0 < hQ.isHermitian.minEigenvalue + hQ.isHermitian.maxEigenvalue := by
    linarith [hQ.isHermitian.minEigenvalue_le_maxEigenvalue]
  rw [norm_smul, Real.norm_eq_abs, optimalQuadStep_def, abs_of_pos (div_pos two_pos hsum),
    hQ.posSemidef.l2_opNorm_eq_maxEigenvalue, PosDef.l2CondNumber_eq_div hQ, mul_div_assoc',
    div_add_one hμ.ne', div_div_div_cancel_right₀ hμ.ne', div_mul_eq_mul_div, add_comm]
theorem quadObj_quadGDTraj_standardQuadStep_le (hQ : Q.PosDef) (xStar x₀ : 𝔼[n]) (k : ℕ) :
    quadObj Q xStar (quadGDTraj Q xStar (standardQuadStep hQ) x₀ k) ≤
      ((1 - 1 / Q.l2CondNumber) ^ 2) ^ k * quadObj Q xStar x₀ := by
  have hL := hQ.minEigenvalue_pos.trans_le hQ.isHermitian.minEigenvalue_le_maxEigenvalue
  refine quadObj_quadGDTraj_le_of_eig_bound hQ (fun i ↦ ?_) xStar x₀ k
  have hnonneg : 0 ≤ 1 - standardQuadStep hQ * hQ.isHermitian.eigenvalues i := by
    rw [standardQuadStep_def, one_div_mul_eq_div]
    exact sub_nonneg.mpr ((div_le_one hL).mpr (hQ.isHermitian.eigenvalues_le_maxEigenvalue i))
  refine pow_le_pow_left₀ hnonneg ?_ 2
  rw [standardQuadStep_def, one_div_mul_eq_div, PosDef.l2CondNumber_eq_div hQ, one_div_div]
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (hQ.isHermitian.minEigenvalue_le_eigenvalues i) hL.le) 1
theorem convergesDiscreteRate_quadObj_standardQuadStep (hQ : Q.PosDef) (xStar x₀ : 𝔼[n]) :
    ConvergesDiscreteRate
      (fun k ↦ quadObj Q xStar (quadGDTraj Q xStar (standardQuadStep hQ) x₀ k))
      0 ((1 - 1 / Q.l2CondNumber) ^ 2) := by
  have hκ := PosDef.one_le_l2CondNumber hQ
  have hρ : (1 - 1 / Q.l2CondNumber) ^ 2 ∈ Set.Ico 0 1 := ⟨sq_nonneg _, pow_lt_one₀
    (sub_nonneg.mpr (div_le_self zero_le_one hκ))
    (by linarith [div_pos one_pos (zero_lt_one.trans_le hκ)]) two_ne_zero⟩
  exact convergesDiscreteRate_zero_of_bound hρ (quadObj_nonneg hQ.posSemidef xStar x₀) fun k ↦
    ⟨quadObj_nonneg hQ.posSemidef xStar _, quadObj_quadGDTraj_standardQuadStep_le hQ xStar x₀ k⟩
theorem quadObj_quadGDTraj_optimalQuadStep_le (hQ : Q.PosDef) (xStar x₀ : 𝔼[n]) (k : ℕ) :
    quadObj Q xStar (quadGDTraj Q xStar (optimalQuadStep hQ) x₀ k) ≤
      ((1 - 2 / (Q.l2CondNumber + 1)) ^ 2) ^ k * quadObj Q xStar x₀ := by
  obtain ⟨-, hrate, heig⟩ := optimalQuadStep_rate_identities hQ
  have hκ := PosDef.one_le_l2CondNumber hQ
  have hr₀ : 0 ≤ 1 - 2 / (Q.l2CondNumber + 1) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  refine quadObj_quadGDTraj_le_of_eig_bound hQ (fun i ↦ sq_le_sq.mpr ?_) xStar x₀ k
  rw [abs_of_nonneg hr₀, hrate]; exact heig i
theorem convergesDiscreteRate_quadObj_optimalQuadStep (hQ : Q.PosDef) (xStar x₀ : 𝔼[n]) :
    ConvergesDiscreteRate (fun k ↦ quadObj Q xStar (quadGDTraj Q xStar (optimalQuadStep hQ) x₀ k))
      0 ((1 - 2 / (Q.l2CondNumber + 1)) ^ 2) := by
  have hκ := PosDef.one_le_l2CondNumber hQ
  have hd_pos : 0 < 2 / (Q.l2CondNumber + 1) := div_pos two_pos (by linarith)
  have hd_le : 2 / (Q.l2CondNumber + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hρ : (1 - 2 / (Q.l2CondNumber + 1)) ^ 2 ∈ Set.Ico 0 1 :=
    ⟨sq_nonneg _, pow_lt_one₀ (sub_nonneg.mpr hd_le) (by linarith) two_ne_zero⟩
  exact convergesDiscreteRate_zero_of_bound hρ (quadObj_nonneg hQ.posSemidef xStar x₀) fun k ↦
    ⟨quadObj_nonneg hQ.posSemidef xStar _, quadObj_quadGDTraj_optimalQuadStep_le hQ xStar x₀ k⟩
/-- Convex-quadratic convergence bundling standard and optimal gradient-descent rates. -/
theorem thm_nesterov_convex_quadratics (hQ : Q.PosDef) (xStar x₀ : 𝔼[n]) :
    ConvergesDiscreteRate
        (fun k ↦ quadObj Q xStar (quadGDTraj Q xStar (standardQuadStep hQ) x₀ k))
        0 ((1 - 1 / Q.l2CondNumber) ^ 2) ∧
      ConvergesDiscreteRate
        (fun k ↦ quadObj Q xStar (quadGDTraj Q xStar (optimalQuadStep hQ) x₀ k))
        0 ((1 - 2 / (Q.l2CondNumber + 1)) ^ 2) :=
  ⟨convergesDiscreteRate_quadObj_standardQuadStep hQ xStar x₀,
    convergesDiscreteRate_quadObj_optimalQuadStep hQ xStar x₀⟩
/-- For `α ∈ (0, 2)`, `natGradLinTrajEta` converges at rate `|1 - α|` in norm and `(1 - α)²` in
quadratic objective, with `cond(I) = 1`. -/
theorem convergesDiscreteRate_natGradLinTrajEta (q p₀ : Δ[n]) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 2) : (1 : 𝗠[n]).l2CondNumber = 1 ∧
      ConvergesDiscreteRate (fun k ↦ ‖natGradLinTrajEta q α p₀ k - phiM q‖) 0 |1 - α| ∧
      ConvergesDiscreteRate (fun k ↦ quadObj 1 (phiM q) (natGradLinTrajEta q α p₀ k)) 0
        ((1 - α) ^ 2) := by
  have habs : |1 - α| < 1 := abs_lt.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩
  refine ⟨Matrix.l2CondNumber_one,
    convergesDiscreteRate_zero_of_bound ⟨abs_nonneg _, habs⟩ (norm_nonneg _) fun k ↦
      ⟨norm_nonneg _, (norm_natGradLinTrajEta_sub_phiM q α p₀ k).le⟩,
    convergesDiscreteRate_zero_of_bound
      ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) habs two_ne_zero⟩
      (quadObj_nonneg Matrix.PosDef.one.posSemidef _ _) fun k ↦
      ⟨quadObj_nonneg Matrix.PosDef.one.posSemidef _ _, (quadObj_natGradLinTrajEta q α p₀ k).le⟩⟩
@[simp, grind =] theorem optimalQuadStep_one :
    optimalQuadStep (Matrix.PosDef.one : (1 : 𝗠[n]).PosDef) = 1 := by
  rw [optimalQuadStep_def, Matrix.IsHermitian.minEigenvalue_one,
    Matrix.IsHermitian.maxEigenvalue_one]; norm_num
end QuadraticRates

/-! ### 3. Hessian Condition-Number Bounds, Counterexample, and Repaired Weyl Inequalities -/
section HessianConditionNumber
variable {n : ℕ}
/-- Ascending rearrangement of the `n` mixture coordinates `φ_m(q)` via `Tuple.sort`. -/
noncomputable def etaSorted (q : Δ[n]) (k : Fin n) : ℝ :=
  (phiM q).ofLp (Tuple.sort (phiM q).ofLp k)
theorem etaSorted_def (q : Δ[n]) :
    etaSorted q = fun k : Fin n ↦ (phiM q).ofLp (Tuple.sort (phiM q).ofLp k) := by rfl
@[simp, grind =] theorem etaSorted_apply (q : Δ[n]) (k : Fin n) :
    etaSorted q k = (phiM q).ofLp (Tuple.sort (phiM q).ofLp k) := by rfl
theorem monotone_etaSorted (q : Δ[n]) : Monotone (etaSorted q) :=
  Tuple.monotone_sort (phiM q).ofLp
/-- Smallest entry of `φ_m(q)` for `2 ≤ n`. -/
noncomputable def etaMin (hn : 2 ≤ n) (q : Δ[n]) : ℝ := etaSorted q ⟨0, by omega⟩
theorem etaMin_def (hn : 2 ≤ n) (q : Δ[n]) : etaMin hn q = etaSorted q ⟨0, by omega⟩ := by rfl
/-- Second-smallest entry of `φ_m(q)` for `2 ≤ n`. -/
noncomputable def etaSecondMin (hn : 2 ≤ n) (q : Δ[n]) : ℝ := etaSorted q ⟨1, by omega⟩
theorem etaSecondMin_def (hn : 2 ≤ n) (q : Δ[n]) :
    etaSecondMin hn q = etaSorted q ⟨1, by omega⟩ := by rfl
/-- Second-largest entry of `φ_m(q)` for `2 ≤ n`. -/
noncomputable def etaSecondMax (hn : 2 ≤ n) (q : Δ[n]) : ℝ := etaSorted q ⟨n - 2, by omega⟩
theorem etaSecondMax_def (hn : 2 ≤ n) (q : Δ[n]) :
    etaSecondMax hn q = etaSorted q ⟨n - 2, by omega⟩ := by rfl
/-- Ratio `η_{min,2} / η_{min}` defined in the source statement. -/
noncomputable def kappaQ (hn : 2 ≤ n) (q : Δ[n]) : ℝ := etaSecondMin hn q / etaMin hn q
theorem kappaQ_def (hn : 2 ≤ n) (q : Δ[n]) :
    kappaQ hn q = etaSecondMin hn q / etaMin hn q := by rfl
/-- Counterexample distribution `(1 / 7, 3 / 7, 3 / 7) ∈ openSimplex 2`. -/
noncomputable def lemma6CounterDist : Fin 3 → ℝ := ![1 / 7, 3 / 7, 3 / 7]
theorem lemma6CounterDist_def : lemma6CounterDist = ![1 / 7, 3 / 7, 3 / 7] := by rfl
theorem lemma6CounterDist_mem_openSimplex : lemma6CounterDist ∈ openSimplex 2 := by
  rw [mem_openSimplex_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [lemma6CounterDist_def], ?_⟩
  simp [Fin.sum_univ_three, lemma6CounterDist_def]; norm_num
private lemma sort_lemma6CounterDist : Tuple.sort (phiM lemma6CounterDist).ofLp 0 = 0 ∧
      Tuple.sort (phiM lemma6CounterDist).ofLp 1 = 1 := by
  set σ := Tuple.sort (phiM lemma6CounterDist).ofLp
  have hmono : (phiM lemma6CounterDist).ofLp (σ 0) ≤ (phiM lemma6CounterDist).ofLp (σ 1) :=
    Tuple.monotone_sort (phiM lemma6CounterDist).ofLp (by decide : (0 : Fin 2) ≤ 1)
  have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hmono; simp [lemma6CounterDist_def] at hmono; norm_num at hmono
  · exact absurd (h0.trans h1.symm) hne
theorem kappaQ_lemma6CounterDist : kappaQ (by decide : 2 ≤ 2) lemma6CounterDist = 3 := by
  obtain ⟨h0, h1⟩ := sort_lemma6CounterDist
  rw [kappaQ_def, etaSecondMin_def, etaMin_def, etaSorted_apply, etaSorted_apply]
  change (phiM lemma6CounterDist).ofLp (Tuple.sort (phiM lemma6CounterDist).ofLp 1) /
    (phiM lemma6CounterDist).ofLp (Tuple.sort (phiM lemma6CounterDist).ofLp 0) = 3
  rw [h0, h1]; simp [lemma6CounterDist_def]
theorem kappaQ_uniformDist_two : kappaQ (by decide : 2 ≤ 2) (uniformDist 2) = 1 := by
  rw [kappaQ_def, etaSecondMin_def, etaMin_def, etaSorted_apply, etaSorted_apply, phiM_apply,
    phiM_apply, uniformDist_apply, uniformDist_apply]; norm_num
/-- Explicit counterexample on `openSimplex 2`: for `q = lemma6CounterDist`,
`1 / etaSecondMin < λ_min(∇²φ(φ_m(q)))` and `cond(∇²L_q(φ_m(q))) < kappaQ _ q = 3`. -/
theorem lemma6_counterexample :
    1 / etaSecondMin (by decide : 2 ≤ 2) lemma6CounterDist <
        (posDef_hessianMat_varphi
          (phiM_mem_etaDomain lemma6CounterDist_mem_openSimplex)).isHermitian.minEigenvalue ∧
      (hessianMat (lossLqEta lemma6CounterDist) (phiM lemma6CounterDist)).l2CondNumber <
        kappaQ (by decide : 2 ≤ 2) lemma6CounterDist := by
  have hq := lemma6CounterDist_mem_openSimplex
  set H := hessianMat varphi (phiM lemma6CounterDist)
  have hH : H.PosDef := posDef_hessianMat_varphi (phiM_mem_etaDomain hq)
  have hH_form : H = varphiHessForm (phiM lemma6CounterDist) :=
    hessianMat_varphi (phiM_mem_etaDomain hq)
  have htr : H.trace = 14 := by
    simp only [Matrix.trace_fin_two, hH_form, varphiHessForm_apply, etaLast_phiM hq]
    simp [lemma6CounterDist_def]; norm_num
  have hdet : H.det = 343 / 9 := by
    simp only [Matrix.det_fin_two, hH_form, varphiHessForm_apply, etaLast_phiM hq]
    simp [lemma6CounterDist_def]; norm_num
  have hmin := hH.isHermitian.minEigenvalue_fin_two
  have hmax := hH.isHermitian.maxEigenvalue_fin_two
  simp only [RCLike.re_to_real, htr, hdet] at hmin hmax
  have hdisc : (14 : ℝ) ^ 2 - 4 * (343 / 9) = 392 / 9 := by norm_num
  rw [hdisc] at hmin hmax
  have hsqrt_lt : Real.sqrt (392 / 9 : ℝ) < 7 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7)).mpr (by norm_num)
  have heta2 : 1 / etaSecondMin (by decide : 2 ≤ 2) lemma6CounterDist = 7 / 3 := by
    rw [etaSecondMin_def, etaSorted_apply]
    change 1 / (phiM lemma6CounterDist).ofLp (Tuple.sort (phiM lemma6CounterDist).ofLp 1) = 7 / 3
    rw [sort_lemma6CounterDist.2]; simp [lemma6CounterDist_def]
  refine ⟨by linarith, ?_⟩; rw [hessianMat_lossLqEta_at_opt hq, PosDef.l2CondNumber_eq_div hH,
    kappaQ_lemma6CounterDist, div_lt_iff₀ hH.minEigenvalue_pos]
  change hH.isHermitian.maxEigenvalue < 3 * hH.isHermitian.minEigenvalue; linarith
theorem l2CondNumber_hessianMat_varphi_eq_psi {q : Δ[n]} (hq : q ∈ S[n]) :
    (hessianMat varphi (phiM q)).l2CondNumber = (hessianMat psi (phiE q)).l2CondNumber := by
  rw [hessianMat_varphi_eq_inv_hessianMat_psi hq, Matrix.l2CondNumber_inv]
theorem l2CondNumber_hessianMat_lossLqEta_eq_theta {q : Δ[n]} (hq : q ∈ S[n]) :
    (hessianMat (lossLqEta q) (phiM q)).l2CondNumber =
      (hessianMat (lossLqTheta q) (phiE q)).l2CondNumber := by
  rw [hessianMat_lossLqEta_at_opt_eq_inv hq, Matrix.l2CondNumber_inv]
private lemma single_one_dotProduct (i : Fin n) (u : Fin n → ℝ) :
    Pi.single i (1 : ℝ) ⬝ᵥ u = u i := by simp [dotProduct, Pi.single_apply]
theorem inv_etaMin_add_inv_last_le_maxEigenvalue_hessianMat_varphi (hn : 2 ≤ n) {q : Δ[n]}
    (hq : q ∈ S[n]) : have : NeZero n := ⟨by omega⟩
    1 / etaMin hn q + 1 / q (Fin.last n) ≤
      (posDef_hessianMat_varphi (phiM_mem_etaDomain hq)).isHermitian.maxEigenvalue := by
  let _ : NeZero n := ⟨by omega⟩; set hH := posDef_hessianMat_varphi (phiM_mem_etaDomain hq)
  let i₀ : Fin n := Tuple.sort (phiM q).ofLp ⟨0, by omega⟩; let e : Fin n → ℝ := Pi.single i₀ 1
  have hray := hH.isHermitian.dotProduct_le_maxEigenvalue_mul e
  have hquad : e ⬝ᵥ hessianMat varphi (phiM q) *ᵥ e = 1 / etaMin hn q + 1 / q (Fin.last n) := by
    simp only [e, single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply,
      hessianMat_varphi (phiM_mem_etaDomain hq), varphiHessForm_apply, ↓reduceIte, etaLast_phiM hq,
      etaMin_def, etaSorted_apply, one_div]; rfl
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  rw [hquad, hee, mul_one] at hray; linarith
theorem minEigenvalue_hessianMat_varphi_le_inv_etaSecondMax (hn : 2 ≤ n) {q : Δ[n]}
    (hq : q ∈ S[n]) : have : NeZero n := ⟨by omega⟩
    (posDef_hessianMat_varphi (phiM_mem_etaDomain hq)).isHermitian.minEigenvalue ≤
      1 / etaSecondMax hn q := by
  let _ : NeZero n := ⟨by omega⟩; set hH := posDef_hessianMat_varphi (phiM_mem_etaDomain hq)
  let σ := Tuple.sort (phiM q).ofLp
  let j₀ : Fin n := σ ⟨n - 2, by omega⟩; let j₁ : Fin n := σ ⟨n - 1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ Fin.ne_of_val_ne (by dsimp; omega) (σ.injective h)
  let v : Fin n → ℝ := Pi.single j₀ 1 - Pi.single j₁ 1
  have hvv : v ⬝ᵥ v = 2 := by simp [v, dotProduct_sub, hj_ne, hj_ne.symm]; norm_num
  have hquad : v ⬝ᵥ hessianMat varphi (phiM q) *ᵥ v =
      (etaSecondMax hn q)⁻¹ + ((phiM q).ofLp j₁)⁻¹ := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub, sub_dotProduct,
      single_one_dotProduct, Matrix.col_apply, hessianMat_varphi (phiM_mem_etaDomain hq),
      varphiHessForm_apply, hj_ne, hj_ne.symm, ↓reduceIte]
    rw [etaSecondMax_def, etaSorted_apply]; dsimp only [j₀, σ]; ring
  have hj₀_pos : 0 < etaSecondMax hn q := (mem_etaDomain_iff.mp (phiM_mem_etaDomain hq)).1 j₀
  have hinv_le : ((phiM q).ofLp j₁)⁻¹ ≤ (etaSecondMax hn q)⁻¹ :=
    inv_anti₀ hj₀_pos (Tuple.monotone_sort (phiM q).ofLp (Fin.mk_le_mk.mpr (by omega)))
  have hray := hH.isHermitian.minEigenvalue_mul_dotProduct_le v
  rw [hvv, hquad] at hray; rw [one_div]; linarith
/-- Repaired Hessian condition-number bound for `q ∈ openSimplex n` (`2 ≤ n`). -/
theorem lem_hessian_cond_number (hn : 2 ≤ n) {q : Δ[n]} (hq : q ∈ S[n]) :
    1 < 1 + etaMin hn q / q (Fin.last n) ∧
      1 + etaMin hn q / q (Fin.last n) ≤
        (etaSecondMax hn q / etaMin hn q) * (1 + etaMin hn q / q (Fin.last n)) ∧
      (etaSecondMax hn q / etaMin hn q) * (1 + etaMin hn q / q (Fin.last n)) ≤
        (hessianMat (lossLqEta q) (phiM q)).l2CondNumber ∧
      (hessianMat (lossLqEta q) (phiM q)).l2CondNumber =
        (hessianMat (lossLqTheta q) (phiE q)).l2CondNumber := by
  let _ : NeZero n := ⟨by omega⟩; set hH := posDef_hessianMat_varphi (phiM_mem_etaDomain hq)
  have hmin_pos : 0 < etaMin hn q :=
    (mem_etaDomain_iff.mp (phiM_mem_etaDomain hq)).1 (Tuple.sort (phiM q).ofLp ⟨0, by omega⟩)
  have hlast_pos : 0 < q (Fin.last n) := (mem_openSimplex_iff.mp hq).1 (Fin.last n)
  have hmin_le_max2 : etaMin hn q ≤ etaSecondMax hn q :=
    monotone_etaSorted q (Fin.mk_le_mk.mpr (by omega))
  have hmax2_pos : 0 < etaSecondMax hn q := hmin_pos.trans_le hmin_le_max2
  have h1lt : 1 < 1 + etaMin hn q / q (Fin.last n) := by linarith [div_pos hmin_pos hlast_pos]
  have hstep2 := le_mul_of_one_le_left (by linarith : 0 ≤ 1 + etaMin hn q / q (Fin.last n))
    ((one_le_div hmin_pos).mpr hmin_le_max2)
  have hstep3 : (etaSecondMax hn q / etaMin hn q) * (1 + etaMin hn q / q (Fin.last n)) ≤
      (hessianMat (lossLqEta q) (phiM q)).l2CondNumber := by
    rw [hessianMat_lossLqEta_at_opt hq, PosDef.l2CondNumber_eq_div hH, show
      (etaSecondMax hn q / etaMin hn q) * (1 + etaMin hn q / q (Fin.last n)) =
        (1 / etaMin hn q + 1 / q (Fin.last n)) / (1 / etaSecondMax hn q) by
          field_simp [hmin_pos.ne', hlast_pos.ne', hmax2_pos.ne']]
    exact (div_le_div_of_nonneg_right
      (inv_etaMin_add_inv_last_le_maxEigenvalue_hessianMat_varphi hn hq)
      (one_div_nonneg.mpr hmax2_pos.le)).trans (div_le_div_of_nonneg_left
      (hH.minEigenvalue_pos.le.trans hH.isHermitian.minEigenvalue_le_maxEigenvalue)
      hH.minEigenvalue_pos (minEigenvalue_hessianMat_varphi_le_inv_etaSecondMax hn hq))
  exact ⟨h1lt, hstep2, hstep3, l2CondNumber_hessianMat_lossLqEta_eq_theta hq⟩
theorem one_lt_l2CondNumber_hessianMat_lossLq (hn : 2 ≤ n) {q : Δ[n]} (hq : q ∈ S[n]) :
    1 < (hessianMat varphi (phiM q)).l2CondNumber := by
  obtain ⟨h1, h2, h3, -⟩ := lem_hessian_cond_number hn hq
  rw [← hessianMat_lossLqEta_at_opt hq]; exact h1.trans_le (h2.trans h3)
end HessianConditionNumber

end Papers.arxiv_2504_19259
