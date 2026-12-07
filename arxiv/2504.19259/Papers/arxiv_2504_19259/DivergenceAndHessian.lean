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
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2504_19259.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
/-!
# Bregman–KL Divergences, Natural Gradients, and Hessian Bounds
Kullback–Leibler divergence, coordinate losses, Fisher–Rao natural gradients, and Hessian Loewner
bounds on `openSimplex n` from `arXiv:2504.19259v2` under standard Lean axioms (`intro_inf_geom`,
`tmlr`, `lemma_bounds_hessian_new`, `conv_analysis`, `proofs`). Source discrepancies: None. -/
public section
namespace Papers.arxiv_2504_19259
open Filter InformationTheory InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace Topology
local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "Δ[" m "]" => Fin (m + 1) → ℝ
local notation "S[" m "]" => openSimplex m
local notation "E[" m "]" => etaDomain m
variable {n : ℕ} {p q : Δ[n]} {η : 𝔼[n]}
private lemma sPos (hp : p ∈ S[n]) : ∀ i, 0 < p i := (mem_openSimplex_iff.mp hp).1
private lemma sSum (hp : p ∈ S[n]) : ∑ i, p i = 1 := (mem_openSimplex_iff.mp hp).2
private lemma ePos (hη : η ∈ E[n]) : ∀ i, 0 < η.ofLp i := (mem_etaDomain_iff.mp hη).1
/-! ### 1. Bregman Divergences, KL Divergence, Pinsker Bounds, and Empirical KL -/
/-- Bregman divergence `D_ψ(θ_p ‖ θ_q) = ψ(θ_p) - ψ(θ_q) - ⟪∇ψ(θ_q), θ_p - θ_q⟫` of `psi`. -/
noncomputable def bregmanPsi (θp θq : 𝔼[n]) : ℝ := psi θp - psi θq - ⟪∇ psi θq, θp - θq⟫_ℝ
theorem bregmanPsi_def (θp θq : 𝔼[n]) :
    bregmanPsi θp θq = psi θp - psi θq - ⟪∇ psi θq, θp - θq⟫_ℝ := by rfl
@[simp, grind =] theorem bregmanPsi_self (θ : 𝔼[n]) : bregmanPsi θ θ = 0 := by simp [bregmanPsi_def]
/-- Bregman divergence `D_φ(η_q ‖ η_p) = φ(η_q) - φ(η_p) - ⟪∇φ(η_p), η_q - η_p⟫` of `varphi`. -/
noncomputable def bregmanVarphi (ηq ηp : 𝔼[n]) : ℝ :=
    varphi ηq - varphi ηp - ⟪∇ varphi ηp, ηq - ηp⟫_ℝ
theorem bregmanVarphi_def (ηq ηp : 𝔼[n]) :
    bregmanVarphi ηq ηp = varphi ηq - varphi ηp - ⟪∇ varphi ηp, ηq - ηp⟫_ℝ := by rfl
@[simp, grind =] theorem bregmanVarphi_self (η : 𝔼[n]) : bregmanVarphi η η = 0 := by
  simp [bregmanVarphi_def]
/-- Discrete Kullback–Leibler divergence `D(q ‖ p) = ∑_{i=1}^{n+1} q_i log(q_i / p_i)`. -/
noncomputable def simplexKL (q p : Δ[n]) : ℝ := ∑ i, q i * Real.log (q i / p i)
theorem simplexKL_def (q p : Δ[n]) : simplexKL q p = ∑ i, q i * Real.log (q i / p i) := by rfl
@[simp, grind =] theorem simplexKL_self (hq : q ∈ S[n]) : simplexKL q q = 0 :=
  simplexKL_def q q ▸ Finset.sum_eq_zero fun i _ ↦ by simp [div_self (sPos hq i).ne']
/-- Gibbs' inequality on `openSimplex n`: `0 ≤ simplexKL q p`. -/
theorem simplexKL_nonneg (hq : q ∈ S[n]) (hp : p ∈ S[n]) : 0 ≤ simplexKL q p := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    show q i - p i ≤ q i * Real.log (q i / p i) by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (sPos hp i) (sPos hq i))) (sPos hq i).le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (sPos hq i).ne'] at hmul
      rw [show Real.log (q i / p i) = -Real.log (p i / q i) by rw [← Real.log_inv, inv_div]]
      linarith
  rwa [Finset.sum_sub_distrib, sSum hq, sSum hp, sub_self, ← simplexKL_def] at hsum
/-- Bridge from `InformationTheory.klDiv` on `simplexMeasure` to `simplexKL`. -/
theorem klDiv_simplexMeasure_eq_ofReal_simplexKL (hq : q ∈ S[n]) (hp : p ∈ S[n]) :
    klDiv (simplexMeasure q) (simplexMeasure p) = ENNReal.ofReal (simplexKL q p) := by
  let _ := isProbabilityMeasure_simplexMeasure hq; let _ := isProbabilityMeasure_simplexMeasure hp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (simplexMeasure_singleton_ne_zero hp),
    probReal_univ, probReal_univ, add_sub_cancel_right, simplexKL_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [simplexMeasure_real_singleton i (sPos hq i).le,
    simplexMeasure_real_singleton i (sPos hp i).le]
/-- `simplexKL q p = 0` on `openSimplex n` if and only if `q = p`. -/
theorem simplexKL_eq_zero_iff (hq : q ∈ S[n]) (hp : p ∈ S[n]) : simplexKL q p = 0 ↔ q = p := by
  let _ := isProbabilityMeasure_simplexMeasure hq; let _ := isProbabilityMeasure_simplexMeasure hp
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ simplexKL_self hq⟩; have hmeq := klDiv_eq_zero_iff.mp
    (by rw [klDiv_simplexMeasure_eq_ofReal_simplexKL hq hp, h0, ENNReal.ofReal_zero])
  ext i; rw [← simplexMeasure_real_singleton (p := q) i (sPos hq i).le,
    ← simplexMeasure_real_singleton (p := p) i (sPos hp i).le, hmeq]
/-- For distinct `q, p ∈ openSimplex n`, `0 < simplexKL q p`. -/
theorem simplexKL_pos_of_ne (hq : q ∈ S[n]) (hp : p ∈ S[n]) (hne : q ≠ p) : 0 < simplexKL q p :=
  lt_of_le_of_ne' (simplexKL_nonneg hq hp) ((simplexKL_eq_zero_iff hq hp).not.mpr hne)
/-- Pinsker's inequality in `ℓ₁` form: `(1 / 2) * (∑ i, |q_i - p_i|)² ≤ simplexKL q p`. -/
theorem half_l1_sq_le_simplexKL (hq : q ∈ S[n]) (hp : p ∈ S[n]) :
    (1 / 2 : ℝ) * (∑ i, |q i - p i|) ^ 2 ≤ simplexKL q p := by
  let _ := isProbabilityMeasure_simplexMeasure hq; let _ := isProbabilityMeasure_simplexMeasure hp
  set A : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ p i ≤ q i
  have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := simplexMeasure q) (ν := simplexMeasure p) (s := (A : Set (Fin (n + 1)))) A.measurableSet
  rw [klDiv_simplexMeasure_eq_ofReal_simplexKL hq hp,
    ENNReal.ofReal_le_ofReal_iff (simplexKL_nonneg hq hp)] at hpin
  have hm {r : Δ[n]} (hr : r ∈ S[n]) :
      (simplexMeasure r).real (A : Set (Fin (n + 1))) = ∑ i ∈ A, r i := by
    let _ := isProbabilityMeasure_simplexMeasure hr
    rw [show (A : Set (Fin (n + 1))) = ⋃ i ∈ A, ({i} : Set (Fin (n + 1))) by ext j; simp,
      measureReal_biUnion_finset (fun _ _ _ _ ↦ disjoint_singleton.mpr)
        (fun i _ ↦ measurableSet_singleton i)]
    exact Finset.sum_congr rfl fun i _ ↦ simplexMeasure_real_singleton i (sPos hr i).le
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ show |q i - p i| + (q i - p i) =
      if p i ≤ q i then 2 * (q i - p i) else 0 by
    split_ifs with h <;> [rw [abs_of_nonneg (sub_nonneg.mpr h)];
      rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]] <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sSum hq, sSum hp, sub_self, add_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, Finset.sum_sub_distrib]
      at hsum; rw [show ∑ i, |q i - p i| = 2 * ((simplexMeasure q).real (A : Set (Fin (n + 1))) -
    (simplexMeasure p).real (A : Set (Fin (n + 1)))) by rw [hm hq, hm hp, hsum]]; nlinarith
/-- Euclidean mixture-coordinate Pinsker bound `(1 / 2) * ‖φ_m(q) - φ_m(p)‖² ≤ simplexKL q p`. -/
theorem half_norm_phiM_sub_sq_le_simplexKL (hq : q ∈ S[n]) (hp : p ∈ S[n]) :
    (1 / 2 : ℝ) * ‖phiM q - phiM p‖ ^ 2 ≤ simplexKL q p := by
  set d := phiM q - phiM p; have hsq : ‖d‖ ^ 2 ≤ (∑ i : Fin n, |d.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sq,
      Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs, sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (d.ofLp j)) (Finset.mem_univ i)) (abs_nonneg _)
  have hle : ∑ i : Fin n, |d.ofLp i| ≤ ∑ i, |q i - p i| := by
    rw [Fin.sum_univ_castSucc]; simp only [d, WithLp.ofLp_sub, Pi.sub_apply, phiM_apply]
    linarith [abs_nonneg (q (Fin.last n) - p (Fin.last n))]
  exact (mul_le_mul_of_nonneg_left (hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) hle 2)) (by positivity)).trans (half_l1_sq_le_simplexKL hq hp)
/-- Legendre duality of Bregman divergences: `D_ψ(φ_e(p) ‖ φ_e(q)) = D_φ(φ_m(q) ‖ φ_m(p))`. -/
theorem bregmanPsi_phiE_eq_bregmanVarphi_phiM (hp : p ∈ S[n]) (hq : q ∈ S[n]) :
    bregmanPsi (phiE p) (phiE q) = bregmanVarphi (phiM q) (phiM p) := by
  rw [bregmanPsi_def, bregmanVarphi_def, gradient_psi_phiE hq, gradient_varphi_phiM hp,
    varphi_phiM_eq_inner_sub_psi hq, varphi_phiM_eq_inner_sub_psi hp, inner_sub_right,
    inner_sub_right, real_inner_comm (phiE p) (phiM q), real_inner_comm (phiE p) (phiM p)]; ring
/-- Identity between `D_φ(φ_m(q) ‖ φ_m(p))` and `simplexKL q p`. -/
theorem bregmanVarphi_phiM_eq_simplexKL (hq : q ∈ S[n]) (hp : p ∈ S[n]) :
    bregmanVarphi (phiM q) (phiM p) = simplexKL q p := by
  rw [bregmanVarphi_def, varphi_phiM_eq_sum hq, varphi_phiM_eq_sum hp, gradient_varphi_phiM hp,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, simplexKL_def]
  have hsq := sSum hq; have hsp := sSum hp; rw [Fin.sum_univ_castSucc] at hsq hsp
  set c := Real.log (p (Fin.last n))
  rw [show ∑ i : Fin n, (phiM q - phiM p).ofLp i * (phiE p).ofLp i =
      ∑ i, (q i - p i) * Real.log (p i) by
    rw [Fin.sum_univ_castSucc]; simp only [phiE_apply, WithLp.ofLp_sub, Pi.sub_apply, phiM_apply]
    simp_rw [show ∀ i : Fin n, (q i.castSucc - p i.castSucc) * Real.log (p i.castSucc /
        p (Fin.last n)) = (q i.castSucc - p i.castSucc) * Real.log (p i.castSucc) -
          (q i.castSucc - p i.castSucc) * c from fun i ↦ by
      rw [Real.log_div (sPos hp i.castSucc).ne' (sPos hp (Fin.last n)).ne']; ring,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    linarith [congrArg (· * c) (show -(∑ x : Fin n, q x.castSucc - ∑ x : Fin n, p x.castSucc) =
      q (Fin.last n) - p (Fin.last n) by linarith)],
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_div (sPos hq i).ne' (sPos hp i).ne']; ring
/-- Identity between `D_ψ(φ_e(p) ‖ φ_e(q))` and `simplexKL q p`. -/
theorem bregmanPsi_phiE_eq_simplexKL (hp : p ∈ S[n]) (hq : q ∈ S[n]) :
    bregmanPsi (phiE p) (phiE q) = simplexKL q p :=
  (bregmanPsi_phiE_eq_bregmanVarphi_phiM hp hq).trans (bregmanVarphi_phiM_eq_simplexKL hq hp)
/-- Negative Shannon entropy `H(q) = ∑_{i=1}^{n+1} q_i log q_i`. -/
noncomputable def shannonNegEntropy (q : Δ[n]) : ℝ := ∑ i, q i * Real.log (q i)
theorem shannonNegEntropy_def (q : Δ[n]) : shannonNegEntropy q = ∑ i, q i * Real.log (q i) := by rfl
/-- Cross-entropy `-∑_{i=1}^{n+1} q_i log p_i` of `p` relative to `q`. -/
noncomputable def crossEntropy (q p : Δ[n]) : ℝ := -∑ i, q i * Real.log (p i)
theorem crossEntropy_def (q p : Δ[n]) : crossEntropy q p = -∑ i, q i * Real.log (p i) := by rfl
/-- Entropy–cross-entropy decomposition `simplexKL q p = shannonNegEntropy q + crossEntropy q p`. -/
theorem simplexKL_eq_shannonNegEntropy_add_crossEntropy (hq : q ∈ S[n]) (hp : p ∈ S[n]) :
    simplexKL q p = shannonNegEntropy q + crossEntropy q p := by
  rw [simplexKL_def, shannonNegEntropy_def, crossEntropy_def, ← sub_eq_add_neg]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.log_div (sPos hq i).ne' (sPos hp i).ne', mul_sub]
/-- Empirical relative-frequency distribution `q̂_i = |{j | D_j = i}| / N` of a sample `D`. -/
noncomputable def empiricalDist {N : ℕ} (D : Fin N → Fin (n + 1)) : Δ[n] :=
  fun i ↦ ((Finset.univ.filter fun j ↦ D j = i).card : ℝ) / (N : ℝ)
theorem empiricalDist_def {N : ℕ} (D : Fin N → Fin (n + 1)) :
    empiricalDist D = fun i ↦ ((Finset.univ.filter fun j ↦ D j = i).card : ℝ) / (N : ℝ) := by rfl
@[simp, grind =] theorem empiricalDist_apply {N : ℕ} (D : Fin N → Fin (n + 1)) (i : Fin (n + 1)) :
    empiricalDist D i = ((Finset.univ.filter fun j ↦ D j = i).card : ℝ) / (N : ℝ) := by rfl
/-- If every outcome occurs in a nonempty sample `D`, `empiricalDist D ∈ openSimplex n`. -/
theorem empiricalDist_mem_openSimplex {N : ℕ} {D : Fin N → Fin (n + 1)} (hN : N ≠ 0)
    (hsurj : Function.Surjective D) : empiricalDist D ∈ S[n] := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hsurj i; exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)) hNpos
  · simp only [empiricalDist_apply, ← Finset.sum_div]
    have hcard : (∑ i, (Finset.univ.filter fun j ↦ D j = i).card) = N := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := D) (s := Finset.univ) (t := Finset.univ)
        fun j _ ↦ Finset.mem_univ (D j)).symm
    exact_mod_cast div_self hNpos.ne' ▸ congrArg (fun m : ℕ ↦ (m : ℝ) / (N : ℝ)) hcard
/-- Empirical KL divergence `L̂_D(p) = D(q̂ ‖ p)` associated with sample `D`. -/
noncomputable def empiricalKL {N : ℕ} (D : Fin N → Fin (n + 1)) (p : Δ[n]) : ℝ :=
  simplexKL (empiricalDist D) p
theorem empiricalKL_def {N : ℕ} (D : Fin N → Fin (n + 1)) (p : Δ[n]) :
    empiricalKL D p = simplexKL (empiricalDist D) p := by rfl
/-- Sample-average negative log-likelihood equals `crossEntropy (empiricalDist D) p`. -/
theorem neg_inv_sum_log_eq_crossEntropy_empiricalDist {N : ℕ} (D : Fin N → Fin (n + 1)) (p : Δ[n]) :
    -(1 / (N : ℝ)) * ∑ j : Fin N, Real.log (p (D j)) = crossEntropy (empiricalDist D) p := by
  rw [crossEntropy_def, ← Finset.sum_fiberwise_of_maps_to (g := D) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (D j)) (fun j ↦ Real.log (p (D j)))]
  simp_rw [show ∀ i, (∑ j ∈ Finset.univ.filter (fun j ↦ D j = i), Real.log (p (D j))) =
      ((Finset.univ.filter fun j ↦ D j = i).card : ℝ) * Real.log (p i) from fun i ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
      nsmul_eq_mul], empiricalDist_apply, div_mul_eq_mul_div, ← Finset.sum_div]; ring
/-! ### 2. Coordinate Losses, Euclidean Gradients, Fisher–Rao Metric, and Natural Gradients -/
private noncomputable def coordCLM (i : Fin n) : 𝔼[n] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ((LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
@[simp] private lemma coordCLM_apply (i : Fin n) (w : 𝔼[n]) : coordCLM i w = w.ofLp i := rfl
private lemma contDiff_ofLp_apply (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun w : 𝔼[n] ↦ w.ofLp i) :=
  (coordCLM i).contDiff
private lemma ofLp_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) (v : 𝔼[n]) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl
private lemma contDiff_grad_psi : ContDiff ℝ (⊤ : ℕ∞) (∇ (psi (n := n))) := by
  rw [funext gradient_psi]; exact (contDiff_phiM n).comp contDiff_phiEInv
private lemma hasFDerivAt_etaLast (η : 𝔼[n]) : HasFDerivAt etaLast (-∑ i, coordCLM i) η :=
  (((hasFDerivAt_const (1 : ℝ) η).sub (∑ i : Fin n, coordCLM i).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [etaLast_def, sum_apply])).congr_fderiv (zero_sub _)
private lemma hessianMat_eq_of_hasFDerivAt_gradient {f : 𝔼[n] → ℝ} {x : 𝔼[n]} {M : Matrix (Fin n)
    (Fin n) ℝ} (hH : HasFDerivAt (∇ f) M.toEuclideanLin.toContinuousLinearMap x) :
    hessianMat f x = M := by
  ext i j; have hv := congrArg (· i) (hessianMat_mulVec f x (EuclideanSpace.single j (1 : ℝ)))
  rw [← TauCeti.fderiv_gradient, hH.fderiv] at hv
  simpa [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply] using hv
private lemma hessianMat_eq_of_coord {f : 𝔼[n] → ℝ} {g : 𝔼[n] → Fin n → ℝ} {x : 𝔼[n]}
    {L : Fin n → 𝔼[n] →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i, HasFDerivAt (fun y ↦ g y i) (L i) x)
    (hev : ∇ f =ᶠ[𝓝 x] (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘ g)
    (hM : ∀ v i, L i v = (M *ᵥ v.ofLp) i) : hessianMat f x = M :=
  hessianMat_eq_of_hasFDerivAt_gradient
    ((((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr hg)).congr_of_eventuallyEq hev).congr_fderiv (by ext v i; exact hM v i))
/-- Forward KL loss `L_q(p) = D(q ‖ p)` for target `q`. -/
noncomputable def lossLq (q p : Δ[n]) : ℝ := simplexKL q p
theorem lossLq_def (q p : Δ[n]) : lossLq q p = simplexKL q p := by rfl
@[simp, grind =] theorem lossLq_self (hq : q ∈ S[n]) : lossLq q q = 0 := simplexKL_self hq
/-- Reverse (dual) KL loss `L^*_p(q) = D(q ‖ p)` for target `p`. -/
noncomputable def lossLStar (p q : Δ[n]) : ℝ := simplexKL q p
theorem lossLStar_def (p q : Δ[n]) : lossLStar p q = simplexKL q p := by rfl
@[simp, grind =] theorem lossLStar_self (hp : p ∈ S[n]) : lossLStar p p = 0 := simplexKL_self hp
/-- Mixture-coordinate forward loss `L_q(η) = D(q ‖ φ_m⁻¹(η))`. -/
noncomputable def lossLqEta (q : Δ[n]) (η : 𝔼[n]) : ℝ := simplexKL q (phiMInv η)
theorem lossLqEta_def (q) (η : 𝔼[n]) : lossLqEta q η = simplexKL q (phiMInv η) := by rfl
@[simp, grind =] theorem lossLqEta_phiM_self (hq : q ∈ S[n]) : lossLqEta q (phiM q) = 0 := by
  rw [lossLqEta_def, phiMInv_phiM hq, simplexKL_self hq]
/-- Exponential-coordinate forward loss `L_q(θ) = D(q ‖ φ_e⁻¹(θ))`. -/
noncomputable def lossLqTheta (q : Δ[n]) (θ : 𝔼[n]) : ℝ := simplexKL q (phiEInv θ)
theorem lossLqTheta_def (q) (θ : 𝔼[n]) : lossLqTheta q θ = simplexKL q (phiEInv θ) := by rfl
@[simp, grind =] theorem lossLqTheta_phiE_self (hq : q ∈ S[n]) : lossLqTheta q (phiE q) = 0 := by
  rw [lossLqTheta_def, phiEInv_phiE hq, simplexKL_self hq]
/-- Mixture-coordinate dual loss `L^*_p(η) = D(φ_m⁻¹(η) ‖ p)`. -/
noncomputable def lossLStarEta (p : Δ[n]) (η : 𝔼[n]) : ℝ := simplexKL (phiMInv η) p
theorem lossLStarEta_def (p) (η : 𝔼[n]) : lossLStarEta p η = simplexKL (phiMInv η) p := by rfl
@[simp, grind =] theorem lossLStarEta_phiM_self (hp : p ∈ S[n]) : lossLStarEta p (phiM p) = 0 := by
  rw [lossLStarEta_def, phiMInv_phiM hp, simplexKL_self hp]
/-- Exponential-coordinate dual loss `L^*_p(θ) = D(φ_e⁻¹(θ) ‖ p)`. -/
noncomputable def lossLStarTheta (p : Δ[n]) (θ : 𝔼[n]) : ℝ := simplexKL (phiEInv θ) p
theorem lossLStarTheta_def (p) (θ : 𝔼[n]) : lossLStarTheta p θ = simplexKL (phiEInv θ) p := by rfl
@[simp, grind =] theorem lossLStarTheta_phiE_self (hp : p ∈ S[n]) :
    lossLStarTheta p (phiE p) = 0 := by rw [lossLStarTheta_def, phiEInv_phiE hp, simplexKL_self hp]
/-- Bregman representation `L_q(θ) = D_ψ(θ ‖ φ_e(q))` for `q ∈ openSimplex n`. -/
theorem lossLqTheta_eq_bregmanPsi (hq : q ∈ S[n]) (θ) :
    lossLqTheta q θ = bregmanPsi θ (phiE q) := by
  rw [lossLqTheta_def, ← bregmanPsi_phiE_eq_simplexKL (phiEInv_mem_openSimplex θ) hq,
    phiE_phiEInv]
/-- Bregman representation `L_q(η) = D_φ(φ_m(q) ‖ η)` on `etaDomain n`. -/
theorem lossLqEta_eq_bregmanVarphi (hq : q ∈ S[n]) (hη : η ∈ E[n]) :
    lossLqEta q η = bregmanVarphi (phiM q) η := by
  rw [lossLqEta_def, ← bregmanVarphi_phiM_eq_simplexKL hq (phiMInv_mem_openSimplex hη),
    phiM_phiMInv]
/-- Bregman representation `L^*_p(η) = D_φ(η ‖ φ_m(p))` on `etaDomain n`. -/
theorem lossLStarEta_eq_bregmanVarphi (hp : p ∈ S[n]) (hη : η ∈ E[n]) :
    lossLStarEta p η = bregmanVarphi η (phiM p) := by
  rw [lossLStarEta_def, ← bregmanVarphi_phiM_eq_simplexKL (phiMInv_mem_openSimplex hη) hp,
    phiM_phiMInv]
/-- Bregman representation `L^*_p(θ) = D_ψ(φ_e(p) ‖ θ)` for `p ∈ openSimplex n`. -/
theorem lossLStarTheta_eq_bregmanPsi (hp : p ∈ S[n]) (θ) :
    lossLStarTheta p θ = bregmanPsi (phiE p) θ := by
  rw [lossLStarTheta_def, ← bregmanPsi_phiE_eq_simplexKL hp (phiEInv_mem_openSimplex θ),
    phiE_phiEInv]
private lemma lossLqTheta_eq_affineShift (hq : q ∈ S[n]) :
    lossLqTheta q = fun w ↦ psi w - psi (phiE q) - ⟪w - phiE q, ∇ psi (phiE q)⟫_ℝ :=
  funext fun w ↦ by rw [lossLqTheta_eq_bregmanPsi hq, bregmanPsi_def, real_inner_comm]
private lemma lossLqEta_eq_sub_sum_log (hq : q ∈ S[n]) (hη : η ∈ E[n]) :
    lossLqEta q η = shannonNegEntropy q - (∑ i : Fin n, q i.castSucc * Real.log (η.ofLp i)) -
      q (Fin.last n) * Real.log (etaLast η) := by
  rw [lossLqEta_def, simplexKL_eq_shannonNegEntropy_add_crossEntropy hq
    (phiMInv_mem_openSimplex hη), crossEntropy_def, Fin.sum_univ_castSucc]; simp; ring
/-- `lossLqTheta q` is globally `C^∞` for `q ∈ openSimplex n`. -/
theorem contDiff_lossLqTheta (hq : q ∈ S[n]) : ContDiff ℝ (⊤ : ℕ∞) (lossLqTheta q) :=
  (lossLqTheta_eq_affineShift hq).symm ▸ (contDiff_psi.sub contDiff_const).sub
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
/-- `lossLStarTheta p` is globally `C^∞` for `p ∈ openSimplex n`. -/
theorem contDiff_lossLStarTheta (hp : p ∈ S[n]) : ContDiff ℝ (⊤ : ℕ∞) (lossLStarTheta p) := by
  rw [funext (lossLStarTheta_eq_bregmanPsi hp), funext (bregmanPsi_def (phiE p) ·)]
  exact (contDiff_const.sub contDiff_psi).sub
    (contDiff_grad_psi.inner ℝ (contDiff_const.sub contDiff_id))
/-- `lossLqEta q` is `C^∞` on `etaDomain n` for `q ∈ openSimplex n`. -/
theorem contDiffOn_lossLqEta (hq : q ∈ S[n]) : ContDiffOn ℝ (⊤ : ℕ∞) (lossLqEta q) E[n] := by
  refine ContDiffOn.congr ?_ fun _ hη ↦ lossLqEta_eq_sub_sum_log hq hη
  have hlast : ContDiff ℝ (⊤ : ℕ∞) (etaLast (n := n)) :=
    (funext etaLast_def) ▸ contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_ofLp_apply i)
  exact (contDiffOn_const.sub (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul
    ((contDiff_ofLp_apply i).contDiffOn.log fun _ hη ↦ (ePos hη i).ne'))).sub
    (contDiffOn_const.mul (hlast.contDiffOn.log fun _ hη ↦ (etaLast_pos hη).ne'))
/-- `lossLStarEta p` is `C^∞` on `etaDomain n` for `p ∈ openSimplex n`. -/
theorem contDiffOn_lossLStarEta (hp : p ∈ S[n]) : ContDiffOn ℝ (⊤ : ℕ∞) (lossLStarEta p) E[n] := by
  refine ContDiffOn.congr ?_ fun _ hη ↦ lossLStarEta_eq_bregmanVarphi hp hη
  rw [funext (bregmanVarphi_def · (phiM p))]; exact (contDiffOn_varphi.sub contDiffOn_const).sub
    (((innerSL ℝ (∇ varphi (phiM p))).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
private lemma varphiHessForm_mulVec_sub (hq : q ∈ S[n]) (hη : η ∈ E[n]) (i : Fin n) :
    (varphiHessForm η *ᵥ (phiM q - η).ofLp) i =
      q i.castSucc * (η.ofLp i)⁻¹ - q (Fin.last n) * (etaLast η)⁻¹ := by
  have hsq := sSum hq; rw [Fin.sum_univ_castSucc] at hsq
  simp only [Matrix.mulVec, dotProduct, varphiHessForm_apply, WithLp.ofLp_sub, Pi.sub_apply,
    phiM_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, show ∑ k : Fin n, (q k.castSucc - η.ofLp k) =
      etaLast η - q (Fin.last n) by rw [Finset.sum_sub_distrib, etaLast_def]; linarith]
  have hi := (ePos hη i).ne'; have hlast := (etaLast_pos hη).ne'; field_simp [hi, hlast]; ring
/-- Euclidean gradient of `lossLqEta q`: `∇ L_q(η) = -∇²φ(η) (φ_m(q) - η)`. -/
theorem gradient_lossLqEta (hq : q ∈ S[n]) (hη : η ∈ E[n]) :
    ∇ (lossLqEta q) η = -(hessianMat varphi η).toEuclideanLin (phiM q - η) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hsum : HasFDerivAt (fun x : 𝔼[n] ↦ ∑ i : Fin n, q i.castSucc * Real.log (x.ofLp i))
      (∑ i : Fin n, (q i.castSucc * (η.ofLp i)⁻¹) • coordCLM i) η :=
    (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ by
      simpa only [Function.comp_def, coordCLM_apply, smul_smul] using
        ((Real.hasDerivAt_log (ePos hη i).ne').comp_hasFDerivAt η
          (coordCLM i).hasFDerivAt).const_mul (q i.castSucc)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [Finset.sum_apply])
  have hlast := ((Real.hasDerivAt_log (etaLast_pos hη).ne').comp_hasFDerivAt η
    (hasFDerivAt_etaLast η)).const_mul (q (Fin.last n))
  have hev : lossLqEta q =ᶠ[𝓝 η] fun x ↦ shannonNegEntropy q -
      (∑ i : Fin n, q i.castSucc * Real.log (x.ofLp i)) - q (Fin.last n) * (Real.log ∘ etaLast) x :=
    ((isOpen_etaDomain n).eventually_mem hη).mono fun _ hx ↦ lossLqEta_eq_sub_sum_log hq hx
  refine ((((hasFDerivAt_const (shannonNegEntropy q) η).fun_sub hsum).fun_sub
    hlast).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v; rw [hessianMat_varphi hη, toDual_apply_apply, inner_neg_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin, dotProduct]
  simp only [sub_apply, sum_apply, smul_apply, neg_apply, coordCLM_apply, zero_sub, smul_eq_mul,
    varphiHessForm_mulVec_sub hq hη, mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ x : Fin n, v.ofLp x * (q x.castSucc * (η.ofLp x)⁻¹) =
    ∑ i : Fin n, q i.castSucc * (η.ofLp i)⁻¹ * v.ofLp i from
      Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.sum_mul]; ring
/-- Euclidean gradient of `lossLqTheta q`: `∇ L_q(θ) = ∇ψ(θ) - ∇ψ(φ_e(q))`. -/
theorem gradient_lossLqTheta (hq : q ∈ S[n]) (θ) :
    ∇ (lossLqTheta q) θ = ∇ psi θ - ∇ psi (phiE q) :=
  lossLqTheta_eq_affineShift hq ▸
    TauCeti.gradient_affineShift (hasGradientAt_psi θ).differentiableAt
/-- Euclidean gradient of `lossLStarEta p`: `∇ L^*_p(η) = ∇φ(η) - ∇φ(φ_m(p))`. -/
theorem gradient_lossLStarEta (hp : p ∈ S[n]) (hη : η ∈ E[n]) :
    ∇ (lossLStarEta p) η = ∇ varphi η - ∇ varphi (phiM p) := by
  have hev : lossLStarEta p =ᶠ[𝓝 η] fun w ↦ varphi w - varphi (phiM p) -
      ⟪w - phiM p, ∇ varphi (phiM p)⟫_ℝ := ((isOpen_etaDomain n).eventually_mem hη).mono fun w hw ↦
    by rw [lossLStarEta_eq_bregmanVarphi hp hw, bregmanVarphi_def, real_inner_comm]
  exact ((TauCeti.hasGradientAt_affineShift (x₀ := phiM p)
    (hasGradientAt_varphi hη).differentiableAt).congr_of_eventuallyEq hev).gradient
private lemma hasFDerivAt_gradient_psi (θ : 𝔼[n]) :
    HasFDerivAt (∇ psi) (hessianMat psi θ).toEuclideanLin.toContinuousLinearMap θ := by
  have hc : ContDiffAt ℝ 2 psi θ := contDiff_psi.contDiffAt.of_le (by norm_num)
  refine hc.hasStrictFDerivAt_gradient.hasFDerivAt.congr_fderiv ?_
  ext v i; simpa [ofLp_toEuclideanLin] using (congrArg (· i) (hessianMat_mulVec psi θ v)).symm
/-- Euclidean gradient of `lossLStarTheta p`: `∇ L^*_p(θ) = -∇²ψ(θ) (φ_e(p) - θ)`. -/
theorem gradient_lossLStarTheta (hp : p ∈ S[n]) (θ : 𝔼[n]) :
    ∇ (lossLStarTheta p) θ = -(hessianMat psi θ).toEuclideanLin (phiE p - θ) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hpsi := (hasGradientAt_psi θ).hasFDerivAt; rw [← gradient_psi] at hpsi
  have hprod := ((hasFDerivAt_const (phiE p) θ).fun_sub (hasFDerivAt_id θ)).inner ℝ
    (hasFDerivAt_gradient_psi θ)
  have hev : ∀ x, lossLStarTheta p x = psi (phiE p) - psi x - ⟪phiE p - id x, ∇ psi x⟫_ℝ :=
    fun x ↦ by rw [lossLStarTheta_eq_bregmanPsi hp, bregmanPsi_def, real_inner_comm]; rfl
  have hsymm := isSymm_hessianMat (x := θ) (contDiff_psi.contDiffAt.of_le (by norm_num))
  refine ((((hasFDerivAt_const (psi (phiE p)) θ).fun_sub hpsi).fun_sub
    hprod).congr_of_eventuallyEq (Eventually.of_forall hev)).congr_fderiv ?_; ext v
  have hHsymm : ⟪phiE p - θ, (hessianMat psi θ).toEuclideanLin v⟫_ℝ =
      ⟪(hessianMat psi θ).toEuclideanLin (phiE p - θ), v⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin,
      Matrix.dotProduct_mulVec]; rw [← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  simp only [sub_apply, zero_sub, toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    inner_neg_left, id_eq, LinearMap.coe_toContinuousLinearMap', hHsymm]
  rw [real_inner_comm v]; ring
/-- Tangent space `{v ∈ ℝ^{n+1} | ∑_{i=1}^{n+1} v_i = 0}` to `openSimplex n`. -/
def tangentSimplex (n : ℕ) : Set Δ[n] := {v | ∑ i, v i = 0}
theorem tangentSimplex_def (n : ℕ) : tangentSimplex n = {v | ∑ i, v i = 0} := by rfl
@[simp, grind =] theorem mem_tangentSimplex_iff {v} : v ∈ tangentSimplex n ↔ ∑ i, v i = 0 := Iff.rfl
/-- Fisher–Rao Riemannian metric `⟨u, v⟩_p = ∑_{i=1}^{n+1} (u_i v_i) / p_i` on `openSimplex n`. -/
noncomputable def fisherMetric (p u v : Δ[n]) : ℝ := ∑ i, (u i * v i) / p i
theorem fisherMetric_def (p u v : Δ[n]) : fisherMetric p u v = ∑ i, (u i * v i) / p i := by rfl
private lemma fderiv_snoc_eq {F : 𝔼[n] → Δ[n]} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x u : 𝔼[n])
    {a : Fin n → ℝ} {b : ℝ} (hb : HasDerivAt (fun t : ℝ ↦ F (x + t • u) (Fin.last n)) b 0)
    (ha : ∀ j : Fin n, HasDerivAt (fun t : ℝ ↦ F (x + t • u) j.castSucc) (a j) 0) :
    fderiv ℝ F x u = Fin.snoc a b := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hfd := (hF.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  ext i; exact ((ContinuousLinearMap.proj i : Δ[n] →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    hfd).unique (Fin.lastCases (by simpa [Function.comp_def] using hb)
      (fun j ↦ by simpa [Function.comp_def] using ha j) i)
private lemma fderiv_phiMInv_apply (η u : 𝔼[n]) :
    fderiv ℝ phiMInv η u = Fin.snoc u.ofLp (-∑ k : Fin n, u.ofLp k) :=
  fderiv_snoc_eq (contDiff_phiMInv n) η u
    (by simp only [phiMInv_last, etaLast_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
          ((hasDerivAt_const (0 : ℝ) (∑ k : Fin n, η.ofLp k)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (∑ k : Fin n, u.ofLp k)))) fun j ↦ by
    simp only [phiMInv_castSucc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.ofLp j)).const_add (η.ofLp j)
private lemma fderiv_phiEInv_apply (θ u : 𝔼[n]) : fderiv ℝ phiEInv θ u = Fin.snoc
    (fun i : Fin n ↦ phiEInv θ i.castSucc * (u.ofLp i - ⟪∇ psi θ, u⟫_ℝ))
    (-phiEInv θ (Fin.last n) * ⟪∇ psi θ, u⟫_ℝ) := by
  have hpsi_t : HasDerivAt (fun t : ℝ ↦ psi (θ + t • u)) ⟪∇ psi θ, u⟫_ℝ 0 := by
    have h := (hasGradientAt_psi θ).hasFDerivAt; rw [← gradient_psi] at h
    simpa [Function.comp_def, toDual_apply_apply] using h.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ) (by simp)
  refine fderiv_snoc_eq contDiff_phiEInv θ u (by simpa [phiEInv_last, neg_mul] using
    hpsi_t.fun_neg.exp) fun j ↦ ?_
  have hj : HasDerivAt (fun t : ℝ ↦ (θ + t • u).ofLp j) (u.ofLp j) 0 := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.ofLp j)).const_add (θ.ofLp j)
  simpa [phiEInv_castSucc] using (hj.fun_sub hpsi_t).exp
/-- Mixture-chart pushforward `fderiv ℝ phiMInv η u` lies in `tangentSimplex n`. -/
theorem fderiv_phiMInv_mem_tangentSimplex (η u) : fderiv ℝ phiMInv η u ∈ tangentSimplex n := by
  rw [mem_tangentSimplex_iff, fderiv_phiMInv_apply, Fin.sum_univ_castSucc]; simp
/-- Exponential-chart pushforward `fderiv ℝ phiEInv θ u` lies in `tangentSimplex n`. -/
theorem fderiv_phiEInv_mem_tangentSimplex (θ u) : fderiv ℝ phiEInv θ u ∈ tangentSimplex n := by
  rw [mem_tangentSimplex_iff, fderiv_phiEInv_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum := sSum (phiEInv_mem_openSimplex θ); rw [Fin.sum_univ_castSucc] at hsum
  rw [show ∑ x : Fin n, phiEInv θ x.castSucc * u.ofLp x = ⟪∇ psi θ, u⟫_ℝ by
    rw [gradient_psi, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [phiM_apply, mul_comm]]
  linear_combination -hsum * ⟪∇ psi θ, u⟫_ℝ
/-- Mixture-coordinate Fisher–Rao metric: `⟨du, dv⟩_p = ⟪u, ∇²φ(φ_m(p)) v⟫`. -/
theorem fisherMetric_fderiv_phiMInv (hp : p ∈ S[n]) (u v : 𝔼[n]) :
    fisherMetric p (fderiv ℝ phiMInv (phiM p) u) (fderiv ℝ phiMInv (phiM p) v) =
      ⟪u, (hessianMat varphi (phiM p)).toEuclideanLin v⟫_ℝ := by
  rw [fisherMetric_def, fderiv_phiMInv_apply, fderiv_phiMInv_apply, Fin.sum_univ_castSucc,
    hessianMat_varphi (phiM_mem_etaDomain hp), EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, ofLp_toEuclideanLin, dotProduct]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct, varphiHessForm_apply,
    etaLast_phiM hp, phiM_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, div_eq_mul_inv]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring
/-- Exponential-coordinate Fisher–Rao metric: `⟨du, dv⟩_p = ⟪u, ∇²ψ(φ_e(p)) v⟫`. -/
theorem fisherMetric_fderiv_phiEInv (hp : p ∈ S[n]) (u v : 𝔼[n]) :
    fisherMetric p (fderiv ℝ phiEInv (phiE p) u) (fderiv ℝ phiEInv (phiE p) v) =
      ⟪u, (hessianMat psi (phiE p)).toEuclideanLin v⟫_ℝ := by
  rw [fisherMetric_def, fderiv_phiEInv_apply, fderiv_phiEInv_apply, phiEInv_phiE hp,
    gradient_psi_phiE hp, Fin.sum_univ_castSucc, hessianMat_psi]
  have hpdot (w : 𝔼[n]) : ∑ x : Fin n, p x.castSucc * w.ofLp x = ⟪phiM p, w⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [show ⟪u, (psiHessForm (phiE p)).toEuclideanLin v⟫_ℝ =
      (∑ x : Fin n, p x.castSucc * u.ofLp x * v.ofLp x) - ⟪phiM p, u⟫_ℝ * ⟪phiM p, v⟫_ℝ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin, dotProduct]
    simp only [Matrix.mulVec, dotProduct, psiHessForm_apply, gradient_psi_phiE hp, phiM_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [← hpdot u, ← hpdot v, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  set A := ⟪phiM p, u⟫_ℝ; set B := ⟪phiM p, v⟫_ℝ
  have hdiv (i : Fin n) : p i.castSucc * (u.ofLp i - A) * (p i.castSucc * (v.ofLp i - B)) /
      p i.castSucc = p i.castSucc * (u.ofLp i - A) * (v.ofLp i - B) := by
    have hi := (sPos hp i.castSucc).ne'; field_simp [hi]
  have hlast : -p (Fin.last n) * A * (-p (Fin.last n) * B) / p (Fin.last n) =
      p (Fin.last n) * A * B := by have hl := (sPos hp (Fin.last n)).ne'; field_simp [hl]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hdiv, hlast]
  have hsum := sSum hp; rw [Fin.sum_univ_castSucc] at hsum
  simp_rw [show ∀ i : Fin n, p i.castSucc * (u.ofLp i - A) * (v.ofLp i - B) =
      p i.castSucc * u.ofLp i * v.ofLp i - B * (p i.castSucc * u.ofLp i) -
        A * (p i.castSucc * v.ofLp i) + p i.castSucc * (A * B) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hpdot u, hpdot v]; dsimp only [A, B]; linear_combination hsum * (⟪phiM p, u⟫_ℝ * ⟪phiM p, v⟫_ℝ)
private lemma hessianMat_varphi_inv_eq (hη : η ∈ E[n]) :
    (hessianMat varphi η)⁻¹ = hessianMat psi (∇ varphi η) := Matrix.inv_eq_right_inv <| by
  simpa [gradient_psi_gradient_varphi hη] using hessianMat_varphi_mul_hessianMat_psi (∇ varphi η)
private lemma hessianMat_psi_inv_eq (θ : 𝔼[n]) :
    (hessianMat psi θ)⁻¹ = hessianMat varphi (∇ psi θ) :=
  Matrix.inv_eq_right_inv (hessianMat_psi_mul_hessianMat_varphi θ)
private lemma inner_inv_hessian_gradient {H M : Matrix (Fin n) (Fin n) ℝ} {f : 𝔼[n] → ℝ}
    {x v : 𝔼[n]} (hs : H.IsSymm) (hinv : H⁻¹ = M) (hmul : H * M = 1) :
    ⟪H⁻¹.toEuclideanLin (∇ f x), H.toEuclideanLin v⟫_ℝ = fderiv ℝ f x v := by
  rw [← DFunLike.congr_fun toDual_gradient v, toDual_apply_apply, hinv,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, ofLp_toEuclideanLin, ofLp_toEuclideanLin, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec, dotProduct_comm]
/-- Natural gradient `grad L_q(η) = (∇²φ(η))⁻¹ ∇L_q(η)` of `lossLqEta` in mixture coordinates. -/
noncomputable def natGradLqEta (q : Δ[n]) (η : 𝔼[n]) : 𝔼[n] :=
  (hessianMat varphi η)⁻¹.toEuclideanLin (∇ (lossLqEta q) η)
theorem natGradLqEta_def (q) (η : 𝔼[n]) :
    natGradLqEta q η = (hessianMat varphi η)⁻¹.toEuclideanLin (∇ (lossLqEta q) η) := by rfl
/-- Linear formula `grad L_q(η) = η - φ_m(q) = -(φ_m(q) - η)` in mixture coordinates. -/
theorem natGradLqEta_eq_sub (hq : q ∈ S[n]) (hη : η ∈ E[n]) : natGradLqEta q η = η - phiM q := by
  have hmul : hessianMat psi (∇ varphi η) * hessianMat varphi η = 1 := by
    simpa [gradient_psi_gradient_varphi hη] using hessianMat_psi_mul_hessianMat_varphi (∇ varphi η)
  rw [natGradLqEta_def, gradient_lossLqEta hq hη, hessianMat_varphi_inv_eq hη, map_neg]; ext i
  simp [Matrix.mulVec_mulVec, hmul]
/-- Riemannian defining property `⟪grad L_q(η), ∇²φ(η) v⟫ = dL_q(η)[v]` for `natGradLqEta`. -/
theorem inner_hessianMat_varphi_natGradLqEta (q : Δ[n]) (hη : η ∈ E[n]) (v : 𝔼[n]) :
    ⟪natGradLqEta q η, (hessianMat varphi η).toEuclideanLin v⟫_ℝ = fderiv ℝ (lossLqEta q) η v := by
  have hmul := hessianMat_varphi_mul_hessianMat_psi (∇ varphi η)
  rw [gradient_psi_gradient_varphi hη] at hmul; rw [natGradLqEta_def]
  exact inner_inv_hessian_gradient (isSymm_hessianMat ((contDiffOn_varphi.contDiffAt
    ((isOpen_etaDomain n).mem_nhds hη)).of_le (by norm_num))) (hessianMat_varphi_inv_eq hη) hmul
/-- Natural gradient `grad L_q(θ) = (∇²ψ(θ))⁻¹ ∇L_q(θ)` of `lossLqTheta` in `θ`-coordinates. -/
noncomputable def natGradLqTheta (q : Δ[n]) (θ : 𝔼[n]) : 𝔼[n] :=
  (hessianMat psi θ)⁻¹.toEuclideanLin (∇ (lossLqTheta q) θ)
theorem natGradLqTheta_def (q) (θ : 𝔼[n]) :
    natGradLqTheta q θ = (hessianMat psi θ)⁻¹.toEuclideanLin (∇ (lossLqTheta q) θ) := by rfl
/-- Riemannian defining property `⟪grad L_q(θ), ∇²ψ(θ) v⟫ = dL_q(θ)[v]` for `natGradLqTheta`. -/
theorem inner_hessianMat_psi_natGradLqTheta (q : Δ[n]) (θ v : 𝔼[n]) :
    ⟪natGradLqTheta q θ, (hessianMat psi θ).toEuclideanLin v⟫_ℝ = fderiv ℝ (lossLqTheta q) θ v :=
  natGradLqTheta_def q θ ▸ inner_inv_hessian_gradient
    (isSymm_hessianMat (x := θ) (contDiff_psi.contDiffAt.of_le (by norm_num)))
    (hessianMat_psi_inv_eq θ) (hessianMat_psi_mul_hessianMat_varphi θ)
/-- Natural gradient `grad L^*_p(θ) = (∇²ψ(θ))⁻¹ ∇L^*_p(θ)` of `lossLStarTheta`. -/
noncomputable def natGradLStarTheta (p : Δ[n]) (θ : 𝔼[n]) : 𝔼[n] :=
  (hessianMat psi θ)⁻¹.toEuclideanLin (∇ (lossLStarTheta p) θ)
theorem natGradLStarTheta_def (p) (θ : 𝔼[n]) :
    natGradLStarTheta p θ = (hessianMat psi θ)⁻¹.toEuclideanLin (∇ (lossLStarTheta p) θ) := by rfl
/-- Linear formula `grad L^*_p(θ) = θ - φ_e(p) = -(φ_e(p) - θ)` in exponential coordinates. -/
theorem natGradLStarTheta_eq_sub (hp : p ∈ S[n]) (θ) : natGradLStarTheta p θ = θ - phiE p := by
  rw [natGradLStarTheta_def, gradient_lossLStarTheta hp θ, hessianMat_psi_inv_eq θ, map_neg]; ext i
  simp only [WithLp.ofLp_neg, ofLp_toEuclideanLin, Matrix.mulVec_mulVec,
    hessianMat_varphi_mul_hessianMat_psi θ, Matrix.one_mulVec, WithLp.ofLp_sub, Pi.neg_apply,
    Pi.sub_apply, neg_sub]
/-- Riemannian defining property `⟪grad L^*_p(θ), ∇²ψ(θ) v⟫ = dL^*_p(θ)[v]`. -/
theorem inner_hessianMat_psi_natGradLStarTheta (p : Δ[n]) (θ v : 𝔼[n]) :
    ⟪natGradLStarTheta p θ, (hessianMat psi θ).toEuclideanLin v⟫_ℝ =
      fderiv ℝ (lossLStarTheta p) θ v := natGradLStarTheta_def p θ ▸ inner_inv_hessian_gradient
  (isSymm_hessianMat (x := θ) (contDiff_psi.contDiffAt.of_le (by norm_num)))
  (hessianMat_psi_inv_eq θ) (hessianMat_psi_mul_hessianMat_varphi θ)
/-! ### 3. Hessian Loewner Bounds, Convexity, and Non-Convexity -/
/-- Hessian identity `∇²L_q(θ) = ∇²ψ(θ)` for `q ∈ openSimplex n`. -/
theorem hessianMat_lossLqTheta (hq : q ∈ S[n]) (θ) :
    hessianMat (lossLqTheta q) θ = hessianMat psi θ := by
  rw [hessianMat_def, hessianMat_def, lossLqTheta_eq_affineShift hq]
  exact TauCeti.hessianMatrix_affineShift _ (fun w ↦ (hasGradientAt_psi w).differentiableAt) _ θ
/-- Hessian identity `∇²L^*_p(η) = ∇²φ(η)` on `etaDomain n` for `p ∈ openSimplex n`. -/
theorem hessianMat_lossLStarEta (hp : p ∈ S[n]) (hη : η ∈ E[n]) :
    hessianMat (lossLStarEta p) η = hessianMat varphi η := by
  have hev : (∇ (lossLStarEta p)) =ᶠ[𝓝 η] fun x ↦ ∇ varphi x - ∇ varphi (phiM p) :=
    ((isOpen_etaDomain n).eventually_mem hη).mono fun _ hx ↦ gradient_lossLStarEta hp hx
  rw [hessianMat_def, hessianMat_def, TauCeti.hessianMatrix_def, TauCeti.hessianMatrix_def,
    ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hev.fderiv_eq, fderiv_sub_const]
/-- Explicit Hessian matrix of `lossLqEta q` on `etaDomain n`. -/
theorem hessianMat_lossLqEta (hq : q ∈ S[n]) (hη : η ∈ E[n]) :
    hessianMat (lossLqEta q) η = Matrix.diagonal (fun i ↦ q i.castSucc / (η.ofLp i) ^ 2) +
      (q (Fin.last n) / (etaLast η) ^ 2) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hlast_inv := ((hasDerivAt_inv (etaLast_pos hη).ne').comp_hasFDerivAt η
    (hasFDerivAt_etaLast η)).const_mul (q (Fin.last n)); refine hessianMat_eq_of_coord
    (g := fun x i ↦ -q i.castSucc * (x.ofLp i)⁻¹ + q (Fin.last n) * (etaLast x)⁻¹) (fun i ↦ by
      simpa only [Function.comp_def, coordCLM_apply, smul_smul, mul_comm (-q i.castSucc),
        mul_comm (q (Fin.last n))] using (((hasDerivAt_inv (ePos hη i).ne').comp_hasFDerivAt η
          (coordCLM i).hasFDerivAt).const_mul (-q i.castSucc)).fun_add hlast_inv)
    (((isOpen_etaDomain n).eventually_mem hη).mono fun x hx ↦ by
      ext i; rw [gradient_lossLqEta hq hx, WithLp.ofLp_neg, ofLp_toEuclideanLin,
        hessianMat_varphi hx, Pi.neg_apply, varphiHessForm_mulVec_sub hq hx i]; simp; ring)
    fun v i ↦ by
      simp only [add_apply, smul_apply, neg_apply, sum_apply, coordCLM_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.of_apply, mul_one, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, div_eq_mul_inv]; ring
/-- At the optimum `η_q = phiM q`, `∇²L_q(φ_m(q)) = ∇²φ(φ_m(q))`. -/
theorem hessianMat_lossLqEta_at_opt (hq : q ∈ S[n]) :
    hessianMat (lossLqEta q) (phiM q) = hessianMat varphi (phiM q) := by
  rw [hessianMat_lossLqEta hq (phiM_mem_etaDomain hq), hessianMat_varphi (phiM_mem_etaDomain hq),
    varphiHessForm_def]; ext i j
  simp only [phiM_apply, etaLast_phiM hq, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, sq]
  have hlast := (sPos hq (Fin.last n)).ne'; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, inv_eq_one_div]; field_simp [(sPos hq i.castSucc).ne', hlast]
  · simp only [hij, ↓reduceIte, inv_eq_one_div]; field_simp [hlast]
/-- At the optimum, `∇²L_q(φ_m(q)) = (∇²L_q(φ_e(q)))⁻¹`. -/
theorem hessianMat_lossLqEta_at_opt_eq_inv (hq : q ∈ S[n]) :
    hessianMat (lossLqEta q) (phiM q) = (hessianMat (lossLqTheta q) (phiE q))⁻¹ := by
  rw [hessianMat_lossLqEta_at_opt hq, hessianMat_lossLqTheta hq,
    hessianMat_varphi_eq_inv_hessianMat_psi hq]
/-- At the optimum `θ_p = phiE p`, `∇²L^*_p(φ_e(p)) = ∇²ψ(φ_e(p))`. -/
theorem hessianMat_lossLStarTheta_at_opt (hp : p ∈ S[n]) :
    hessianMat (lossLStarTheta p) (phiE p) = hessianMat psi (phiE p) := by
  set θ₀ := phiE p; have hg (k : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔼[n] ↦ (∇ psi x).ofLp k) :=
    (contDiff_ofLp_apply k).comp contDiff_grad_psi
  have hHdiff (i j : Fin n) : DifferentiableAt ℝ (fun x ↦ psiHessForm x i j) θ₀ := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : 𝔼[n] ↦ psiHessForm x i j) := by
      rw [funext fun x ↦ psiHessForm_apply x i j]; by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact (hg i).sub ((hg i).mul (hg i))
      · simp only [hij, ↓reduceIte]; exact contDiff_const.sub ((hg i).mul (hg j))
    exact hc.contDiffAt.differentiableAt (by simp)
  rw [hessianMat_psi]; refine hessianMat_eq_of_coord
    (g := fun y i ↦ ∑ j : Fin n, psiHessForm y i j * (y.ofLp j - θ₀.ofLp j))
    (fun i ↦ (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ by
      simpa [sub_self] using (hHdiff i j).hasFDerivAt.mul
        ((coordCLM j).hasFDerivAt (x := θ₀) |>.sub_const (θ₀.ofLp j))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [Finset.sum_apply])) (Eventually.of_forall fun x ↦ by
      ext i; rw [gradient_lossLStarTheta hp x, hessianMat_psi, WithLp.ofLp_neg, ofLp_toEuclideanLin]
      simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
        WithLp.linearEquiv_symm_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sub,
        Pi.sub_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    fun v i ↦ by simp [sum_apply, smul_apply, Matrix.mulVec, dotProduct]
/-- At the optimum, `∇²L^*_p(φ_m(p)) = (∇²L^*_p(φ_e(p)))⁻¹`. -/
theorem hessianMat_lossLStarEta_at_opt_eq_inv (hp : p ∈ S[n]) :
    hessianMat (lossLStarEta p) (phiM p) = (hessianMat (lossLStarTheta p) (phiE p))⁻¹ := by
  rw [hessianMat_lossLStarEta hp (phiM_mem_etaDomain hp), hessianMat_lossLStarTheta_at_opt hp,
    hessianMat_varphi_eq_inv_hessianMat_psi hp]
private lemma posSemidef_ones (n : ℕ) : (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp) fun u ↦ by
    rw [star_trivial, show u ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ u) =
      (∑ i : Fin n, u i) ^ 2 by simp [dotProduct, Matrix.mulVec, sq, Finset.sum_mul]]; positivity
private lemma posSemidef_vecMulVec_self (w : Fin n → ℝ) : (Matrix.vecMulVec w w).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]) fun u ↦ by
    rw [star_trivial, show u ⬝ᵥ (Matrix.vecMulVec w w *ᵥ u) = (∑ i : Fin n, w i * u i) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum, mul_left_comm,
        mul_comm]]; exact sq_nonneg _
private lemma hessianMat_varphi_sub_smul_one (hη : η ∈ E[n]) (c : ℝ) :
    hessianMat varphi η - c • 1 = Matrix.diagonal (fun i ↦ (η.ofLp i)⁻¹ - c) +
      (etaLast η)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [hessianMat_varphi hη, varphiHessForm_def]; ext i j; by_cases hij : i = j <;> simp [hij]; ring
/-- Key strict identity bound `I ≺ (1 / max_i η_i) I` on `etaDomain n` when `n ≠ 0`. -/
theorem posDef_inv_sup_eta_smul_one_sub_one [NeZero n] (hη : η ∈ E[n]) :
    (((Finset.univ.sup' Finset.univ_nonempty η.ofLp)⁻¹ : ℝ) •
      (1 : Matrix (Fin n) (Fin n) ℝ) - 1).PosDef := by
  set m := Finset.univ.sup' Finset.univ_nonempty η.ofLp
  have hm_pos : 0 < m := (ePos hη ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).trans_le
    (Finset.le_sup' η.ofLp (Finset.mem_univ _))
  have hm_lt : m < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (mem_Ioo_of_mem_etaDomain hη i).2
  simpa [sub_smul] using Matrix.PosDef.one.smul (n := Fin n) (R := ℝ)
    (sub_pos.mpr ((one_lt_inv₀ hm_pos).mpr hm_lt))
/-- Key Loewner lower bound `(1 / max_i η_i) I ≼ ∇²φ(η)` on `etaDomain n` when `n ≠ 0`. -/
theorem posSemidef_hessianMat_varphi_sub_inv_sup [NeZero n] (hη : η ∈ E[n]) :
    (hessianMat varphi η -
      ((Finset.univ.sup' Finset.univ_nonempty η.ofLp)⁻¹ : ℝ) • 1).PosSemidef := by
  rw [hessianMat_varphi_sub_smul_one hη]; exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr
    (inv_anti₀ (ePos hη i) (Finset.le_sup' η.ofLp (Finset.mem_univ i)))).add
    ((posSemidef_ones n).smul (inv_nonneg.mpr (etaLast_pos hη).le))
/-- Global upper bound `∇²ψ(θ) ≺ I` (`(1 - ∇²ψ(θ)).PosDef`) for all `θ`. -/
theorem posDef_one_sub_hessianMat_psi (θ : 𝔼[n]) : (1 - hessianMat psi θ).PosDef := by
  have hη := gradient_psi_mem_etaDomain θ
  rw [show 1 - hessianMat psi θ = Matrix.diagonal (fun i ↦ 1 - (∇ psi θ).ofLp i) +
      Matrix.vecMulVec (∇ psi θ).ofLp (∇ psi θ).ofLp by
    rw [hessianMat_psi]; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]; ring]
  exact (Matrix.PosDef.diagonal fun i ↦
    sub_pos.mpr (mem_Ioo_of_mem_etaDomain hη i).2).add_posSemidef (posSemidef_vecMulVec_self _)
/-- Global lower bound `I ≺ ∇²φ(η)` (`(∇²φ(η) - 1).PosDef`) on `etaDomain n`. -/
theorem posDef_hessianMat_varphi_sub_one (hη : η ∈ E[n]) : (hessianMat varphi η - 1).PosDef := by
  rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), hessianMat_varphi_sub_smul_one hη]
  exact (Matrix.PosDef.diagonal fun i ↦ sub_pos.mpr
    ((one_lt_inv₀ (ePos hη i)).mpr (mem_Ioo_of_mem_etaDomain hη i).2)).add_posSemidef
    ((posSemidef_ones n).smul (inv_nonneg.mpr (etaLast_pos hη).le))
/-- Global bound `0 ≺ ∇²L_q(θ)` for `q ∈ openSimplex n`. -/
theorem posDef_hessianMat_lossLqTheta (hq : q ∈ S[n]) (θ) :
    (hessianMat (lossLqTheta q) θ).PosDef := hessianMat_lossLqTheta hq θ ▸ posDef_hessianMat_psi θ
/-- Global bound `∇²L_q(θ) ≺ I` for `q ∈ openSimplex n`. -/
theorem posDef_one_sub_hessianMat_lossLqTheta (hq : q ∈ S[n]) (θ) :
    (1 - hessianMat (lossLqTheta q) θ).PosDef :=
  hessianMat_lossLqTheta hq θ ▸ posDef_one_sub_hessianMat_psi θ
/-- Global bound `0 ≺ ∇²L^*_p(η)` on `etaDomain n` for `p ∈ openSimplex n`. -/
theorem posDef_hessianMat_lossLStarEta (hp : p ∈ S[n]) (hη : η ∈ E[n]) :
    (hessianMat (lossLStarEta p) η).PosDef :=
  hessianMat_lossLStarEta hp hη ▸ posDef_hessianMat_varphi hη
/-- Global bound `I ≺ ∇²L^*_p(η)` on `etaDomain n` for `p ∈ openSimplex n`. -/
theorem posDef_hessianMat_lossLStarEta_sub_one (hp : p ∈ S[n]) (hη : η ∈ E[n]) :
    (hessianMat (lossLStarEta p) η - 1).PosDef :=
  hessianMat_lossLStarEta hp hη ▸ posDef_hessianMat_varphi_sub_one hη
/-- Global bound `0 ≺ ∇²L_q(η)` on `etaDomain n` for `q ∈ openSimplex n`. -/
theorem posDef_hessianMat_lossLqEta (hq : q ∈ S[n]) (hη : η ∈ E[n]) :
    (hessianMat (lossLqEta q) η).PosDef := by
  rw [hessianMat_lossLqEta hq hη]; exact (Matrix.PosDef.diagonal fun i ↦
    div_pos (sPos hq i.castSucc) (sq_pos_of_pos (ePos hη i))).add_posSemidef
    ((posSemidef_ones n).smul (div_nonneg (sPos hq (Fin.last n)).le (sq_nonneg _)))
/-- Local bound at optimum `I ≺ ∇²L_q(φ_m(q))` for `q ∈ openSimplex n`. -/
theorem posDef_hessianMat_lossLqEta_at_opt_sub_one (hq : q ∈ S[n]) :
    (hessianMat (lossLqEta q) (phiM q) - 1).PosDef :=
  hessianMat_lossLqEta_at_opt hq ▸ posDef_hessianMat_varphi_sub_one (phiM_mem_etaDomain hq)
/-- Local bound at optimum `I ≺ ∇²L^*_p(φ_m(p))` for `p ∈ openSimplex n`. -/
theorem posDef_hessianMat_lossLStarEta_at_opt_sub_one (hp : p ∈ S[n]) :
    (hessianMat (lossLStarEta p) (phiM p) - 1).PosDef :=
  posDef_hessianMat_lossLStarEta_sub_one hp (phiM_mem_etaDomain hp)
/-- `lossLqTheta q` is strictly convex on `EuclideanSpace ℝ (Fin n)` for `q ∈ openSimplex n`. -/
theorem strictConvexOn_lossLqTheta (hq : q ∈ S[n]) : StrictConvexOn ℝ univ (lossLqTheta q) :=
  (lossLqTheta_eq_affineShift hq).symm ▸ strictConvexOn_psi.affineShift (phiE q)
/-- `lossLqTheta q` is convex on `EuclideanSpace ℝ (Fin n)` for `q ∈ openSimplex n`. -/
theorem convexOn_lossLqTheta (hq : q ∈ S[n]) : ConvexOn ℝ univ (lossLqTheta q) :=
  (strictConvexOn_lossLqTheta hq).convexOn
/-- `lossLqEta q` is strictly convex on `etaDomain n` for `q ∈ openSimplex n`. -/
theorem strictConvexOn_lossLqEta (hq : q ∈ S[n]) : StrictConvexOn ℝ E[n] (lossLqEta q) :=
  strictConvexOn_of_posDef_hessianMat (isOpen_etaDomain n) (convex_etaDomain n)
    ((contDiffOn_lossLqEta hq).of_le (by norm_num)) fun _ hη ↦ posDef_hessianMat_lossLqEta hq hη
/-- `lossLqEta q` is convex on `etaDomain n` for `q ∈ openSimplex n`. -/
theorem convexOn_lossLqEta (hq : q ∈ S[n]) : ConvexOn ℝ E[n] (lossLqEta q) :=
  (strictConvexOn_lossLqEta hq).convexOn
/-- `lossLStarEta p` is strictly convex on `etaDomain n` for `p ∈ openSimplex n`. -/
theorem strictConvexOn_lossLStarEta (hp : p ∈ S[n]) : StrictConvexOn ℝ E[n] (lossLStarEta p) :=
  (strictConvexOn_varphi.affineShift (phiM p)).congr fun _ hη ↦ by
    rw [lossLStarEta_eq_bregmanVarphi hp hη, bregmanVarphi_def, real_inner_comm]
/-- `lossLStarEta p` is convex on `etaDomain n` for `p ∈ openSimplex n`. -/
theorem convexOn_lossLStarEta (hp : p ∈ S[n]) : ConvexOn ℝ E[n] (lossLStarEta p) :=
  (strictConvexOn_lossLStarEta hp).convexOn
/-- Target distribution `(99/200, 99/200, 1/100) ∈ openSimplex 2` witnessing non-convexity. -/
noncomputable def fig2TargetDist : Fin 3 → ℝ := ![99 / 200, 99 / 200, 1 / 100]
theorem fig2TargetDist_def : fig2TargetDist = ![99 / 200, 99 / 200, 1 / 100] := by rfl
/-- `fig2TargetDist` belongs to `openSimplex 2`. -/
theorem fig2TargetDist_mem_openSimplex : fig2TargetDist ∈ S[2] := by
  rw [mem_openSimplex_iff]; refine ⟨fun i ↦ by fin_cases i <;> simp [fig2TargetDist_def], ?_⟩
  simp [Fin.sum_univ_three, fig2TargetDist_def]; norm_num
/-- First exponential-coordinate witness `(6, -6)` for non-convexity of `lossLStarTheta`. -/
noncomputable def fig2Theta1 : 𝔼[2] := WithLp.toLp 2 ![6, -6]
theorem fig2Theta1_def : fig2Theta1 = WithLp.toLp 2 ![6, -6] := by rfl
/-- Second exponential-coordinate witness `(-6, 6)` for non-convexity of `lossLStarTheta`. -/
noncomputable def fig2Theta2 : 𝔼[2] := WithLp.toLp 2 ![-6, 6]
theorem fig2Theta2_def : fig2Theta2 = WithLp.toLp 2 ![-6, 6] := by rfl
private lemma log_lt_of_pow {a r b : ℝ} {k : ℕ} (ha : 0 < a) (hr : 0 ≤ 1 + r)
    (hlt : a < (1 + r) ^ k) (hb : (k : ℝ) * r = b) : Real.log a < b :=
  hb ▸ Real.log_exp ((k : ℝ) * r) ▸ Real.log_lt_log ha (hlt.trans_le
    (Real.exp_nat_mul r k ▸ pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp r]) k))
private lemma lossLStarTheta_fig2_zero_gt : (4 / 5 : ℝ) < lossLStarTheta fig2TargetDist 0 := by
  have he15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have h45 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hmul : (4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h45 (Real.exp_pos (1 / 5 : ℝ)).le).trans_eq
        (by rw [← Real.exp_add]; norm_num); linarith
  have he125 : Real.exp (12 / 5 : ℝ) < 4000000 / 264627 := by
    rw [show Real.exp (12 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 12 by rw [← Real.exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he15 12).trans_lt (by norm_num)
  have hlog := Real.log_exp (12 / 5 : ℝ) ▸ Real.log_lt_log (Real.exp_pos _) he125
  have h01 (i : Fin 2) : phiEInv (0 : 𝔼[2]) i.castSucc = 1 / 3 := by
    rw [phiEInv_castSucc_eq_div, Fin.sum_univ_two]; simp; norm_num
  have h2 : phiEInv (0 : 𝔼[2]) 2 = 1 / 3 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, phiEInv_last_eq_div, Fin.sum_univ_two]; simp
    norm_num
  rw [lossLStarTheta_def, simplexKL_def, Fin.sum_univ_three, ← Fin.castSucc_zero,
    ← Fin.castSucc_one, h01 0, h01 1, h2, fig2TargetDist_def]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hl1 : Real.log ((1 / 3 : ℝ) / (99 / 200)) + Real.log ((1 / 3 : ℝ) / (99 / 200)) +
      Real.log ((1 / 3 : ℝ) / (1 / 100)) = Real.log (4000000 / 264627) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith
private lemma lossLStarTheta_fig2_theta1_lt : lossLStarTheta fig2TargetDist fig2Theta1 < 4 / 5 := by
  set q₁ := phiEInv fig2Theta1; have hq := phiEInv_mem_openSimplex fig2Theta1
  have hp := fig2TargetDist_mem_openSimplex
  have hub (i : Fin 3) :
      q₁ i * Real.log (q₁ i / fig2TargetDist i) ≤ q₁ i * Real.log ((fig2TargetDist i)⁻¹) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (sPos hq i) (sPos hp i))
      (div_eq_mul_inv (q₁ i) (fig2TargetDist i) ▸ mul_le_of_le_one_left
        (inv_nonneg.mpr (sPos hp i).le) (le_one_of_mem_openSimplex hq i))) (sPos hq i).le
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hub i
  rw [← simplexKL_def, ← lossLStarTheta_def, Fin.sum_univ_three] at hle
  iterate 3 nth_rw 2 [fig2TargetDist_def] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
  have hl200 : Real.log ((99 / 200 : ℝ)⁻¹) < 23 / 32 := log_lt_of_pow (r := 1 / 32) (k := 23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl100 : Real.log ((1 / 100 : ℝ)⁻¹) < 7 := log_lt_of_pow (r := 1) (k := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq2 : q₁ 2 < 1 / 128 := by
    have h2 : q₁ 2 = 1 / (1 + Real.exp 6 + Real.exp (-6)) := by
      dsimp [q₁]; rw [show (2 : Fin 3) = Fin.last 2 from rfl, phiEInv_last_eq_div, Fin.sum_univ_two,
        fig2Theta1_def]; simp; ring_nf
    have hl128 : Real.log (128 : ℝ) < 6 := log_lt_of_pow (r := 1 / 2) (k := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have he6 := Real.exp_log (by norm_num : (0 : ℝ) < 128) ▸ Real.exp_lt_exp.mpr hl128
    rw [h2, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.exp_pos (-6 : ℝ)]
  have hsum := sSum hq; rw [Fin.sum_univ_three] at hsum
  have hq01 : q₁ 0 + q₁ 1 < 1 := by dsimp [q₁]; linarith [sPos hq 2]
  have hb1 : (q₁ 0 + q₁ 1) * Real.log ((99 / 200 : ℝ)⁻¹) < 23 / 32 := by
    nlinarith [sPos hq 0, sPos hq 1, Real.log_pos (by norm_num : (1 : ℝ) < (99 / 200)⁻¹)]
  have hb2 : q₁ 2 * Real.log ((1 / 100 : ℝ)⁻¹) < 1 / 16 := by
    nlinarith [sPos hq 2, Real.log_pos (by norm_num : (1 : ℝ) < (1 / 100)⁻¹)]
  linarith
private lemma lossLStarTheta_fig2_eq :
    lossLStarTheta fig2TargetDist fig2Theta2 = lossLStarTheta fig2TargetDist fig2Theta1 := by
  have hpsi : psi fig2Theta2 = psi fig2Theta1 := by
    simp [psi_def, Fin.sum_univ_two, fig2Theta1_def, fig2Theta2_def, add_comm]
  have h01 : phiEInv fig2Theta2 0 = phiEInv fig2Theta1 1 := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, show (1 : Fin 3) = (1 : Fin 2).castSucc
      from rfl, phiEInv_castSucc, phiEInv_castSucc, hpsi, fig2Theta1_def, fig2Theta2_def]; simp
  have h10 : phiEInv fig2Theta2 1 = phiEInv fig2Theta1 0 := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, show (1 : Fin 3) = (1 : Fin 2).castSucc
      from rfl, phiEInv_castSucc, phiEInv_castSucc, hpsi, fig2Theta1_def, fig2Theta2_def]; simp
  have h22 : phiEInv fig2Theta2 2 = phiEInv fig2Theta1 2 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, phiEInv_last, phiEInv_last, hpsi]
  rw [lossLStarTheta_def, lossLStarTheta_def, simplexKL_def, simplexKL_def, Fin.sum_univ_three,
    Fin.sum_univ_three, h01, h10, h22, fig2TargetDist_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- Sublevel set of `lossLStarTheta fig2TargetDist` at `fig2Theta1, fig2Theta2` is non-convex. -/
theorem not_convex_sublevel_lossLStarTheta_fig2 : ¬ Convex ℝ {θ : 𝔼[2] |
    lossLStarTheta fig2TargetDist θ ≤
      max (lossLStarTheta fig2TargetDist fig2Theta1) (lossLStarTheta fig2TargetDist fig2Theta2)} :=
  fun hconv ↦ by
  have hmid : (1 / 2 : ℝ) • fig2Theta1 + (1 / 2 : ℝ) • fig2Theta2 = 0 := by
    ext i; fin_cases i <;> simp [fig2Theta1_def, fig2Theta2_def]
  have hmem := hconv (mem_ofPred.mpr (le_max_left _ _)) (mem_ofPred.mpr (le_max_right _ _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_ofPred_eq, hmid, lossLStarTheta_fig2_eq, max_self] at hmem
  linarith [lossLStarTheta_fig2_zero_gt, lossLStarTheta_fig2_theta1_lt]
/-- `lossLStarTheta fig2TargetDist` is not convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_lossLStarTheta_fig2 : ¬ ConvexOn ℝ univ (lossLStarTheta fig2TargetDist) :=
  fun hconv ↦ not_convex_sublevel_lossLStarTheta_fig2
    (by simpa using hconv.convex_le (max (lossLStarTheta fig2TargetDist fig2Theta1)
      (lossLStarTheta fig2TargetDist fig2Theta2)))
end Papers.arxiv_2504_19259
