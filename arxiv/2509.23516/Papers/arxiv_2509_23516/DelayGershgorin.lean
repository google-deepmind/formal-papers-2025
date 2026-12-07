module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2509_23516.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gated Spectral Attenuation, Gershgorin Bounds, and Delay-Aware Perron-Mode Stability

This module formalizes per-link gated spectral attenuation, conservative Gershgorin and
$\ell_\infty$-norm Hurwitz certificates, and delay-aware Perron-mode differential-delay stability
for the Network-Optimised Spiking (NOS) architecture under standard Lean axioms.

## Main declarations

- `perronRoot_mono_of_nonneg`, `perronRoot_smul_of_nonneg`, `perronRoot_effWeight_le_mul`,
  `perronRoot_effWeight_le_of_mem_Icc`, `netMargin_le_netMargin_effWeight`,
  `perronRoot_effWeight_anti_of_anti`, `netMargin_effWeight_mono_of_anti`,
  `perronRoot_effWeight_capacityFadeGate_le`, `perronRoot_effWeight_capacityFadeGate_anti`:
  Perron-root monotonicity, scaling, gated attenuation, antitone queue-gating comparison,
  capacity-fade specialization, and stability-margin enlargement.
- `offDiagRowSum_nosBlockJacobian_inl`, `offDiagRowSum_nosBlockJacobian_inr`,
  `isHurwitzStable_nosBlockJacobian_of_gershgorin`, `exists_gershgorin_min_bound_counterexample`,
  `isHurwitzStable_nosBlockJacobian_of_linftyOpNorm`, `exists_hurwitzStable_linftyOpNorm_witness`:
  Gershgorin row-disc bounds, two-node heterogeneous counterexample, repaired $\ell_\infty$-norm
  Hurwitz certificate, and nontrivial $2 \times 2$ witness.
- `IsPerronDelayModeSolution`, `ddeCharVal`, `ddeBoundaryNum`, `ddeCritGain`,
  `exists_exp_perronDelayModeSolution_iff_ddeCharVal_eq_zero`, `ddeCharVal_mul_I_eq_zero_iff`,
  `abs_eq_ddeCritGain_of_ddeCharVal_eq_zero`, `ddeCharVal_mul_I_eq_zero_iff_tau_phase`,
  `ddeCritGain_zero`, `continuous_ddeCritGain`, `ddeCritGain_zero_nosDamping`,
  `exists_ddeCharVal_imag_witness`: delay characteristic equation, critical gain, phase delays,
  undelayed $\Omega \to 0$ recovery, and explicit imaginary-axis Hopf witness.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`):
  Appendix J (`L1294`--`1327`), Appendix K.4 (`L1647`--`1687`), and Appendix K.7
  (`L1863`--`1916`).

## Formalization notes

See `## Formalization Notes` in `README.md` for Item 3 (heterogeneous sign swap between
$-\min_i \bar d_i$ and $-\max_i \bar d_i$ in the $\ell_\infty$-norm Gershgorin bound at
`L1886`--`1890`).
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Topology
open scoped Matrix

/-! ### Per-link gated coupling spectral attenuation -/

private theorem eq_perronRoot_of_spectralRadius {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hspec : spectralRadius ℂ (A.map (↑) : Matrix ι ι ℂ) = ENNReal.ofReal r) :
    r = Matrix.perronRoot A := by
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hspec
  exact ((ENNReal.ofReal_eq_ofReal_iff (Matrix.perronRoot_nonneg A) hr0).mp hspec).symm

/-- Entrywise monotonicity of the Perron root: $0 \le A \le B$ implies $\rho(A) \le \rho(B)$. -/
theorem perronRoot_mono_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
  obtain ⟨r, hr0, hspecA, v, hv_nn, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq := eq_perronRoot_of_spectralRadius A hr0 hspecA
  have hle : r • v ≤ B *ᵥ v := fun i ↦ by
    have hAi := congr_fun hAv i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hAi ⊢
    rw [← hAi]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv_nn j)
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB hv_nn hv0 hle
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot B, hr_eq] at hspec
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg B)).mp hspec

/-- Nonnegative scalar homogeneity: for $c \ge 0$ and $W \ge 0$, $\rho(c W) = c\,\rho(W)$. -/
theorem perronRoot_smul_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℝ} (hc : 0 ≤ c) {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    Matrix.perronRoot (c • W) = c * Matrix.perronRoot W := by
  have hcW : ∀ i j, 0 ≤ (c • W) i j := fun i j ↦ mul_nonneg hc (hW i j)
  apply le_antisymm
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [zero_smul, zero_mul]
      have h0 : Matrix.linftyOpNorm (0 : Matrix ι ι ℝ) = 0 := by
        rw [Matrix.linftyOpNorm_eq_sup'_rowSum]; simp [Finset.sup'_const]
      linarith [Matrix.perronRoot_nonneg (0 : Matrix ι ι ℝ),
        Matrix.perronRoot_le_linftyOpNorm (0 : Matrix ι ι ℝ)]
    · obtain ⟨r, hr0, hspeccW, v, hv_nn, hv0, hcWv⟩ :=
        Matrix.exists_mulVec_eq_smul_of_nonneg hcW
      have hr_eq := eq_perronRoot_of_spectralRadius (c • W) hr0 hspeccW
      have hle : (r / c) • v ≤ W *ᵥ v := fun i ↦ by
        have hi := congr_fun hcWv i
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hi ⊢
        exact ((div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hc_pos.ne').mpr (by linarith))).le
      have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hW hv_nn hv0 hle
      rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot W] at hspec
      rw [← hr_eq]
      exact (div_le_iff₀' hc_pos).mp
        ((ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg W)).mp hspec)
  · obtain ⟨r, hr0, hspecW, v, hv_nn, hv0, hWv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hW
    have hr_eq := eq_perronRoot_of_spectralRadius W hr0 hspecW
    have hle : (c * r) • v ≤ (c • W) *ᵥ v := fun i ↦ by
      have hi := congr_fun hWv i
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hi ⊢; rw [hi, mul_assoc]
    have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hcW hv_nn hv0 hle
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot (c • W), hr_eq] at hspec
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg (c • W))).mp hspec

/-- Per-link capacity gating attenuates the Perron root: if $W \ge 0$ and $0 \le g_{ij} \le
g_{\max}$ with $g_{\max} \ge 0$, then $\rho(W^{\mathrm{eff}}) \le g_{\max}\,\rho(W)$. -/
theorem perronRoot_effWeight_le_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) {gMax : ℝ} (hgMax : 0 ≤ gMax)
    {gate : ι → ι → ℝ} (hgate : ∀ i j, 0 ≤ gate i j ∧ gate i j ≤ gMax) :
    Matrix.perronRoot (effWeight W gate) ≤ gMax * Matrix.perronRoot W := by
  have heff_nn : ∀ i j, 0 ≤ effWeight W gate i j := fun i j ↦ by
    rw [effWeight_apply]; exact mul_nonneg (hW i j) (hgate i j).1
  have heff_le : ∀ i j, effWeight W gate i j ≤ (gMax • W) i j := fun i j ↦ by
    rw [effWeight_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgate i j).2 (hW i j)
  exact (perronRoot_mono_of_nonneg heff_nn heff_le).trans_eq (perronRoot_smul_of_nonneg hgMax hW)

/-- Normalised per-link gates $g_{ij} \in [0, 1]$ satisfy $\rho(W^{\mathrm{eff}}) \le \rho(W)$. -/
theorem perronRoot_effWeight_le_of_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {gate : ι → ι → ℝ} (hgate : ∀ i j, gate i j ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.perronRoot (effWeight W gate) ≤ Matrix.perronRoot W := by
  linarith [perronRoot_effWeight_le_mul hW zero_le_one fun i j ↦ hgate i j]

/-- Strict spectral attenuation when $0 \le g_{ij} \le g_{\max} < 1$ and $\rho(W) > 0$. -/
theorem perronRoot_effWeight_lt_of_gate_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) (hρ : 0 < Matrix.perronRoot W)
    {gMax : ℝ} (hg0 : 0 ≤ gMax) (hg1 : gMax < 1)
    {gate : ι → ι → ℝ} (hgate : ∀ i j, 0 ≤ gate i j ∧ gate i j ≤ gMax) :
    Matrix.perronRoot (effWeight W gate) < Matrix.perronRoot W := by
  nlinarith [perronRoot_effWeight_le_mul hW hg0 hgate]

/-- Per-link gating $g_{ij} \in [0, 1]$ enlarges $\Delta_{\mathrm{net}}$ whenever $g \ge 0$. -/
theorem netMargin_le_netMargin_effWeight {ι : Type*} [Fintype ι] [Nonempty ι]
    (α κ β lam χ a b μ : ℝ) {g : ℝ} (hg : 0 ≤ g) {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {gate : ι → ι → ℝ} (hgate : ∀ i j, gate i j ∈ Set.Icc (0 : ℝ) 1) (vStar : ℝ) :
    netMargin α κ β lam χ a b μ g (Matrix.perronRoot W) vStar ≤
      netMargin α κ β lam χ a b μ g (Matrix.perronRoot (effWeight W gate)) vStar := by
  rw [netMargin_eq, netMargin_eq]
  linarith [mul_le_mul_of_nonneg_left (perronRoot_effWeight_le_of_mem_Icc hW hgate) hg]

/-- Logistic per-link queue gating attenuates $\rho(W)$ for all link states $q_{ij}$. -/
theorem perronRoot_effWeight_linkLogisticGate_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) (k θ : ℝ) (q : ι → ι → ℝ) :
    Matrix.perronRoot (effWeight W (fun i j ↦ linkLogisticGate k θ (q i j))) ≤
      Matrix.perronRoot W := by
  refine perronRoot_effWeight_le_of_mem_Icc hW fun i j ↦ ?_
  rw [linkLogisticGate_eq]
  have hexp : 0 < Real.exp (k * (q i j - θ)) := Real.exp_pos _
  exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Increasing queue occupancy $q_1 \le q_2$ under a nonnegative antitone gate $g$ shrinks
the effective spectral radius $\rho(W^{\mathrm{eff}}(q_2)) \le \rho(W^{\mathrm{eff}}(q_1))$
(`references.tex:1317-1318, 1327`). -/
theorem perronRoot_effWeight_anti_of_anti {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) {g : ℝ → ℝ} {s : Set ℝ}
    (hg : AntitoneOn g s) {q₁ q₂ : ι → ι → ℝ} (hq₁ : ∀ i j, q₁ i j ∈ s)
    (hq₂ : ∀ i j, q₂ i j ∈ s) (hle : ∀ i j, q₁ i j ≤ q₂ i j)
    (hnn : ∀ i j, 0 ≤ g (q₂ i j)) :
    Matrix.perronRoot (effWeight W (fun i j ↦ g (q₂ i j))) ≤
      Matrix.perronRoot (effWeight W (fun i j ↦ g (q₁ i j))) :=
  perronRoot_mono_of_nonneg
    (fun i j ↦ by rw [effWeight_apply]; exact mul_nonneg (hW i j) (hnn i j))
    (fun i j ↦ by
      rw [effWeight_apply, effWeight_apply]
      exact mul_le_mul_of_nonneg_left (hg (hq₁ i j) (hq₂ i j) (hle i j)) (hW i j))

/-- Corresponding `netMargin` monotonicity under an antitone nonnegative gate when `0 ≤ gCoup`. -/
theorem netMargin_effWeight_mono_of_anti {ι : Type*} [Fintype ι] [Nonempty ι]
    (α κ β lam χ a b μ : ℝ) {gCoup : ℝ} (hgCoup : 0 ≤ gCoup) {W : Matrix ι ι ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {g : ℝ → ℝ} {s : Set ℝ} (hg : AntitoneOn g s)
    {q₁ q₂ : ι → ι → ℝ} (hq₁ : ∀ i j, q₁ i j ∈ s) (hq₂ : ∀ i j, q₂ i j ∈ s)
    (hle : ∀ i j, q₁ i j ≤ q₂ i j) (hnn : ∀ i j, 0 ≤ g (q₂ i j)) (vStar : ℝ) :
    netMargin α κ β lam χ a b μ gCoup
        (Matrix.perronRoot (effWeight W (fun i j ↦ g (q₁ i j)))) vStar ≤
      netMargin α κ β lam χ a b μ gCoup
        (Matrix.perronRoot (effWeight W (fun i j ↦ g (q₂ i j)))) vStar := by
  rw [netMargin_eq, netMargin_eq]
  linarith [mul_le_mul_of_nonneg_left
    (perronRoot_effWeight_anti_of_anti hW hg hq₁ hq₂ hle hnn) hgCoup]

/-- Capacity-fade link gating $g(q) = (1 - q)^p$ with $p > 0$ and $q_{ij} \in [0, 1]$ attenuates
the Perron root $\rho(W^{\mathrm{eff}}) \le \rho(W)$. -/
theorem perronRoot_effWeight_capacityFadeGate_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) {p : ℝ} (hp : 0 < p) (q : ι → ι → ℝ)
    (hq : ∀ i j, q i j ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.perronRoot (effWeight W (fun i j ↦ capacityFadeGate p (q i j))) ≤
      Matrix.perronRoot W := by
  refine perronRoot_effWeight_le_of_mem_Icc hW fun i j ↦ ?_
  rw [capacityFadeGate_eq]
  have h1 : 0 ≤ 1 - q i j := sub_nonneg.mpr (hq i j).2
  have h2 : 1 - q i j ≤ 1 := sub_le_self 1 (hq i j).1
  exact ⟨Real.rpow_nonneg h1 p, Real.rpow_le_one h1 h2 hp.le⟩

/-- Increasing queue occupancy $q_1 \le q_2$ in $[0, 1]$ under `capacityFadeGate p` ($p > 0$)
shrinks the effective Perron root $\rho(W^{\mathrm{eff}}(q_2)) \le \rho(W^{\mathrm{eff}}(q_1))$. -/
theorem perronRoot_effWeight_capacityFadeGate_anti {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) {p : ℝ} (hp : 0 < p) {q₁ q₂ : ι → ι → ℝ}
    (hq₁ : ∀ i j, q₁ i j ∈ Set.Icc (0 : ℝ) 1) (hq₂ : ∀ i j, q₂ i j ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i j, q₁ i j ≤ q₂ i j) :
    Matrix.perronRoot (effWeight W (fun i j ↦ capacityFadeGate p (q₂ i j))) ≤
      Matrix.perronRoot (effWeight W (fun i j ↦ capacityFadeGate p (q₁ i j))) := by
  refine perronRoot_effWeight_anti_of_anti hW (s := Set.Icc (0 : ℝ) 1) ?_ hq₁ hq₂ hle ?_
  · intro x hx y hy hxy
    rw [capacityFadeGate_eq, capacityFadeGate_eq]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) hp.le
  · intro i j
    rw [capacityFadeGate_eq]
    exact Real.rpow_nonneg (sub_nonneg.mpr (hq₂ i j).2) p

/-! ### Conservative Gershgorin and $\ell_\infty$-norm Hurwitz bounds -/

private theorem offDiagRowSum_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : n) :
    (M.map Complex.ofReal).offDiagRowSum k = M.offDiagRowSum k := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.norm_real]

private theorem isHurwitzStable_of_diag_add_offDiagRowSum_neg {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hdisc : ∀ k : n, M k k + M.offDiagRowSum k < 0) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hroot : (M.map Complex.ofReal).charpoly.IsRoot z := by
    have haeval : Polynomial.aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    change (M.map Complex.ofReal).charpoly.eval z = 0
    have hmap : M.map (algebraMap ℝ ℂ) = M.map Complex.ofReal := rfl
    rw [← hmap, ← haeval]; exact hz
  obtain ⟨k, hk⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
  rw [Matrix.mem_gershgorinDisc_iff, offDiagRowSum_map_ofReal] at hk
  have hre : z.re - M k k ≤ ‖z - (M.map Complex.ofReal) k k‖ := by
    simpa [Matrix.map_apply] using Complex.re_le_norm (z - (M k k : ℂ))
  linarith [hdisc k]

/-- Top-block diagonal entry of `nosBlockJacobian dVec (g • W) a b μ` when $W_{ii} = 0$. -/
theorem nosBlockJacobian_diag_inl {ι : Type*} [DecidableEq ι]
    (dVec : ι → ℝ) (g : ℝ) {W : Matrix ι ι ℝ} (hW : ∀ i, W i i = 0) (a b μ : ℝ) (i : ι) :
    nosBlockJacobian dVec (g • W) a b μ (Sum.inl i) (Sum.inl i) = dVec i := by
  rw [nosBlockJacobian_eq]; simp [hW i]

/-- Bottom-block diagonal entry of `nosBlockJacobian dVec G a b μ`. -/
theorem nosBlockJacobian_diag_inr {ι : Type*} [DecidableEq ι]
    (dVec : ι → ℝ) (G : Matrix ι ι ℝ) (a b μ : ℝ) (i : ι) :
    nosBlockJacobian dVec G a b μ (Sum.inr i) (Sum.inr i) = -(a + μ) := by
  rw [nosBlockJacobian_eq]; simp

/-- Off-diagonal row sum of `nosBlockJacobian dVec (g • W) a b μ` on top-block row `Sum.inl i`. -/
theorem offDiagRowSum_nosBlockJacobian_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVec : ι → ℝ) (g : ℝ) (W : Matrix ι ι ℝ) (a b μ : ℝ) (i : ι) :
    (nosBlockJacobian dVec (g • W) a b μ).offDiagRowSum (Sum.inl i) =
      |g| * (∑ j ∈ Finset.univ.erase i, |W i j|) + 1 := by
  rw [nosBlockJacobian_eq, Matrix.offDiagRowSum_fromBlocks_inl]
  have htop : (Matrix.diagonal dVec + g • W).offDiagRowSum i =
      |g| * ∑ j ∈ Finset.univ.erase i, |W i j| := by
    rw [Matrix.offDiagRowSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm]
  have hbot : (∑ j : ι, ‖(-1 : Matrix ι ι ℝ) i j‖) = 1 := by
    refine (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
  rw [htop, hbot]

/-- Off-diagonal row sum of `nosBlockJacobian dVec G a b μ` on bottom-block row `Sum.inr i`. -/
theorem offDiagRowSum_nosBlockJacobian_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVec : ι → ℝ) (G : Matrix ι ι ℝ) (a b μ : ℝ) (i : ι) :
    (nosBlockJacobian dVec G a b μ).offDiagRowSum (Sum.inr i) = |a * b| := by
  rw [nosBlockJacobian_eq, Matrix.offDiagRowSum_fromBlocks_inr]
  have hleft : (∑ k : ι, ‖((a * b) • (1 : Matrix ι ι ℝ)) i k‖) = |a * b| :=
    (Finset.sum_eq_single i (fun k _ hki ↦ by simp [Matrix.one_apply_ne (Ne.symm hki)])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
  have hright : (-(a + μ) • (1 : Matrix ι ι ℝ)).offDiagRowSum i = 0 := by
    rw [Matrix.offDiagRowSum_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm]
  rw [hleft, hright, add_zero]

/-- Complexified top-block off-diagonal row sum of `nosBlockJacobian dVec (g • W) a b μ`. -/
theorem offDiagRowSum_map_ofReal_nosBlockJacobian_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVec : ι → ℝ) (g : ℝ) (W : Matrix ι ι ℝ) (a b μ : ℝ) (i : ι) :
    ((nosBlockJacobian dVec (g • W) a b μ).map Complex.ofReal).offDiagRowSum (Sum.inl i) =
      |g| * (∑ j ∈ Finset.univ.erase i, |W i j|) + 1 := by
  rw [offDiagRowSum_map_ofReal, offDiagRowSum_nosBlockJacobian_inl]

/-- Complexified bottom-block off-diagonal row sum of `nosBlockJacobian dVec G a b μ`. -/
theorem offDiagRowSum_map_ofReal_nosBlockJacobian_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVec : ι → ℝ) (G : Matrix ι ι ℝ) (a b μ : ℝ) (i : ι) :
    ((nosBlockJacobian dVec G a b μ).map Complex.ofReal).offDiagRowSum (Sum.inr i) = |a * b| := by
  rw [offDiagRowSum_map_ofReal, offDiagRowSum_nosBlockJacobian_inr]

/-- **Row-wise Gershgorin Hurwitz certificate** for the $2N \times 2N$ NOS block Jacobian. -/
theorem isHurwitzStable_nosBlockJacobian_of_gershgorin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dVec : ι → ℝ} {g : ℝ} {W : Matrix ι ι ℝ} {a b μ : ℝ} (hW : ∀ i, W i i = 0)
    (htop : ∀ i, dVec i + 1 + |g| * (∑ j ∈ Finset.univ.erase i, |W i j|) < 0)
    (hbot : |a * b| < a + μ) :
    (nosBlockJacobian dVec (g • W) a b μ).IsHurwitzStable := by
  refine isHurwitzStable_of_diag_add_offDiagRowSum_neg ?_
  rintro (i | i)
  · rw [nosBlockJacobian_diag_inl dVec g hW a b μ i, offDiagRowSum_nosBlockJacobian_inl]
    linarith [htop i]
  · rw [nosBlockJacobian_diag_inr, offDiagRowSum_nosBlockJacobian_inr]; linarith

/-- Row-sum ratio corollary of the Gershgorin Hurwitz bound when every row of $W$ is nonzero. -/
theorem isHurwitzStable_nosBlockJacobian_of_gershgorin_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dVec : ι → ℝ} {g : ℝ} {W : Matrix ι ι ℝ} {a b μ : ℝ} (hW : ∀ i, W i i = 0)
    (hrow : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, |W i j|)
    (hg : ∀ i, |g| < (-dVec i - 1) / (∑ j ∈ Finset.univ.erase i, |W i j|))
    (hbot : |a * b| < a + μ) :
    (nosBlockJacobian dVec (g • W) a b μ).IsHurwitzStable :=
  isHurwitzStable_nosBlockJacobian_of_gershgorin hW
    (fun i ↦ by linarith [(lt_div_iff₀ (hrow i)).mp (hg i)]) hbot

/-- **Counterexample to the heterogeneous $-\min_i \bar d_i$ Gershgorin norm bound**: on a coupled
two-node undirected graph $W = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$
at strictly positive coupling $g = 1/10 > 0$ and coupled subthreshold steady state
$v^* = (1/5, 1/2) \in [0, 1]^2$, $u^* = (1/20, 1/8)$ driven by positive exogenous arrivals
$\bar\eta = (173/260, 113/104) > 0$ ($\alpha = 10$, $\kappa = 1$, $\beta = 0$, $\gamma = 0$,
$\lambda = 5$, $\chi = 1$, $v_{\mathrm{rest}} = 0$, $a = 1$, $b = 1/2$, $\mu = 1$), the node
damping vector $\bar d_i = f'_{\mathrm{sat}}(v_i^*) + \beta - \lambda - \chi = (-389/169, 2/5)$
satisfies $|g| < (-\min_i \bar d_i - 1) / \|W\|_\infty$ and $|ab| < a + \mu$, yet
$\det(\mathcal{J}) = -26551 / 16900 < 0$ so `nosBlockJacobian dVec (g • W) a b μ` is not Hurwitz
stable. -/
theorem exists_gershgorin_min_bound_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
    let α : ℝ := 10; let κ : ℝ := 1; let β : ℝ := 0; let γ : ℝ := 0
    let lam : ℝ := 5; let χ : ℝ := 1; let vRest : ℝ := 0
    let a : ℝ := 1; let b : ℝ := 1 / 2; let μ : ℝ := 1; let g : ℝ := 1 / 10
    let vStar : Fin 2 → ℝ := ![1 / 5, 1 / 2]
    let uStar : Fin 2 → ℝ := ![1 / 20, 1 / 8]
    let ηBar : Fin 2 → ℝ := ![173 / 260, 113 / 104]
    let IStar : Fin 2 → ℝ := fun i ↦ g * (∑ j : Fin 2, W i j * fSat α κ (vStar j)) + ηBar i
    let dVec : Fin 2 → ℝ := fun i ↦ nosDamping (fSatDeriv α κ (vStar i)) β lam χ
    0 < α ∧ 0 < κ ∧ 0 ≤ lam ∧ 0 ≤ χ ∧ 0 < a ∧ 0 < b ∧ 0 ≤ μ ∧ 0 < g ∧
      (∀ i j : Fin 2, 0 ≤ W i j) ∧ (∀ i : Fin 2, W i i = 0) ∧ W.IsSymm ∧
      Matrix.linftyOpNorm W = 1 ∧ (∀ i : Fin 2, vStar i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, 0 < ηBar i ∧ 0 < IStar i) ∧
      (∀ i : Fin 2, nosVDrift α κ β γ lam χ vRest (IStar i) (vStar i) (uStar i) = 0 ∧
        nosUDrift a b μ (vStar i) (uStar i) = 0) ∧
      |g| < (-Finset.univ.inf' Finset.univ_nonempty dVec - 1) / Matrix.linftyOpNorm W ∧
      |a * b| < a + μ ∧ ¬ (nosBlockJacobian dVec (g • W) a b μ).IsHurwitzStable := by
  intro W α κ β γ lam χ vRest a b μ g vStar uStar ηBar IStar dVec
  have hW_norm : Matrix.linftyOpNorm W = 1 := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [W, Fin.sum_univ_two]
    · have h0 : (1 : ℝ) ≤ ∑ j : Fin 2, |W 0 j| := by simp [W, Fin.sum_univ_two]
      exact h0.trans (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |W i j|) (Finset.mem_univ 0))
  have hd0 : dVec 0 = -389 / 169 := by
    norm_num [dVec, nosDamping_eq, fSatDeriv_eq, α, κ, β, lam, χ, vStar]
  have hd1 : dVec 1 = 2 / 5 := by
    norm_num [dVec, nosDamping_eq, fSatDeriv_eq, α, κ, β, lam, χ, vStar]
  have hd_inf : Finset.univ.inf' Finset.univ_nonempty dVec = -389 / 169 := by
    refine le_antisymm ((Finset.inf'_le dVec (Finset.mem_univ 0)).trans_eq hd0)
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i <;> norm_num [dVec, nosDamping_eq, fSatDeriv_eq, α, κ, β, lam, χ, vStar]
  refine ⟨by norm_num [α], by norm_num [κ], by norm_num [lam], by norm_num [χ], by norm_num [a],
    by norm_num [b], by norm_num [μ], by norm_num [g],
    fun i j ↦ by dsimp [W]; split_ifs <;> norm_num, fun i ↦ by simp [W],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [W], hW_norm,
    fun i ↦ by fin_cases i <;> norm_num [vStar],
    fun i ↦ by fin_cases i <;> norm_num [ηBar, IStar, W, Fin.sum_univ_two, fSat_eq, α, κ, g, vStar],
    fun i ↦ by fin_cases i <;>
      norm_num [nosVDrift_eq, nosUDrift_eq, IStar, ηBar, W, Fin.sum_univ_two, fSat_eq,
        α, κ, β, γ, lam, χ, vRest, a, b, μ, g, vStar, uStar],
    by rw [hd_inf, hW_norm]; norm_num [g], by norm_num [a, b, μ], fun hHurw ↦ ?_⟩
  have hdet_pos : 0 < (nosBlockJacobian dVec (g • W) a b μ).det :=
    hHurw.det_pos_of_even (by decide : Even (Fintype.card (Fin 2 ⊕ Fin 2)))
  let _ : Invertible (-(a + μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨(-(a + μ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [a, μ],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [a, μ]⟩
  have hdet_neg : (nosBlockJacobian dVec (g • W) a b μ).det = -26551 / 16900 := by
    rw [nosBlockJacobian_eq, Matrix.det_fromBlocks₂₂, Matrix.det_fin_two, Matrix.det_fin_two]
    change (-(a + μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        (-(a + μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 -
        (-(a + μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 *
        (-(a + μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0) *
      ((Matrix.diagonal dVec + g • W -
          (-1) * ((-(a + μ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 0 *
        (Matrix.diagonal dVec + g • W -
          (-1) * ((-(a + μ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 1 1 -
        (Matrix.diagonal dVec + g • W -
          (-1) * ((-(a + μ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 1 *
        (Matrix.diagonal dVec + g • W -
          (-1) * ((-(a + μ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 1 0) = -26551 / 16900
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, smul_eq_mul, hd0,
      show dVec 1 = 2 / 5 from hd1]
    norm_num [W, a, b, μ, g]
  linarith

/-- **Repaired $\ell_\infty$-norm Gershgorin Hurwitz theorem**: $\max_i \bar d_i + 1 +
|g|\,\|W\|_\infty < 0$ and $|ab| < a + \mu$ certify Hurwitz stability when $W_{ii} = 0$. -/
theorem isHurwitzStable_nosBlockJacobian_of_linftyOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {dVec : ι → ℝ} {g : ℝ} {W : Matrix ι ι ℝ} {a b μ : ℝ} (hW : ∀ i, W i i = 0)
    (htop : Finset.univ.sup' Finset.univ_nonempty dVec + 1 + |g| * Matrix.linftyOpNorm W < 0)
    (hbot : |a * b| < a + μ) :
    (nosBlockJacobian dVec (g • W) a b μ).IsHurwitzStable := by
  refine isHurwitzStable_nosBlockJacobian_of_gershgorin hW (fun i ↦ ?_) hbot
  have hd : dVec i ≤ Finset.univ.sup' Finset.univ_nonempty dVec :=
    Finset.le_sup' dVec (Finset.mem_univ i)
  have hrow : (∑ j ∈ Finset.univ.erase i, |W i j|) ≤ Matrix.linftyOpNorm W := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (W i j)).trans ?_
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    exact Finset.le_sup' (fun k : ι ↦ ∑ j : ι, |W k j|) (Finset.mem_univ i)
  linarith [mul_le_mul_of_nonneg_left hrow (abs_nonneg g)]

/-- Ratio form $|g| < (-\max_i \bar d_i - 1) / \|W\|_\infty$ of the repaired $\ell_\infty$-norm
Hurwitz certificate when $\|W\|_\infty > 0$ (reducing to $(-\bar d - 1)/\|W\|_\infty$ for
homogeneous $\bar d_i \equiv \bar d$). -/
theorem isHurwitzStable_nosBlockJacobian_of_linftyOpNorm_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {dVec : ι → ℝ} {g : ℝ} {W : Matrix ι ι ℝ} {a b μ : ℝ}
    (hW : ∀ i, W i i = 0) (hnorm : 0 < Matrix.linftyOpNorm W)
    (hg : |g| < (-Finset.univ.sup' Finset.univ_nonempty dVec - 1) / Matrix.linftyOpNorm W)
    (hbot : |a * b| < a + μ) :
    (nosBlockJacobian dVec (g • W) a b μ).IsHurwitzStable :=
  isHurwitzStable_nosBlockJacobian_of_linftyOpNorm hW
    (by linarith [(lt_div_iff₀ hnorm).mp hg]) hbot

/-- Unconditional Hurwitz-stability witness on a nontrivial $2 \times 2$ coupled network
(`W = ![![0, 1], ![1, 0]]`, `g = 1 / 4 > 0`) certified via
`isHurwitzStable_nosBlockJacobian_of_linftyOpNorm`. -/
theorem exists_hurwitzStable_linftyOpNorm_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let dVec : Fin 2 → ℝ := ![-2, -3]
    let g : ℝ := 1 / 4; let a : ℝ := 1; let b : ℝ := 1; let μ : ℝ := 1
    0 < g ∧ (∀ i : Fin 2, W i i = 0) ∧ Matrix.linftyOpNorm W = 1 ∧
      (nosBlockJacobian dVec (g • W) a b μ).IsHurwitzStable := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  set dVec : Fin 2 → ℝ := ![-2, -3]
  have hdiag : ∀ i : Fin 2, W i i = 0 := fun i ↦ by fin_cases i <;> simp [W]
  have hnorm : Matrix.linftyOpNorm W = 1 := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [W, Fin.sum_univ_two]
    · have h0 : (1 : ℝ) ≤ ∑ j : Fin 2, |W 0 j| := by simp [W, Fin.sum_univ_two]
      exact h0.trans (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |W i j|) (Finset.mem_univ 0))
  have hsup : Finset.univ.sup' Finset.univ_nonempty dVec = -2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [dVec]
    · exact (by norm_num [dVec] : (-2 : ℝ) ≤ dVec 0).trans
        (Finset.le_sup' dVec (Finset.mem_univ 0))
  have htop : Finset.univ.sup' Finset.univ_nonempty dVec + 1 +
      |(1 / 4 : ℝ)| * Matrix.linftyOpNorm W < 0 := by
    rw [hsup, hnorm]; norm_num
  exact ⟨by norm_num, hdiag, hnorm,
    isHurwitzStable_nosBlockJacobian_of_linftyOpNorm hdiag htop (by norm_num)⟩

/-! ### Delay-aware Perron-mode stability (DDE extension) -/

/-- Trajectory predicate for the linearised $2 \times 2$ delayed Perron-mode system
$\dot{\delta v}(t) = \bar d\,\delta v(t) - \delta u(t) + k\,\delta v(t - \tau)$,
$\dot{\delta u}(t) = ab\,\delta v(t) - (a + \mu)\,\delta u(t)$. -/
def IsPerronDelayModeSolution (dBar k τ a b μ : ℝ) (δv δu : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt δv ((dBar : ℂ) * δv t - δu t + (k : ℂ) * δv (t - τ)) t ∧
    HasDerivAt δu (((a * b : ℝ) : ℂ) * δv t - ((a + μ : ℝ) : ℂ) * δu t) t

theorem isPerronDelayModeSolution_def (dBar k τ a b μ : ℝ) (δv δu : ℝ → ℂ) :
    IsPerronDelayModeSolution dBar k τ a b μ δv δu = ∀ t : ℝ,
      HasDerivAt δv ((dBar : ℂ) * δv t - δu t + (k : ℂ) * δv (t - τ)) t ∧
        HasDerivAt δu (((a * b : ℝ) : ℂ) * δv t - ((a + μ : ℝ) : ℂ) * δu t) t := by rfl

@[simp]
theorem isPerronDelayModeSolution_iff {dBar k τ a b μ : ℝ} {δv δu : ℝ → ℂ} :
    IsPerronDelayModeSolution dBar k τ a b μ δv δu ↔ ∀ t : ℝ,
      HasDerivAt δv ((dBar : ℂ) * δv t - δu t + (k : ℂ) * δv (t - τ)) t ∧
        HasDerivAt δu (((a * b : ℝ) : ℂ) * δv t - ((a + μ : ℝ) : ℂ) * δu t) t := by rfl

/-- Characteristic quasipolynomial $(s - \bar d - k e^{-s\tau})(s + (a + \mu)) + ab$. -/
noncomputable def ddeCharVal (dBar k τ a b μ : ℝ) (s : ℂ) : ℂ :=
  (s - (dBar : ℂ) - (k : ℂ) * Complex.exp (-s * (τ : ℂ))) * (s + ((a + μ : ℝ) : ℂ)) +
    ((a * b : ℝ) : ℂ)

theorem ddeCharVal_eq (dBar k τ a b μ : ℝ) (s : ℂ) :
    ddeCharVal dBar k τ a b μ s = (s - (dBar : ℂ) - (k : ℂ) * Complex.exp (-s * (τ : ℂ))) *
      (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) := by rfl

theorem ddeCharVal_def (dBar k τ a b μ : ℝ) :
    ddeCharVal dBar k τ a b μ = fun s ↦ (s - (dBar : ℂ) - (k : ℂ) * Complex.exp (-s * (τ : ℂ))) *
      (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) := by rfl

/-- Imaginary-axis boundary numerator $N(\Omega) = (\mathrm{i}\Omega + (a + \mu))(\mathrm{i}\Omega
- \bar d) + ab$. -/
def ddeBoundaryNum (dBar a b μ Ω : ℝ) : ℂ :=
  (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) * (Complex.I * (Ω : ℂ) - (dBar : ℂ)) +
    ((a * b : ℝ) : ℂ)

theorem ddeBoundaryNum_eq (dBar a b μ Ω : ℝ) :
    ddeBoundaryNum dBar a b μ Ω = (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) *
      (Complex.I * (Ω : ℂ) - (dBar : ℂ)) + ((a * b : ℝ) : ℂ) := by rfl

theorem ddeBoundaryNum_def (dBar a b μ : ℝ) :
    ddeBoundaryNum dBar a b μ = fun Ω : ℝ ↦ (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) *
      (Complex.I * (Ω : ℂ) - (dBar : ℂ)) + ((a * b : ℝ) : ℂ) := by rfl

/-- Critical coupling gain $k(\Omega) = \frac{|N(\Omega)|}{\sqrt{\Omega^2 + (a + \mu)^2}}$. -/
noncomputable def ddeCritGain (dBar a b μ Ω : ℝ) : ℝ :=
  ‖ddeBoundaryNum dBar a b μ Ω‖ / Real.sqrt (Ω ^ 2 + (a + μ) ^ 2)

theorem ddeCritGain_eq (dBar a b μ Ω : ℝ) :
    ddeCritGain dBar a b μ Ω =
      ‖ddeBoundaryNum dBar a b μ Ω‖ / Real.sqrt (Ω ^ 2 + (a + μ) ^ 2) := by rfl

theorem ddeCritGain_def (dBar a b μ : ℝ) :
    ddeCritGain dBar a b μ =
      fun Ω ↦ ‖ddeBoundaryNum dBar a b μ Ω‖ / Real.sqrt (Ω ^ 2 + (a + μ) ^ 2) := by rfl

private theorem hasDerivAt_cexp_mul_ofReal (s c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (s * (x : ℂ)) * c)
      (Complex.exp (s * (t : ℂ)) * s * c) t :=
  (by simpa using ((hasDerivAt_id t).ofReal_comp.const_mul s) :
    HasDerivAt (fun x : ℝ ↦ s * (x : ℂ)) s t).cexp.mul_const c

/-- Nonzero exponential eigenmodes $(\delta v(t), \delta u(t)) = (e^{st} c_0, e^{st} c_1)$ solve
the delayed Perron-mode DDE if and only if `ddeCharVal dBar k τ a b μ s = 0`. -/
theorem exists_exp_perronDelayModeSolution_iff_ddeCharVal_eq_zero (dBar k τ a b μ : ℝ) (s : ℂ) :
    (∃ c : Fin 2 → ℂ, c ≠ 0 ∧ IsPerronDelayModeSolution dBar k τ a b μ
      (fun t ↦ Complex.exp (s * (t : ℂ)) * c 0) (fun t ↦ Complex.exp (s * (t : ℂ)) * c 1)) ↔
      ddeCharVal dBar k τ a b μ s = 0 := by
  set A₁ : ℂ := s - (dBar : ℂ) - (k : ℂ) * Complex.exp (-s * (τ : ℂ))
  set A₂ : ℂ := s + ((a + μ : ℝ) : ℂ)
  set B : ℂ := ((a * b : ℝ) : ℂ)
  have hshift : ∀ t : ℝ, Complex.exp (s * ((t - τ : ℝ) : ℂ)) =
      Complex.exp (s * (t : ℂ)) * Complex.exp (-s * (τ : ℂ)) := fun t ↦ by
    rw [← Complex.exp_add]; push_cast; ring_nf
  constructor
  · rintro ⟨c, hc_ne, hsol⟩
    obtain ⟨hv0, hu0⟩ := (isPerronDelayModeSolution_iff.mp hsol) 0
    have hv_eq := (hasDerivAt_cexp_mul_ofReal s (c 0) 0).unique hv0
    have hu_eq := (hasDerivAt_cexp_mul_ofReal s (c 1) 0).unique hu0
    rw [hshift 0] at hv_eq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hv_eq hu_eq
    have hc1 : c 1 = -A₁ * c 0 := by dsimp [A₁]; linear_combination hv_eq
    have hc0_ne : c 0 ≠ 0 := fun hc0 ↦ hc_ne <| funext fun i ↦ by
      fin_cases i
      · exact hc0
      · simp [hc1, hc0]
    have hprod : (A₁ * A₂ + B) * c 0 = 0 := by
      have h2 : A₂ * c 1 - B * c 0 = 0 := by dsimp [A₂, B]; linear_combination hu_eq
      rw [hc1] at h2; linear_combination -h2
    rw [ddeCharVal_eq]; exact (mul_eq_zero.mp hprod).resolve_right hc0_ne
  · intro hchar
    rw [ddeCharVal_eq] at hchar
    refine ⟨![1, -A₁], fun h0 ↦ by have h1 := congr_fun h0 0; norm_num at h1,
      isPerronDelayModeSolution_iff.mpr fun t ↦ ⟨?_, ?_⟩⟩
    · refine (hasDerivAt_cexp_mul_ofReal s 1 t).congr_deriv ?_
      rw [hshift t]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp [A₁]; ring
    · refine (hasDerivAt_cexp_mul_ofReal s (-A₁) t).congr_deriv ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [A₁, A₂, B] at hchar ⊢; linear_combination -Complex.exp (s * (t : ℂ)) * hchar

private theorem I_mul_ofReal_add_ne_zero {a μ : ℝ} (haμ : 0 < a + μ) (Ω : ℝ) :
    Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith

private theorem norm_I_mul_ofReal_add {a μ : ℝ} (Ω : ℝ) :
    ‖Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)‖ = Real.sqrt (Ω ^ 2 + (a + μ) ^ 2) := by
  rw [Complex.norm_def]; congr 1; simp [Complex.normSq_apply]; ring

/-- **Frequency-domain phase/gain boundary equation**: for $a + \mu > 0$, $s = \mathrm{i}\Omega$
solves `ddeCharVal = 0` iff $k e^{-\mathrm{i}\Omega\tau} = \frac{N(\Omega)}{\mathrm{i}\Omega + a
+ \mu}$. -/
theorem ddeCharVal_mul_I_eq_zero_iff {dBar k τ a b μ Ω : ℝ} (haμ : 0 < a + μ) :
    ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0 ↔
      (k : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ)) =
        ddeBoundaryNum dBar a b μ Ω / (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) := by
  have hD : Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ) ≠ 0 := I_mul_ofReal_add_ne_zero haμ Ω
  have hexp_arg : -(Complex.I * (Ω : ℂ)) * (τ : ℂ) = -Complex.I * (Ω : ℂ) * (τ : ℂ) := by ring
  rw [ddeCharVal_eq, ddeBoundaryNum_eq, hexp_arg, eq_div_iff hD]
  constructor <;> intro h <;> linear_combination -h

/-- **Critical coupling magnitude**: if $a + \mu > 0$ and $s = \mathrm{i}\Omega$ solves
`ddeCharVal = 0`, then $|k| = k(\Omega)$. -/
theorem abs_eq_ddeCritGain_of_ddeCharVal_eq_zero {dBar k τ a b μ Ω : ℝ}
    (haμ : 0 < a + μ) (hchar : ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0) :
    |k| = ddeCritGain dBar a b μ Ω := by
  have hnorm := congrArg Norm.norm ((ddeCharVal_mul_I_eq_zero_iff haμ).mp hchar)
  have hexp_norm : ‖Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ))‖ = 1 := by
    have harg : -Complex.I * (Ω : ℂ) * (τ : ℂ) = ((-Ω * τ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm, mul_one, norm_div,
    norm_I_mul_ofReal_add, ← ddeCritGain_eq] at hnorm
  exact hnorm

/-- Nonnegative coupling specialization $k = k(\Omega)$ of the critical gain identity. -/
theorem eq_ddeCritGain_of_ddeCharVal_eq_zero {dBar k τ a b μ Ω : ℝ}
    (haμ : 0 < a + μ) (hk : 0 ≤ k)
    (hchar : ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0) :
    k = ddeCritGain dBar a b μ Ω := by
  rw [← abs_of_nonneg hk]; exact abs_eq_ddeCritGain_of_ddeCharVal_eq_zero haμ hchar

/-- **Exact frequency-domain phase-delay characterization**: for $a + \mu > 0$, $k \ge 0$,
$\Omega \ne 0$, and $N(\Omega) \ne 0$, $s = \mathrm{i}\Omega$ solves `ddeCharVal = 0` iff
$k = k(\Omega)$ and $\tau = \frac{1}{\Omega}(\arg(\mathrm{i}\Omega + a + \mu) - \arg N(\Omega) +
2\pi m)$ for some $m \in \mathbb{Z}$. -/
theorem ddeCharVal_mul_I_eq_zero_iff_tau_phase {dBar k τ a b μ Ω : ℝ}
    (haμ : 0 < a + μ) (hk : 0 ≤ k) (hΩ : Ω ≠ 0) (hN : ddeBoundaryNum dBar a b μ Ω ≠ 0) :
    ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0 ↔ k = ddeCritGain dBar a b μ Ω ∧
      ∃ m : ℤ, τ = (1 / Ω) * (Complex.arg (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) -
        Complex.arg (ddeBoundaryNum dBar a b μ Ω) + 2 * Real.pi * (m : ℝ)) := by
  set N : ℂ := ddeBoundaryNum dBar a b μ Ω
  set D : ℂ := Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)
  have hD_norm_eq : ‖D‖ = Real.sqrt (Ω ^ 2 + (a + μ) ^ 2) := norm_I_mul_ofReal_add Ω
  have hcrit_pos : 0 < ddeCritGain dBar a b μ Ω := by
    rw [ddeCritGain_eq]; exact div_pos (norm_pos_iff.mpr hN) (Real.sqrt_pos.mpr (by positivity))
  have hpolar : N / D = (ddeCritGain dBar a b μ Ω : ℂ) *
      Complex.exp (((Complex.arg N - Complex.arg D : ℝ) : ℂ) * Complex.I) := by
    have h1 : N / D = ((‖N‖ : ℂ) / (‖D‖ : ℂ)) * (Complex.exp ((Complex.arg N : ℂ) * Complex.I) /
        Complex.exp ((Complex.arg D : ℂ) * Complex.I)) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I N, ← Complex.norm_mul_exp_arg_mul_I D]
      exact mul_div_mul_comm _ _ _ _
    rw [h1, ← Complex.exp_sub, ddeCritGain_eq, hD_norm_eq]; push_cast; congr 2; ring
  have hexp_lhs : -Complex.I * (Ω : ℂ) * (τ : ℂ) = ((-Ω * τ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  constructor
  · intro hchar
    have hk_eq := eq_ddeCritGain_of_ddeCharVal_eq_zero haμ hk hchar
    refine ⟨hk_eq, ?_⟩
    have hphase : (k : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ)) = N / D :=
      (ddeCharVal_mul_I_eq_zero_iff haμ).mp hchar
    rw [hpolar, ← hk_eq, hexp_lhs] at hphase
    have hk_cne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hk_eq ▸ hcrit_pos.ne')
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hk_cne hphase)
    have him := congrArg Complex.im hn; simp at him
    refine ⟨-n, ?_⟩; push_cast; field_simp [hΩ]; linarith
  · rintro ⟨hk_eq, m, hτ⟩
    rw [ddeCharVal_mul_I_eq_zero_iff haμ]
    change (k : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ) * (τ : ℂ)) = N / D
    rw [hpolar, ← hk_eq, hexp_lhs]; congr 1; rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    have hmul := congrArg (Ω * ·) hτ; field_simp [hΩ] at hmul
    have hreal : -Ω * τ = Complex.arg N - Complex.arg D + (-m : ℤ) * (2 * Real.pi) := by
      push_cast; linarith
    have hc := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
    push_cast at hc ⊢; linear_combination hc

/-- Positive-coupling phase-delay characterization ($k > 0$, automatic nonvanishing numerator). -/
theorem ddeCharVal_mul_I_eq_zero_iff_tau_phase_of_pos {dBar k τ a b μ Ω : ℝ}
    (haμ : 0 < a + μ) (hk : 0 < k) (hΩ : Ω ≠ 0) :
    ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0 ↔ k = ddeCritGain dBar a b μ Ω ∧
      ∃ m : ℤ, τ = (1 / Ω) * (Complex.arg (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) -
        Complex.arg (ddeBoundaryNum dBar a b μ Ω) + 2 * Real.pi * (m : ℝ)) := by
  by_cases hN : ddeBoundaryNum dBar a b μ Ω = 0
  · have hcrit0 : ddeCritGain dBar a b μ Ω = 0 := by simp [ddeCritGain_eq, hN]
    exact ⟨fun h ↦ by linarith [eq_ddeCritGain_of_ddeCharVal_eq_zero haμ hk.le h],
      fun ⟨hk_eq, _⟩ ↦ by linarith⟩
  · exact ddeCharVal_mul_I_eq_zero_iff_tau_phase haμ hk.le hΩ hN

/-- Zero-frequency critical coupling $k(0) = |ab / (a + \mu) - \bar d|$ for $a + \mu > 0$. -/
theorem ddeCritGain_zero {dBar a b μ : ℝ} (haμ : 0 < a + μ) :
    ddeCritGain dBar a b μ 0 = |a * b / (a + μ) - dBar| := by
  rw [ddeCritGain_eq, ddeBoundaryNum_eq]
  have hnum : (Complex.I * ((0 : ℝ) : ℂ) + ((a + μ : ℝ) : ℂ)) *
      (Complex.I * ((0 : ℝ) : ℂ) - (dBar : ℂ)) + ((a * b : ℝ) : ℂ) =
      ((a * b - (a + μ) * dBar : ℝ) : ℂ) := by push_cast; ring
  have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 + (a + μ) ^ 2) = a + μ := by
    rw [sq (0 : ℝ), mul_zero, zero_add, Real.sqrt_sq haμ.le]
  rw [hnum, Complex.norm_real, Real.norm_eq_abs, hsqrt, div_sub' haμ.ne', abs_div, abs_of_pos haμ]

/-- Continuity of $\Omega \mapsto k(\Omega)$ on $\mathbb{R}$ when $a + \mu > 0$. -/
theorem continuous_ddeCritGain (dBar a b μ : ℝ) (haμ : 0 < a + μ) :
    Continuous (ddeCritGain dBar a b μ) := by
  rw [ddeCritGain_def]
  have hnum : Continuous fun Ω : ℝ ↦ ‖ddeBoundaryNum dBar a b μ Ω‖ := by
    refine Continuous.norm ?_; rw [ddeBoundaryNum_def]; fun_prop
  exact hnum.div (Real.continuous_sqrt.comp (by fun_prop)) fun Ω ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Small-frequency limit $\lim_{\Omega \to 0} k(\Omega) = |ab / (a + \mu) - \bar d|$. -/
theorem tendsto_ddeCritGain_zero {dBar a b μ : ℝ} (haμ : 0 < a + μ) :
    Tendsto (ddeCritGain dBar a b μ) (𝓝 0) (𝓝 |a * b / (a + μ) - dBar|) :=
  ddeCritGain_zero haμ ▸ (continuous_ddeCritGain dBar a b μ haμ).continuousAt

/-- For $f'_{\mathrm{sat}}(v^*) < \Lambda$ and $a + \mu > 0$, $k(0) = \Lambda - f'(v^*)$. -/
theorem ddeCritGain_zero_nosDamping {α κ vStar β lam χ a b μ : ℝ}
    (haμ : 0 < a + μ) (hsub : fSatDeriv α κ vStar < netDrain β lam χ a b μ) :
    ddeCritGain (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ 0 =
      netDrain β lam χ a b μ - fSatDeriv α κ vStar := by
  rw [ddeCritGain_zero haμ]
  have hid : a * b / (a + μ) - nosDamping (fSatDeriv α κ vStar) β lam χ =
      netDrain β lam χ a b μ - fSatDeriv α κ vStar := by rw [nosDamping_eq, netDrain_eq]; ring
  rw [hid, abs_of_pos (sub_pos.mpr hsub)]

/-- Equivalence of $k < ab / (a + \mu) - \bar d$ with $k + f'_{\mathrm{sat}}(v^*) < \Lambda$. -/
theorem undelayed_det_branch_iff_netDrain (α κ vStar β lam χ a b μ k : ℝ) :
    k < a * b / (a + μ) - nosDamping (fSatDeriv α κ vStar) β lam χ ↔
      k + fSatDeriv α κ vStar < netDrain β lam χ a b μ := by
  rw [nosDamping_eq, netDrain_eq]; constructor <;> intro h <;> linarith

/-- When $a + \mu > 0$ and $f'(v^*) < \Lambda$, $k < k(0)$ recovers $k + f'(v^*) < \Lambda$. -/
theorem lt_ddeCritGain_zero_iff_add_fSatDeriv_lt_netDrain {α κ vStar β lam χ a b μ k : ℝ}
    (haμ : 0 < a + μ) (hsub : fSatDeriv α κ vStar < netDrain β lam χ a b μ) :
    k < ddeCritGain (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ 0 ↔
      k + fSatDeriv α κ vStar < netDrain β lam χ a b μ := by
  rw [ddeCritGain_zero_nosDamping haμ hsub]; constructor <;> intro h <;> linarith

/-- Undelayed, ungated, noise-free reduction of `nosGraphDelayedInput` to
$I_i(t) = \sum_j w_{ij} S_j(t)$ (Equation (1)). -/
theorem nosGraphDelayedInput_undelayed_eq_mulVec {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (q : ι → ι → ℝ → ℝ) (S : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    nosGraphDelayedInput W (fun _ ↦ 1) q S (fun _ _ ↦ 0) (fun _ _ ↦ 0) i t =
      (W *ᵥ fun j ↦ S j t) i := by
  simp only [nosGraphDelayedInput_eq, mul_one, sub_zero, add_zero, Matrix.mulVec, dotProduct]

/-- Steady-state reduction of `nosGraphDelayedInput` to $I_i^* = \sum_j w_{ij} S_j^*$
(Equation (88)). -/
theorem nosGraphDelayedInput_steadyState_eq_mulVec {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (q : ι → ι → ℝ → ℝ) (sStar : ι → ℝ) (τ : ι → ι → ℝ)
    (i : ι) (t : ℝ) :
    nosGraphDelayedInput W (fun _ ↦ 1) q (fun j _ ↦ sStar j) τ (fun _ _ ↦ 0) i t =
      (W *ᵥ sStar) i := by
  simp only [nosGraphDelayedInput_eq, mul_one, add_zero, Matrix.mulVec, dotProduct]

/-- Gated steady-state reduction of `nosGraphDelayedInput` to
$I_i^* = \sum_j w_{ij} g(q_{ij}^*) S_j^*$ using `effWeight` (Equation (45)). -/
theorem nosGraphDelayedInput_gated_steadyState_eq_mulVec {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (g : ℝ → ℝ) (qStar : ι → ι → ℝ) (sStar : ι → ℝ)
    (τ : ι → ι → ℝ) (i : ι) (t : ℝ) :
    nosGraphDelayedInput W g (fun i j _ ↦ qStar i j) (fun j _ ↦ sStar j) τ
        (fun _ _ ↦ 0) i t =
      (effWeight W (fun i j ↦ g (qStar i j)) *ᵥ sStar) i := by
  simp only [nosGraphDelayedInput_eq, add_zero, Matrix.mulVec, dotProduct, effWeight_apply]

/-- Unconditional Hopf-boundary witness for the delayed Perron-mode characteristic equation and
exponential trajectory `IsPerronDelayModeSolution`: with `dBar = -1, a = 1, b = 1, μ = 0, Ω = 1`,
`k = Real.sqrt 5 / Real.sqrt 2 > 0`, and `m = 1` in the phase formula, we have `0 < τ`,
`k = ddeCritGain dBar a b μ Ω`, `ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0`, and an
explicit nonzero oscillating trajectory satisfying `IsPerronDelayModeSolution`. -/
theorem exists_ddeCharVal_imag_witness :
    let dBar : ℝ := -1; let a : ℝ := 1; let b : ℝ := 1; let μ : ℝ := 0; let Ω : ℝ := 1
    let k : ℝ := Real.sqrt 5 / Real.sqrt 2
    let τ : ℝ := (1 / Ω) * (Complex.arg (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) -
      Complex.arg (ddeBoundaryNum dBar a b μ Ω) + 2 * Real.pi * ((1 : ℤ) : ℝ))
    0 < a + μ ∧ 0 < k ∧ 0 < Ω ∧ 0 < τ ∧ k = ddeCritGain dBar a b μ Ω ∧
      ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0 ∧
      ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ IsPerronDelayModeSolution dBar k τ a b μ
        (fun t ↦ Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) * c 0)
        (fun t ↦ Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) * c 1) := by
  dsimp only
  set dBar : ℝ := -1; set a : ℝ := 1; set b : ℝ := 1; set μ : ℝ := 0; set Ω : ℝ := 1
  set k : ℝ := Real.sqrt 5 / Real.sqrt 2
  set τ : ℝ := (1 / Ω) * (Complex.arg (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ)) -
    Complex.arg (ddeBoundaryNum dBar a b μ Ω) + 2 * Real.pi * ((1 : ℤ) : ℝ))
  have haμ : 0 < a + μ := by norm_num [a, μ]
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hΩ_pos : 0 < Ω := by norm_num [Ω]
  have hτ_pos : 0 < τ := by
    have h1 := Complex.neg_pi_lt_arg (Complex.I * (Ω : ℂ) + ((a + μ : ℝ) : ℂ))
    have h2 := Complex.arg_le_pi (ddeBoundaryNum dBar a b μ Ω)
    push_cast at h1
    dsimp [τ]; rw [show (1 / Ω : ℝ) = 1 by norm_num [Ω], one_mul]; push_cast; linarith
  have hN : ddeBoundaryNum dBar a b μ Ω = ⟨1, 2⟩ := by
    rw [ddeBoundaryNum_eq]
    apply Complex.ext <;> norm_num [dBar, a, b, μ, Ω, Complex.I_re, Complex.I_im]
  have hk_eq : k = ddeCritGain dBar a b μ Ω := by
    rw [ddeCritGain_eq, hN, Complex.norm_def, Complex.normSq_apply]
    dsimp [k]; norm_num [a, μ, Ω]
  have hchar : ddeCharVal dBar k τ a b μ (Complex.I * (Ω : ℂ)) = 0 :=
    (ddeCharVal_mul_I_eq_zero_iff_tau_phase_of_pos haμ hk_pos hΩ_pos.ne').mpr
      ⟨hk_eq, 1, rfl⟩
  have hsol :=
    (exists_exp_perronDelayModeSolution_iff_ddeCharVal_eq_zero dBar k τ a b μ
      (Complex.I * (Ω : ℂ))).mpr hchar
  exact ⟨haμ, hk_pos, hΩ_pos, hτ_pos, hk_eq, hchar, hsol⟩

end Papers.arxiv_2509_23516
end
