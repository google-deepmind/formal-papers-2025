module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v2), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2510_12926.DeterminantAndRegularization
public import Papers.arxiv_2510_12926.ReplicaAndSaddlePoint

/-!
# Appendix A Calculations: Disorder Average, Gauge Invariance, and Annealed Limits

This module formalizes the detailed derivations in Appendix A of Jaron Kent-Dobias,
*"Structure of solutions to continuous constraint satisfaction problems through the statistics of
wedged and inscribed spheres"* (`arXiv:2510.12926v2`, Eqs. 42–60), under standard Lean axioms:

* **Appendix A.1 (The number of wedged points, Eqs. 42–52)**:
  - Replica overlap matrices `Q_{ab}, D_{ab}, R_{ab}` and the Gaussian disorder-average quadratic
    form `gaussianDisorderAvg_exponent` (Eqs. 42–43).
  - Berezin exterior-algebra prefactor `berezinIntegral n (berezinExpQuad (G + 1)) = det(G + 1)`
    and Gaussian `t`-integral prefactor `1 / √(d + 1)` yielding `replicaTransferPrefactor`
    (Eqs. 46–47).
  - Finite-`n` effective action `replicaEffectiveAction` at `R = 0` (Eq. 48), matrix log-determinant
    directional derivatives (`hasDerivAt_replicaDGAction_left`, `hasDerivAt_replicaDGAction_right`,
    Eqs. 49–50) proving `D = G = d_d • 1`, and the `ω → ∞` scaling limit of
    `ω^{-n} T_RS(n, α, κ, q₀, ρ, ω)` (Eqs. 51–52).
* **Appendix A.2 (The number of inscribed spheres, Eqs. 53–55)**:
  - Completing the square for the `e^{-s₀ t}` factor (`inscribedGaussianShift_quad`, Eq. 53),
    the inscribed-sphere effective action `inscribedEffectiveAction` (Eq. 54), exact gauge
    invariance under `(ρ, s₀) ↦ (ρ exp(s₀²/2), 0)` (`inscribedEffectiveAction_gauge_invariance`),
    and the derivative proportionality `∂_{s₀} S = s₀ ρ ∂_ρ S`
    (`deriv_inscribedEffectiveAction_s0_eq`, Eq. 55).
* **Appendix A.3 (Annealed solution, Eqs. 56–60)**:
  - Stirling asymptotic convergence of the direct finite-`N` annealed log count
    `finiteNAnnealedLogCount N (M N) κ` to `annealedEntropy α κ` as `M N / N → α > 1` (Eq. 58),
    and extremization of the finite-`ω` RS action `finiteOmegaRsAction` at
    `finiteOmegaOptimalD` with its `ω → ∞` convergence to `annealedEntropy α κ` (Eqs. 59–60).

## Source correspondence

* `inscribed_spheres.tex`, Appendix A.1–A.3, Eqs. (42)–(60).
-/

public section

namespace Papers.arxiv_2510_12926

open scoped Matrix

/-! ### 1. Appendix A.1 Gaussian disorder average & transfer prefactor (Eqs. 42–47) -/

/-- Normalized replica overlap matrix `(1 / N) ⟪u_a, v_b⟫` defining `Q_{ab}`, `D_{ab}`, `R_{ab}`
in Appendix A.1 (Eq. 43). -/
noncomputable def replicaOverlapMatrix {n N : ℕ}
    (u v : Fin n → EuclideanSpace ℝ (Fin N)) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ (1 / (N : ℝ)) * @inner ℝ _ _ (u a) (v b)

@[simp]
theorem replicaOverlapMatrix_apply {n N : ℕ}
    (u v : Fin n → EuclideanSpace ℝ (Fin N)) (a b : Fin n) :
    replicaOverlapMatrix u v a b = (1 / (N : ℝ)) * @inner ℝ _ _ (u a) (v b) := by
  unfold replicaOverlapMatrix; rfl

/-- Transpose of a cross-overlap matrix swaps the two replica families:
`(replicaOverlapMatrix u v).transpose = replicaOverlapMatrix v u`. -/
theorem replicaOverlapMatrix_transpose {n N : ℕ}
    (u v : Fin n → EuclideanSpace ℝ (Fin N)) :
    (replicaOverlapMatrix u v).transpose = replicaOverlapMatrix v u := by
  ext a b
  simp only [Matrix.transpose_apply, replicaOverlapMatrix_apply, real_inner_comm]

/-- Self-overlap matrices `Q_{ab}` and `D_{ab}` are symmetric. -/
theorem replicaOverlapMatrix_isSymm {n N : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin N)) :
    (replicaOverlapMatrix u u).IsSymm :=
  replicaOverlapMatrix_transpose u u

/-- Quadratic form identity for the Gaussian disorder average in Appendix A.1 (Eq. 42):
`‖∑_a (ŷ_a u_a + t̂_a v_a)‖²` equals
`N ∑_{a,b} (ŷ_a Q_{ab} ŷ_b + t̂_a D_{ab} t̂_b + 2 ŷ_a R_{ab} t̂_b)`. -/
theorem gaussianDisorderAvg_exponent {n N : ℕ}
    (u v : Fin n → EuclideanSpace ℝ (Fin N)) (yHat tHat : Fin n → ℝ) :
    ‖∑ a : Fin n, (yHat a • u a + tHat a • v a)‖ ^ 2 =
      (N : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        (yHat a * replicaOverlapMatrix u u a b * yHat b +
          tHat a * replicaOverlapMatrix v v a b * tHat b +
          2 * yHat a * replicaOverlapMatrix u v a b * tHat b) := by
  by_cases hN : N = 0
  · subst hN
    have hzero : (∑ a : Fin n, (yHat a • u a + tHat a • v a)) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial]
    have hcross :
        (∑ a : Fin n, ∑ b : Fin n, tHat a * (yHat b * @inner ℝ _ _ (v a) (u b))) =
          ∑ a : Fin n, ∑ b : Fin n, yHat a * (tHat b * @inner ℝ _ _ (u a) (v b)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_comm]
      ring
    have hexpand :
        (∑ a : Fin n, ∑ b : Fin n,
          (yHat a * (yHat b * @inner ℝ _ _ (u a) (u b)) +
            yHat a * (tHat b * @inner ℝ _ _ (u a) (v b)) +
            (tHat a * (yHat b * @inner ℝ _ _ (v a) (u b)) +
              tHat a * (tHat b * @inner ℝ _ _ (v a) (v b))))) =
          ∑ a : Fin n, ∑ b : Fin n,
            (yHat a * yHat b * @inner ℝ _ _ (u a) (u b) +
              tHat a * tHat b * @inner ℝ _ _ (v a) (v b) +
              2 * yHat a * tHat b * @inner ℝ _ _ (u a) (v b)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hcross]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [replicaOverlapMatrix_apply]
    field_simp [hN_ne]

/-- Grassmann `(ψ̄, ψ, ψ̄̂, ψ̂)` Gaussian integration factor in Appendix A.1 (Eq. 46 → Eq. 47):
integrating out `ψ̄, ψ` shifts `G ↦ G + 1` in the Berezin quadratic form, yielding `det(G + 1)`. -/
theorem berezinTransferPrefactor_eq_det_add_one {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    berezinIntegral n (berezinExpQuad (G + 1)) = (G + 1).det :=
  berezinIntegral_berezinExpQuad (G + 1)

/-- One-dimensional Gaussian `(t, t̂)` integration factor in Appendix A.1 (Eq. 46 → Eq. 47):
for `0 < d + 1`, `∫ t, γ_1(t) exp(-(d / 2) t²) = 1 / √(d + 1)`. -/
theorem gaussianTransferPrefactor_oneDim {d : ℝ} (hd : 0 < d + 1) :
    (∫ t : ℝ, gaussianDensity 1 t * Real.exp (-(d / 2 : ℝ) * t ^ 2)) =
      1 / Real.sqrt (d + 1) := by
  set s := (Real.sqrt (d + 1))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsqrt_sq : Real.sqrt (d + 1) ^ 2 = d + 1 := Real.sq_sqrt (le_of_lt hd)
  have hs_sq : s ^ 2 = (d + 1)⁻¹ := by
    dsimp only [s]
    rw [inv_pow, hsqrt_sq]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ ↦ gaussianDensity 1 t * Real.exp (-(d / 2 : ℝ) * t ^ 2)) s
  rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul] at hcomp
  have hlhs : (∫ z : ℝ, gaussianDensity 1 (s * z) * Real.exp (-(d / 2 : ℝ) * (s * z) ^ 2)) =
      ∫ z : ℝ, gaussianDensity 1 z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [gaussianDensity_def, gaussianDensity_def, mul_one, mul_assoc, ← Real.exp_add]
    congr 2
    have hsz : (s * z) ^ 2 = (d + 1)⁻¹ * z ^ 2 := by
      calc
        (s * z) ^ 2 = s ^ 2 * z ^ 2 := by ring
        _ = (d + 1)⁻¹ * z ^ 2 := by rw [hs_sq]
    rw [hsz]
    have hd_ne : d + 1 ≠ 0 := ne_of_gt hd
    field_simp [hd_ne]
    ring
  have hg1 : (∫ z : ℝ, gaussianDensity 1 z) = 1 := by
    have heq : (fun z : ℝ ↦ gaussianDensity 1 z) =
        fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 z := by
      ext z
      exact gaussianDensity_eq_gaussianPDFReal zero_lt_one z
    rw [heq]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [hlhs, hg1] at hcomp
  calc
    (∫ t : ℝ, gaussianDensity 1 t * Real.exp (-(d / 2 : ℝ) * t ^ 2))
      = s * (s⁻¹ * ∫ t : ℝ, gaussianDensity 1 t * Real.exp (-(d / 2 : ℝ) * t ^ 2)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    _ = s * 1 := by rw [← hcomp]
    _ = 1 / Real.sqrt (d + 1) := by dsimp only [s]; ring

/-- Determinant transfer prefactor `det(G + 1) / √(det(D + 1))` from integrating out
`(t, t̂, ψ̄, ψ, ψ̄̂, ψ̂)` in Appendix A.1 (Eq. 47). -/
noncomputable def replicaTransferPrefactor {n : ℕ}
    (D G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (G + 1).det / Real.sqrt (D + 1).det

theorem replicaTransferPrefactor_def {n : ℕ} (D G : Matrix (Fin n) (Fin n) ℝ) :
    replicaTransferPrefactor D G = (G + 1).det / Real.sqrt (D + 1).det := by
  unfold replicaTransferPrefactor; rfl

/-- Evaluation of `replicaTransferPrefactor` on the diagonal saddle point `D = G = d_d • 1`:
for `0 < d_d + 1`, `det(d_d • 1 + 1) / √(det(d_d • 1 + 1)) = (d_d + 1)^{n/2}` (Eq. 51). -/
theorem replicaTransferPrefactor_smul_one (n : ℕ) {d : ℝ} (hd : 0 < d + 1) :
    replicaTransferPrefactor
      (d • (1 : Matrix (Fin n) (Fin n) ℝ)) (d • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (d + 1) ^ ((n : ℝ) / 2) := by
  rw [replicaTransferPrefactor_def]
  have hmat : d • (1 : Matrix (Fin n) (Fin n) ℝ) + 1 =
      (d + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_smul, one_smul]
  have hdet : ((d + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (d + 1) ^ n := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  rw [hmat, hdet]
  have hpow_pos : 0 < (d + 1) ^ n := pow_pos hd n
  have hsqrt_ne : Real.sqrt ((d + 1) ^ n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpow_pos)
  have hsqrt_sq : Real.sqrt ((d + 1) ^ n) ^ 2 = (d + 1) ^ n := Real.sq_sqrt (le_of_lt hpow_pos)
  have hdiv : (d + 1) ^ n / Real.sqrt ((d + 1) ^ n) = Real.sqrt ((d + 1) ^ n) := by
    calc
      (d + 1) ^ n / Real.sqrt ((d + 1) ^ n)
        = Real.sqrt ((d + 1) ^ n) ^ 2 / Real.sqrt ((d + 1) ^ n) := by rw [hsqrt_sq]
      _ = Real.sqrt ((d + 1) ^ n) := by field_simp [hsqrt_ne]
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_natCast (d + 1) n, ← Real.rpow_mul (le_of_lt hd)]
  congr 1
  ring

/-! ### 2. Appendix A.1 Matrix log-det stationarity & large-`ω` limit (Eqs. 48–52) -/

/-- Finite-`n` replica effective action `S(Q, R, D, G)` in Appendix A.1 (Eq. 48):
`(1 / 2) log(2π) + (1 / 2) log det [[Q, R], [Rᵀ, D]] - log det G + α log T`. -/
noncomputable def replicaEffectiveAction {n : ℕ} (α : ℝ)
    (Q R D G : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
    (1 / 2 : ℝ) * Real.log (Matrix.fromBlocks Q R Rᵀ D).det -
    Real.log G.det + α * Real.log T

theorem replicaEffectiveAction_def {n : ℕ} (α : ℝ)
    (Q R D G : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    replicaEffectiveAction α Q R D G T =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log (Matrix.fromBlocks Q R Rᵀ D).det -
        Real.log G.det + α * Real.log T := by
  unfold replicaEffectiveAction; rfl

/-- At the extremal off-diagonal solution `R = 0`, the block determinant splits as
`det Q · det D`, separating the `(D, G)` dependence in `replicaEffectiveAction` (Eq. 48). -/
theorem replicaEffectiveAction_zero_offDiag {n : ℕ} (α : ℝ)
    {Q D G : Matrix (Fin n) (Fin n) ℝ} (hQ : 0 < Q.det) (hD : 0 < D.det) (T : ℝ) :
    replicaEffectiveAction α Q 0 D G T =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log Q.det +
        (1 / 2 : ℝ) * Real.log D.det -
        Real.log G.det + α * Real.log T := by
  rw [replicaEffectiveAction_def, Matrix.transpose_zero, Matrix.det_fromBlocks_zero₁₂,
    Real.log_mul hQ.ne' hD.ne']
  ring

/-- The `(D, G)`-dependent part of the finite-`n` action `S(Q, 0, D, G)` in Eqs. (48)–(50),
where `A₀ = ω^n I_θ(Q)` and `C₀ = ω^{n(1 - α)} I_δ(Q)` are independent of `(D, G)`. -/
noncomputable def replicaDGAction {n : ℕ} (α A₀ C₀ : ℝ)
    (D G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log D.det - Real.log G.det +
    α * Real.log (A₀ + C₀ * replicaTransferPrefactor D G)

theorem replicaDGAction_def {n : ℕ} (α A₀ C₀ : ℝ) (D G : Matrix (Fin n) (Fin n) ℝ) :
    replicaDGAction α A₀ C₀ D G =
      (1 / 2 : ℝ) * Real.log D.det - Real.log G.det +
        α * Real.log (A₀ + C₀ * replicaTransferPrefactor D G) := by
  unfold replicaDGAction; rfl

/-- Directional derivative of `replicaDGAction` with respect to `D` along `H` (Eq. 49):
`∂_t|_{t=0} S(D + t H, G) = (1 / 2) tr((D⁻¹ - c (D + 1)⁻¹) H)` where
`c = α C₀ replicaTransferPrefactor D G / (A₀ + C₀ replicaTransferPrefactor D G)`. -/
theorem hasDerivAt_replicaDGAction_left {n : ℕ} (α A₀ C₀ : ℝ)
    {D G : Matrix (Fin n) (Fin n) ℝ}
    (hD : 0 < D.det) (hD1 : 0 < (D + 1).det)
    (hT : 0 < A₀ + C₀ * replicaTransferPrefactor D G)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    let c := α * C₀ * replicaTransferPrefactor D G / (A₀ + C₀ * replicaTransferPrefactor D G)
    HasDerivAt (fun t : ℝ ↦ replicaDGAction α A₀ C₀ (D + t • H) G)
      ((1 / 2 : ℝ) * (((D⁻¹ - c • (D + 1)⁻¹) * H).trace)) 0 := by
  intro c
  have hD1_ne : (D + 1).det ≠ 0 := ne_of_gt hD1
  have hlogD : HasDerivAt (fun t : ℝ ↦ Real.log (D + t • H).det) ((D⁻¹ * H).trace) 0 := by
    simpa using Matrix.hasDerivAt_log_det_add_smul_of_det_ne_zero (A := D) (B := H) (t := 0)
      (by simpa using hD.ne')
  have hlogD1 : HasDerivAt (fun t : ℝ ↦ Real.log (D + 1 + t • H).det)
      (((D + 1)⁻¹ * H).trace) 0 := by
    simpa using Matrix.hasDerivAt_log_det_add_smul_of_det_ne_zero (A := D + 1) (B := H) (t := 0)
      (by simpa using hD1_ne)
  have hexpD1 : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log (D + 1 + t • H).det))
      (Real.exp (Real.log (D + 1).det) * ((D + 1)⁻¹ * H).trace) 0 := by
    simpa using hlogD1.exp
  have hcont_det : Continuous (fun t : ℝ ↦ (D + 1 + t • H).det) := by
    fun_prop
  have hev_pos : ∀ᶠ t : ℝ in nhds 0, 0 < (D + 1 + t • H).det :=
    (hcont_det.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simpa using hD1)
  have hdetD1 : HasDerivAt (fun t : ℝ ↦ (D + 1 + t • H).det)
      ((D + 1).det * ((D + 1)⁻¹ * H).trace) 0 := by
    have hcongr := hexpD1.congr_of_eventuallyEq
      (hev_pos.mono fun t ht ↦ (Real.exp_log (x := (D + 1 + t • H).det) ht).symm)
    rw [Real.exp_log (x := (D + 1).det) hD1] at hcongr
    exact hcongr
  set s := Real.sqrt (D + 1).det
  have hs : 0 < s := Real.sqrt_pos.mpr hD1
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hs_sq : s ^ 2 = (D + 1).det := Real.sq_sqrt (le_of_lt hD1)
  have hsqrtD1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (D + 1 + t • H).det)
      ((1 / (2 * s)) * ((D + 1).det * ((D + 1)⁻¹ * H).trace)) 0 := by
    have hc := (Real.hasDerivAt_sqrt (by simpa using hD1_ne)).comp (0 : ℝ) hdetD1
    convert hc using 1
    · rfl
    · simp only [zero_smul, add_zero, s]
  have hpref : HasDerivAt (fun t : ℝ ↦ replicaTransferPrefactor (D + t • H) G)
      (-(1 / 2 : ℝ) * replicaTransferPrefactor D G * ((D + 1)⁻¹ * H).trace) 0 := by
    have hinv := hsqrtD1.inv (by simpa using hs_ne)
    have hmul := hinv.const_mul (G + 1).det
    convert hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) using 1
    · dsimp only [s]
      simp only [zero_smul, add_zero]
      rw [replicaTransferPrefactor_def, hs_sq]
      have hD1_ne' : (D + 1).det ≠ 0 := hD1_ne
      field_simp [hs_ne, hD1_ne']
    · rw [replicaTransferPrefactor_def, div_eq_mul_inv]
      have hmat : D + t • H + 1 = D + 1 + t • H := by abel
      rw [hmat]
      rfl
  have harg : HasDerivAt (fun t : ℝ ↦ A₀ + C₀ * replicaTransferPrefactor (D + t • H) G)
      (C₀ * (-(1 / 2 : ℝ) * replicaTransferPrefactor D G * ((D + 1)⁻¹ * H).trace)) 0 :=
    (hpref.const_mul C₀).const_add A₀
  have hlogT :
      HasDerivAt (fun t : ℝ ↦ α * Real.log (A₀ + C₀ * replicaTransferPrefactor (D + t • H) G))
        (α * ((C₀ * (-(1 / 2 : ℝ) * replicaTransferPrefactor D G * ((D + 1)⁻¹ * H).trace)) /
          (A₀ + C₀ * replicaTransferPrefactor D G))) 0 := by
    convert (harg.log (by simpa using hT.ne')).const_mul α using 1
    simp only [zero_smul, add_zero]
  have htot := ((hlogD.const_mul (1 / 2 : ℝ)).sub_const (Real.log G.det)).add hlogT
  have hfun : HasDerivAt (fun t : ℝ ↦ replicaDGAction α A₀ C₀ (D + t • H) G)
      ((1 / 2 : ℝ) * (D⁻¹ * H).trace +
        α * ((C₀ * (-(1 / 2 : ℝ) * replicaTransferPrefactor D G * ((D + 1)⁻¹ * H).trace)) /
          (A₀ + C₀ * replicaTransferPrefactor D G))) 0 := by
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [replicaDGAction_def]
  convert hfun using 1
  rw [sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  dsimp only [c]
  ring

/-- Directional derivative of `replicaDGAction` with respect to `G` along `H` (Eq. 50):
`∂_t|_{t=0} S(D, G + t H) = -tr((G⁻¹ - c (G + 1)⁻¹) H)` with the exact same scalar `c`. -/
theorem hasDerivAt_replicaDGAction_right {n : ℕ} (α A₀ C₀ : ℝ)
    {D G : Matrix (Fin n) (Fin n) ℝ}
    (_hD1 : 0 < (D + 1).det) (hG : 0 < G.det) (hG1 : 0 < (G + 1).det)
    (hT : 0 < A₀ + C₀ * replicaTransferPrefactor D G)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    let c := α * C₀ * replicaTransferPrefactor D G / (A₀ + C₀ * replicaTransferPrefactor D G)
    HasDerivAt (fun t : ℝ ↦ replicaDGAction α A₀ C₀ D (G + t • H))
      (-(((G⁻¹ - c • (G + 1)⁻¹) * H).trace)) 0 := by
  intro c
  have hG1_ne : (G + 1).det ≠ 0 := ne_of_gt hG1
  have hlogG : HasDerivAt (fun t : ℝ ↦ Real.log (G + t • H).det) ((G⁻¹ * H).trace) 0 := by
    simpa using Matrix.hasDerivAt_log_det_add_smul_of_det_ne_zero (A := G) (B := H) (t := 0)
      (by simpa using hG.ne')
  have hlogG1 : HasDerivAt (fun t : ℝ ↦ Real.log (G + 1 + t • H).det)
      (((G + 1)⁻¹ * H).trace) 0 := by
    simpa using Matrix.hasDerivAt_log_det_add_smul_of_det_ne_zero (A := G + 1) (B := H) (t := 0)
      (by simpa using hG1_ne)
  have hexpG1 : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log (G + 1 + t • H).det))
      (Real.exp (Real.log (G + 1).det) * ((G + 1)⁻¹ * H).trace) 0 := by
    simpa using hlogG1.exp
  have hcont_det : Continuous (fun t : ℝ ↦ (G + 1 + t • H).det) := by
    fun_prop
  have hev_pos : ∀ᶠ t : ℝ in nhds 0, 0 < (G + 1 + t • H).det :=
    (hcont_det.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simpa using hG1)
  have hdetG1 : HasDerivAt (fun t : ℝ ↦ (G + 1 + t • H).det)
      ((G + 1).det * ((G + 1)⁻¹ * H).trace) 0 := by
    have hcongr := hexpG1.congr_of_eventuallyEq
      (hev_pos.mono fun t ht ↦ (Real.exp_log (x := (G + 1 + t • H).det) ht).symm)
    rw [Real.exp_log (x := (G + 1).det) hG1] at hcongr
    exact hcongr
  have hpref : HasDerivAt (fun t : ℝ ↦ replicaTransferPrefactor D (G + t • H))
      (replicaTransferPrefactor D G * ((G + 1)⁻¹ * H).trace) 0 := by
    have hdiv := hdetG1.div_const (Real.sqrt (D + 1).det)
    have hcongr : HasDerivAt (fun t : ℝ ↦ replicaTransferPrefactor D (G + t • H))
        (((G + 1).det * ((G + 1)⁻¹ * H).trace) / Real.sqrt (D + 1).det) 0 := by
      refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [replicaTransferPrefactor_def]
      have hmat : G + t • H + 1 = G + 1 + t • H := by abel
      rw [hmat]
    convert hcongr using 1
    rw [replicaTransferPrefactor_def]
    ring
  have harg : HasDerivAt (fun t : ℝ ↦ A₀ + C₀ * replicaTransferPrefactor D (G + t • H))
      (C₀ * (replicaTransferPrefactor D G * ((G + 1)⁻¹ * H).trace)) 0 :=
    (hpref.const_mul C₀).const_add A₀
  have hlogT :
      HasDerivAt (fun t : ℝ ↦ α * Real.log (A₀ + C₀ * replicaTransferPrefactor D (G + t • H)))
        (α * ((C₀ * (replicaTransferPrefactor D G * ((G + 1)⁻¹ * H).trace)) /
          (A₀ + C₀ * replicaTransferPrefactor D G))) 0 := by
    convert (harg.log (by simpa using hT.ne')).const_mul α using 1
    simp only [zero_smul, add_zero]
  have htot := (hlogG.const_sub ((1 / 2 : ℝ) * Real.log D.det)).add hlogT
  have hfun : HasDerivAt (fun t : ℝ ↦ replicaDGAction α A₀ C₀ D (G + t • H))
      (-(G⁻¹ * H).trace +
        α * ((C₀ * (replicaTransferPrefactor D G * ((G + 1)⁻¹ * H).trace)) /
          (A₀ + C₀ * replicaTransferPrefactor D G))) 0 := by
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [replicaDGAction_def]
  convert hfun using 1
  rw [sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  dsimp only [c]
  ring

/-- Matrix saddle-point reduction in Appendix A.1 (lines 1597–1633): any invertible matrix `D`
satisfying `D⁻¹ = c • (D + 1)⁻¹` with `c ≠ 1` must be a scalar multiple of the identity,
`D = (1 / (c - 1)) • 1` (hence diagonal with equal entries). -/
theorem diag_saddle_of_inv_eq_mul_add_one_inv {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hD : D.det ≠ 0) (hD1 : (D + 1).det ≠ 0) (hc : c ≠ 1)
    (heq : D⁻¹ = c • (D + 1)⁻¹) :
    D = (1 / (c - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hmul : D * D⁻¹ * (D + 1) = D * (c • (D + 1)⁻¹) * (D + 1) := by
    rw [heq]
  rw [Matrix.mul_nonsing_inv D hD.isUnit, one_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul (D + 1) hD1.isUnit, mul_one] at hmul
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  have hsub : (c - 1) • D = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_smul, one_smul, ← hmul]
    abel
  calc
    D = (1 / (c - 1)) • ((c - 1) • D) := by
      rw [smul_smul, one_div_mul_cancel hc1, one_smul]
    _ = (1 / (c - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hsub]

/-- Simultaneous saddle-point uniqueness `D = G = d_d • 1` from the coupled stationarity
equations `D⁻¹ = c • (D + 1)⁻¹` and `G⁻¹ = c • (G + 1)⁻¹` in Appendix A.1 (lines 1633). -/
theorem eq_diagonal_saddle_of_stationary {n : ℕ}
    {D G : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hD : D.det ≠ 0) (hD1 : (D + 1).det ≠ 0)
    (hG : G.det ≠ 0) (hG1 : (G + 1).det ≠ 0)
    (hc : c ≠ 1)
    (heqD : D⁻¹ = c • (D + 1)⁻¹) (heqG : G⁻¹ = c • (G + 1)⁻¹) :
    D = G ∧ D = (1 / (c - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hD' := diag_saddle_of_inv_eq_mul_add_one_inv hD hD1 hc heqD
  have hG' := diag_saddle_of_inv_eq_mul_add_one_inv hG hG1 hc heqG
  exact ⟨hD'.trans hG'.symm, hD'⟩

/-- Large-`ω` scaling of the saddle-point determinant ratio under `d_d = ρ² ω^{2α}` in
Appendix A.1 (Eqs. 51–52): `(ω^{-α})^n (1 + ρ² ω^{2α})^{n/2} → ρ^n` as `ω → ∞`. -/
theorem tendsto_omega_rescaled_det_ratio {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (n : ℕ) :
    Filter.Tendsto
      (fun ω : ℝ ↦ (ω ^ (-α)) ^ n * (1 + ρ ^ 2 * ω ^ (2 * α)) ^ ((n : ℝ) / 2))
      Filter.atTop (nhds (ρ ^ n)) := by
  have hev : ∀ᶠ ω : ℝ in Filter.atTop,
      (ω ^ (-α)) ^ n * (1 + ρ ^ 2 * ω ^ (2 * α)) ^ ((n : ℝ) / 2) =
        (ω ^ (-2 * α) + ρ ^ 2) ^ ((n : ℝ) / 2) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
    have hω_nn : 0 ≤ ω := le_of_lt hω
    have hpow1 : (ω ^ (-α)) ^ n = ω ^ (-α * (n : ℝ)) := by
      rw [← Real.rpow_natCast (ω ^ (-α)) n, ← Real.rpow_mul hω_nn]
    have hfac : 1 + ρ ^ 2 * ω ^ (2 * α) = ω ^ (2 * α) * (ω ^ (-2 * α) + ρ ^ 2) := by
      have hneg : -2 * α = -(2 * α) := by ring
      rw [mul_add, hneg, Real.rpow_neg hω_nn,
        mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hω (2 * α)))]
      ring
    have hpow2 : (1 + ρ ^ 2 * ω ^ (2 * α)) ^ ((n : ℝ) / 2) =
        ω ^ (α * (n : ℝ)) * (ω ^ (-2 * α) + ρ ^ 2) ^ ((n : ℝ) / 2) := by
      rw [hfac, Real.mul_rpow (Real.rpow_nonneg hω_nn _) (by positivity),
        ← Real.rpow_mul hω_nn]
      congr 2
      ring
    rw [hpow1, hpow2, ← mul_assoc, ← Real.rpow_add hω]
    have hzero : -α * (n : ℝ) + α * (n : ℝ) = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  have hlim_base : Filter.Tendsto (fun ω : ℝ ↦ ω ^ (-2 * α) + ρ ^ 2)
      Filter.atTop (nhds (0 + ρ ^ 2)) := by
    have hneg : Filter.Tendsto (fun ω : ℝ ↦ ω ^ (-(2 * α))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    simpa [neg_mul] using hneg.add_const (ρ ^ 2)
  have hlim_pow : Filter.Tendsto (fun ω : ℝ ↦ (ω ^ (-2 * α) + ρ ^ 2) ^ ((n : ℝ) / 2))
      Filter.atTop (nhds ((0 + ρ ^ 2) ^ ((n : ℝ) / 2))) :=
    hlim_base.rpow_const (Or.inr (by positivity))
  have htarget : (0 + ρ ^ 2) ^ ((n : ℝ) / 2) = ρ ^ n := by
    rw [zero_add, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul (le_of_lt hρ)]
    push_cast
    have hexp : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  rw [htarget] at hlim_pow
  exact hlim_pow.congr' (hev.mono fun _ h ↦ h.symm)

/-- Finite-`ω`, `n`-replica transfer integral `T_RS(n, α, κ, q₀, ρ, ω)` evaluated on the
diagonal saddle point `D = G = ρ² ω^{2α} • 1` (Appendix A.1, Eq. 51), where each replica factor
carries the per-replica transfer prefactor `√(1 + ρ² ω^{2α})`. -/
noncomputable def finiteOmegaRsTransfer (n : ℕ) (α κ q₀ ρ ω : ℝ) : ℝ :=
  ∫ h : ℝ, gaussianDensity q₀ (h + κ) *
    (ω * gaussianCdf (1 - q₀) h +
      ω ^ (1 - α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α)) *
        gaussianDensity (1 - q₀) h) ^ n

theorem finiteOmegaRsTransfer_def (n : ℕ) (α κ q₀ ρ ω : ℝ) :
    finiteOmegaRsTransfer n α κ q₀ ρ ω =
      ∫ h : ℝ, gaussianDensity q₀ (h + κ) *
        (ω * gaussianCdf (1 - q₀) h +
          ω ^ (1 - α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α)) *
            gaussianDensity (1 - q₀) h) ^ n := by
  unfold finiteOmegaRsTransfer; rfl

/-- Exact rescaling identity for `ω^{-n} T_RS(n, α, κ, q₀, ρ, ω)` for `0 < ω` (Eq. 51). -/
theorem omega_pow_neg_mul_finiteOmegaRsTransfer_eq (n : ℕ) (α κ q₀ ρ : ℝ)
    {ω : ℝ} (hω : 0 < ω) :
    ω ^ (-(n : ℝ)) * finiteOmegaRsTransfer n α κ q₀ ρ ω =
      ∫ h : ℝ, gaussianDensity q₀ (h + κ) *
        (gaussianCdf (1 - q₀) h +
          (ω ^ (-α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α))) *
            gaussianDensity (1 - q₀) h) ^ n := by
  rw [finiteOmegaRsTransfer_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hω_nn : 0 ≤ ω := le_of_lt hω
  have hω_neg : ω ^ (-(n : ℝ)) = (ω⁻¹) ^ n := by
    rw [Real.rpow_neg hω_nn, Real.rpow_natCast, inv_pow]
  have hω_1a : ω ^ (1 - α) = ω * ω ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hω, Real.rpow_one]
  rw [hω_neg, hω_1a]
  calc
    (ω⁻¹) ^ n * (gaussianDensity q₀ (h + κ) *
        (ω * gaussianCdf (1 - q₀) h +
          ω * ω ^ (-α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α)) *
            gaussianDensity (1 - q₀) h) ^ n)
      = gaussianDensity q₀ (h + κ) *
          (ω⁻¹ * (ω * gaussianCdf (1 - q₀) h +
            ω * ω ^ (-α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α)) *
              gaussianDensity (1 - q₀) h)) ^ n := by
          rw [mul_left_comm, ← mul_pow]
    _ = gaussianDensity q₀ (h + κ) *
          (gaussianCdf (1 - q₀) h +
            (ω ^ (-α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α))) *
              gaussianDensity (1 - q₀) h) ^ n := by
          congr 2
          field_simp [hω_ne]

/-- Large-`ω` limit of `ω^{-n} T_RS(n, α, κ, q₀, ρ, ω)` in Appendix A.1 (Eq. 51):
for `0 < q₀ < 1`, `0 < ρ`, and `0 < α`, `ω^{-n} T_RS` converges as `ω → ∞` to the
Gaussian-convolved `n`-replica integrand `∫ dh γ_{q₀}(h + κ) (Γ_{1-q₀}(h) + ρ γ_{1-q₀}(h))^n`. -/
theorem tendsto_omega_pow_neg_mul_finiteOmegaRsTransfer (n : ℕ) {α q₀ ρ : ℝ}
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) (hρ : 0 < ρ) (hα : 0 < α) (κ : ℝ) :
    Filter.Tendsto
      (fun ω : ℝ ↦ ω ^ (-(n : ℝ)) * finiteOmegaRsTransfer n α κ q₀ ρ ω)
      Filter.atTop
      (nhds (∫ h : ℝ, gaussianDensity q₀ (h + κ) *
        (gaussianCdf (1 - q₀) h + ρ * gaussianDensity (1 - q₀) h) ^ n)) := by
  have hv : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt
  set r : ℝ → ℝ := fun ω ↦ ω ^ (-α) * Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α))
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds ρ) := by
    have h1 := tendsto_omega_rescaled_det_ratio hρ hα 1
    have hcongr : (fun ω : ℝ ↦ (ω ^ (-α)) ^ 1 * (1 + ρ ^ 2 * ω ^ (2 * α)) ^ ((1 : ℕ) / 2 : ℝ)) =
        r := by
      ext ω
      dsimp only [r]
      rw [pow_one, Nat.cast_one, Real.sqrt_eq_rpow]
    rw [hcongr, pow_one] at h1
    exact h1
  set R_hi : ℝ := Real.sqrt (1 + ρ ^ 2)
  have hR_hi_nn : 0 ≤ R_hi := Real.sqrt_nonneg _
  set K_hi : ℝ := (1 + R_hi * (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹) ^ n
  have hK_hi_nn : 0 ≤ K_hi := pow_nonneg (by positivity) n
  let F : ℝ → ℝ → ℝ := fun ω h ↦ gaussianDensity q₀ (h + κ) *
    (gaussianCdf (1 - q₀) h + r ω * gaussianDensity (1 - q₀) h) ^ n
  let f : ℝ → ℝ := fun h ↦ gaussianDensity q₀ (h + κ) *
    (gaussianCdf (1 - q₀) h + ρ * gaussianDensity (1 - q₀) h) ^ n
  let bound : ℝ → ℝ := fun h ↦ K_hi * gaussianDensity q₀ (h + κ)
  have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume := by
    have hshift : MeasureTheory.Integrable (fun h : ℝ ↦ gaussianDensity q₀ (h + κ))
        MeasureTheory.volume := by
      have heq : (fun h : ℝ ↦ gaussianDensity q₀ (h + κ)) =
          fun h : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 ⟨q₀, le_of_lt hq₀_pos⟩ (h + κ) := by
        ext h
        exact gaussianDensity_eq_gaussianPDFReal hq₀_pos (h + κ)
      rw [heq]
      exact (ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨q₀, le_of_lt hq₀_pos⟩).comp_add_right κ
    exact hshift.const_mul K_hi
  have hF_meas : ∀ᶠ ω : ℝ in Filter.atTop,
      MeasureTheory.AEStronglyMeasurable (F ω) MeasureTheory.volume := by
    refine Filter.Eventually.of_forall fun ω ↦ Continuous.aestronglyMeasurable ?_
    have hpdf0 : Continuous (fun h : ℝ ↦ gaussianDensity q₀ (h + κ)) := by
      have heq : (fun h : ℝ ↦ gaussianDensity q₀ (h + κ)) = fun h : ℝ ↦
          (Real.sqrt (2 * Real.pi * q₀))⁻¹ * Real.exp (-((h + κ) ^ 2) / (2 * q₀)) := by
        ext h; exact gaussianDensity_def q₀ (h + κ)
      rw [heq]
      fun_prop
    have hpdf1 : Continuous (gaussianDensity (1 - q₀)) := by
      have heq : gaussianDensity (1 - q₀) = fun h : ℝ ↦
          (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ * Real.exp (-(h ^ 2) / (2 * (1 - q₀))) := by
        ext h; exact gaussianDensity_def (1 - q₀) h
      rw [heq]
      fun_prop
    exact hpdf0.mul (((continuous_gaussianCdf hv).add (continuous_const.mul hpdf1)).pow n)
  have h_bound : ∀ᶠ ω : ℝ in Filter.atTop,
      ∀ᵐ h ∂MeasureTheory.volume, ‖F ω h‖ ≤ bound h := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
    refine Filter.Eventually.of_forall fun h ↦ ?_
    have hω_pos : 0 < ω := by linarith
    have hω_nn : 0 ≤ ω := le_of_lt hω_pos
    have hr_nn : 0 ≤ r ω := by
      dsimp only [r]
      positivity
    have hr_le : r ω ≤ R_hi := by
      have hfac : 1 + ρ ^ 2 * ω ^ (2 * α) = ω ^ (2 * α) * (ω ^ (-2 * α) + ρ ^ 2) := by
        have hneg : -2 * α = -(2 * α) := by ring
        rw [mul_add, hneg, Real.rpow_neg hω_nn,
          mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hω_pos (2 * α)))]
        ring
      have hpow2 : Real.sqrt (1 + ρ ^ 2 * ω ^ (2 * α)) =
          ω ^ α * Real.sqrt (ω ^ (-2 * α) + ρ ^ 2) := by
        rw [hfac, Real.sqrt_mul (Real.rpow_nonneg hω_nn _)]
        congr 1
        have h2a : 2 * α = α * 2 := by ring
        rw [h2a, Real.rpow_mul hω_nn, Real.rpow_two]
        exact Real.sqrt_sq (Real.rpow_nonneg hω_nn α)
      have hr_eq : r ω = Real.sqrt (ω ^ (-2 * α) + ρ ^ 2) := by
        dsimp only [r]
        rw [hpow2, ← mul_assoc, ← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hω_neg2α : ω ^ (-2 * α) ≤ 1 := by
        have hneg : -2 * α ≤ 0 := by nlinarith
        exact Real.rpow_le_one_of_one_le_of_nonpos hω hneg
      have hbase_le : ω ^ (-2 * α) + ρ ^ 2 ≤ 1 + ρ ^ 2 := by linarith
      rw [hr_eq]
      exact Real.sqrt_le_sqrt hbase_le
    have hcdf_le : gaussianCdf (1 - q₀) h ≤ 1 := le_of_lt (gaussianCdf_lt_one hv h)
    have hpdf_le : gaussianDensity (1 - q₀) h ≤
        (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ := by
      rw [gaussianDensity_def]
      have hexp_le : Real.exp (-(h ^ 2) / (2 * (1 - q₀))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnum : -(h ^ 2) ≤ 0 := by nlinarith [sq_nonneg h]
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      calc
        (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ * Real.exp (-(h ^ 2) / (2 * (1 - q₀)))
          ≤ (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ := mul_one _
    have hbase_nonneg : 0 ≤ gaussianCdf (1 - q₀) h + r ω * gaussianDensity (1 - q₀) h :=
      add_nonneg (le_of_lt (gaussianCdf_pos hv h))
        (mul_nonneg hr_nn (le_of_lt (gaussianDensity_pos hv h)))
    have hbase_le_K : gaussianCdf (1 - q₀) h + r ω * gaussianDensity (1 - q₀) h ≤
        1 + R_hi * (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ := by
      have hmul : r ω * gaussianDensity (1 - q₀) h ≤
          R_hi * (Real.sqrt (2 * Real.pi * (1 - q₀)))⁻¹ :=
        mul_le_mul hr_le hpdf_le (le_of_lt (gaussianDensity_pos hv h)) hR_hi_nn
      linarith
    have hpow_le : (gaussianCdf (1 - q₀) h + r ω * gaussianDensity (1 - q₀) h) ^ n ≤ K_hi :=
      pow_le_pow_left₀ hbase_nonneg hbase_le_K n
    have hF_nn : 0 ≤ F ω h :=
      mul_nonneg (le_of_lt (gaussianDensity_pos hq₀_pos (h + κ))) (pow_nonneg hbase_nonneg n)
    rw [Real.norm_of_nonneg hF_nn]
    dsimp only [F, bound]
    calc
      gaussianDensity q₀ (h + κ) *
          (gaussianCdf (1 - q₀) h + r ω * gaussianDensity (1 - q₀) h) ^ n
        ≤ gaussianDensity q₀ (h + κ) * K_hi :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt (gaussianDensity_pos hq₀_pos (h + κ)))
      _ = K_hi * gaussianDensity q₀ (h + κ) := mul_comm _ _
  have h_lim : ∀ᵐ h ∂MeasureTheory.volume,
      Filter.Tendsto (fun ω : ℝ ↦ F ω h) Filter.atTop (nhds (f h)) := by
    refine Filter.Eventually.of_forall fun h ↦ ?_
    dsimp only [F, f]
    have h1 : Filter.Tendsto (fun ω : ℝ ↦ r ω * gaussianDensity (1 - q₀) h)
        Filter.atTop (nhds (ρ * gaussianDensity (1 - q₀) h)) :=
      hr_tend.mul_const _
    have h2 : Filter.Tendsto
        (fun ω : ℝ ↦ (gaussianCdf (1 - q₀) h + r ω * gaussianDensity (1 - q₀) h) ^ n)
        Filter.atTop
        (nhds ((gaussianCdf (1 - q₀) h + ρ * gaussianDensity (1 - q₀) h) ^ n)) :=
      (h1.const_add _).pow n
    exact h2.const_mul _
  have hint_tend : Filter.Tendsto (fun ω : ℝ ↦ ∫ h : ℝ, F ω h) Filter.atTop (nhds (∫ h : ℝ, f h)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
      hbound_int h_lim
  refine hint_tend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
  exact (omega_pow_neg_mul_finiteOmegaRsTransfer_eq n α κ q₀ ρ hω).symm

/-! ### 3. Appendix A.2 Inscribed-sphere effective action & `s₀` gauge invariance (Eqs. 53–55) -/

/-- Completing the square for the additional `e^{-s₀ t}` factor in the Gaussian `t`-integral
for inscribed spheres (Appendix A.2, Eq. 53):
`-(1 / 2) t² - s₀ t = -(1 / 2) (t + s₀)² + (1 / 2) s₀²`, producing the shift `ρ ↦ ρ exp(s₀²/2)`. -/
theorem inscribedGaussianShift_quad (t s₀ : ℝ) :
    -(1 / 2 : ℝ) * t ^ 2 - s₀ * t =
      -(1 / 2 : ℝ) * (t + s₀) ^ 2 + (1 / 2 : ℝ) * s₀ ^ 2 := by
  ring

/-- Finite-`n` inscribed-sphere effective action `S_insc(n, Φ, ρ, s₀)` in Appendix A.2 (Eq. 54):
`-(n / 2) s₀² - (n / 2) log(ρ² / (2π)) + Φ(ρ exp((1 / 2) s₀²))`, where `Φ(ρ̃)` represents
`(1 / 2) log det Q + α log Z(Q, ρ̃)`. -/
noncomputable def inscribedEffectiveAction (n : ℝ) (Φ : ℝ → ℝ) (ρ s₀ : ℝ) : ℝ :=
  -(n / 2 : ℝ) * s₀ ^ 2 - (n / 2 : ℝ) * Real.log (ρ ^ 2 / (2 * Real.pi)) +
    Φ (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2))

theorem inscribedEffectiveAction_def (n : ℝ) (Φ : ℝ → ℝ) (ρ s₀ : ℝ) :
    inscribedEffectiveAction n Φ ρ s₀ =
      -(n / 2 : ℝ) * s₀ ^ 2 - (n / 2 : ℝ) * Real.log (ρ ^ 2 / (2 * Real.pi)) +
        Φ (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) := by
  unfold inscribedEffectiveAction; rfl

/-- Exact gauge invariance of `inscribedEffectiveAction` (Appendix A.2, Eq. 54):
for any `0 < ρ` and `s₀ : ℝ`, `S_insc(n, Φ, ρ, s₀) = S_insc(n, Φ, ρ exp(s₀²/2), 0)`.
Consequently, `s₀` is absorbed into `ρ̃ = ρ exp(s₀²/2)` and setting `s₀ = 0` loses no
generality. -/
theorem inscribedEffectiveAction_gauge_invariance (n : ℝ) (Φ : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (s₀ : ℝ) :
    inscribedEffectiveAction n Φ ρ s₀ =
      inscribedEffectiveAction n Φ (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) 0 := by
  rw [inscribedEffectiveAction_def, inscribedEffectiveAction_def]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hexp_pos : 0 < Real.exp ((1 / 2 : ℝ) * s₀ ^ 2) := Real.exp_pos _
  have hexp_ne : Real.exp ((1 / 2 : ℝ) * s₀ ^ 2) ≠ 0 := ne_of_gt hexp_pos
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hlog_eq :
      Real.log ((ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) ^ 2 / (2 * Real.pi)) =
        Real.log (ρ ^ 2 / (2 * Real.pi)) + s₀ ^ 2 := by
    have hprod : (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) ^ 2 / (2 * Real.pi) =
        (ρ ^ 2 / (2 * Real.pi)) * (Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) ^ 2 := by
      field_simp [hpi_ne]
    rw [hprod, Real.log_mul (div_ne_zero (pow_ne_zero 2 hρ_ne) hpi_ne) (pow_ne_zero 2 hexp_ne),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hlog_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one, zero_sub]
  ring

/-- Derivative of `inscribedEffectiveAction n Φ ρ` with respect to `s₀` (Appendix A.2, Eq. 55):
`∂_{s₀} S_insc(n, Φ, ρ, s₀) = s₀ (-n + ρ̃ Φ'(ρ̃))` where `ρ̃ = ρ exp(s₀²/2)`. -/
theorem hasDerivAt_inscribedEffectiveAction_s0 (n : ℝ) {Φ : ℝ → ℝ} {Φ' ρ s₀ : ℝ}
    (hΦ : HasDerivAt Φ Φ' (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2))) :
    HasDerivAt (fun s : ℝ ↦ inscribedEffectiveAction n Φ ρ s)
      (s₀ * (-n + (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) * Φ')) s₀ := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s₀) s₀ := by
    simpa using hasDerivAt_pow 2 s₀
  have h1 : HasDerivAt (fun s : ℝ ↦ -(n / 2 : ℝ) * s ^ 2) (-n * s₀) s₀ := by
    convert hsq.const_mul (-(n / 2 : ℝ)) using 1
    ring
  have hhalf : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) s₀ s₀ := by
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((1 / 2 : ℝ) * s ^ 2))
      (Real.exp ((1 / 2 : ℝ) * s₀ ^ 2) * s₀) s₀ :=
    hhalf.exp
  have hrho_tilde : HasDerivAt (fun s : ℝ ↦ ρ * Real.exp ((1 / 2 : ℝ) * s ^ 2))
      (ρ * (Real.exp ((1 / 2 : ℝ) * s₀ ^ 2) * s₀)) s₀ :=
    hexp.const_mul ρ
  have hcomp := hΦ.comp s₀ hrho_tilde
  have htot := (h1.sub_const ((n / 2 : ℝ) * Real.log (ρ ^ 2 / (2 * Real.pi)))).add hcomp
  have hfun : HasDerivAt (fun s : ℝ ↦ inscribedEffectiveAction n Φ ρ s)
      (-n * s₀ + Φ' * (ρ * (Real.exp ((1 / 2 : ℝ) * s₀ ^ 2) * s₀))) s₀ := by
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [inscribedEffectiveAction_def]
  convert hfun using 1
  ring

/-- Derivative of `inscribedEffectiveAction n Φ · s₀` with respect to `ρ` for `0 < ρ`
(Appendix A.2, Eq. 55): `∂_ρ S_insc(n, Φ, ρ, s₀) = -n / ρ + exp(s₀²/2) Φ'(ρ̃)`. -/
theorem hasDerivAt_inscribedEffectiveAction_rho (n : ℝ) {Φ : ℝ → ℝ} {Φ' ρ s₀ : ℝ}
    (hρ : 0 < ρ)
    (hΦ : HasDerivAt Φ Φ' (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2))) :
    HasDerivAt (fun r : ℝ ↦ inscribedEffectiveAction n Φ r s₀)
      (-n / ρ + Real.exp ((1 / 2 : ℝ) * s₀ ^ 2) * Φ') ρ := by
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / (2 * Real.pi)) (2 * ρ / (2 * Real.pi)) ρ := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    exact hp.div_const (2 * Real.pi)
  have hlog : HasDerivAt (fun r : ℝ ↦ (n / 2 : ℝ) * Real.log (r ^ 2 / (2 * Real.pi)))
      ((n / 2 : ℝ) * ((2 * ρ / (2 * Real.pi)) / (ρ ^ 2 / (2 * Real.pi)))) ρ :=
    (hsq.log (div_ne_zero (pow_ne_zero 2 hρ_ne) hpi_ne)).const_mul (n / 2 : ℝ)
  have hlin : HasDerivAt (fun r : ℝ ↦ r * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2))
      (1 * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2)) ρ :=
    (hasDerivAt_id ρ).mul_const _
  have hcomp := hΦ.comp ρ hlin
  have htot := (hlog.const_sub (-(n / 2 : ℝ) * s₀ ^ 2)).add hcomp
  convert htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_) using 1
  · field_simp [hρ_ne, hpi_ne]
  · dsimp only [Pi.add_apply, Function.comp_apply]
    rw [inscribedEffectiveAction_def]

/-- Exact derivative proportionality identity in Appendix A.2 (Eq. 55): for `0 < ρ`, `s₀ : ℝ`,
and `Φ` differentiable at `ρ exp(s₀²/2)`,
`∂_{s₀} S_insc(n, Φ, ρ, s₀) = s₀ ρ ∂_ρ S_insc(n, Φ, ρ, s₀)`.
In particular, `s₀ = 0` is always a stationary point
(`hasDerivAt_inscribedEffectiveAction_s0_zero`), and at any `ρ`-stationary point
(`∂_ρ S_insc = 0`), `∂_{s₀} S_insc = 0` identically. -/
theorem deriv_inscribedEffectiveAction_s0_eq (n : ℝ) {Φ : ℝ → ℝ} {ρ s₀ : ℝ}
    (hρ : 0 < ρ)
    (hΦ : DifferentiableAt ℝ Φ (ρ * Real.exp ((1 / 2 : ℝ) * s₀ ^ 2))) :
    deriv (fun s : ℝ ↦ inscribedEffectiveAction n Φ ρ s) s₀ =
      s₀ * ρ * deriv (fun r : ℝ ↦ inscribedEffectiveAction n Φ r s₀) ρ := by
  have hs0 := hasDerivAt_inscribedEffectiveAction_s0 n hΦ.hasDerivAt
  have hrho := hasDerivAt_inscribedEffectiveAction_rho n hρ hΦ.hasDerivAt
  rw [hs0.deriv, hrho.deriv]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  field_simp [hρ_ne]

/-- Stationarity at `s₀ = 0`: `∂_{s₀}|_{s₀=0} S_insc(n, Φ, ρ, s₀) = 0` (Appendix A.2). -/
theorem hasDerivAt_inscribedEffectiveAction_s0_zero (n : ℝ) {Φ : ℝ → ℝ} {Φ' ρ : ℝ}
    (hΦ : HasDerivAt Φ Φ' ρ) :
    HasDerivAt (fun s : ℝ ↦ inscribedEffectiveAction n Φ ρ s) 0 0 := by
  have hΦ0 : HasDerivAt Φ Φ' (ρ * Real.exp ((1 / 2 : ℝ) * (0 : ℝ) ^ 2)) := by
    simpa using hΦ
  simpa using hasDerivAt_inscribedEffectiveAction_s0 n hΦ0

/-! ### 4. Appendix A.3 Direct annealed entropy & finite-`ω` saddle point (Eqs. 56–60) -/

/-- Direct finite-`N` annealed log count `(1 / N) log \overline{\#_0}` for `M` patterns in
dimension `D = N - 1` (Appendix A.3, Eq. 58 line 1):
`(1 / N) log C(M, N) + (1 / 2) log(2π) + ((N - 1)/N) log γ_1(-κ) + ((M - N + 1)/N) log Γ_1(-κ)`. -/
noncomputable def finiteNAnnealedLogCount (N M : ℕ) (κ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (Nat.choose M N : ℝ) +
    (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
    (((N : ℝ) - 1) / (N : ℝ)) * Real.log (gaussianDensity 1 (-κ)) +
    (((M : ℝ) - ((N : ℝ) - 1)) / (N : ℝ)) * Real.log (gaussianCdf 1 (-κ))

theorem finiteNAnnealedLogCount_def (N M : ℕ) (κ : ℝ) :
    finiteNAnnealedLogCount N M κ =
      (1 / (N : ℝ)) * Real.log (Nat.choose M N : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (((N : ℝ) - 1) / (N : ℝ)) * Real.log (gaussianDensity 1 (-κ)) +
        (((M : ℝ) - ((N : ℝ) - 1)) / (N : ℝ)) * Real.log (gaussianCdf 1 (-κ)) := by
  unfold finiteNAnnealedLogCount; rfl

private lemma log_factorial_eq_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Nat.factorial n : ℝ) =
      Real.log (Stirling.stirlingSeq n) + (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) +
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hform := Stirling.log_stirlingSeq_formula n
  have hlog_div : Real.log ((n : ℝ) / Real.exp 1) = Real.log (n : ℝ) - 1 := by
    rw [Real.log_div hn_ne (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  rw [hlog_div] at hform
  linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; push_cast; ring
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  linarith

private lemma tendsto_log_two_mul_div_atTop {a : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (ha_ge : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ a N)
    (ha_le : ∀ᶠ N : ℕ in Filter.atTop, (a N : ℝ) ≤ C * (N : ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (2 * (a N : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ ↦ (0 : ℝ))
    (f := fun N : ℕ ↦ Real.log (2 * (a N : ℝ)) / (N : ℝ))
    (h := fun N : ℕ ↦ 2 * Real.sqrt (2 * C) / Real.sqrt (N : ℝ))
    tendsto_const_nhds ?_ ?_ ?_
  · have hsqrt : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp tendsto_natCast_atTop_atTop
        |>.congr fun N ↦ (Real.sqrt_eq_rpow (N : ℝ)).symm
    exact tendsto_const_nhds.div_atTop hsqrt
  · filter_upwards [ha_ge, Filter.eventually_ge_atTop 1] with N ha hN
    have ha_pos : (1 : ℝ) ≤ (a N : ℝ) := by exact_mod_cast ha
    have hlog_nn : 0 ≤ Real.log (2 * (a N : ℝ)) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog_nn (Nat.cast_nonneg N)
  · filter_upwards [ha_ge, ha_le, Filter.eventually_ge_atTop 1] with N ha hle hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : (0 : ℝ) < (a N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log (2 * (a N : ℝ)) ≤ 2 * Real.sqrt (2 * C * (N : ℝ)) := by
      calc
        Real.log (2 * (a N : ℝ)) ≤ 2 * Real.sqrt (2 * (a N : ℝ)) :=
          log_le_two_mul_sqrt (by positivity)
        _ ≤ 2 * Real.sqrt (2 * C * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
    have hsqrt_N : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
    have hsq_N : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
    calc
      Real.log (2 * (a N : ℝ)) / (N : ℝ)
        ≤ (2 * Real.sqrt (2 * C * (N : ℝ))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hlog (le_of_lt hN_pos)
      _ = (2 * (Real.sqrt (2 * C) * Real.sqrt (N : ℝ))) / (Real.sqrt (N : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), hsq_N]
      _ = 2 * Real.sqrt (2 * C) / Real.sqrt (N : ℝ) := by
          field_simp [hsqrt_N]

/-- Stirling asymptotic limit of the direct finite-`N` annealed log count in Appendix A.3
(Eq. 58, line 1 → line 2): for any sequence `M : ℕ → ℕ` with `M N / N → α > 1` as `N → ∞`,
`finiteNAnnealedLogCount N (M N) κ → annealedEntropy α κ`. -/
theorem tendsto_finiteNAnnealedLogCount {α : ℝ} (hα : 1 < α)
    {M : ℕ → ℕ}
    (hM : Filter.Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) Filter.atTop (nhds α))
    (κ : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ finiteNAnnealedLogCount N (M N) κ)
      Filter.atTop (nhds (annealedEntropy α κ)) := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hM_gt : ∀ᶠ N : ℕ in Filter.atTop, (α + 1) / 2 < (M N : ℝ) / (N : ℝ) :=
    hM.eventually (Ioi_mem_nhds (by linarith))
  have hM_lt : ∀ᶠ N : ℕ in Filter.atTop, (M N : ℝ) / (N : ℝ) < α + 1 :=
    hM.eventually (Iio_mem_nhds (by linarith))
  have hN_ge : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  have hMK : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ N + 1 ≤ M N := by
    filter_upwards [hN_ge, hM_gt] with N hN hgt
    refine ⟨hN, ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 : ℝ) < (α + 1) / 2 := by linarith
    have hlt_real : (N : ℝ) < (M N : ℝ) := by
      have h2 : (1 : ℝ) < (M N : ℝ) / (N : ℝ) := lt_trans h1 hgt
      rwa [one_lt_div hN_pos] at h2
    exact_mod_cast hlt_real
  let K : ℕ → ℕ := fun N ↦ M N - N
  have hK_ratio : Filter.Tendsto (fun N : ℕ ↦ (K N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (α - 1)) := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop, (K N : ℝ) / (N : ℝ) = (M N : ℝ) / (N : ℝ) - 1 := by
      filter_upwards [hMK] with N ⟨hN, hNM⟩
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (K N : ℝ) = (M N : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]
      field_simp [hN_ne]
    exact (hM.sub_const 1).congr' (hev.mono fun _ h ↦ h.symm)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hMK
  have hM_tend_top : Filter.Tendsto M Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max N₀ b, fun N hN ↦ ?_⟩
    have h1 := (hN₀ N (le_of_max_le_left hN)).2
    have h2 : b ≤ N := le_of_max_le_right hN
    omega
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hK_ratio.eventually (Ioi_mem_nhds (by linarith : (α - 1) / 2 < α - 1)))
  have hK_tend_top : Filter.Tendsto K Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((b : ℝ) / ((α - 1) / 2))
    refine ⟨max (max N₀ N₂) N₁, fun N hN ↦ ?_⟩
    have hN_pos_nat := (hN₀ N (le_of_max_le_left (le_of_max_le_left hN))).1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat := hN₂ N (le_of_max_le_right (le_of_max_le_left hN))
    have h1 : (b : ℝ) / ((α - 1) / 2) ≤ (N : ℝ) :=
      le_trans hN₁ (Nat.cast_le.mpr (le_of_max_le_right hN))
    have h2 : (b : ℝ) ≤ ((α - 1) / 2) * (N : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    have h3 : ((α - 1) / 2) * (N : ℝ) < (K N : ℝ) := by
      rwa [lt_div_iff₀ hN_pos] at hrat
    exact_mod_cast (le_of_lt (lt_of_le_of_lt h2 h3))
  let sSeq : ℕ → ℝ := fun n ↦ Real.log (Stirling.stirlingSeq n)
  have hs_tend : Filter.Tendsto sSeq Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hs_N : Filter.Tendsto (fun N : ℕ ↦ sSeq N / (N : ℝ)) Filter.atTop (nhds 0) :=
    hs_tend.div_atTop tendsto_natCast_atTop_atTop
  have hs_M : Filter.Tendsto (fun N : ℕ ↦ sSeq (M N) / (N : ℝ)) Filter.atTop (nhds 0) :=
    (hs_tend.comp hM_tend_top).div_atTop tendsto_natCast_atTop_atTop
  have hs_K : Filter.Tendsto (fun N : ℕ ↦ sSeq (K N) / (N : ℝ)) Filter.atTop (nhds 0) :=
    (hs_tend.comp hK_tend_top).div_atTop tendsto_natCast_atTop_atTop
  have hlog_N : Filter.Tendsto (fun N : ℕ ↦ Real.log (2 * (N : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_log_two_mul_div_atTop zero_lt_one hN_ge
      (Filter.Eventually.of_forall fun N ↦ by ring_nf; exact le_rfl)
  have hlog_M : Filter.Tendsto (fun N : ℕ ↦ Real.log (2 * (M N : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_log_two_mul_div_atTop (by positivity : 0 < α + 1) ?_ ?_
    · filter_upwards [hMK] with N ⟨hN, hNM⟩
      omega
    · filter_upwards [hN_ge, hM_lt] with N hN hlt
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      exact le_of_lt ((div_lt_iff₀ hN_pos).mp hlt)
  have hlog_K : Filter.Tendsto (fun N : ℕ ↦ Real.log (2 * (K N : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_log_two_mul_div_atTop (by positivity : 0 < α + 1) ?_ ?_
    · filter_upwards [hMK] with N ⟨hN, hNM⟩
      dsimp only [K]; omega
    · filter_upwards [hN_ge, hM_lt] with N hN hlt
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_le : (K N : ℝ) ≤ (M N : ℝ) := Nat.cast_le.mpr (Nat.sub_le (M N) N)
      have hM_le : (M N : ℝ) ≤ (α + 1) * (N : ℝ) := le_of_lt ((div_lt_iff₀ hN_pos).mp hlt)
      linarith
  have hterm_M : Filter.Tendsto
      (fun N : ℕ ↦ ((M N : ℝ) / (N : ℝ)) * Real.log ((M N : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (α * Real.log α)) :=
    hM.mul (hM.log (ne_of_gt hα_pos))
  have hterm_K : Filter.Tendsto
      (fun N : ℕ ↦ ((K N : ℝ) / (N : ℝ)) * Real.log ((K N : ℝ) / (N : ℝ)))
      Filter.atTop (nhds ((α - 1) * Real.log (α - 1))) :=
    hK_ratio.mul (hK_ratio.log (ne_of_gt hα1_pos))
  have hN1_div : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) / (N : ℝ)) Filter.atTop (nhds 1) := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop, ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
      filter_upwards [hN_ge] with N hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN_ne]
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds.sub hinv).congr' (hev.mono fun _ h ↦ h.symm)
  have hMK_div : Filter.Tendsto
      (fun N : ℕ ↦ (((M N : ℝ) - ((N : ℝ) - 1)) / (N : ℝ)))
      Filter.atTop (nhds (α - 1)) := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (((M N : ℝ) - ((N : ℝ) - 1)) / (N : ℝ)) = (K N : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      filter_upwards [hMK] with N ⟨hN, hNM⟩
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (K N : ℝ) = (M N : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]
      field_simp [hN_ne]
      ring
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (hK_ratio.add hinv).congr' (hev.mono fun _ h ↦ h.symm)
  have hγ_log : Real.log (gaussianDensity 1 (-κ)) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * κ ^ 2 := by
    rw [gaussianDensity_def, mul_one,
      Real.log_mul (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
        (ne_of_gt (Real.exp_pos _)), Real.log_inv, Real.log_exp, Real.sqrt_eq_rpow,
      Real.log_rpow (by positivity)]
    ring
  have hev_eq : ∀ᶠ N : ℕ in Filter.atTop,
      finiteNAnnealedLogCount N (M N) κ =
        ((M N : ℝ) / (N : ℝ)) * Real.log ((M N : ℝ) / (N : ℝ)) -
          ((K N : ℝ) / (N : ℝ)) * Real.log ((K N : ℝ) / (N : ℝ)) +
          (sSeq (M N) / (N : ℝ) - sSeq N / (N : ℝ) - sSeq (K N) / (N : ℝ)) +
          (1 / 2 : ℝ) * (Real.log (2 * (M N : ℝ)) / (N : ℝ) -
            Real.log (2 * (N : ℝ)) / (N : ℝ) - Real.log (2 * (K N : ℝ)) / (N : ℝ)) +
          ((1 / 2 : ℝ) * Real.log (2 * Real.pi) +
            (((N : ℝ) - 1) / (N : ℝ)) * Real.log (gaussianDensity 1 (-κ))) +
          (((M N : ℝ) - ((N : ℝ) - 1)) / (N : ℝ)) * Real.log (gaussianCdf 1 (-κ)) := by
    filter_upwards [hMK] with N ⟨hN, hNM⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hM_ge : 1 ≤ M N := by omega
    have hK_ge : 1 ≤ K N := by dsimp only [K]; omega
    have hM_pos : (0 : ℝ) < (M N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_pos : (0 : ℝ) < (K N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hchoose_cast : (Nat.choose (M N) N : ℝ) =
        (Nat.factorial (M N) : ℝ) / ((Nat.factorial N : ℝ) * (Nat.factorial (K N) : ℝ)) := by
      rw [Nat.choose_eq_factorial_div_factorial (by omega : N ≤ M N)]
      have hdvd : Nat.factorial N * Nat.factorial (K N) ∣ Nat.factorial (M N) :=
        Nat.factorial_mul_factorial_dvd_factorial (by omega : N ≤ M N)
      rw [Nat.cast_div hdvd (by positivity), Nat.cast_mul]
    have hlog_choose : Real.log (Nat.choose (M N) N : ℝ) =
        Real.log (Nat.factorial (M N) : ℝ) - Real.log (Nat.factorial N : ℝ) -
          Real.log (Nat.factorial (K N) : ℝ) := by
      rw [hchoose_cast, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    have hlog_M_fact := log_factorial_eq_stirling hM_ge
    have hlog_N_fact := log_factorial_eq_stirling hN
    have hlog_K_fact := log_factorial_eq_stirling hK_ge
    have hM_split : (M N : ℝ) = (N : ℝ) + (K N : ℝ) := by
      have hnat : M N = N + K N := by dsimp only [K]; omega
      exact_mod_cast hnat
    have hlog_M_div : (M N : ℝ) * Real.log (M N : ℝ) =
        (M N : ℝ) * Real.log ((M N : ℝ) / (N : ℝ)) + (M N : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_div (ne_of_gt hM_pos) hN_ne]
      ring
    have hlog_K_div : (K N : ℝ) * Real.log (K N : ℝ) =
        (K N : ℝ) * Real.log ((K N : ℝ) / (N : ℝ)) + (K N : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_div (ne_of_gt hK_pos) hN_ne]
      ring
    rw [finiteNAnnealedLogCount_def, hlog_choose, hlog_M_fact, hlog_N_fact, hlog_K_fact,
      hlog_M_div, hlog_K_div]
    dsimp only [sSeq]
    rw [hM_split]
    field_simp [hN_ne]
    ring
  have hlim_sum :=
    (((((hterm_M.sub hterm_K).add ((hs_M.sub hs_N).sub hs_K)).add
      (((hlog_M.sub hlog_N).sub hlog_K).const_mul (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log (2 * Real.pi))).add
        (hN1_div.mul_const (Real.log (gaussianDensity 1 (-κ)))))).add
      (hMK_div.mul_const (Real.log (gaussianCdf 1 (-κ)))))
  have hlim_val :
      α * Real.log α - (α - 1) * Real.log (α - 1) + (0 - 0 - 0) +
        (1 / 2 : ℝ) * (0 - 0 - 0) +
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 * Real.log (gaussianDensity 1 (-κ))) +
        (α - 1) * Real.log (gaussianCdf 1 (-κ)) = annealedEntropy α κ := by
    rw [hγ_log, annealedEntropy_def]
    ring
  rw [hlim_val] at hlim_sum
  exact hlim_sum.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Finite-`ω` replica symmetric effective action at `q₀ = 0` in the annealed limit
(Appendix A.3, Eq. 59):
`S_0^RS(d) = -(1/2) log(d / (2π)) + α log[ω Γ_1(-κ) + ω^{1-α} √(1 + d) γ_1(-κ)]`. -/
noncomputable def finiteOmegaRsAction (α κ ω d : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (d / (2 * Real.pi)) +
    α * Real.log (ω * gaussianCdf 1 (-κ) + ω ^ (1 - α) * Real.sqrt (1 + d) * gaussianDensity 1 (-κ))

theorem finiteOmegaRsAction_def (α κ ω d : ℝ) :
    finiteOmegaRsAction α κ ω d =
      -(1 / 2 : ℝ) * Real.log (d / (2 * Real.pi)) +
        α * Real.log (ω * gaussianCdf 1 (-κ) +
          ω ^ (1 - α) * Real.sqrt (1 + d) * gaussianDensity 1 (-κ)) := by
  unfold finiteOmegaRsAction; rfl

/-- Exact finite-`ω` saddle-point solution `d_d(ω)` extremizing `finiteOmegaRsAction`
(Appendix A.3, Eq. 60). -/
noncomputable def finiteOmegaOptimalD (α κ ω : ℝ) : ℝ :=
  1 / (α - 1) +
    (gaussianCdf 1 (-κ) * ω ^ α) / (2 * (α - 1) ^ 2 * gaussianDensity 1 (-κ) ^ 2) *
      (gaussianCdf 1 (-κ) * ω ^ α +
        Real.sqrt (4 * (α - 1) * α * gaussianDensity 1 (-κ) ^ 2 +
          ω ^ (2 * α) * gaussianCdf 1 (-κ) ^ 2))

theorem finiteOmegaOptimalD_def (α κ ω : ℝ) :
    finiteOmegaOptimalD α κ ω =
      1 / (α - 1) +
        (gaussianCdf 1 (-κ) * ω ^ α) / (2 * (α - 1) ^ 2 * gaussianDensity 1 (-κ) ^ 2) *
          (gaussianCdf 1 (-κ) * ω ^ α +
            Real.sqrt (4 * (α - 1) * α * gaussianDensity 1 (-κ) ^ 2 +
              ω ^ (2 * α) * gaussianCdf 1 (-κ) ^ 2)) := by
  unfold finiteOmegaOptimalD; rfl

/-- The finite-`ω` saddle-point parameter `finiteOmegaOptimalD α κ ω` is strictly positive
whenever `1 < α` and `0 < ω`. -/
theorem finiteOmegaOptimalD_pos {α κ ω : ℝ} (hα : 1 < α) (hω : 0 < ω) :
    0 < finiteOmegaOptimalD α κ ω := by
  rw [finiteOmegaOptimalD_def]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hΓ : 0 < gaussianCdf 1 (-κ) := gaussianCdf_pos zero_lt_one (-κ)
  have hγ : 0 < gaussianDensity 1 (-κ) := gaussianDensity_pos zero_lt_one (-κ)
  have hωα : 0 < ω ^ α := Real.rpow_pos_of_pos hω α
  have hsqrt : 0 ≤ Real.sqrt (4 * (α - 1) * α * gaussianDensity 1 (-κ) ^ 2 +
      ω ^ (2 * α) * gaussianCdf 1 (-κ) ^ 2) := Real.sqrt_nonneg _
  positivity

/-- Quadratic saddle-point identity satisfied by `d₀ = finiteOmegaOptimalD α κ ω`:
`(α - 1) d₀ - 1 = (Γ_1(-κ) ω^α / γ_1(-κ)) √(1 + d₀)`. -/
private lemma finiteOmegaOptimalD_quad_rel {α κ ω : ℝ} (hα : 1 < α) (hω : 0 < ω) :
    (α - 1) * finiteOmegaOptimalD α κ ω - 1 =
      (gaussianCdf 1 (-κ) * ω ^ α / gaussianDensity 1 (-κ)) *
        Real.sqrt (1 + finiteOmegaOptimalD α κ ω) := by
  set Γ := gaussianCdf 1 (-κ)
  set γ := gaussianDensity 1 (-κ)
  set u := Γ * ω ^ α / γ
  set R := Real.sqrt (4 * (α - 1) * α + u ^ 2)
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα1_ne : α - 1 ≠ 0 := ne_of_gt hα1
  have hΓ : 0 < Γ := gaussianCdf_pos zero_lt_one (-κ)
  have hγ : 0 < γ := gaussianDensity_pos zero_lt_one (-κ)
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hωα : 0 < ω ^ α := Real.rpow_pos_of_pos hω α
  have hu : 0 < u := by positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 4 * (α - 1) * α + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsqrt_factor :
      Real.sqrt (4 * (α - 1) * α * γ ^ 2 + ω ^ (2 * α) * Γ ^ 2) = γ * R := by
    have hω2α : ω ^ (2 * α) = (ω ^ α) ^ 2 := by
      rw [← Real.rpow_natCast (ω ^ α) 2, ← Real.rpow_mul (le_of_lt hω)]
      push_cast
      congr 1
      ring
    have hinside : 4 * (α - 1) * α * γ ^ 2 + ω ^ (2 * α) * Γ ^ 2 =
        γ ^ 2 * (4 * (α - 1) * α + u ^ 2) := by
      rw [hω2α]
      simp only [u]
      field_simp [hγ_ne]
    rw [hinside, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq (le_of_lt hγ)]
  have hd_u : finiteOmegaOptimalD α κ ω =
      1 / (α - 1) + u * (u + R) / (2 * (α - 1) ^ 2) := by
    rw [finiteOmegaOptimalD_def]
    change 1 / (α - 1) + (Γ * ω ^ α) / (2 * (α - 1) ^ 2 * γ ^ 2) *
      (Γ * ω ^ α + Real.sqrt (4 * (α - 1) * α * γ ^ 2 + ω ^ (2 * α) * Γ ^ 2)) = _
    rw [hsqrt_factor]
    simp only [u]
    field_simp [hγ_ne, hα1_ne]
  have hLHS : (α - 1) * finiteOmegaOptimalD α κ ω - 1 = u * (u + R) / (2 * (α - 1)) := by
    rw [hd_u]
    field_simp [hα1_ne]
    ring
  have hLHS_pos : 0 < (α - 1) * finiteOmegaOptimalD α κ ω - 1 := by
    rw [hLHS]
    positivity
  have hRHS_pos : 0 < u * Real.sqrt (1 + finiteOmegaOptimalD α κ ω) := by
    have hd_pos : 0 < finiteOmegaOptimalD α κ ω := finiteOmegaOptimalD_pos hα hω
    positivity
  have hsq_eq : ((α - 1) * finiteOmegaOptimalD α κ ω - 1) ^ 2 =
      (u * Real.sqrt (1 + finiteOmegaOptimalD α κ ω)) ^ 2 := by
    have hd_pos : 0 < finiteOmegaOptimalD α κ ω := finiteOmegaOptimalD_pos hα hω
    have hd_nn : 0 ≤ 1 + finiteOmegaOptimalD α κ ω := by linarith
    rw [mul_pow, Real.sq_sqrt hd_nn, hLHS, hd_u]
    calc
      (u * (u + R) / (2 * (α - 1))) ^ 2
        = u ^ 2 * (u ^ 2 + 2 * u * R + R ^ 2) / (4 * (α - 1) ^ 2) := by
          field_simp [hα1_ne]
          ring
      _ = u ^ 2 * (u ^ 2 + 2 * u * R + (4 * (α - 1) * α + u ^ 2)) / (4 * (α - 1) ^ 2) := by
          rw [hR_sq]
      _ = u ^ 2 * (1 + (1 / (α - 1) + u * (u + R) / (2 * (α - 1) ^ 2))) := by
          field_simp [hα1_ne]
          ring
  nlinarith

/-- Exact stationarity of `finiteOmegaRsAction α κ ω` at `d = finiteOmegaOptimalD α κ ω` for
`1 < α` and `0 < ω` (Appendix A.3, Eqs. 59–60). -/
theorem hasDerivAt_finiteOmegaRsAction_eq_zero {α κ ω : ℝ} (hα : 1 < α) (hω : 0 < ω) :
    HasDerivAt (finiteOmegaRsAction α κ ω) 0 (finiteOmegaOptimalD α κ ω) := by
  set d₀ := finiteOmegaOptimalD α κ ω
  set Γ := gaussianCdf 1 (-κ)
  set γ := gaussianDensity 1 (-κ)
  set A := ω * Γ
  set B := ω ^ (1 - α) * γ
  have hd₀ : 0 < d₀ := finiteOmegaOptimalD_pos hα hω
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
  have h1d : 0 < 1 + d₀ := by linarith
  have h1d_ne : 1 + d₀ ≠ 0 := ne_of_gt h1d
  have hΓ : 0 < Γ := gaussianCdf_pos zero_lt_one (-κ)
  have hγ : 0 < γ := gaussianDensity_pos zero_lt_one (-κ)
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hA : 0 < A := mul_pos hω hΓ
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hω (1 - α)) hγ
  have hB_ne : B ≠ 0 := ne_of_gt hB
  set s := Real.sqrt (1 + d₀)
  have hs : 0 < s := Real.sqrt_pos.mpr h1d
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hs_sq : s ^ 2 = 1 + d₀ := Real.sq_sqrt (le_of_lt h1d)
  have hABs : 0 < A + B * s := by positivity
  have hABs_ne : A + B * s ≠ 0 := ne_of_gt hABs
  have hterm1 : HasDerivAt (fun d : ℝ ↦ -(1 / 2 : ℝ) * Real.log (d / (2 * Real.pi)))
      (-1 / (2 * d₀)) d₀ := by
    have hdiv : HasDerivAt (fun d : ℝ ↦ d / (2 * Real.pi)) (1 / (2 * Real.pi)) d₀ := by
      simpa using (hasDerivAt_id d₀).div_const (2 * Real.pi)
    have hlog := hdiv.log (div_ne_zero hd₀_ne (by positivity))
    have hmul := hlog.const_mul (-(1 / 2 : ℝ))
    convert hmul using 1
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hd₀_ne, hpi_ne]
  have hterm2 : HasDerivAt
      (fun d : ℝ ↦ α * Real.log (A + B * Real.sqrt (1 + d)))
      (α * B / (2 * s * (A + B * s))) d₀ := by
    have hadd : HasDerivAt (fun d : ℝ ↦ 1 + d) 1 d₀ := by
      simpa using (hasDerivAt_id d₀).const_add (1 : ℝ)
    have hsqrt : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 + d)) (1 / (2 * s)) d₀ := by
      have hc : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 + d))
          (1 / (2 * Real.sqrt (1 + d₀)) * 1) d₀ :=
        (Real.hasDerivAt_sqrt h1d_ne).comp d₀ hadd
      convert hc using 1
      simp [s]
    have harg : HasDerivAt (fun d : ℝ ↦ A + B * Real.sqrt (1 + d)) (B * (1 / (2 * s))) d₀ :=
      (hsqrt.const_mul B).const_add A
    have hlog := harg.log hABs_ne
    have hmul := hlog.const_mul α
    convert hmul using 1
    field_simp [hs_ne, hABs_ne]
    ring
  have htot := hterm1.add hterm2
  have hfun : HasDerivAt (finiteOmegaRsAction α κ ω)
      (-1 / (2 * d₀) + α * B / (2 * s * (A + B * s))) d₀ := by
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun d ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [finiteOmegaRsAction_def]
    simp only [A, B, Γ, γ]
    congr 3
    ring
  have hquad := @finiteOmegaOptimalD_quad_rel α κ ω hα hω
  have hAB_ratio : A / B = Γ * ω ^ α / γ := by
    simp only [A, B]
    have hωpow : ω / ω ^ (1 - α) = ω ^ α := by
      rw [Real.rpow_sub hω, Real.rpow_one]
      have hω_ne : ω ≠ 0 := ne_of_gt hω
      have hωα_ne : ω ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hω α)
      field_simp [hω_ne, hωα_ne]
    calc
      ω * Γ / (ω ^ (1 - α) * γ) = (ω / ω ^ (1 - α)) * (Γ / γ) := by ring
      _ = ω ^ α * (Γ / γ) := by rw [hωpow]
      _ = Γ * ω ^ α / γ := by ring
  have hrel_AB : ((α - 1) * d₀ - 1) * B = A * s := by
    have h1 : ((α - 1) * d₀ - 1) = (A / B) * s := by
      rw [hAB_ratio]
      exact hquad
    calc
      ((α - 1) * d₀ - 1) * B = ((A / B) * s) * B := by rw [h1]
      _ = A * s := by field_simp [hB_ne]
  have hderiv_zero : -1 / (2 * d₀) + α * B / (2 * s * (A + B * s)) = 0 := by
    have hnum : -(s * (A + B * s)) + α * B * d₀ = 0 := by
      calc
        -(s * (A + B * s)) + α * B * d₀ = -(A * s) - B * s ^ 2 + α * B * d₀ := by ring
        _ = -(((α - 1) * d₀ - 1) * B) - B * (1 + d₀) + α * B * d₀ := by rw [hrel_AB, hs_sq]
        _ = 0 := by ring
    calc
      -1 / (2 * d₀) + α * B / (2 * s * (A + B * s))
        = (-(s * (A + B * s)) + α * B * d₀) / (2 * d₀ * s * (A + B * s)) := by
          field_simp [hd₀_ne, hs_ne, hABs_ne]
      _ = 0 := by rw [hnum, zero_div]
  rw [hderiv_zero] at hfun
  exact hfun

/-- Large-`ω` limit of the finite-`ω` replica symmetric action evaluated at the saddle point
`d_d(ω)` (Appendix A.3, lines 1826–1828):
`lim_{ω → ∞} finiteOmegaRsAction α κ ω (finiteOmegaOptimalD α κ ω) = annealedEntropy α κ`. -/
theorem tendsto_finiteOmegaRsAction_optimalD {α : ℝ} (hα : 1 < α) (κ : ℝ) :
    Filter.Tendsto (fun ω : ℝ ↦ finiteOmegaRsAction α κ ω (finiteOmegaOptimalD α κ ω))
      Filter.atTop (nhds (annealedEntropy α κ)) := by
  set Γ := gaussianCdf 1 (-κ)
  set γ := gaussianDensity 1 (-κ)
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα1_ne : α - 1 ≠ 0 := ne_of_gt hα1
  have hΓ : 0 < Γ := gaussianCdf_pos zero_lt_one (-κ)
  have hΓ_ne : Γ ≠ 0 := ne_of_gt hΓ
  have hγ : 0 < γ := gaussianDensity_pos zero_lt_one (-κ)
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  set u : ℝ → ℝ := fun ω ↦ Γ * ω ^ α / γ
  set R : ℝ → ℝ := fun ω ↦ Real.sqrt (4 * (α - 1) * α + u ω ^ 2)
  set q : ℝ → ℝ := fun ω ↦ (1 / (2 * (α - 1))) * (1 + Real.sqrt (4 * (α - 1) * α / u ω ^ 2 + 1))
  set r : ℝ → ℝ := fun ω ↦ q ω / (α - 1) + 1 / ((α - 1) * u ω ^ 2)
  have hu_tend : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have hωα : Filter.Tendsto (fun ω : ℝ ↦ ω ^ α) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hα_pos
    exact (hωα.const_mul_atTop hΓ).atTop_div_const hγ
  have hu2_tend : Filter.Tendsto (fun ω : ℝ ↦ u ω ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hu_tend
  have hinv_u2 : Filter.Tendsto (fun ω : ℝ ↦ 4 * (α - 1) * α / u ω ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hu2_tend
  have hq_tend : Filter.Tendsto q Filter.atTop (nhds (1 / (α - 1))) := by
    have h1 : Filter.Tendsto (fun ω : ℝ ↦ Real.sqrt (4 * (α - 1) * α / u ω ^ 2 + 1))
        Filter.atTop (nhds (Real.sqrt (0 + 1))) :=
      (hinv_u2.add_const (1 : ℝ)).sqrt
    have h2 : Filter.Tendsto q Filter.atTop
        (nhds ((1 / (2 * (α - 1))) * (1 + Real.sqrt (0 + 1)))) :=
      (h1.const_add (1 : ℝ)).const_mul (1 / (2 * (α - 1)))
    have hval : (1 / (2 * (α - 1))) * (1 + Real.sqrt (0 + 1)) = 1 / (α - 1) := by
      rw [zero_add, Real.sqrt_one]
      field_simp [hα1_ne]
      ring
    rwa [hval] at h2
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds (1 / (α - 1) ^ 2)) := by
    have h1 : Filter.Tendsto (fun ω : ℝ ↦ q ω / (α - 1)) Filter.atTop
        (nhds ((1 / (α - 1)) / (α - 1))) :=
      hq_tend.div_const (α - 1)
    have h2 : Filter.Tendsto (fun ω : ℝ ↦ 1 / ((α - 1) * u ω ^ 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (hu2_tend.const_mul_atTop hα1)
    have h3 := h1.add h2
    have hval : (1 / (α - 1)) / (α - 1) + 0 = 1 / (α - 1) ^ 2 := by
      field_simp [hα1_ne]
      ring
    rwa [hval] at h3
  have hev : ∀ᶠ ω : ℝ in Filter.atTop,
      finiteOmegaRsAction α κ ω (finiteOmegaOptimalD α κ ω) =
        -(1 / 2 : ℝ) * Real.log ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * r ω) +
          α * Real.log (Γ * (1 + q ω)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    have hωα : 0 < ω ^ α := Real.rpow_pos_of_pos hω α
    have hu_pos : 0 < u ω := by
      simp only [u]
      positivity
    have hu_ne : u ω ≠ 0 := ne_of_gt hu_pos
    have hR_factor : R ω = u ω * Real.sqrt (4 * (α - 1) * α / u ω ^ 2 + 1) := by
      simp only [R]
      have hins : 4 * (α - 1) * α + u ω ^ 2 = u ω ^ 2 * (4 * (α - 1) * α / u ω ^ 2 + 1) := by
        field_simp [hu_ne]
      rw [hins, Real.sqrt_mul (sq_nonneg (u ω)), Real.sqrt_sq (le_of_lt hu_pos)]
    have hsqrt_γ :
        Real.sqrt (4 * (α - 1) * α * γ ^ 2 + ω ^ (2 * α) * Γ ^ 2) = γ * R ω := by
      have hω2α : ω ^ (2 * α) = (ω ^ α) ^ 2 := by
        rw [← Real.rpow_natCast (ω ^ α) 2, ← Real.rpow_mul (le_of_lt hω)]
        push_cast
        congr 1
        ring
      have hins : 4 * (α - 1) * α * γ ^ 2 + ω ^ (2 * α) * Γ ^ 2 =
          γ ^ 2 * (4 * (α - 1) * α + u ω ^ 2) := by
        rw [hω2α]
        simp only [u]
        field_simp [hγ_ne]
      rw [hins, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq (le_of_lt hγ)]
    have hd_u : finiteOmegaOptimalD α κ ω =
        1 / (α - 1) + u ω * (u ω + R ω) / (2 * (α - 1) ^ 2) := by
      rw [finiteOmegaOptimalD_def]
      change 1 / (α - 1) + (Γ * ω ^ α) / (2 * (α - 1) ^ 2 * γ ^ 2) *
        (Γ * ω ^ α + Real.sqrt (4 * (α - 1) * α * γ ^ 2 + ω ^ (2 * α) * Γ ^ 2)) = _
      rw [hsqrt_γ]
      simp only [u]
      field_simp [hγ_ne, hα1_ne]
    have hq_rel : ((α - 1) * finiteOmegaOptimalD α κ ω - 1) / u ω ^ 2 = q ω := by
      rw [hd_u, hR_factor]
      simp only [q]
      field_simp [hα1_ne, hu_ne]
      ring
    have hr_rel : finiteOmegaOptimalD α κ ω = u ω ^ 2 * r ω := by
      simp only [r, ← hq_rel]
      field_simp [hα1_ne, hu_ne]
      ring
    have hquad := @finiteOmegaOptimalD_quad_rel α κ ω hα hω
    have hinner : ω * Γ + ω ^ (1 - α) * Real.sqrt (1 + finiteOmegaOptimalD α κ ω) * γ =
        ω * (Γ * (1 + q ω)) := by
      have hωpow : ω ^ (1 - α) = ω / ω ^ α := by
        rw [Real.rpow_sub hω, Real.rpow_one]
      have hsqrt_d : Real.sqrt (1 + finiteOmegaOptimalD α κ ω) =
          ((α - 1) * finiteOmegaOptimalD α κ ω - 1) / u ω := by
        change Real.sqrt (1 + finiteOmegaOptimalD α κ ω) =
          ((α - 1) * finiteOmegaOptimalD α κ ω - 1) / (Γ * ω ^ α / γ)
        have hquad' : (α - 1) * finiteOmegaOptimalD α κ ω - 1 =
            (Γ * ω ^ α / γ) * Real.sqrt (1 + finiteOmegaOptimalD α κ ω) := hquad
        rw [hquad']
        field_simp [hΓ_ne, ne_of_gt hωα, hγ_ne]
      rw [hωpow, hsqrt_d, ← hq_rel]
      simp only [u]
      field_simp [hΓ_ne, ne_of_gt hωα, hγ_ne, hω_ne]
    have hd_log : finiteOmegaOptimalD α κ ω / (2 * Real.pi) =
        (ω ^ α) ^ 2 * ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * r ω) := by
      rw [hr_rel]
      simp only [u]
      field_simp [hγ_ne]
    have hr_pos : 0 < r ω := by
      have hd_pos : 0 < finiteOmegaOptimalD α κ ω := finiteOmegaOptimalD_pos hα hω
      rw [hr_rel] at hd_pos
      exact pos_of_mul_pos_right hd_pos (sq_nonneg (u ω))
    have h1q_pos : 0 < 1 + q ω := by
      simp only [q]
      have hsq : 0 ≤ Real.sqrt (4 * (α - 1) * α / u ω ^ 2 + 1) := Real.sqrt_nonneg _
      positivity
    rw [finiteOmegaRsAction_def]
    change -(1 / 2 : ℝ) * Real.log (finiteOmegaOptimalD α κ ω / (2 * Real.pi)) +
        α * Real.log (ω * Γ + ω ^ (1 - α) * Real.sqrt (1 + finiteOmegaOptimalD α κ ω) * γ) = _
    rw [hd_log, hinner,
      Real.log_mul (ne_of_gt (sq_pos_of_pos hωα)) (ne_of_gt (by positivity)),
      Real.log_pow, Real.log_mul hω_ne (ne_of_gt (mul_pos hΓ h1q_pos)),
      Real.log_rpow hω α]
    push_cast
    ring
  have hlim_tot : Filter.Tendsto
      (fun ω : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * r ω) +
        α * Real.log (Γ * (1 + q ω)))
      Filter.atTop
      (nhds (-(1 / 2 : ℝ) * Real.log ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * (1 / (α - 1) ^ 2)) +
        α * Real.log (Γ * (1 + 1 / (α - 1))))) := by
    have hlog1 : Filter.Tendsto
        (fun ω : ℝ ↦ Real.log ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * r ω))
        Filter.atTop (nhds (Real.log ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * (1 / (α - 1) ^ 2)))) :=
      (hr_tend.const_mul _).log (ne_of_gt (by positivity))
    have hlog2 : Filter.Tendsto
        (fun ω : ℝ ↦ Real.log (Γ * (1 + q ω)))
        Filter.atTop (nhds (Real.log (Γ * (1 + 1 / (α - 1))))) :=
      ((hq_tend.const_add (1 : ℝ)).const_mul Γ).log (ne_of_gt (by positivity))
    exact (hlog1.const_mul (-(1 / 2 : ℝ))).add (hlog2.const_mul α)
  have hlimit_eq :
      -(1 / 2 : ℝ) * Real.log ((Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * (1 / (α - 1) ^ 2)) +
        α * Real.log (Γ * (1 + 1 / (α - 1))) = annealedEntropy α κ := by
    have harg1 : (Γ ^ 2 / (2 * Real.pi * γ ^ 2)) * (1 / (α - 1) ^ 2) =
        (Γ / (Real.sqrt (2 * Real.pi) * γ * (α - 1))) ^ 2 := by
      have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hγ_ne, hα1_ne, hsqrt_ne]
      rw [hsq]
    have harg2 : Γ * (1 + 1 / (α - 1)) = Γ * α / (α - 1) := by
      field_simp [hα1_ne]
      ring
    rw [harg1, harg2, Real.log_pow,
      Real.log_div hΓ_ne (by positivity),
      Real.log_mul (by positivity) hα1_ne,
      Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) hγ_ne,
      Real.log_div (ne_of_gt (mul_pos hΓ hα_pos)) hα1_ne,
      Real.log_mul hΓ_ne (ne_of_gt hα_pos)]
    have hγ_log : Real.log γ = -Real.log (Real.sqrt (2 * Real.pi)) - (1 / 2 : ℝ) * κ ^ 2 := by
      simp only [γ, gaussianDensity_def, mul_one]
      rw [Real.log_mul (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
        (ne_of_gt (Real.exp_pos _)), Real.log_inv, Real.log_exp]
      ring
    rw [hγ_log, annealedEntropy_def]
    push_cast
    ring
  rw [hlimit_eq] at hlim_tot
  exact hlim_tot.congr' (hev.mono fun _ h ↦ h.symm)

attribute [nolint defsWithUnderscore]
  replicaOverlapMatrix replicaTransferPrefactor replicaEffectiveAction replicaDGAction
  finiteOmegaRsTransfer inscribedEffectiveAction finiteNAnnealedLogCount
  finiteOmegaRsAction finiteOmegaOptimalD

end Papers.arxiv_2510_12926

