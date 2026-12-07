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

public import Papers.arxiv_2509_23516.Defs
public import Papers.arxiv_2509_23516.DelayGershgorin
public import Papers.arxiv_2509_23516.Equilibrium
public import Papers.arxiv_2509_23516.HardwareSimulation
public import Papers.arxiv_2509_23516.LocalStability
public import Papers.arxiv_2509_23516.NetworkSpectrum
public import Papers.arxiv_2509_23516.ScalingGates
public import Papers.arxiv_2509_23516.StochasticResponse

/-!
# End-to-End Multi-Node NOS Network Synthesis and Joint Admissibility

This module connects the node equilibrium, local Jacobian Routh--Hurwitz stability, Perron-mode
block-Jacobian spectrum, per-link gated spectral attenuation, compound Poisson linearised variance,
dimensional scaling invariance, neuromorphic quantisation robustness, and discrete-time state-box
invariance theorems across `Papers.arxiv_2509_23516` under standard Lean axioms on a concrete
five-node undirected star topology inside the admissible parameter region of Table 4.

## Main declarations

- `Papers.arxiv_2509_23516.starFiveMatrix`, `isSymm_starFiveMatrix`,
  `isIrreducible_starFiveMatrix`, `perronRoot_starFiveMatrix`: canonical five-node hub-and-leaf
  star coupling matrix normalised to unit spectral radius $\rho(W) = 1$.
- `Papers.arxiv_2509_23516.starFive_table3_end_to_end_synthesis`,
  `starFive_table3_coupled_guarantees`, `existsUnique_starFive_table3_coupled_guarantees`,
  `starFive_table3_stochastic_attenuation`:
  unconditional intended-domain synthesis theorems verifying unique subthreshold equilibrium
  $(v^*, u^*) \in (0, 1] \times \mathbb{R}$, positive operational and network margins, single-node
  and $10 \times 10$ block-Jacobian Hurwitz stability, link-gate margin enlargement,
  positive-damping closed-form stochastic output variance, parameter-lever attenuation, and
  near-margin blowup, dimensional rescaling invariance, scalar and two-sided matrix quantised
  stability, and discrete forward-Euler box invariance.
- `Papers.arxiv_2509_23516.starFive_table3_sim_network_run`,
  `starFive_table3_sim_network_run_invariants`: single- and multi-step Algorithm 1 (`L2280`)
  state-box invariance, edge delay-buffer length invariance, and $2$-tick causal spike delivery.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`):
  Sections 2, 3, and 4.1, Table 4 (`L698`--`730`), Lemma 1 (`L1538`), Corollary 1.1 (`L1608`),
  Appendix G (`L1110`--`1129`), Lemma 2 (`L2001`), Corollary 2.1 (`L2025`), and Algorithm 1
  (`L2280`).

## Formalization notes

See `## Formalization Notes` in `README.md` for statement repairs and counterexamples across the
formalization (notably Items 1, 4, 5, and 6 used in the Table 4 equilibrium, stochastic response,
rescaling, and quantised-margin synthesis here).
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Topology
open scoped Matrix Topology

/-- Five-node undirected hub-and-leaf star coupling matrix $W \in M_5(\mathbb{R})$ with hub `0`
connected to four leaves `1, 2, 3, 4` by weight $1/2$, normalised so $\rho(W) = 1$. -/
noncomputable def starFiveMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then (1 / 2 : ℝ) else 0

theorem starFiveMatrix_eq :
    starFiveMatrix = Matrix.of fun i j : Fin 5 ↦
      if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then (1 / 2 : ℝ) else 0 := by rfl

@[simp]
theorem starFiveMatrix_apply (i j : Fin 5) :
    starFiveMatrix i j =
      if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then (1 / 2 : ℝ) else 0 := by rfl

/-- Entrywise nonnegativity of `starFiveMatrix`. -/
theorem starFiveMatrix_nonneg (i j : Fin 5) : 0 ≤ starFiveMatrix i j := by
  rw [starFiveMatrix_apply]
  split_ifs <;> norm_num

/-- Zero diagonal of `starFiveMatrix`. -/
theorem starFiveMatrix_diag_zero (i : Fin 5) : starFiveMatrix i i = 0 := by
  simp [starFiveMatrix_apply]

/-- Symmetry of the undirected five-node star coupling matrix. -/
theorem isSymm_starFiveMatrix : starFiveMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, starFiveMatrix_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- Hub-localised positive Perron eigenvector $(1, 1/2, 1/2, 1/2, 1/2)$ of `starFiveMatrix`. -/
noncomputable def starFivePerronVec : Fin 5 → ℝ :=
  fun i ↦ if i = 0 then 1 else 1 / 2

theorem starFivePerronVec_eq :
    starFivePerronVec = fun i : Fin 5 ↦ if i = 0 then (1 : ℝ) else 1 / 2 := by rfl

/-- Positivity of every entry of `starFivePerronVec`. -/
theorem starFivePerronVec_pos (i : Fin 5) : 0 < starFivePerronVec i := by
  rw [starFivePerronVec_eq]
  dsimp only
  split_ifs <;> norm_num

/-- Right Perron eigenpair identity $W_{\mathrm{star}} \phi = 1 \cdot \phi$. -/
theorem mulVec_starFiveMatrix_perronVec :
    starFiveMatrix *ᵥ starFivePerronVec = (1 : ℝ) • starFivePerronVec := by
  ext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, starFivePerronVec_eq]

/-- Irreducibility of the five-node undirected star coupling matrix. -/
theorem isIrreducible_starFiveMatrix : starFiveMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess starFiveMatrix_nonneg]
  intro i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      refine ⟨2, by norm_num, ?_⟩
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_five]
      norm_num
    · exact Matrix.hasAccess_of_pos (by simp [hj])
  · by_cases hj : j = 0
    · subst hj
      exact Matrix.hasAccess_of_pos (by simp [hi])
    · refine ⟨2, by norm_num, ?_⟩
      have hpos : (0 : ℝ) < starFiveMatrix i 0 * starFiveMatrix 0 j := by
        simp [hi, hj]
      have hle : starFiveMatrix i 0 * starFiveMatrix 0 j ≤
          ∑ k : Fin 5, starFiveMatrix i k * starFiveMatrix k j :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg (starFiveMatrix_nonneg i k)
          (starFiveMatrix_nonneg k j)) (Finset.mem_univ 0)
      simpa [pow_two, Matrix.mul_apply] using lt_of_lt_of_le hpos hle

/-- Unit spectral radius $\rho(W_{\mathrm{star}}) = 1$ of `starFiveMatrix`. -/
theorem perronRoot_starFiveMatrix : Matrix.perronRoot starFiveMatrix = 1 :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec isIrreducible_starFiveMatrix (by norm_num)
    starFivePerronVec_pos mulVec_starFiveMatrix_perronVec

private theorem fSatDerivMax_seven_tenths_two_lt :
    fSatDerivMax (7 / 10) 2 < 7 / 20 := by
  rw [fSatDerivMax_eq]
  have hsqrt6 : Real.sqrt 3 / Real.sqrt 2 < 13 / 10 := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ h2]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  have hrew : 3 * Real.sqrt 3 / 8 * ((7 / 10) / Real.sqrt 2) =
      (21 / 80) * (Real.sqrt 3 / Real.sqrt 2) := by ring
  rw [hrew]
  linarith

/-- End-to-end admissibility and equilibrium uniqueness inside Table 4: at
$(\alpha, \kappa, \beta, \gamma, \lambda, \chi, a, b, \mu, I^*) =
(7/10, 2, 1/10, 1/10, 1/5, 1/20, 1, 6/5, 1/5, 1/10)$ with $v_{\mathrm{rest}} = 0$, all parameters
lie inside Table 4, the operational margin is strictly positive, and each node admits a unique
subthreshold equilibrium $(v^*, u^*)$ with $v^* \in [0, 1]$. -/
theorem starFive_table3_end_to_end_synthesis :
    let α : ℝ := 7 / 10
    let κ : ℝ := 2
    let β : ℝ := 1 / 10
    let γ : ℝ := 1 / 10
    let lam : ℝ := 1 / 5
    let χ : ℝ := 1 / 20
    let vRest : ℝ := 0
    let a : ℝ := 1
    let b : ℝ := 6 / 5
    let μ : ℝ := 1 / 5
    let IStar : ℝ := 1 / 10
    (α ∈ Set.Icc (2 / 5 : ℝ) 1 ∧ κ ∈ ({1 / 2, 2} : Set ℝ) ∧
      β ∈ Set.Icc (-1 / 10 : ℝ) (4 / 5) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / 20) ∧
      lam ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧ χ ∈ Set.Icc (0 : ℝ) (2 / 25) ∧
      a ∈ Set.Icc (3 / 5 : ℝ) (9 / 5) ∧ b ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧
      μ ∈ Set.Icc (0 : ℝ) (7 / 20) ∧ IStar ∈ Set.Icc (2 / 25 : ℝ) (4 / 25)) ∧
    0 < opMargin α (nosLinSlope β lam χ a b μ) γ IStar ∧
    ∃! p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      nosVDrift α κ β γ lam χ vRest IStar p.1 p.2 = 0 ∧
      nosUDrift a b μ p.1 p.2 = 0 := by
  dsimp only
  have hdom : fSatDerivMax (7 / 10) 2 + 1 / 10 < 1 / 5 + 1 / 20 + 1 * (6 / 5) / (1 + 1 / 5) := by
    linarith [fSatDerivMax_seven_tenths_two_lt]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩
  · rw [opMargin_eq, nosLinSlope_eq]
    norm_num
  · refine existsUnique_steadyState_Icc_of_repaired_cor (by norm_num) (by norm_num) (by norm_num)
      hdom (by rw [nosConstDrive_eq]; norm_num) ?_
    rw [nosEqMap_eq, fSat_eq, nosLinSlope_eq, nosConstDrive_eq]
    norm_num

/-- Coupled spectral, stochastic, rescaled, quantised, and discrete-simulator guarantees at any
subthreshold equilibrium $v^* \in (0, 1]$ of the Table 4 five-node star network. -/
theorem starFive_table3_coupled_guarantees {vStar uStar : ℝ}
    (hvStar : vStar ∈ Set.Ioc (0 : ℝ) 1)
    (hV0 : nosVDrift (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 (1 / 10) vStar uStar = 0)
    (hU0 : nosUDrift 1 (6 / 5) (1 / 5) vStar uStar = 0)
    (kGate θGate : ℝ) (qLink : Fin 5 → Fin 5 → ℝ) (vInit uInit ξNoise : ℝ) :
    let dBar := nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20)
    let ρW := Matrix.perronRoot starFiveMatrix
    let gate := fun i j : Fin 5 ↦ linkLogisticGate kGate θGate (qLink i j)
    0 < netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5) (1 / 2) ρW vStar ∧
    (nosNodeJacobian dBar 1 (6 / 5) (1 / 5)).IsHurwitzStable ∧
    (nosBlockJacobian (fun _ : Fin 5 ↦ dBar) ((1 / 2 : ℝ) • starFiveMatrix)
      1 (6 / 5) (1 / 5)).IsHurwitzStable ∧
    0 < netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5) (1 / 2)
      (Matrix.perronRoot (effWeight starFiveMatrix gate)) vStar ∧
    0 < nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) 20 (1 / 4) 1 ∧
    ((1 / 2 * 5 : ℝ) * ρW + fSatDeriv (7 / 10 * 5 * 1) (2 * 1 ^ 2) vStar <
      netDrainGen (1 * 5) (1 / 10 * 5) (1 / 5 * 5) (1 / 20 * 5) (1 * 5) (6 / 5) (1 / 5 * 5)) ∧
    ((1 / 2 * (1 + 1 / 20)) * (ρW * (1 + 1 / 20)) +
      fSatDeriv (7 / 10) 2 vStar * (1 + 1 / 20) + 0 <
      netDrain (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5)) ∧
    nosSimPostV (1 / 10) 5 1 (3 / 5) (1 / 20) ξNoise
      (nosEulerClampV 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1 (1 / 10) vInit uInit) ∈
        Set.Icc (0 : ℝ) 1 ∧
    uStar = vStar := by
  dsimp only
  have huEq : uStar = vStar := by
    have h := (nosSteadyState_iff_nosEqMap (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 (1 / 10)
      1 (6 / 5) (1 / 5) vStar uStar (by norm_num)).mp ⟨hV0, hU0⟩
    linarith [h.1]
  have hf_lt : fSatDeriv (7 / 10) 2 vStar < 7 / 20 :=
    lt_of_le_of_lt (fSatDeriv_le_fSatDerivMax (by norm_num) (by norm_num) vStar)
      fSatDerivMax_seven_tenths_two_lt
  have hf_nn : 0 ≤ fSatDeriv (7 / 10) 2 vStar :=
    fSatDeriv_nonneg (by norm_num) (by norm_num) hvStar.1.le
  have hρ : Matrix.perronRoot starFiveMatrix = 1 := perronRoot_starFiveMatrix
  have hdBar_lt : nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20) < 1 / 5 := by
    rw [nosDamping_eq]; linarith
  have hT_neg : nosNodeTrace (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20))
      1 (1 / 5) < 0 := by
    rw [nosNodeTrace_eq]; linarith
  have hΔ_pos : 0 < nosNodeDet (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20))
      1 (6 / 5) (1 / 5) := by
    rw [nosNodeDet_eq]; nlinarith
  have hMargin_gt : (3 / 10 : ℝ) < netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5)
      (1 / 5) (1 / 2) (Matrix.perronRoot starFiveMatrix) vStar := by
    rw [netMargin_eq, netDrain_eq, hρ]; linarith
  have hkStar_gt : (1 / 2 : ℝ) * Matrix.perronRoot starFiveMatrix <
      kStar (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20))
        1 (6 / 5) (1 / 5) := by
    rw [hρ, kStar_eq]
    exact lt_min (by linarith) (by linarith)
  refine ⟨by linarith, (isHurwitzStable_nosNodeJacobian_iff _ _ _ _).mpr ⟨hT_neg, hΔ_pos⟩,
    (isHurwitzStable_nosBlockJacobian_iff_of_isSymm starFiveMatrix_nonneg isSymm_starFiveMatrix
      (by norm_num) (by norm_num)).mpr hkStar_gt, ?_,
    nosLinearOutputVar_pos hT_neg hΔ_pos (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, huEq⟩
  · have hle := netMargin_le_netMargin_effWeight (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5)
      (1 / 5) (g := 1 / 2) (by norm_num) starFiveMatrix_nonneg
      (fun i j ↦ linkLogisticGate_mem_Icc kGate θGate (qLink i j)) vStar
    linarith
  · rw [threshold_proxy_rescale_iff (by norm_num) (by norm_num)]
    rw [one_mul, netDrainGen_eq, hρ]
    linarith
  · exact quantised_stability_of_repaired_nm_margin
      (g := 1 / 2) (ρW := Matrix.perronRoot starFiveMatrix)
      (δf := 1 / 20) (δW := 1 / 20) (δg := 1 / 20)
      (εLut := 0) (meanAbsVC := 0)
      (fHat := fSatDeriv (7 / 10) 2 vStar * (1 + 1 / 20))
      (gHat := 1 / 2 * (1 + 1 / 20))
      (ρWHat := Matrix.perronRoot starFiveMatrix * (1 + 1 / 20))
      (lutShift := 0)
      (by norm_num) (by norm_num) (by rw [hρ]; norm_num) le_rfl le_rfl le_rfl (by norm_num)
      (by rw [hρ] at hMargin_gt ⊢; linarith)
  · exact nosSimPostV_nosEulerClampV_mem_Icc (by norm_num) ⟨by norm_num, by norm_num⟩
      (by norm_num) _ _ _ _ _ _ _ _ _ _ _ _

/-- Unconditional end-to-end Table 4 synthesis on the five-node star network: without assuming an
equilibrium in advance, there exists a unique subthreshold equilibrium $(v^*, u^*)$ with
$v^* \in (0, 1]$, and at that equilibrium all coupled spectral, stochastic, rescaling, scalar
quantised, discrete forward-Euler, and two-sided matrix quantised stability guarantees (via
`quantised_stability_of_repaired_nm_margin_of_abs` for $\widehat{W} = \frac{21}{20} W$ and
$\varepsilon_{\mathrm{LUT}} = 1/100$) hold simultaneously. -/
theorem existsUnique_starFive_table3_coupled_guarantees
    (kGate θGate : ℝ) (qLink : Fin 5 → Fin 5 → ℝ) (vInit uInit ξNoise : ℝ) :
    (∃! p : ℝ × ℝ, p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧
      nosVDrift (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 (1 / 10) p.1 p.2 = 0 ∧
      nosUDrift 1 (6 / 5) (1 / 5) p.1 p.2 = 0) ∧
    (∀ vStar uStar : ℝ,
      vStar ∈ Set.Ioc (0 : ℝ) 1 →
      nosVDrift (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 (1 / 10) vStar uStar = 0 →
      nosUDrift 1 (6 / 5) (1 / 5) vStar uStar = 0 →
      let dBar := nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20)
      let ρW := Matrix.perronRoot starFiveMatrix
      let gate := fun i j : Fin 5 ↦ linkLogisticGate kGate θGate (qLink i j)
      let WHat : Matrix (Fin 5) (Fin 5) ℝ := (21 / 20 : ℝ) • starFiveMatrix
      let gHat : ℝ := (1 / 2 : ℝ) * (1 + 1 / 20)
      let fHat : ℝ := fSatDeriv (7 / 10) 2 vStar * (1 + 1 / 20)
      0 < netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5) (1 / 2) ρW vStar ∧
      (nosNodeJacobian dBar 1 (6 / 5) (1 / 5)).IsHurwitzStable ∧
      (nosBlockJacobian (fun _ : Fin 5 ↦ dBar) ((1 / 2 : ℝ) • starFiveMatrix)
        1 (6 / 5) (1 / 5)).IsHurwitzStable ∧
      0 < netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5) (1 / 2)
        (Matrix.perronRoot (effWeight starFiveMatrix gate)) vStar ∧
      0 < nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) 20 (1 / 4) 1 ∧
      ((1 / 2 * 5 : ℝ) * ρW + fSatDeriv (7 / 10 * 5 * 1) (2 * 1 ^ 2) vStar <
        netDrainGen (1 * 5) (1 / 10 * 5) (1 / 5 * 5) (1 / 20 * 5) (1 * 5) (6 / 5) (1 / 5 * 5)) ∧
      ((1 / 2 * (1 + 1 / 20)) * (ρW * (1 + 1 / 20)) +
        fSatDeriv (7 / 10) 2 vStar * (1 + 1 / 20) + 0 <
        netDrain (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5)) ∧
      nosSimPostV (1 / 10) 5 1 (3 / 5) (1 / 20) ξNoise
        (nosEulerClampV 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1 (1 / 10)
          vInit uInit) ∈ Set.Icc (0 : ℝ) 1 ∧
      uStar = vStar ∧
      gHat * Matrix.perronRoot WHat + fHat + (1 / 100 : ℝ) <
        netDrain (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, ⟨hpIcc, hpV, hpU⟩, hpUniq⟩ := starFive_table3_end_to_end_synthesis.2.2
    have hp0 : p.1 ≠ 0 := by
      intro h0
      have hmap := ((nosSteadyState_iff_nosEqMap (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0
        (1 / 10) 1 (6 / 5) (1 / 5) p.1 p.2 (by norm_num)).mp ⟨hpV, hpU⟩).2
      rw [h0, nosEqMap_zero, nosConstDrive_eq] at hmap
      norm_num at hmap
    refine ⟨p, ⟨⟨lt_of_le_of_ne hpIcc.1 hp0.symm, hpIcc.2⟩, hpV, hpU⟩, ?_⟩
    rintro q ⟨hqIoc, hqV, hqU⟩
    exact hpUniq q ⟨Set.Ioc_subset_Icc_self hqIoc, hqV, hqU⟩
  · intro vStar uStar hvStar hV0 hU0 dBar ρW gate WHat gHat fHat
    have hcoup := starFive_table3_coupled_guarantees hvStar hV0 hU0 kGate θGate qLink
      vInit uInit ξNoise
    dsimp only at hcoup
    refine ⟨hcoup.1, hcoup.2.1, hcoup.2.2.1, hcoup.2.2.2.1, hcoup.2.2.2.2.1,
      hcoup.2.2.2.2.2.1, hcoup.2.2.2.2.2.2.1, hcoup.2.2.2.2.2.2.2.1,
      hcoup.2.2.2.2.2.2.2.2, ?_⟩
    have hf_nn : 0 ≤ fSatDeriv (7 / 10) 2 vStar :=
      fSatDeriv_nonneg (by norm_num) (by norm_num) hvStar.1.le
    have hf_lt : fSatDeriv (7 / 10) 2 vStar < 7 / 20 :=
      lt_of_le_of_lt (fSatDeriv_le_fSatDerivMax (by norm_num) (by norm_num) vStar)
        fSatDerivMax_seven_tenths_two_lt
    have hρ : Matrix.perronRoot starFiveMatrix = 1 := perronRoot_starFiveMatrix
    have hfAbs : |fHat - fSatDeriv (7 / 10) 2 vStar| ≤
        (1 / 20 : ℝ) * fSatDeriv (7 / 10) 2 vStar := by
      dsimp [fHat]
      rw [show fSatDeriv (7 / 10) 2 vStar * (1 + 1 / 20) - fSatDeriv (7 / 10) 2 vStar =
          (1 / 20 : ℝ) * fSatDeriv (7 / 10) 2 vStar by ring,
        abs_of_nonneg (mul_nonneg (by norm_num) hf_nn)]
    have hgAbs : |gHat - 1 / 2| ≤ (1 / 20 : ℝ) * (1 / 2) := by
      dsimp [gHat]
      norm_num
    have hWAbs : |Matrix.perronRoot WHat - Matrix.perronRoot starFiveMatrix| ≤
        (1 / 20 : ℝ) * Matrix.perronRoot starFiveMatrix := by
      dsimp [WHat]
      rw [perronRoot_smul_of_nonneg (by norm_num) starFiveMatrix_nonneg, hρ]
      norm_num
    have hMargin : fSatDeriv (7 / 10) 2 vStar * (1 / 20) +
        (1 / 2 : ℝ) * Matrix.perronRoot starFiveMatrix *
          (1 / 20 + 1 / 20 + 1 / 20 * (1 / 20)) +
        (1 / 100 : ℝ) * Matrix.perronRoot starFiveMatrix * 1 <
        netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5) (1 / 2)
          (Matrix.perronRoot starFiveMatrix) vStar := by
      have hnet : (3 / 10 : ℝ) < netMargin (7 / 10) 2 (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5)
          (1 / 5) (1 / 2) 1 vStar := by
        rw [netMargin_eq, netDrain_eq]
        linarith
      rw [hρ]
      linarith
    exact quantised_stability_of_repaired_nm_margin_of_abs (by norm_num) (by norm_num)
      hfAbs hgAbs hWAbs (by rw [hρ]; norm_num) hMargin

/-- Coupled Algorithm 1 (`L2280`) simulation instantiation on the five-node star network
with Table 4 parameters ($c = 1/10$, $r_{\mathrm{reset}} = 5$, $d = 1/5$, $v_{\mathrm{th}} = 3/5$,
$2$-tick edge delay buffers): one coupled network step preserves $[0, 1] \times [0, 6/5]$ and all
$25$ buffer lengths, and multi-step execution delivers every emitted spike after $2$ ticks. -/
theorem starFive_table3_sim_network_run
    (v₀ u₀ : Fin 5 → ℝ) (gate : ℕ → Fin 5 → Fin 5 → ℝ) (η ξ : ℕ → Fin 5 → ℝ)
    (j i : Fin 5) (t : ℕ) :
    let st₀ : NosSimState (Fin 5) :=
      { v := v₀, u := u₀, buf := fun _ _ ↦ List.replicate 2 0 }
    let st₁ := nosSimNetworkStep 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1
      1 (6 / 5) (1 / 5) 0 1 (1 / 10) 5 (1 / 5) (3 / 5) (1 / 20)
      starFiveMatrix (gate 0) (η 0) (ξ 0) st₀
    ((∀ k : Fin 5, st₁.v k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin 5, st₁.u k ∈ Set.Icc (0 : ℝ) (6 / 5)) ∧
      (∀ p q : Fin 5, (st₁.buf p q).length = 2)) ∧
    delayBufPop ((nosSimNetworkRun 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1
      1 (6 / 5) (1 / 5) 0 1 (1 / 10) 5 (1 / 5) (3 / 5) (1 / 20)
      starFiveMatrix gate η ξ st₀ (t + 2)).buf j i) =
      nosSimSpikeVec 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1 (3 / 5) (1 / 20)
        starFiveMatrix (gate t) (η t) (ξ t)
        (nosSimNetworkRun 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1
          1 (6 / 5) (1 / 5) 0 1 (1 / 10) 5 (1 / 5) (3 / 5) (1 / 20)
          starFiveMatrix gate η ξ st₀ t) j := by
  intro st₀ st₁
  refine ⟨?_, delayBufPop_nosSimNetworkRun_add_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    gate η ξ (by norm_num) rfl t⟩
  have hinv := nosSimNetworkStep_invariants (L := fun _ _ : Fin 5 ↦ 2) (st := st₀)
    (vRest := 0) (vMax := 1) (c := 1 / 10) (rReset := 5) (dt := 1)
    (α := 7 / 10) (κ := 2) (β := 1 / 10) (γ := 1 / 10) (lam := 1 / 5) (χ := 1 / 20)
    (a := 1) (b := 6 / 5) (μ := 1 / 5) (uMin := 0) (uMax := 1) (d := 1 / 5)
    (vTh := 3 / 5) (σ := 1 / 20)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    starFiveMatrix (gate 0) (η 0) (ξ 0) (fun _ _ ↦ ⟨by norm_num, List.length_replicate⟩)
  dsimp only at hinv
  rwa [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at hinv

/-- Multi-step Algorithm 1 (`L2280`) simulation invariants on the five-node star network
with Table 4 parameters: across all ticks `t : ℕ`, every edge buffer keeps length $2$, every
post-step state lies in $[0, 1] \times [0, 6/5]$, and every emitted spike is delivered after
$2$ ticks. -/
theorem starFive_table3_sim_network_run_invariants
    (v₀ u₀ : Fin 5 → ℝ) (gate : ℕ → Fin 5 → Fin 5 → ℝ) (η ξ : ℕ → Fin 5 → ℝ) :
    let st₀ : NosSimState (Fin 5) :=
      { v := v₀, u := u₀, buf := fun _ _ ↦ List.replicate 2 0 }
    let run := nosSimNetworkRun 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1
      1 (6 / 5) (1 / 5) 0 1 (1 / 10) 5 (1 / 5) (3 / 5) (1 / 20)
      starFiveMatrix gate η ξ st₀
    (∀ t : ℕ, ∀ p q : Fin 5, ((run t).buf p q).length = 2) ∧
    (∀ t : ℕ,
      (∀ k : Fin 5, (run (t + 1)).v k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin 5, (run (t + 1)).u k ∈ Set.Icc (0 : ℝ) (6 / 5))) ∧
    (∀ t : ℕ, ∀ j i : Fin 5,
      delayBufPop ((run (t + 2)).buf j i) =
        nosSimSpikeVec 1 (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 1 (3 / 5) (1 / 20)
          starFiveMatrix (gate t) (η t) (ξ t) (run t) j) := by
  intro st₀ run
  have hinv := nosSimNetworkRun_invariants (L := fun _ _ : Fin 5 ↦ 2) (st₀ := st₀)
    (vRest := 0) (vMax := 1) (c := 1 / 10) (rReset := 5) (dt := 1)
    (α := 7 / 10) (κ := 2) (β := 1 / 10) (γ := 1 / 10) (lam := 1 / 5) (χ := 1 / 20)
    (a := 1) (b := 6 / 5) (μ := 1 / 5) (uMin := 0) (uMax := 1) (d := 1 / 5)
    (vTh := 3 / 5) (σ := 1 / 20)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    starFiveMatrix gate η ξ (fun _ _ ↦ ⟨by norm_num, List.length_replicate⟩)
  rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at hinv
  exact ⟨hinv.1, hinv.2, fun t j i ↦
    delayBufPop_nosSimNetworkRun_add_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      gate η ξ (by norm_num) rfl t⟩

/-- Positive-damping stochastic response, closed-form $H_2$ variance, parameter-lever attenuation,
and near-margin blowup at the unique subthreshold equilibrium $(v^*, u^*)$ of the canonical
Table 4 five-node star network (`references.tex:1110-1129`). -/
theorem starFive_table3_stochastic_attenuation {vStar uStar : ℝ}
    (hvStar : vStar ∈ Set.Ioc (0 : ℝ) 1)
    (hV0 : nosVDrift (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0 (1 / 10) vStar uStar = 0)
    (hU0 : nosUDrift 1 (6 / 5) (1 / 5) vStar uStar = 0)
    {ν m2 τs : ℝ} (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    let dBar := nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20)
    let a₁ := -nosNodeTrace dBar 1 (1 / 5)
    let a₂ := nosNodeDet dBar 1 (6 / 5) (1 / 5)
    let α₀ := 1 / τs
    let D := a₂ + a₁ * α₀ + α₀ ^ 2
    (1 / 6 < vStar ∧ vStar < 1 / 5) ∧
    0 < dBar ∧
    nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) ν m2 τs =
      (ν * m2 / 2) *
        (1 / (a₁ * D) + (1 + 1 / 5 : ℝ) ^ 2 / (α₀ * a₂ * D) +
          (1 + 1 / 5 : ℝ) ^ 2 / (a₁ * a₂ * D)) ∧
    (∀ {dBar₂ : ℝ}, dBar₂ < dBar →
      nosLinearOutputVar dBar₂ 1 (6 / 5) (1 / 5) ν m2 τs <
        nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) ν m2 τs) ∧
    (∀ {lam₂ : ℝ}, 1 / 5 < lam₂ →
      nosLinearOutputVar (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) lam₂ (1 / 20))
        1 (6 / 5) (1 / 5) ν m2 τs <
        nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) ν m2 τs) ∧
    (∀ {χ₂ : ℝ}, 1 / 20 < χ₂ →
      nosLinearOutputVar (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) χ₂)
        1 (6 / 5) (1 / 5) ν m2 τs <
        nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) ν m2 τs) ∧
    (∀ {κ₂ : ℝ}, 2 < κ₂ →
      nosLinearOutputVar (nosDamping (fSatDeriv (7 / 10) κ₂ vStar) (1 / 10) (1 / 5) (1 / 20))
        1 (6 / 5) (1 / 5) ν m2 τs <
        nosLinearOutputVar dBar 1 (6 / 5) (1 / 5) ν m2 τs) ∧
    Tendsto (fun b' : ℝ ↦ nosLinearOutputVar dBar 1 b' (1 / 5) ν m2 τs)
      (𝓝[>] ((1 + 1 / 5 : ℝ) * dBar / 1)) atTop := by
  dsimp only
  set L := nosLinSlope (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5)
  set C := nosConstDrive (1 / 10) (1 / 20) 0 (1 / 10)
  have hmap := ((nosSteadyState_iff_nosEqMap (7 / 10) 2 (1 / 10) (1 / 10) (1 / 5) (1 / 20) 0
    (1 / 10) 1 (6 / 5) (1 / 5) vStar uStar (by norm_num)).mp ⟨hV0, hU0⟩).2
  have hanti : StrictAntiOn (nosEqMap (7 / 10) 2 L C) Set.univ := by
    refine strictAntiOn_nosEqMap_of_deriv_neg _ (by norm_num) convex_univ fun v _ ↦ ?_
    have hle := fSatDeriv_le_fSatDerivMax (by norm_num : (0 : ℝ) < 7 / 10)
      (by norm_num : (0 : ℝ) < 2) v
    dsimp [L]
    rw [nosLinSlope_eq]
    linarith [fSatDerivMax_seven_tenths_two_lt]
  have h16 : (0 : ℝ) < nosEqMap (7 / 10) 2 L C (1 / 6) := by
    dsimp [L, C]; rw [nosEqMap_eq, fSat_eq, nosLinSlope_eq, nosConstDrive_eq]; norm_num
  have h15 : nosEqMap (7 / 10) 2 L C (1 / 5) < 0 := by
    dsimp [L, C]; rw [nosEqMap_eq, fSat_eq, nosLinSlope_eq, nosConstDrive_eq]; norm_num
  have hv_lo : 1 / 6 < vStar := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact absurd (hanti (Set.mem_univ _) (Set.mem_univ _) hlt) (by linarith)
    · linarith
  have hv_hi : vStar < 1 / 5 := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact absurd (hanti (Set.mem_univ _) (Set.mem_univ _) hlt) (by linarith)
    · linarith
  have hf_gt : 3 / 20 < fSatDeriv (7 / 10) 2 vStar := by
    rw [fSatDeriv_eq, lt_div_iff₀ (by positivity)]
    have hsq : 1 + 2 * vStar ^ 2 < 27 / 25 := by nlinarith
    have hsq2 : (1 + 2 * vStar ^ 2) ^ 2 < (27 / 25 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hdBar_pos : 0 < nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20) := by
    rw [nosDamping_eq]; linarith
  have hf_lt : fSatDeriv (7 / 10) 2 vStar < 7 / 20 :=
    lt_of_le_of_lt (fSatDeriv_le_fSatDerivMax (by norm_num) (by norm_num) vStar)
      fSatDerivMax_seven_tenths_two_lt
  have hT_neg : nosNodeTrace (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20))
      1 (1 / 5) < 0 := by
    rw [nosNodeTrace_eq, nosDamping_eq]; linarith
  have hΔ_pos : 0 < nosNodeDet (nosDamping (fSatDeriv (7 / 10) 2 vStar) (1 / 10) (1 / 5) (1 / 20))
      1 (6 / 5) (1 / 5) := by
    rw [nosNodeDet_eq, nosDamping_eq]; nlinarith
  refine ⟨⟨hv_lo, hv_hi⟩, hdBar_pos,
    nosLinearOutputVar_eq_closedForm hT_neg hΔ_pos hτ,
    fun {_} hd ↦ nosLinearOutputVar_lt_of_dBar_lt hd hT_neg (by norm_num) hΔ_pos hν hm2 hτ,
    fun {_} hlam ↦ nosLinearOutputVar_nosDamping_lt_of_lam_lt hlam hT_neg (by norm_num) hΔ_pos
      hν hm2 hτ,
    fun {_} hχ ↦ nosLinearOutputVar_nosDamping_lt_of_chi_lt hχ hT_neg (by norm_num) hΔ_pos
      hν hm2 hτ,
    fun {_} hκ ↦ nosLinearOutputVar_nosDamping_lt_of_kappa_lt (by norm_num) (by norm_num) hκ
      hvStar.1 hT_neg (by norm_num) hΔ_pos hν hm2 hτ,
    tendsto_nosLinearOutputVar_b_atTop (by norm_num) (by norm_num) hT_neg hν hm2 hτ⟩

end Papers.arxiv_2509_23516

end
