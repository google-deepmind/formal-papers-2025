module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17950.HydrogenWave
public import Papers.arxiv_2502_17950.Regularity

/-!
# Hydrogen Ground State Witness & Counterexample to Unguarded Lemma 4.6

This module connects the explicit hydrogen $1s$ ground state
$\psi(x) = e^{-\|x\|}$ (`HydrogenWave.lean`, `CoulombEigenfunction.hydrogenGroundState`) to the
electronic Schrödinger equation and regularity theorems (`CoulombOp.lean`, `Regularity.lean`).

## Main declarations

* `Papers.arxiv_2502_17950.isWeakElectronicEigenfunction_hydrogenGroundState`: the hydrogen $1s$
  ground state satisfies the weak electronic Schrödinger equation `(1.1)` with $N = 1$, $K = 1$,
  $a_0 = 0$, $Z_0 = 1$, and $\lambda = -1/2 < 0$.
* `Papers.arxiv_2502_17950.isMomentumEigenfunction_hydrogenHatConf1`: the lifted momentum-space
  wave function `hydrogenHatConf1 ≠ 0` solves the momentum-space equation `(4.2)`, providing a
  genuine nonzero non-vacuity witness for the Main Theorem (`main_theorem_momentum_regularity`,
  `main_theorem_barron_regularity`).
* `Papers.arxiv_2502_17950.lemma4_5_counterexample_without_nonneg`: compiling counterexample
  showing that Lemma 4.6 (eq. `(4.11)`, `paper.tex:964–987`) is false without
  the nonnegativity hypothesis $0 \le \vartheta$ for every constant $C \in \mathbb{R}$, using the
  hydrogen ground state (`N = 1`, `K = 1`, `a = 0`, `Z = 1`, `λ = -1/2`, `Ω = 1`, `ϑ = -1`).

## Source correspondence

* `paper.tex`:
  * Section 1 (eqs. `(1.5)`–`(1.6)`) and Section 4 (`paper.tex:1055–1058`):
    `isWeakElectronicEigenfunction_hydrogenGroundState`,
    `isMomentumEigenfunction_hydrogenHatConf1`,
    `main_theorem_barron_regularity_hydrogen_witness`.
  * Section 4 (Lemma 4.6, eq. `(4.11)`, `paper.tex:964–987`):
    `lemma4_5_counterexample_without_nonneg` (see also `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Real Topology
open scoped ENNReal

/-! ### Hydrogen Ground State as an Electronic Eigenfunction -/

/-- The hydrogen $1s$ ground state `CoulombEigenfunction.hydrogenGroundState`
($x \mapsto e^{-\|x_0\|}$) satisfies the weak electronic Schrödinger equation with one
electron ($N = 1$), one nucleus of charge $Z_0 = 1$ at the origin ($a_0 = 0$), and eigenvalue
$\lambda = -1/2 < 0$. -/
theorem isWeakElectronicEigenfunction_hydrogenGroundState :
    IsWeakElectronicEigenfunction (N := 1) (K := 1)
      (fun _ ↦ 0) (fun _ ↦ 1) (-(1 / 2 : ℝ)) CoulombEigenfunction.hydrogenGroundState := by
  have hC := CoulombEigenfunction.isWeakCoulombEigenfunction_hydrogenGroundState
  rw [CoulombEigenfunction.isWeakCoulombEigenfunction_iff] at hC
  rw [isWeakElectronicEigenfunction_def]
  refine ⟨hC.1, fun φ hφ_cd hφ_cs ↦ ?_⟩
  have hEq := hC.2 φ hφ_cd hφ_cs
  have hpot : ∀ x : ConfSpace 1,
      CoulombEigenfunction.coulombPotential (N := 1) (M := 1) (fun _ ↦ 0) (fun _ ↦ 2) x =
        2 * CoulombEigenfunction.coulombPotential (N := 1) (M := 1) (fun _ ↦ 0) (fun _ ↦ 1) x := by
    intro x
    simp [CoulombEigenfunction.coulombPotential_def]
    ring
  have hV : ∫ x : ConfSpace 1,
      (CoulombEigenfunction.coulombPotential (N := 1) (M := 1) (fun _ ↦ 0) (fun _ ↦ 2) x : ℂ) *
        CoulombEigenfunction.hydrogenGroundState x * φ x =
      (2 : ℂ) * ∫ x : ConfSpace 1,
        (CoulombEigenfunction.coulombPotential (N := 1) (M := 1) (fun _ ↦ 0) (fun _ ↦ 1) x : ℂ) *
          CoulombEigenfunction.hydrogenGroundState x * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hpot x, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hV] at hEq
  have hhalf := congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) hEq
  push_cast at hhalf ⊢
  linear_combination hhalf

private theorem unitaryFourierL2_symm_hydrogenHatConf1_ae :
    ((unitaryFourierL2 (ConfSpace 1)).symm (weightedL2ToL2 zero_le_one hydrogenHatConf1) :
      ConfSpace 1 → ℂ) =ᵐ[volume] CoulombEigenfunction.hydrogenGroundState := by
  have hfun_l1 : Integrable (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) volume :=
    ((conf1EquivVec3.measurePreserving.integrable_comp_emb
      conf1EquivVec3.toHomeomorph.measurableEmbedding).mpr integrable_hydrogenHat3D).congr
      (Eventually.of_forall fun ω ↦ by simp only [Function.comp_apply, conf1EquivVec3_apply])
  have hfun_l2 : MemLp (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) 2 volume :=
    (Lp.memLp (weightedL2ToL2 zero_le_one hydrogenHatConf1)).ae_eq
      ((weightedL2ToL2_coeFn_ae zero_le_one hydrogenHatConf1).trans hydrogenHatConf1_coeFn_ae)
  have htoLp : hfun_l2.toLp (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) =
      weightedL2ToL2 zero_le_one hydrogenHatConf1 :=
    Lp.ext_iff.mpr (hfun_l2.coeFn_toLp.trans
      (hydrogenHatConf1_coeFn_ae.symm.trans
        (weightedL2ToL2_coeFn_ae zero_le_one hydrogenHatConf1).symm))
  rw [← htoLp]
  filter_upwards [unitaryFourierL2_symm_eq_unitaryFourierInv_ae hfun_l1 hfun_l2] with x hx
  rw [hx]
  have hinv_eq : unitaryFourierInv (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) x =
      unitaryFourierInv hydrogenHat3D (x 0) := by
    rw [unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourierInv_eq_unitaryFourier_neg]
    have hcomp : (fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0)) =
        hydrogenHat3D ∘ conf1EquivVec3 :=
      funext fun ω ↦ by simp only [Function.comp_apply, conf1EquivVec3_apply]
    rw [hcomp, unitaryFourier_comp_linearIsometry conf1EquivVec3, map_neg, conf1EquivVec3_apply]
  rw [hinv_eq, unitaryFourierInv_hydrogenHat3D (x 0), hydrogenWave3D_def,
    CoulombEigenfunction.hydrogenGroundState_apply]

/-- Non-vacuity witness for the momentum-space electronic Schrödinger equation:
the nonzero function `hydrogenHatConf1 ∈ WeightedL2 (ConfSpace 1) 1` satisfies
`IsMomentumEigenfunction (fun _ ↦ 0) (fun _ ↦ 1) (by norm_num : -(1 / 2 : ℝ) < 0)`. -/
theorem isMomentumEigenfunction_hydrogenHatConf1 :
    IsMomentumEigenfunction (N := 1) (K := 1)
      (fun _ ↦ 0) (fun _ ↦ 1) (by norm_num : -(1 / 2 : ℝ) < 0) hydrogenHatConf1 := by
  rw [← isWeakElectronicEigenfunction_iff_isMomentumEigenfunction]
  exact isWeakElectronicEigenfunction_hydrogenGroundState.congr_ae
    unitaryFourierL2_symm_hydrogenHatConf1_ae.symm

/-- Non-vacuity instantiation of `main_theorem_barron_regularity` on the nonzero hydrogen ground
state (`N = 1`, `K = 1`, `a = 0`, `Z = 1`, `λ = -1/2 < 0`). -/
theorem main_theorem_barron_regularity_hydrogen_witness {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ v : BarronSpace (ConfSpace 1) s hs0,
      (v : ConfSpace 1 → ℂ) =ᵐ[volume] CoulombEigenfunction.hydrogenGroundState ∧
      (v.hat : ConfSpace 1 → ℂ) =ᵐ[volume] (hydrogenHatConf1 : ConfSpace 1 → ℂ) ∧
      ‖v‖ ≤ schrodingerBarronConst 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (-(1 / 2)) * kappa (2 - s) *
        ∫ ω : ConfSpace 1, ‖(hydrogenHatConf1 : ConfSpace 1 → ℂ) ω‖ ∧
      ‖v‖ ≤ schrodingerBarronConst 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (-(1 / 2)) * (2 / (1 - s)) *
        ∫ ω : ConfSpace 1, ‖(hydrogenHatConf1 : ConfSpace 1 → ℂ) ω‖ := by
  have hweak : IsWeakElectronicEigenfunction (N := 1) (K := 1)
      (fun _ ↦ 0) (fun _ ↦ 1) (-(1 / 2 : ℝ))
      ((unitaryFourierL2 (ConfSpace 1)).symm
        (weightedL2ToL2 zero_le_one hydrogenHatConf1) : ConfSpace 1 → ℂ) :=
    isWeakElectronicEigenfunction_hydrogenGroundState.congr_ae
      unitaryFourierL2_symm_hydrogenHatConf1_ae.symm
  obtain ⟨v, hv_ae, hv_hat, hb1, hb2⟩ := main_theorem_barron_regularity
    (fun _ : Fin 1 ↦ (0 : Vec3)) (fun _ : Fin 1 ↦ (1 : ℝ)) (by norm_num : -(1 / 2 : ℝ) < 0)
    hydrogenHatConf1 hweak hs0 hs1
  exact ⟨v, hv_ae.trans unitaryFourierL2_symm_hydrogenHatConf1_ae, hv_hat, hb1, hb2⟩

/-! ### Counterexample to Unguarded High-Frequency Weighted-$L^1$ Estimate -/

private theorem integral_barronWeight_mul_highFreqChi_hydrogenHat3D_ge {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    (∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖) -
        (∫ ω : Vec3, (Metric.closedBall (0 : Vec3) 1).indicator
          (fun ξ : Vec3 ↦ (2 : ℝ) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ξ‖) ω) ≤
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(highFreqChi (1 : ℝ) ω : ℂ) * hydrogenHat3D ω‖ := by
  let f : Vec3 → ℝ := fun ω ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖
  let g : Vec3 → ℝ := fun ω ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) *
    ‖(highFreqChi (1 : ℝ) ω : ℂ) * hydrogenHat3D ω‖
  let h : Vec3 → ℝ := (Metric.closedBall (0 : Vec3) 1).indicator
    (fun ξ : Vec3 ↦ (2 : ℝ) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ξ‖)
  have hf_int : Integrable f volume := integrable_barronWeight_mul_hydrogenHat3D hs1
  have hg_int : Integrable g volume := by
    refine hf_int.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne')).measurable.mul
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_highFreqChi (1 : ℝ))).mul
          continuous_hydrogenHat3D.measurable).norm).aestronglyMeasurable
    · dsimp only [g, f]
      rw [Real.norm_of_nonneg (by positivity), norm_mul]
      have hchi : ‖(highFreqChi (1 : ℝ) ω : ℂ)‖ ≤ 1 := by
        rw [highFreqChi_def]; split_ifs <;> simp
      calc (1 + ‖ω‖ ^ 2) ^ (s / 2) * (‖(highFreqChi (1 : ℝ) ω : ℂ)‖ * ‖hydrogenHat3D ω‖)
          ≤ (1 + ‖ω‖ ^ 2) ^ (s / 2) * (1 * ‖hydrogenHat3D ω‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hchi (norm_nonneg _)) (by positivity)
        _ = (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ := by rw [one_mul]
  have hh_int : Integrable h volume := by
    refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr ?_
    exact (integrable_hydrogenHat3D.norm.const_mul _).integrableOn
  have hle : ∀ ω : Vec3, f ω ≤ g ω + h ω := fun ω ↦ by
    dsimp only [f, g, h]
    by_cases hω : (1 : ℝ) ≤ ‖ω‖
    · have hg_eq : (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(highFreqChi (1 : ℝ) ω : ℂ) * hydrogenHat3D ω‖ =
          (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ := by
        rw [highFreqChi_def, ite_eq_left hω, Complex.ofReal_one, one_mul]
      rw [hg_eq]
      have hh_nn : 0 ≤ (Metric.closedBall (0 : Vec3) 1).indicator
          (fun ξ : Vec3 ↦ (2 : ℝ) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ξ‖) ω :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
      linarith
    · push Not at hω
      have hmem : ω ∈ Metric.closedBall (0 : Vec3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hω.le
      rw [Set.indicator_of_mem hmem]
      have h12 : 1 + ‖ω‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ω]
      have hw : (1 + ‖ω‖ ^ 2) ^ (s / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        calc (1 + ‖ω‖ ^ 2) ^ (s / 2)
            ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_le_rpow (by positivity) h12 (by linarith)
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hfh : (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ ≤
          (2 : ℝ) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ω‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      have hg_nn : 0 ≤ (1 + ‖ω‖ ^ 2) ^ (s / 2) *
          ‖(highFreqChi (1 : ℝ) ω : ℂ) * hydrogenHat3D ω‖ := by positivity
      linarith
  have hint_le : (∫ ω : Vec3, f ω) ≤ (∫ ω : Vec3, g ω) + ∫ ω : Vec3, h ω := by
    rw [← integral_add hg_int hh_int]
    exact integral_mono hf_int (hg_int.add hh_int) hle
  dsimp only [f, g, h] at hint_le
  linarith

/-- Sharpness counterexample showing that the high-frequency weighted $L^1$ bound
`‖P T(λ) u‖_{1,s} ≤ C * (1 / (1 + Ω^2))^(ϑ/2) * κ(2 - (s + ϑ)) * ‖u‖_{1,0}`
fails without the nonnegativity hypothesis `0 ≤ ϑ`.

With `N = 1`, `K = 1`, `a = 0`, `Z = 1 > 0`, `λ = -1/2 < 0`, `Ω = 1 > 0`, and the nonzero hydrogen
ground state `u = hydrogenInterZero`, the choice `ϑ = -1` satisfies `ϑ < 1 - s` for every
`0 ≤ s < 1`, yet for every real constant `C : ℝ`, there exists `s ∈ [0, 1)` such that the right-hand
side is strictly smaller than `‖P T(λ) u‖_{1,s}`.

Indeed, because `T(-1/2) u = u`, the norm `‖P T(-1/2) u‖_{1,s}` diverges to `+∞` as `s → 1⁻`, while
`2 - (s + (-1)) = 3 - s ≥ 2` gives `κ(3 - s) ≤ 2` (`kappa_le_two`), keeping the right-hand side
uniformly bounded above by `max C 0 * 2 * √2 * ‖u‖_{1,0}`. -/
theorem lemma4_5_counterexample_without_nonneg (C : ℝ) :
    let a : Fin 1 → Vec3 := fun _ ↦ 0
    let Z : Fin 1 → ℝ := fun _ ↦ 1
    let lam : ℝ := -(1 / 2)
    let hlam : lam < 0 := by norm_num
    let Ω : ℝ := 1
    let ϑ : ℝ := -1
    let u : InterSpace (ConfSpace 1) 0 := hydrogenInterZero
    0 < Z 0 ∧ 0 < Ω ∧ u ≠ 0 ∧
      ∃ s : ℝ, 0 ≤ s ∧ ∃ hs : s < 1, ϑ < 1 - s ∧
        C * (1 / (1 + Ω ^ 2)) ^ (ϑ / 2) * kappa (2 - (s + ϑ)) * ‖u.toBs‖ <
          ‖(highFreqCutoffInter (ConfSpace 1) s Ω
            (schrodingerIterInter a Z hlam hs u)).toBs‖ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, hydrogenInterZero_ne_zero, ?_⟩
  let a : Fin 1 → Vec3 := fun _ ↦ 0
  let Z : Fin 1 → ℝ := fun _ ↦ 1
  let lam : ℝ := -(1 / 2)
  have hlam : lam < 0 := by norm_num
  have hfix : schrodingerIterH1 a Z hlam hydrogenHatConf1 = hydrogenHatConf1 :=
    ((isMomentumEigenfunction_iff_eq_iter a Z hlam hydrogenHatConf1).mp
      isMomentumEigenfunction_hydrogenHatConf1).symm
  let B₀ : ℝ := ∫ ω : Vec3, (Metric.closedBall (0 : Vec3) 1).indicator
    (fun ξ : Vec3 ↦ (2 : ℝ) ^ ((1 : ℝ) / 2) * ‖hydrogenHat3D ξ‖) ω
  let Rbound : ℝ := max C 0 * ((1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) * 2 *
    ‖hydrogenInterZero.toBs‖)
  have hev : ∀ᶠ s : ℝ in 𝓝[<] 1,
      Rbound + B₀ + 1 ≤ ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖hydrogenHat3D ω‖ ∧
      0 ≤ s ∧ s < 1 := by
    have h1 := (tendsto_atTop.mp tendsto_hydrogen_barronNorm_atTop) (Rbound + B₀ + 1)
    have h2 : ∀ᶠ s : ℝ in 𝓝[<] 1, (0 : ℝ) ≤ s :=
      Filter.Eventually.mono
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)))
        fun _ h ↦ le_of_lt h
    exact (h1.and (h2.and self_mem_nhdsWithin))
  obtain ⟨s, hs_big, hs0, hs1⟩ := hev.exists
  refine ⟨s, hs0, hs1, by linarith, ?_⟩
  have hnorm_eq :
      ‖(highFreqCutoffInter (ConfSpace 1) s 1
          (schrodingerIterInter a Z hlam hs1 hydrogenInterZero)).toBs‖ =
        ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(highFreqChi (1 : ℝ) ω : ℂ) * hydrogenHat3D ω‖ := by
    rw [highFreqCutoffInter_toBs, weightedL1_norm_eq_integral_raw]
    have hae_T : ((schrodingerIterInter a Z hlam hs1 hydrogenInterZero).toBs : ConfSpace 1 → ℂ)
        =ᵐ[volume] fun ω : ConfSpace 1 ↦ hydrogenHat3D (ω 0) := by
      refine (schrodingerIterInter a Z hlam hs1 hydrogenInterZero).ae_eq.symm.trans ?_
      rw [schrodingerIterInter_toH1, hydrogenInterZero_toH1, hfix]
      exact hydrogenHatConf1_coeFn_ae
    have hcongr : ∫ ω : ConfSpace 1, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
          ‖(highFreqCutoffL1 (ConfSpace 1) s 1
            (schrodingerIterInter a Z hlam hs1 hydrogenInterZero).toBs : ConfSpace 1 → ℂ) ω‖ =
        ∫ ω : ConfSpace 1, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
          ‖(highFreqChi (1 : ℝ) (ω 0) : ℂ) * hydrogenHat3D (ω 0)‖ := by
      refine integral_congr_ae ?_
      filter_upwards
        [highFreqCutoffL1_coeFn_ae (1 : ℝ)
          (schrodingerIterInter a Z hlam hs1 hydrogenInterZero).toBs,
         hae_T] with ω h1 h2
      have hchi_eq : highFreqChi (1 : ℝ) ω = highFreqChi (1 : ℝ) (ω 0) := by
        rw [highFreqChi_def, highFreqChi_def, ← conf1EquivVec3_apply ω, conf1EquivVec3.norm_map]
      rw [h1, h2, hchi_eq]
    rw [hcongr]
    rw [← conf1EquivVec3.measurePreserving.integral_comp'
      (f := conf1EquivVec3.toMeasurableEquiv)
      (g := fun ξ : Vec3 ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
        ‖(highFreqChi (1 : ℝ) ξ : ℂ) * hydrogenHat3D ξ‖)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← conf1EquivVec3.norm_map ω]
    simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, conf1EquivVec3_apply]
  have hkap_le : kappa (2 - (s + (-1 : ℝ))) ≤ 2 := kappa_le_two (by linarith)
  have hkap_pos : 0 < kappa (2 - (s + (-1 : ℝ))) := kappa_pos (by linarith)
  have hrhs_le :
      C * (1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) * kappa (2 - (s + (-1 : ℝ))) *
          ‖hydrogenInterZero.toBs‖ ≤ Rbound := by
    have hfac_nn : 0 ≤ (1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) *
        kappa (2 - (s + (-1 : ℝ))) * ‖hydrogenInterZero.toBs‖ := by positivity
    have h1 : C * ((1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) *
        kappa (2 - (s + (-1 : ℝ))) * ‖hydrogenInterZero.toBs‖) ≤
        max C 0 * ((1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) *
          kappa (2 - (s + (-1 : ℝ))) * ‖hydrogenInterZero.toBs‖) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hfac_nn
    have h2 : (1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) *
        kappa (2 - (s + (-1 : ℝ))) * ‖hydrogenInterZero.toBs‖ ≤
        (1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) * 2 * ‖hydrogenInterZero.toBs‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkap_le (by positivity)) (norm_nonneg _)
    calc C * (1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) * kappa (2 - (s + (-1 : ℝ))) *
            ‖hydrogenInterZero.toBs‖
        = C * ((1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) *
            kappa (2 - (s + (-1 : ℝ))) * ‖hydrogenInterZero.toBs‖) := by ring
      _ ≤ max C 0 * ((1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) *
            kappa (2 - (s + (-1 : ℝ))) * ‖hydrogenInterZero.toBs‖) := h1
      _ ≤ max C 0 * ((1 / (1 + (1 : ℝ) ^ 2)) ^ ((-1 : ℝ) / 2) * 2 *
            ‖hydrogenInterZero.toBs‖) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right C 0)
  have hge := integral_barronWeight_mul_highFreqChi_hydrogenHat3D_ge hs0 hs1
  rw [hnorm_eq]
  dsimp only [B₀] at hs_big
  linarith

end Papers.arxiv_2502_17950
