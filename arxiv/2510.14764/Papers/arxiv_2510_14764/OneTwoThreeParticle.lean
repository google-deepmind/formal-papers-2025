module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Quantum
   Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
   Time-dependent Interaction Strength", arXiv:2510.14764 (v1),
   https://arxiv.org/abs/2510.14764. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14764.ModelDefs
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-, Two-, and Three-Particle Wavefunctions and Yang-Baxter Integrability

Formalization of Sections 2.1-2.3 (`arXiv:2510.14764v1`, lines 185-318) of P. R. Pasnoori,
*Quantum Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
Time-dependent Interaction Strength*.

## Main declarations

- Section 2.1 (`eq:1pse` L191, `eq:1pansatz` L194, L196-L197, `eq:1conststrength` L201):
  `oneParticleAnsatzR`, `oneParticleAnsatzL`, `dtPlusDx_oneParticleAnsatzR`,
  `dtMinusDx_oneParticleAnsatzL`, `oneParticleAnsatzR_pbc_iff`, `oneParticleAnsatzL_pbc_iff`,
  `oneParticlePlaneWaveR`, `oneParticlePlaneWaveL`, `dtPlusDx_oneParticleAnsatzR_planeWave`,
  `dtMinusDx_oneParticleAnsatzL_planeWave`.
- Section 2.2 (`eq:se2p` L212, `eq:2pwf` L216, `eq:2prel` L220, `eq:smatlr` L223, `eq:2ppbc`
  L231-L232, `eq:diffeq` L236): `twoParticleAnsatz`, `twoParticleKineticAction`,
  `gnKineticAction_twoParticle_eq`, `twoParticleKineticAction_ansatz_eq_zero`,
  `twoParticleJumpResidual`, `twoParticleJumpResidual_two_iff_gnSMatrix`,
  `TwoParticleJumpRel`, `TwoParticlePBC`, `twoParticleAnsatz_pbc_of_TwoParticlePBC`,
  `twoParticle_diffEq`, `twoParticleJumpEq_literal_counterexample`.
- Section 2.3 (`eq:3pwf` L257-L260, `eq:3prelLR` L264, `eq:intconst` L271, `eq:intstrength` L275,
  `eq:3prelLL` L279-L282, `eq:YB` L288, L289, `eq:3ppbc` L293, `eq:3pme1` L298, L301, `eq:3pme2`
  L305, L308, `eq:comm3p` L311, L315): `threeParticleAnsatz`, `threeParticleAnsatz_chambers`,
  `integrableCouplingPlus`, `integrableCouplingMinus`, `integrableCouplingRealPlus`,
  `integrableCouplingRealMinus`, `gnCouplingParam_eq_affine_iff_quadratic`,
  `gnCouplingParam_integrableCoupling`, `eq_integrableCoupling_of_gnCouplingParam_eq_affine`,
  `gnCouplingParam_integrableCouplingReal`, `threeParticle_yangBaxter`,
  `threeParticle_yangBaxter_nec_pointwise`, `gnCouplingParam_cauchy_of_yangBaxter`,
  `gnCouplingParam_affine_of_yangBaxter_continuous`, `gnCouplingParam_affine_of_yangBaxter_real`,
  `ThreeParticleRelLR`, `ThreeParticleRelLL`, `ThreeParticlePBC`, `threeParticle_rel_consistency`,
  `threeParticleRelLL_of_threeParticleRelLR`, `gnSMatrixInv`, `transportOp3Z1`, `transportOp3Z2`,
  `transportOp3Z3`, `threeParticle_matrixDiffEq1`, `threeParticle_matrixDiffEq2`,
  `threeParticle_matrixDiffEq3`, `threeParticle_matrixDiffEq2_literal_counterexample`,
  `transportOp3_comm_*`, `threeParticleRRL_yangBaxter`,
  `threeParticleRRL_yangBaxter_nec_pointwise`, `transportOp3RRLZ1/2/3`,
  `gnCouplingParam_affine_of_yangBaxterRRL_continuous`, `transportOp3RRL_comm_*`.

## Formalization notes

- Section 2.1 (`eq:1conststrength`, L201): prints `f_{La}(z)` instead of `f_{La}(\bar{z})`.
- Section 2.2 (`eq:se2p`, L212): prints `+ g(t)` instead of `+ 2 g(t)`; refuted by
  `twoParticleJumpEq_literal_counterexample` and repaired in
  `twoParticleJumpResidual_two_iff_gnSMatrix`.
- Section 2.3 (`eq:3pme2`, L305): prints `Z_1` and `z_2` on both right-hand sides instead of
  `Z_2`, `Z_3`, and `z_1`; refuted by `threeParticle_matrixDiffEq2_literal_counterexample` and
  repaired in `threeParticle_matrixDiffEq2` and `threeParticle_matrixDiffEq3`.
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators InnerProductSpace Topology

private lemma intervalCutoff_zero_and_L {L : ℝ} (hL : 0 < L) :
    intervalCutoff L 0 = 1 / 2 ∧ intervalCutoff L L = 1 / 2 :=
  ⟨by rw [intervalCutoff_def, heaviside_zero, sub_zero, heaviside_pos hL, mul_one],
   by rw [intervalCutoff_def, heaviside_pos hL, sub_self, heaviside_zero, one_mul]⟩

private lemma heaviside_pair {a b : ℝ} (h : a < b) :
    heaviside (b - a) = 1 ∧ heaviside (a - b) = 0 :=
  ⟨heaviside_pos (sub_pos.mpr h), heaviside_neg (sub_neg.mpr h)⟩

private lemma heaviside_triple {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    heaviside (b - a) = 1 ∧ heaviside (a - b) = 0 ∧ heaviside (c - b) = 1 ∧
      heaviside (b - c) = 0 ∧ heaviside (c - a) = 1 ∧ heaviside (a - c) = 0 :=
  ⟨heaviside_pos (sub_pos.mpr hab), heaviside_neg (sub_neg.mpr hab),
   heaviside_pos (sub_pos.mpr hbc), heaviside_neg (sub_neg.mpr hbc),
   heaviside_pos (sub_pos.mpr (hab.trans hbc)), heaviside_neg (sub_neg.mpr (hab.trans hbc))⟩

private lemma siteSwapOp_ket_false {N : ℕ} (i j : Fin N) :
    siteSwapOp i j (ket (fun _ : Fin N ↦ false)) = ket (fun _ : Fin N ↦ false) := by
  rw [siteSwapOp_ket]; congr 1; ext _; simp [bitSwap_apply]

private lemma complex_re_ne_zero {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 :=
  fun e ↦ h (by rw [e, Complex.zero_re])

private lemma gnPhaseFactor_neg_two (x : ℝ) : gnPhaseFactor (fun _ ↦ -2) x = Complex.I := by
  have h1 : 2 + Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have h2 : 2 - 3 * Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  rw [gnPhaseFactor_eq_cayley h1 h2, show (2 - Complex.I * (-2 : ℂ)) =
    Complex.I * (2 + Complex.I * (-2 : ℂ)) by ring_nf; rw [Complex.I_sq]; ring]
  exact mul_div_cancel_right₀ _ h1

private lemma gnSMatrix_neg_two_ket_false {N : ℕ} (zR zL : ℝ) (i j : Fin N) :
    gnSMatrix (fun _ ↦ -2) zR zL i j (ket (fun _ ↦ false)) = Complex.I • ket (fun _ ↦ false) := by
  have hden : Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR) + 1 ≠ 0 :=
    complex_re_ne_zero (by simp [gnCouplingParam_def]; norm_num)
  have hadd : (Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR)) •
      ket (fun _ : Fin N ↦ false) + ket (fun _ ↦ false) =
      (Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR) + 1) • ket (fun _ ↦ false) := by module
  rw [gnSMatrix_def, gnPhaseFactor_neg_two]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_eq_id, LinearMap.id_apply,
    siteSwapOp_ket_false]
  rw [hadd, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hden, mul_one]

private lemma gnSMatrix_shift_left {N : ℕ} (g : ℝ → ℂ) (L z₁ z₂ : ℝ) (i j : Fin N) :
    gnSMatrix g (z₁ + L) z₂ i j = gnSMatrix g z₁ (z₂ - L) i j := by
  simp only [gnSMatrix_def, show z₂ - (z₁ + L) = (z₂ - L) - z₁ by ring]

private lemma gnSMatrix_neg_swap {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    gnSMatrix g zR zL i j = gnSMatrix g (-zL) (-zR) j i := by
  rw [gnSMatrix_comm_indices]; simp only [gnSMatrix_def, show (-zR) - (-zL) = zL - zR by ring]

private lemma hasDerivAt_cexp_ofReal (c : ℂ) (u : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Complex.exp (c * (z : ℂ))) (Complex.exp (c * (u : ℂ)) * c) u :=
  (Complex.hasDerivAt_exp (c * (u : ℂ))).comp u
    (by simpa [Complex.real_smul, mul_comm] using (hasDerivAt_id u).smul_const c)

private lemma differentiableAt_cexp_const_mul_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : ℂ) (A : E) (u : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ ↦ Complex.exp (c * (z : ℂ)) • A) u :=
  ((hasDerivAt_cexp_ofReal c u).smul_const A).differentiableAt

private lemma differentiableAt_cexp_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c₁ c₂ : ℂ) (v : E) (p : ℝ × ℝ) : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
      (Complex.exp (c₁ * (q.1 : ℂ)) * Complex.exp (c₂ * (q.2 : ℂ))) • v) p := by
  have hf1 := (hasDerivAt_cexp_ofReal c₁ p.1).differentiableAt.comp p differentiableAt_fst
  have hf2 := (hasDerivAt_cexp_ofReal c₂ p.2).differentiableAt.comp p differentiableAt_snd
  have hL : DifferentiableAt ℂ (fun z : ℂ ↦ z • v)
      (Complex.exp (c₁ * (p.1 : ℂ)) * Complex.exp (c₂ * (p.2 : ℂ))) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight v).differentiableAt
  exact (hL.restrictScalars ℝ).comp p (hf1.mul hf2)

section OneParticle

/-- Right-moving one-particle ansatz $F_R(x, t) = f_R(x - t)\,\theta(x)\theta(L - x)$
(`eq:1pansatz`, L194). -/
noncomputable def oneParticleAnsatzR {E : Type*} [SMul ℝ E] (fR : ℝ → E) (L x t : ℝ) : E :=
  intervalCutoff L x • fR (lightConeR x t)

lemma oneParticleAnsatzR_def {E : Type*} [SMul ℝ E] (fR : ℝ → E) (L x t : ℝ) :
    oneParticleAnsatzR fR L x t = intervalCutoff L x • fR (lightConeR x t) := by rfl

/-- Left-moving one-particle ansatz $F_L(x, t) = f_L(x + t)\,\theta(x)\theta(L - x)$
(`eq:1pansatz`, L194). -/
noncomputable def oneParticleAnsatzL {E : Type*} [SMul ℝ E] (fL : ℝ → E) (L x t : ℝ) : E :=
  intervalCutoff L x • fL (lightConeL x t)

lemma oneParticleAnsatzL_def {E : Type*} [SMul ℝ E] (fL : ℝ → E) (L x t : ℝ) :
    oneParticleAnsatzL fL L x t = intervalCutoff L x • fL (lightConeL x t) := by rfl

theorem oneParticleAnsatzR_eq_of_mem_Ioo {E : Type*} [MulAction ℝ E] (fR : ℝ → E)
    {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) (t : ℝ) :
    oneParticleAnsatzR fR L x t = fR (lightConeR x t) := by
  rw [oneParticleAnsatzR_def, intervalCutoff_eq_one hx0 hxL, one_smul]

theorem oneParticleAnsatzL_eq_of_mem_Ioo {E : Type*} [MulAction ℝ E] (fL : ℝ → E)
    {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) (t : ℝ) :
    oneParticleAnsatzL fL L x t = fL (lightConeL x t) := by
  rw [oneParticleAnsatzL_def, intervalCutoff_eq_one hx0 hxL, one_smul]

/-- On $(0, L)$, `oneParticleAnsatzR` solves $(\partial_t + \partial_x) F_R = 0$ (`eq:1pse`). -/
theorem dtPlusDx_oneParticleAnsatzR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fR : ℝ → E) {L x t : ℝ} (hx0 : 0 < x) (hxL : x < L)
    (hf : DifferentiableAt ℝ fR (lightConeR x t)) : dtPlusDx (oneParticleAnsatzR fR L) x t = 0 :=
  dtPlusDx_intervalCutoff_lightConeR hx0 hxL hf

/-- On $(0, L)$, `oneParticleAnsatzL` solves $(\partial_t - \partial_x) F_L = 0$ (`eq:1pse`). -/
theorem dtMinusDx_oneParticleAnsatzL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fL : ℝ → E) {L x t : ℝ} (hx0 : 0 < x) (hxL : x < L)
    (hf : DifferentiableAt ℝ fL (lightConeL x t)) : dtMinusDx (oneParticleAnsatzL fL L) x t = 0 :=
  dtMinusDx_intervalCutoff_lightConeL hx0 hxL hf

/-- PBC equivalence $F_R(0, t) = F_R(L, t) \iff \forall z,\, f_R(z) = f_R(z + L)$ (`L196`). -/
theorem oneParticleAnsatzR_pbc_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fR : ℝ → E) {L : ℝ} (hL : 0 < L) :
    (∀ t : ℝ, oneParticleAnsatzR fR L 0 t = oneParticleAnsatzR fR L L t) ↔
      ∀ z : ℝ, fR z = fR (z + L) := by
  obtain ⟨hc0, hcL⟩ := intervalCutoff_zero_and_L hL
  simp only [oneParticleAnsatzR_def, hc0, hcL, lightConeR_apply, zero_sub,
    smul_right_inj (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact ⟨fun h z ↦ by simpa [add_comm] using h (-z),
    fun h t ↦ by simpa [sub_eq_add_neg, add_comm] using h (-t)⟩

/-- PBC equivalence $F_L(0, t) = F_L(L, t) \iff \forall \bar{z},\, f_L(\bar{z}) = f_L(\bar{z} + L)$
(`L197`). -/
theorem oneParticleAnsatzL_pbc_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fL : ℝ → E) {L : ℝ} (hL : 0 < L) :
    (∀ t : ℝ, oneParticleAnsatzL fL L 0 t = oneParticleAnsatzL fL L L t) ↔
      ∀ zbar : ℝ, fL zbar = fL (zbar + L) := by
  obtain ⟨hc0, hcL⟩ := intervalCutoff_zero_and_L hL
  simp only [oneParticleAnsatzL_def, hc0, hcL, lightConeL_apply, zero_add,
    smul_right_inj (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact ⟨fun h zbar ↦ by simpa [add_comm] using h zbar, fun h t ↦ by simpa [add_comm] using h t⟩

/-- Constant-coupling right-moving plane wave $f_R(z) = e^{ikz} A$ (`eq:1conststrength`, L201). -/
noncomputable def oneParticlePlaneWaveR {E : Type*} [SMul ℂ E] (k : ℂ) (A : E) (z : ℝ) : E :=
  Complex.exp (Complex.I * k * (z : ℂ)) • A

lemma oneParticlePlaneWaveR_def {E : Type*} [SMul ℂ E] (k : ℂ) (A : E) (z : ℝ) :
    oneParticlePlaneWaveR k A z = Complex.exp (Complex.I * k * (z : ℂ)) • A := by rfl

/-- Constant-coupling left-moving plane wave $f_L(\bar{z}) = e^{-ik\bar{z}} A$ (`eq:1conststrength`,
L201, repairing the literal argument slip $f_{La}(z)$ to $f_{La}(\bar{z})$). -/
noncomputable def oneParticlePlaneWaveL {E : Type*} [SMul ℂ E] (k : ℂ) (A : E) (zbar : ℝ) : E :=
  Complex.exp (-Complex.I * k * (zbar : ℂ)) • A

lemma oneParticlePlaneWaveL_def {E : Type*} [SMul ℂ E] (k : ℂ) (A : E) (zbar : ℝ) :
    oneParticlePlaneWaveL k A zbar = Complex.exp (-Complex.I * k * (zbar : ℂ)) • A := by rfl

/-- On $(0, L)$, the right-moving plane wave solves $(\partial_t + \partial_x) F_R = 0$ (`L201`). -/
theorem dtPlusDx_oneParticleAnsatzR_planeWave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℂ) (A : E) {L x t : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    dtPlusDx (oneParticleAnsatzR (oneParticlePlaneWaveR k A) L) x t = 0 :=
  dtPlusDx_oneParticleAnsatzR (oneParticlePlaneWaveR k A) hx0 hxL
    (differentiableAt_cexp_const_mul_ofReal (Complex.I * k) A _)

/-- On $(0, L)$, the left-moving plane wave solves $(\partial_t - \partial_x) F_L = 0$ (`L201`). -/
theorem dtMinusDx_oneParticleAnsatzL_planeWave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℂ) (A : E) {L x t : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    dtMinusDx (oneParticleAnsatzL (oneParticlePlaneWaveL k A) L) x t = 0 :=
  dtMinusDx_oneParticleAnsatzL (oneParticlePlaneWaveL k A) hx0 hxL
    (differentiableAt_cexp_const_mul_ofReal (-Complex.I * k) A _)

end OneParticle

section TwoParticle

/-- Two-particle $(1, 1)$ wavefunction ansatz $F^{RL}(x_1, x_2, t)$ (`eq:2pwf`, L216). -/
noncomputable def twoParticleAnsatz (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) (L x₁ x₂ t : ℝ) :
    QubitSpace 2 := (intervalCutoff L x₁ * intervalCutoff L x₂) •
  (heaviside (x₂ - x₁) • f₁₂ (lightConeR x₁ t) (lightConeL x₂ t) +
   heaviside (x₁ - x₂) • f₂₁ (lightConeR x₁ t) (lightConeL x₂ t))

lemma twoParticleAnsatz_def (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) (L x₁ x₂ t : ℝ) :
    twoParticleAnsatz f₁₂ f₂₁ L x₁ x₂ t = (intervalCutoff L x₁ * intervalCutoff L x₂) •
      (heaviside (x₂ - x₁) • f₁₂ (lightConeR x₁ t) (lightConeL x₂ t) +
       heaviside (x₁ - x₂) • f₂₁ (lightConeR x₁ t) (lightConeL x₂ t)) := by rfl

theorem twoParticleAnsatz_lt (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) {L x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < L) (t : ℝ) :
    twoParticleAnsatz f₁₂ f₂₁ L x₁ x₂ t = f₁₂ (lightConeR x₁ t) (lightConeL x₂ t) := by
  obtain ⟨p, n⟩ := heaviside_pair hx₁₂
  rw [twoParticleAnsatz_def, intervalCutoff_eq_one hx₁ (hx₁₂.trans hx₂),
    intervalCutoff_eq_one (hx₁.trans hx₁₂) hx₂, mul_one, one_smul, p, n, one_smul, zero_smul,
    add_zero]

theorem twoParticleAnsatz_gt (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) {L x₁ x₂ : ℝ} (hx₂ : 0 < x₂)
    (hx₂₁ : x₂ < x₁) (hx₁ : x₁ < L) (t : ℝ) :
    twoParticleAnsatz f₁₂ f₂₁ L x₁ x₂ t = f₂₁ (lightConeR x₁ t) (lightConeL x₂ t) := by
  obtain ⟨p, n⟩ := heaviside_pair hx₂₁
  rw [twoParticleAnsatz_def, intervalCutoff_eq_one (hx₂.trans hx₂₁) hx₁,
    intervalCutoff_eq_one hx₂ (hx₂₁.trans hx₁), mul_one, one_smul, p, n, zero_smul, one_smul,
    zero_add]

theorem twoParticleAnsatz_diag (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) {L x : ℝ} (hx0 : 0 < x)
    (hxL : x < L) (t : ℝ) : twoParticleAnsatz f₁₂ f₂₁ L x x t = (1 / 2 : ℝ) •
      (f₁₂ (lightConeR x t) (lightConeL x t) + f₂₁ (lightConeR x t) (lightConeL x t)) := by
  rw [twoParticleAnsatz_def, intervalCutoff_eq_one hx0 hxL, mul_one, one_smul, sub_self,
    heaviside_zero, smul_add]

/-- Free two-particle chiral kinetic operator $(\partial_t + \partial_{x_1} - \partial_{x_2}) F$
(`eq:se2p`, L212). -/
noncomputable def twoParticleKineticAction (F : ℝ → ℝ → ℝ → QubitSpace 2) (x₁ x₂ t : ℝ) :
    QubitSpace 2 :=
  deriv (fun s ↦ F x₁ x₂ s) t + deriv (fun y ↦ F y x₂ t) x₁ - deriv (fun y ↦ F x₁ y t) x₂

lemma twoParticleKineticAction_def (F : ℝ → ℝ → ℝ → QubitSpace 2) (x₁ x₂ t : ℝ) :
    twoParticleKineticAction F x₁ x₂ t = deriv (fun s ↦ F x₁ x₂ s) t +
      deriv (fun y ↦ F y x₂ t) x₁ - deriv (fun y ↦ F x₁ y t) x₂ := by rfl

theorem gnKineticAction_twoParticle_eq (F : ℝ → ℝ → ℝ → QubitSpace 2) (x₁ x₂ t : ℝ) :
    gnKineticAction ![.right, .left] (fun xs s ↦ F (xs 0) (xs 1) s) ![x₁, x₂] t =
      -Complex.I • twoParticleKineticAction F x₁ x₂ t := by
  rw [gnKineticAction_def, twoParticleKineticAction_def, Fin.sum_univ_two]
  have h0 : (fun y ↦ F (Function.update ![x₁, x₂] 0 y 0) (Function.update ![x₁, x₂] 0 y 1) t) =
      fun y ↦ F y x₂ t := by funext y; simp
  have h1 : (fun y ↦ F (Function.update ![x₁, x₂] 1 y 0) (Function.update ![x₁, x₂] 1 y 1) t) =
      fun y ↦ F x₁ y t := by funext y; simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, chiralitySign_right,
    chiralitySign_left, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul]; module

private lemma twoParticleKinetic_of_eventually {F : ℝ → ℝ → ℝ → QubitSpace 2}
    {f : ℝ → ℝ → QubitSpace 2} {x₁ x₂ t : ℝ}
    (ht : ∀ s, F x₁ x₂ s = f (lightConeR x₁ s) (lightConeL x₂ s))
    (hx1 : ∀ᶠ y in 𝓝 x₁, F y x₂ t = f (lightConeR y t) (lightConeL x₂ t))
    (hx2 : ∀ᶠ y in 𝓝 x₂, F x₁ y t = f (lightConeR x₁ t) (lightConeL y t))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (lightConeR x₁ t, lightConeL x₂ t)) :
    twoParticleKineticAction F x₁ x₂ t = 0 := by
  rw [twoParticleKineticAction_def, Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall ht),
    Filter.EventuallyEq.deriv_eq hx1, Filter.EventuallyEq.deriv_eq hx2]
  simp only [lightConeR_apply, lightConeL_apply] at hf ⊢
  let D := fderiv ℝ (Function.uncurry f) (x₁ - t, x₂ + t)
  have hF := hf.hasFDerivAt
  have dt := hF.comp_hasDerivAt t
    (((hasDerivAt_id t).const_sub x₁).prodMk ((hasDerivAt_id t).const_add x₂))
  have dx1 := hF.comp_hasDerivAt x₁
    (((hasDerivAt_id x₁).sub_const t).prodMk (hasDerivAt_const x₁ (x₂ + t)))
  have dx2 := hF.comp_hasDerivAt x₂
    ((hasDerivAt_const x₂ (x₁ - t)).prodMk ((hasDerivAt_id x₂).add_const t))
  have hdt : deriv (fun s ↦ f (x₁ - s) (x₂ + s)) t = D (-1, 1) := by
    simpa [Function.comp_def] using dt.deriv
  have hdx1 : deriv (fun y ↦ f (y - t) (x₂ + t)) x₁ = D (1, 0) := by
    simpa [Function.comp_def] using dx1.deriv
  have hdx2 : deriv (fun y ↦ f (x₁ - t) (y + t)) x₂ = D (0, 1) := by
    simpa [Function.comp_def] using dx2.deriv
  have hsum : ((-1 : ℝ), (1 : ℝ)) + (1, 0) - (0, 1) = (0 : ℝ × ℝ) := by ext <;> simp
  rw [hdt, hdx1, hdx2, ← map_add, ← map_sub, hsum, map_zero]

/-- Away from $x_1 = x_2$ on $(0, L)^2$, `twoParticleAnsatz` solves the free TDSE. -/
theorem twoParticleKineticAction_ansatz_eq_zero (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2)
    {L x₁ x₂ t : ℝ} (hx₁0 : 0 < x₁) (hx₁L : x₁ < L) (hx₂0 : 0 < x₂) (hx₂L : x₂ < L) (hne : x₁ ≠ x₂)
    (hf₁₂ : x₁ < x₂ → DifferentiableAt ℝ (Function.uncurry f₁₂) (lightConeR x₁ t, lightConeL x₂ t))
    (hf₂₁ : x₂ < x₁ → DifferentiableAt ℝ (Function.uncurry f₂₁)
      (lightConeR x₁ t, lightConeL x₂ t)) :
    twoParticleKineticAction (twoParticleAnsatz f₁₂ f₂₁ L) x₁ x₂ t = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact twoParticleKinetic_of_eventually (twoParticleAnsatz_lt f₁₂ f₂₁ hx₁0 hlt hx₂L)
      (by filter_upwards [Ioo_mem_nhds hx₁0 hlt] with y hy
          exact twoParticleAnsatz_lt f₁₂ f₂₁ hy.1 hy.2 hx₂L t)
      (by filter_upwards [Ioo_mem_nhds hlt hx₂L] with y hy
          exact twoParticleAnsatz_lt f₁₂ f₂₁ hx₁0 hy.1 hy.2 t) (hf₁₂ hlt)
  · exact twoParticleKinetic_of_eventually (twoParticleAnsatz_gt f₁₂ f₂₁ hx₂0 hgt hx₁L)
      (by filter_upwards [Ioo_mem_nhds hgt hx₁L] with y hy
          exact twoParticleAnsatz_gt f₁₂ f₂₁ hx₂0 hy.1 hy.2 t)
      (by filter_upwards [Ioo_mem_nhds hx₂0 hgt] with y hy
          exact twoParticleAnsatz_gt f₁₂ f₂₁ hy.1 hy.2 hx₁L t) (hf₂₁ hgt)

/-- Distributional $\delta(x_1 - x_2)$ jump residual of
$-i(\partial_t + \partial_{x_1} - \partial_{x_2}) F + c\,g(t)\,\delta(x_1 - x_2)\,
(\boldsymbol{\sigma}_1 \cdot \boldsymbol{\sigma}_2) F$ at $x_1 = x_2$
(`eq:se2p`, L212 has literal $c = 1$; repaired model has $c = 2$). -/
noncomputable def twoParticleJumpResidual (c γ : ℂ) (v₁₂ v₂₁ : QubitSpace 2) : QubitSpace 2 :=
  (-2 * Complex.I) • (v₂₁ - v₁₂) + (c * γ) • pauliDotOp 0 1 ((1 / 2 : ℂ) • (v₁₂ + v₂₁))

lemma twoParticleJumpResidual_def (c γ : ℂ) (v₁₂ v₂₁ : QubitSpace 2) :
    twoParticleJumpResidual c γ v₁₂ v₂₁ = (-2 * Complex.I) • (v₂₁ - v₁₂) +
      (c * γ) • pauliDotOp 0 1 ((1 / 2 : ℂ) • (v₁₂ + v₂₁)) := by rfl

theorem twoParticleJumpResidual_eq_diag (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) (c : ℂ) (g : ℝ → ℂ)
    {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) (t : ℝ) :
    twoParticleJumpResidual c (g t) (f₁₂ (lightConeR x t) (lightConeL x t))
        (f₂₁ (lightConeR x t) (lightConeL x t)) =
      (-2 * Complex.I) • (f₂₁ (lightConeR x t) (lightConeL x t) -
          f₁₂ (lightConeR x t) (lightConeL x t)) +
        (c * g t) • pauliDotOp 0 1 (twoParticleAnsatz f₁₂ f₂₁ L x x t) := by
  rw [twoParticleJumpResidual_def, twoParticleAnsatz_diag f₁₂ f₂₁ hx0 hxL t, ← Complex.coe_smul]
  norm_num

/-- Sharp `c = 2` jump condition equivalence (`eq:se2p` repaired). -/
theorem twoParticleJumpResidual_two_iff (γ : ℂ) (v₁₂ v₂₁ : QubitSpace 2) :
    twoParticleJumpResidual 2 γ v₁₂ v₂₁ = 0 ↔
      ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) + (Complex.I * γ) • pauliDotOp 0 1 :
          Module.End ℂ (QubitSpace 2)) v₂₁ =
        ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) - (Complex.I * γ) • pauliDotOp 0 1 :
          Module.End ℂ (QubitSpace 2)) v₁₂ := by
  have hI : Complex.I • twoParticleJumpResidual 2 γ v₁₂ v₂₁ =
      ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) + (Complex.I * γ) • pauliDotOp 0 1 :
          Module.End ℂ (QubitSpace 2)) v₂₁ -
        ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) - (Complex.I * γ) • pauliDotOp 0 1 :
          Module.End ℂ (QubitSpace 2)) v₁₂ := by
    rw [twoParticleJumpResidual_def, smul_add, smul_smul, map_smul, smul_smul]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_eq_id, LinearMap.id_apply, map_add, smul_sub, smul_add, smul_smul]
    ext x; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (-2 * (v₂₁.ofLp x - v₁₂.ofLp x)) * Complex.I_sq
  exact ⟨fun h ↦ by rw [h, smul_zero] at hI; exact sub_eq_zero.mp hI.symm,
    fun h ↦ (smul_eq_zero.mp (by rw [hI, h, sub_self])).resolve_left Complex.I_ne_zero⟩

/-- Away from poles, `twoParticleJumpResidual 2 γ v₁₂ v₂₁ = 0` iff
$v_{21} = S_{01}(\gamma) v_{12}$ (`cayleyExchangeOp`). -/
theorem twoParticleJumpResidual_two_iff_cayleyExchangeOp {γ : ℂ} (h1 : 2 + Complex.I * γ ≠ 0)
    (h2 : 2 - 3 * Complex.I * γ ≠ 0) (v₁₂ v₂₁ : QubitSpace 2) :
    twoParticleJumpResidual 2 γ v₁₂ v₂₁ = 0 ↔ v₂₁ = cayleyExchangeOp γ 0 1 v₁₂ := by
  rw [twoParticleJumpResidual_two_iff]
  let A : Module.End ℂ (QubitSpace 2) :=
    (2 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) + (Complex.I * γ) • pauliDotOp 0 1
  let B : Module.End ℂ (QubitSpace 2) :=
    (2 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) - (Complex.I * γ) • pauliDotOp 0 1
  have hu : IsUnit A := isUnit_two_add_mul_pauliDotOp (by decide : (0 : Fin 2) ≠ 1) h1 h2
  have hcomm : A * B = B * A := by
    have hBA : B = (4 : ℂ) • (1 : Module.End ℂ (QubitSpace 2)) - A := by
      ext ψ x; simp [A, B]; ring
    rw [hBA, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hinv_comm : Ring.inverse A * B = B * Ring.inverse A := calc
    Ring.inverse A * B = (Ring.inverse A * B) * (A * Ring.inverse A) := by
      rw [Ring.mul_inverse_cancel A hu, mul_one]
    _ = Ring.inverse A * (A * B) * Ring.inverse A := by rw [hcomm]; simp only [mul_assoc]
    _ = B * Ring.inverse A := by
      rw [← mul_assoc (Ring.inverse A), Ring.inverse_mul_cancel A hu, one_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc v₂₁ = (Ring.inverse A * A) v₂₁ := by rw [Ring.inverse_mul_cancel A hu]; rfl
      _ = (Ring.inverse A * B) v₁₂ := by change Ring.inverse A (A v₂₁) = _; rw [h]; rfl
      _ = cayleyExchangeOp γ 0 1 v₁₂ := by rw [hinv_comm, cayleyExchangeOp_def]
  · rw [h, cayleyExchangeOp_def]
    calc A ((B * Ring.inverse A) v₁₂) = ((B * A) * Ring.inverse A) v₁₂ := by
          change (A * B * Ring.inverse A) v₁₂ = _; rw [hcomm]
      _ = B v₁₂ := by rw [mul_assoc, Ring.mul_inverse_cancel A hu, mul_one]

/-- Repaired `c = 2` jump condition equivalence with `gnSMatrix` (`eq:2prel`, `eq:smatlr`). -/
theorem twoParticleJumpResidual_two_iff_gnSMatrix {g : ℝ → ℂ} {z₁ zbar₂ : ℝ}
    (hg0 : g ((zbar₂ - z₁) / 2) ≠ 0) (hg1 : 2 + Complex.I * g ((zbar₂ - z₁) / 2) ≠ 0)
    (hg2 : 2 - 3 * Complex.I * g ((zbar₂ - z₁) / 2) ≠ 0)
    (hg3 : 2 - Complex.I * g ((zbar₂ - z₁) / 2) ≠ 0) (v₁₂ v₂₁ : QubitSpace 2) :
    twoParticleJumpResidual 2 (g ((zbar₂ - z₁) / 2)) v₁₂ v₂₁ = 0 ↔
      v₂₁ = gnSMatrix g z₁ zbar₂ 0 1 v₁₂ := by
  rw [twoParticleJumpResidual_two_iff_cayleyExchangeOp hg1 hg2,
    gnSMatrix_eq_cayleyExchangeOp (by decide : (0 : Fin 2) ≠ 1) hg0 hg1 hg2 hg3]

/-- Real-coupling repaired `c = 2` jump condition along `x₁ = x₂ = x` (`t = (z̄₂ - z₁)/2`). -/
theorem twoParticleJumpResidual_two_real_iff_gnSMatrix (g : ℝ → ℝ) {x t : ℝ} (hgt : g t ≠ 0)
    (v₁₂ v₂₁ : QubitSpace 2) : twoParticleJumpResidual 2 (g t : ℂ) v₁₂ v₂₁ = 0 ↔
      v₂₁ = gnSMatrix (fun s ↦ (g s : ℂ)) (lightConeR x t) (lightConeL x t) 0 1 v₁₂ := by
  have hdiff : (lightConeL x t - lightConeR x t) / 2 = t := by rw [lightConeL_sub_lightConeR]; ring
  simpa only [hdiff] using twoParticleJumpResidual_two_iff_gnSMatrix (g := fun s ↦ (g s : ℂ))
    (z₁ := lightConeR x t) (zbar₂ := lightConeL x t)
    (Complex.ofReal_ne_zero.mpr (by rwa [hdiff])) (complex_re_ne_zero (by simp))
    (complex_re_ne_zero (by simp)) (complex_re_ne_zero (by simp)) v₁₂ v₂₁

/-- Two-particle scattering jump relation (`eq:2prel`, L220). -/
def TwoParticleJumpRel (g : ℝ → ℂ) (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) : Prop :=
  ∀ z₁ zbar₂ : ℝ, f₂₁ z₁ zbar₂ = gnSMatrix g z₁ zbar₂ 0 1 (f₁₂ z₁ zbar₂)

lemma twoParticleJumpRel_def (g : ℝ → ℂ) (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) :
    TwoParticleJumpRel g f₁₂ f₂₁ ↔
      ∀ z₁ zbar₂ : ℝ, f₂₁ z₁ zbar₂ = gnSMatrix g z₁ zbar₂ 0 1 (f₁₂ z₁ zbar₂) := Iff.rfl

/-- Two-particle periodic boundary conditions (`eq:2ppbc`, L231-L232). -/
@[nolint defsWithUnderscore] def TwoParticlePBC (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) (L : ℝ) : Prop :=
  (∀ z₁ zbar₂ : ℝ, f₁₂ z₁ zbar₂ = f₂₁ (z₁ + L) zbar₂) ∧
    (∀ z₁ zbar₂ : ℝ, f₂₁ z₁ zbar₂ = f₁₂ z₁ (zbar₂ + L))

lemma twoParticlePBC_def (f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2) (L : ℝ) :
    TwoParticlePBC f₁₂ f₂₁ L ↔ (∀ z₁ zbar₂ : ℝ, f₁₂ z₁ zbar₂ = f₂₁ (z₁ + L) zbar₂) ∧
      (∀ z₁ zbar₂ : ℝ, f₂₁ z₁ zbar₂ = f₁₂ z₁ (zbar₂ + L)) := Iff.rfl

/-- Spatial boundary compatibility of `twoParticleAnsatz` under `TwoParticlePBC`. -/
theorem twoParticleAnsatz_pbc_of_TwoParticlePBC {f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2} {L : ℝ}
    (hL : 0 < L) (hpbc : TwoParticlePBC f₁₂ f₂₁ L) :
    (∀ x₂ t : ℝ, 0 < x₂ → x₂ < L →
      twoParticleAnsatz f₁₂ f₂₁ L 0 x₂ t = twoParticleAnsatz f₁₂ f₂₁ L L x₂ t) ∧
    (∀ x₁ t : ℝ, 0 < x₁ → x₁ < L →
      twoParticleAnsatz f₁₂ f₂₁ L x₁ 0 t = twoParticleAnsatz f₁₂ f₂₁ L x₁ L t) := by
  obtain ⟨hc0, hcL⟩ := intervalCutoff_zero_and_L hL
  refine ⟨fun x₂ t hx₂0 hx₂L ↦ ?_, fun x₁ t hx₁0 hx₁L ↦ ?_⟩
  · obtain ⟨p0, n0⟩ := heaviside_pair hx₂0; obtain ⟨pL, nL⟩ := heaviside_pair hx₂L
    rw [twoParticleAnsatz_def, twoParticleAnsatz_def, hc0, hcL,
      intervalCutoff_eq_one hx₂0 hx₂L, mul_one, p0, n0, nL, pL]
    simp only [one_smul, zero_smul, add_zero, zero_add, lightConeR_apply, lightConeL_apply,
      zero_sub]
    congr 1; simpa [sub_eq_add_neg, add_comm] using hpbc.1 (-t) (x₂ + t)
  · obtain ⟨p0, n0⟩ := heaviside_pair hx₁0; obtain ⟨pL, nL⟩ := heaviside_pair hx₁L
    rw [twoParticleAnsatz_def, twoParticleAnsatz_def, hc0, hcL,
      intervalCutoff_eq_one hx₁0 hx₁L, one_mul, n0, p0, pL, nL]
    simp only [zero_smul, one_smul, zero_add, add_zero, lightConeR_apply, lightConeL_apply]
    congr 1; simpa [add_comm] using hpbc.2 (x₁ - t) t

/-- Two-particle matrix difference equation (`eq:diffeq`, L236) and companion shift in $z_1$. -/
theorem twoParticle_diffEq {g : ℝ → ℂ} {f₁₂ f₂₁ : ℝ → ℝ → QubitSpace 2} {L : ℝ}
    (hrel : TwoParticleJumpRel g f₁₂ f₂₁) (hpbc : TwoParticlePBC f₁₂ f₂₁ L) (z₁ zbar₂ : ℝ) :
    f₁₂ z₁ (zbar₂ + L) = gnSMatrix g z₁ zbar₂ 0 1 (f₁₂ z₁ zbar₂) ∧
      f₁₂ (z₁ - L) zbar₂ = gnSMatrix g z₁ zbar₂ 0 1 (f₁₂ z₁ zbar₂) :=
  ⟨by rw [← hpbc.2 z₁ zbar₂, hrel z₁ zbar₂],
   by rw [hpbc.1 (z₁ - L) zbar₂, sub_add_cancel, hrel z₁ zbar₂]⟩

/-- **Literal `eq:se2p` counterexample (L212)**: at `g = -2`, `L = 1`, `x = 1 / 2`,
`t = 0`, and non-degenerate periodic triplet plane waves solving the free TDSE off-diagonal,
`TwoParticleJumpRel`, and `TwoParticlePBC`, `c = 2` holds while literal `c = 1` fails. -/
theorem twoParticleJumpEq_literal_counterexample :
    let g : ℝ → ℂ := fun _ ↦ -2; let L : ℝ := 1; let x : ℝ := 1 / 2; let t : ℝ := 0
    let f₁₂ : ℝ → ℝ → QubitSpace 2 := fun z₁ zbar₂ ↦
      (Complex.exp (-Complex.I * (Real.pi / 2) * (z₁ : ℂ)) *
        Complex.exp (Complex.I * (Real.pi / 2) * (zbar₂ : ℂ))) • ket (fun _ ↦ false)
    let f₂₁ : ℝ → ℝ → QubitSpace 2 := fun z₁ zbar₂ ↦ gnSMatrix g z₁ zbar₂ 0 1 (f₁₂ z₁ zbar₂)
    (0 < x ∧ x < L) ∧ TwoParticleJumpRel g f₁₂ f₂₁ ∧ TwoParticlePBC f₁₂ f₂₁ L ∧
      (∀ x₁ x₂, 0 < x₁ → x₁ < L → 0 < x₂ → x₂ < L → x₁ ≠ x₂ →
        twoParticleKineticAction (twoParticleAnsatz f₁₂ f₂₁ L) x₁ x₂ t = 0) ∧
      twoParticleJumpResidual 2 (g t) (f₁₂ (lightConeR x t) (lightConeL x t))
        (f₂₁ (lightConeR x t) (lightConeL x t)) = 0 ∧
      twoParticleJumpResidual 1 (g t) (f₁₂ (lightConeR x t) (lightConeL x t))
        (f₂₁ (lightConeR x t) (lightConeL x t)) ≠ 0 := by
  intro g L x t f₁₂ f₂₁
  have h1 : 2 + Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have h2 : 2 - 3 * Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have h3 : 2 - Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have hf₂₁_eq : ∀ a b, f₂₁ a b = Complex.I • f₁₂ a b := fun a b ↦ by
    dsimp only [f₂₁, f₁₂, g]; rw [map_smul, gnSMatrix_neg_two_ket_false, smul_comm]
  have hpbc : TwoParticlePBC f₁₂ f₂₁ L := by
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [hf₂₁_eq]; dsimp only [f₁₂, L]; rw [smul_smul]; congr 1; push_cast
      rw [show -Complex.I * (Real.pi / 2) * ((a : ℂ) + 1) =
        -Complex.I * (Real.pi / 2) * (a : ℂ) + -(Real.pi / 2 * Complex.I) by ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      ring_nf; rw [Complex.I_sq]; ring
    · rw [hf₂₁_eq]; dsimp only [f₁₂, L]; rw [smul_smul]; congr 1; push_cast
      rw [show Complex.I * (Real.pi / 2) * ((b : ℂ) + 1) =
        Complex.I * (Real.pi / 2) * (b : ℂ) + Real.pi / 2 * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  have hdiff12 : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry f₁₂) p :=
    differentiableAt_cexp_pair (-Complex.I * (Real.pi / 2)) (Complex.I * (Real.pi / 2))
      (ket (fun _ ↦ false))
  have hfree : ∀ x₁ x₂, 0 < x₁ → x₁ < L → 0 < x₂ → x₂ < L → x₁ ≠ x₂ →
      twoParticleKineticAction (twoParticleAnsatz f₁₂ f₂₁ L) x₁ x₂ t = 0 :=
    fun x₁ x₂ hx₁0 hx₁L hx₂0 hx₂L hne ↦ twoParticleKineticAction_ansatz_eq_zero f₁₂ f₂₁
      hx₁0 hx₁L hx₂0 hx₂L hne (fun _ ↦ hdiff12 _) fun _ ↦ by
        rw [show Function.uncurry f₂₁ = fun p ↦ Complex.I • Function.uncurry f₁₂ p from
          funext fun ⟨a, b⟩ ↦ hf₂₁_eq a b]; exact (hdiff12 _).const_smul Complex.I
  have hc2 : twoParticleJumpResidual 2 (g t) (f₁₂ (lightConeR x t) (lightConeL x t))
      (f₂₁ (lightConeR x t) (lightConeL x t)) = 0 :=
    (twoParticleJumpResidual_two_iff_gnSMatrix (g := g) (z₁ := lightConeR x t)
      (zbar₂ := lightConeL x t) (by simp [g]) h1 h2 h3 _ _).mpr rfl
  refine ⟨⟨by norm_num [x], by norm_num [x, L]⟩, fun _ _ ↦ rfl, hpbc, hfree, hc2, fun hz ↦ ?_⟩
  have hdiff := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp (fun _ ↦ false))
    (show twoParticleJumpResidual 2 (g t) (f₁₂ (lightConeR x t) (lightConeL x t))
        (f₂₁ (lightConeR x t) (lightConeL x t)) -
      twoParticleJumpResidual 1 (g t) (f₁₂ (lightConeR x t) (lightConeL x t))
        (f₂₁ (lightConeR x t) (lightConeL x t)) = 0 by rw [hc2, hz, sub_zero])
  have hp : pauliDotOp (0 : Fin 2) 1 (ket (fun _ ↦ false)) = ket (fun _ ↦ false) := by
    rw [pauliDotOp_eq_two_smul_siteSwapOp_sub_one (by decide : (0 : Fin 2) ≠ 1)]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
      siteSwapOp_ket_false]; module
  have hv : f₁₂ (lightConeR x t) (lightConeL x t) = ket (fun _ ↦ false) := by
    dsimp only [f₁₂, t]; simp only [lightConeR_apply, lightConeL_apply, sub_zero, add_zero]
    rw [← Complex.exp_add, show -Complex.I * (Real.pi / 2) * (x : ℂ) +
      Complex.I * (Real.pi / 2) * (x : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  simp only [PiLp.sub_apply, twoParticleJumpResidual_def, hf₂₁_eq, hv, g, t, map_smul, map_add,
    hp, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply, ↓reduceIte,
    PiLp.zero_apply] at hdiff; norm_num [Complex.ext_iff] at hdiff

end TwoParticle

section ThreeParticle

/-- Three-particle $(1, 2)$ wavefunction ansatz $F^{RLL}(x_1, x_2, x_3, t)$ over all $6$ chambers
(`eq:3pwf`, L257-L260). -/
@[nolint defsWithUnderscore] noncomputable def threeParticleAnsatz
    (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) (L x₁ x₂ x₃ t : ℝ) :
    QubitSpace 3 :=
  let z₁ := lightConeR x₁ t; let zbar₂ := lightConeL x₂ t; let zbar₃ := lightConeL x₃ t
  (intervalCutoff L x₁ * intervalCutoff L x₂ * intervalCutoff L x₃) •
    ((heaviside (x₂ - x₁) * heaviside (x₃ - x₂)) • f₁₂₃ z₁ zbar₂ zbar₃ +
     (heaviside (x₂ - x₃) * heaviside (x₃ - x₁)) • f₁₃₂ z₁ zbar₂ zbar₃ +
     (heaviside (x₁ - x₂) * heaviside (x₃ - x₁)) • f₂₁₃ z₁ zbar₂ zbar₃ +
     (heaviside (x₂ - x₁) * heaviside (x₁ - x₃)) • f₃₁₂ z₁ zbar₂ zbar₃ +
     (heaviside (x₁ - x₃) * heaviside (x₃ - x₂)) • f₂₃₁ z₁ zbar₂ zbar₃ +
     (heaviside (x₂ - x₃) * heaviside (x₁ - x₂)) • f₃₂₁ z₁ zbar₂ zbar₃)

lemma threeParticleAnsatz_def
    (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) (L x₁ x₂ x₃ t : ℝ) :
    threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L x₁ x₂ x₃ t =
      let z₁ := lightConeR x₁ t; let zbar₂ := lightConeL x₂ t; let zbar₃ := lightConeL x₃ t
      (intervalCutoff L x₁ * intervalCutoff L x₂ * intervalCutoff L x₃) •
        ((heaviside (x₂ - x₁) * heaviside (x₃ - x₂)) • f₁₂₃ z₁ zbar₂ zbar₃ +
         (heaviside (x₂ - x₃) * heaviside (x₃ - x₁)) • f₁₃₂ z₁ zbar₂ zbar₃ +
         (heaviside (x₁ - x₂) * heaviside (x₃ - x₁)) • f₂₁₃ z₁ zbar₂ zbar₃ +
         (heaviside (x₂ - x₁) * heaviside (x₁ - x₃)) • f₃₁₂ z₁ zbar₂ zbar₃ +
         (heaviside (x₁ - x₃) * heaviside (x₃ - x₂)) • f₂₃₁ z₁ zbar₂ zbar₃ +
         (heaviside (x₂ - x₃) * heaviside (x₁ - x₂)) • f₃₂₁ z₁ zbar₂ zbar₃) := by rfl

private lemma threeParticle_cutoffs_eq_one {L a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hc : c < L) :
    intervalCutoff L a = 1 ∧ intervalCutoff L b = 1 ∧ intervalCutoff L c = 1 :=
  ⟨intervalCutoff_eq_one ha (hab.trans (hbc.trans hc)),
   intervalCutoff_eq_one (ha.trans hab) (hbc.trans hc),
   intervalCutoff_eq_one (ha.trans (hab.trans hbc)) hc⟩

/-- Chamber reductions of `threeParticleAnsatz` on $(0, L)^3$ across all $6$ orderings. -/
theorem threeParticleAnsatz_chambers
    (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) {L x₁ x₂ x₃ : ℝ} (t : ℝ) :
    (0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < L → threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁
      L x₁ x₂ x₃ t = f₁₂₃ (lightConeR x₁ t) (lightConeL x₂ t) (lightConeL x₃ t)) ∧
    (0 < x₁ → x₁ < x₃ → x₃ < x₂ → x₂ < L → threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁
      L x₁ x₂ x₃ t = f₁₃₂ (lightConeR x₁ t) (lightConeL x₂ t) (lightConeL x₃ t)) ∧
    (0 < x₂ → x₂ < x₁ → x₁ < x₃ → x₃ < L → threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁
      L x₁ x₂ x₃ t = f₂₁₃ (lightConeR x₁ t) (lightConeL x₂ t) (lightConeL x₃ t)) ∧
    (0 < x₃ → x₃ < x₁ → x₁ < x₂ → x₂ < L → threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁
      L x₁ x₂ x₃ t = f₃₁₂ (lightConeR x₁ t) (lightConeL x₂ t) (lightConeL x₃ t)) ∧
    (0 < x₂ → x₂ < x₃ → x₃ < x₁ → x₁ < L → threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁
      L x₁ x₂ x₃ t = f₂₃₁ (lightConeR x₁ t) (lightConeL x₂ t) (lightConeL x₃ t)) ∧
    (0 < x₃ → x₃ < x₂ → x₂ < x₁ → x₁ < L → threeParticleAnsatz f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁
      L x₁ x₂ x₃ t = f₃₂₁ (lightConeR x₁ t) (lightConeL x₂ t) (lightConeL x₃ t)) := by
  refine ⟨fun h1 h12 h23 h3 ↦ ?_, fun h1 h13 h32 h2 ↦ ?_, fun h2 h21 h13 h3 ↦ ?_,
    fun h3 h31 h12 h2 ↦ ?_, fun h2 h23 h31 h1 ↦ ?_, fun h3 h32 h21 h1 ↦ ?_⟩
  · obtain ⟨c1, c2, c3⟩ := threeParticle_cutoffs_eq_one h1 h12 h23 h3
    obtain ⟨p12, n12, p23, n23, _, n13⟩ := heaviside_triple h12 h23
    simp [threeParticleAnsatz_def, c1, c2, c3, p12, p23, n23, n12, n13]
  · obtain ⟨c1, c3, c2⟩ := threeParticle_cutoffs_eq_one h1 h13 h32 h2
    obtain ⟨p13, n13, p32, n32, _, n12⟩ := heaviside_triple h13 h32
    simp [threeParticleAnsatz_def, c1, c2, c3, p32, p13, n32, n13, n12]
  · obtain ⟨c2, c1, c3⟩ := threeParticle_cutoffs_eq_one h2 h21 h13 h3
    obtain ⟨p21, n21, p13, n13, _, n23⟩ := heaviside_triple h21 h13
    simp [threeParticleAnsatz_def, c1, c2, c3, p21, p13, n21, n13, n23]
  · obtain ⟨c3, c1, c2⟩ := threeParticle_cutoffs_eq_one h3 h31 h12 h2
    obtain ⟨p31, n31, p12, n12, _, n32⟩ := heaviside_triple h31 h12
    simp [threeParticleAnsatz_def, c1, c2, c3, p12, p31, n12, n31, n32]
  · obtain ⟨c2, c3, c1⟩ := threeParticle_cutoffs_eq_one h2 h23 h31 h1
    obtain ⟨p23, n23, p31, n31, _, n21⟩ := heaviside_triple h23 h31
    simp [threeParticleAnsatz_def, c1, c2, c3, p31, p23, n31, n23, n21]
  · obtain ⟨c3, c2, c1⟩ := threeParticle_cutoffs_eq_one h3 h32 h21 h1
    obtain ⟨p32, n32, p21, n21, _, n31⟩ := heaviside_triple h32 h21
    simp [threeParticleAnsatz_def, c1, c2, c3, p32, p21, n32, n21, n31]

/-- Plus-branch time-dependent integrable coupling $g_+(t)$ (`eq:intstrength`, L275). -/
@[nolint defsWithUnderscore] noncomputable def integrableCouplingPlus (α β : ℂ) (t : ℝ) : ℂ :=
  (2 / 3 : ℂ) * (-2 * (2 * α * (t : ℂ) + β) + Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3))

lemma integrableCouplingPlus_def (α β : ℂ) (t : ℝ) : integrableCouplingPlus α β t =
    (2 / 3 : ℂ) * (-2 * (2 * α * (t : ℂ) + β) +
      Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3)) := by rfl

/-- Minus-branch time-dependent integrable coupling $g_-(t)$ (`eq:intstrength`, L275). -/
@[nolint defsWithUnderscore] noncomputable def integrableCouplingMinus (α β : ℂ) (t : ℝ) : ℂ :=
  (2 / 3 : ℂ) * (-2 * (2 * α * (t : ℂ) + β) - Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3))

lemma integrableCouplingMinus_def (α β : ℂ) (t : ℝ) : integrableCouplingMinus α β t =
    (2 / 3 : ℂ) * (-2 * (2 * α * (t : ℂ) + β) -
      Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3)) := by rfl

/-- Real-valued plus-branch integrable coupling strength $g_+(t)$ (`eq:intstrength`, L275). -/
@[nolint defsWithUnderscore] noncomputable def integrableCouplingRealPlus (α β t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (-2 * (2 * α * t + β) + Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3))

/-- Real-valued minus-branch integrable coupling strength $g_-(t)$ (`eq:intstrength`, L275). -/
@[nolint defsWithUnderscore] noncomputable def integrableCouplingRealMinus (α β t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (-2 * (2 * α * t + β) - Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3))

lemma integrableCouplingRealPlus_def (α β t : ℝ) : integrableCouplingRealPlus α β t =
    (2 / 3 : ℝ) * (-2 * (2 * α * t + β) + Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3)) := by rfl

lemma integrableCouplingRealMinus_def (α β t : ℝ) : integrableCouplingRealMinus α β t =
    (2 / 3 : ℝ) * (-2 * (2 * α * t + β) - Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3)) := by rfl

/-- Quadratic equivalence (`eq:intconst`, L271): for $g(t) \ne 0$, $f(2t) = 2\alpha t + \beta$ iff
$3 g(t)^2 + 8(2\alpha t + \beta) g(t) - 4 = 0$. -/
theorem gnCouplingParam_eq_affine_iff_quadratic {g : ℝ → ℂ} {α β : ℂ} {t : ℝ} (hgt : g t ≠ 0) :
    gnCouplingParam g (2 * t) = 2 * α * (t : ℂ) + β ↔
      3 * g t ^ 2 + 8 * (2 * α * (t : ℂ) + β) * g t - 4 = 0 := by
  rw [gnCouplingParam_def, show (2 * t) / 2 = t by ring,
    div_eq_iff (mul_ne_zero (by norm_num) hgt)]
  exact ⟨fun h ↦ by linear_combination -4 * h, fun h ↦ by linear_combination -(1 / 4 : ℂ) * h⟩

private lemma two_mul_add_sub_csqrt_ne_zero (w s : ℂ) (hs : s ^ 2 = 4 * w ^ 2 + 3) :
    -2 * w + s ≠ 0 ∧ -2 * w - s ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show s = 2 * w by linear_combination h] at hs
    exact absurd (by linear_combination -hs : (3 : ℂ) = 0) (by norm_num)
  · rw [show s = -2 * w by linear_combination -h] at hs
    exact absurd (by linear_combination -hs : (3 : ℂ) = 0) (by norm_num)

/-- Both branches `integrableCouplingPlus` and `integrableCouplingMinus` are nonzero and satisfy
`gnCouplingParam g (2 * t) = 2 * α * t + β` (`eq:intconst`, `eq:intstrength`). -/
theorem gnCouplingParam_integrableCoupling (α β : ℂ) (t : ℝ) :
    integrableCouplingPlus α β t ≠ 0 ∧ integrableCouplingMinus α β t ≠ 0 ∧
      gnCouplingParam (integrableCouplingPlus α β) (2 * t) = 2 * α * (t : ℂ) + β ∧
      gnCouplingParam (integrableCouplingMinus α β) (2 * t) = 2 * α * (t : ℂ) + β := by
  have hs := Complex.sq_sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3)
  have hne := two_mul_add_sub_csqrt_ne_zero (2 * α * (t : ℂ) + β) _ hs
  have hp : integrableCouplingPlus α β t ≠ 0 := mul_ne_zero (by norm_num) hne.1
  have hm : integrableCouplingMinus α β t ≠ 0 := mul_ne_zero (by norm_num) hne.2
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [gnCouplingParam_eq_affine_iff_quadratic hp, integrableCouplingPlus_def]
    linear_combination (4 / 3 : ℂ) * hs
  · rw [gnCouplingParam_eq_affine_iff_quadratic hm, integrableCouplingMinus_def]
    linear_combination (4 / 3 : ℂ) * hs

/-- Exhaustive converse: any nonvanishing $g(t)$ solving `gnCouplingParam g (2 * t) = 2 * α * t + β`
equals `integrableCouplingPlus α β t` or `integrableCouplingMinus α β t`. -/
theorem eq_integrableCoupling_of_gnCouplingParam_eq_affine {g : ℝ → ℂ} {α β : ℂ} {t : ℝ}
    (hgt : g t ≠ 0) (hf : gnCouplingParam g (2 * t) = 2 * α * (t : ℂ) + β) :
    g t = integrableCouplingPlus α β t ∨ g t = integrableCouplingMinus α β t := by
  have hq := (gnCouplingParam_eq_affine_iff_quadratic hgt).mp hf
  have hs := Complex.sq_sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3)
  have hfac : (g t - integrableCouplingPlus α β t) *
      (g t - integrableCouplingMinus α β t) = 0 := by
    rw [integrableCouplingPlus_def, integrableCouplingMinus_def]
    linear_combination (1 / 3 : ℂ) * hq - (4 / 9 : ℂ) * hs
  exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Real-parameter verification of `integrableCouplingRealPlus` and `integrableCouplingRealMinus`
(`eq:intstrength`, L275). -/
theorem gnCouplingParam_integrableCouplingReal (α β t : ℝ) :
    integrableCouplingRealPlus α β t ≠ 0 ∧ integrableCouplingRealMinus α β t ≠ 0 ∧
      gnCouplingParam (fun s ↦ (integrableCouplingRealPlus α β s : ℂ)) (2 * t) =
        2 * (α : ℂ) * (t : ℂ) + (β : ℂ) ∧
      gnCouplingParam (fun s ↦ (integrableCouplingRealMinus α β s : ℂ)) (2 * t) =
        2 * (α : ℂ) * (t : ℂ) + (β : ℂ) := by
  have hsq : Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3) ^ 2 = 4 * (2 * α * t + β) ^ 2 + 3 :=
    Real.sq_sqrt (by positivity)
  have hp : integrableCouplingRealPlus α β t ≠ 0 := fun h ↦ by
    have h1 : Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3) = 2 * (2 * α * t + β) := by
      rw [integrableCouplingRealPlus_def] at h; linarith
    rw [h1] at hsq; linarith
  have hm : integrableCouplingRealMinus α β t ≠ 0 := fun h ↦ by
    have h1 : Real.sqrt (4 * (2 * α * t + β) ^ 2 + 3) = -2 * (2 * α * t + β) := by
      rw [integrableCouplingRealMinus_def] at h; linarith
    rw [h1] at hsq; linarith
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [@gnCouplingParam_eq_affine_iff_quadratic
      (fun s ↦ (integrableCouplingRealPlus α β s : ℂ)) (α : ℂ) (β : ℂ) t
      (Complex.ofReal_ne_zero.mpr hp)]
    norm_cast; rw [integrableCouplingRealPlus_def]; linear_combination (4 / 3 : ℝ) * hsq
  · rw [@gnCouplingParam_eq_affine_iff_quadratic
      (fun s ↦ (integrableCouplingRealMinus α β s : ℂ)) (α : ℂ) (β : ℂ) t
      (Complex.ofReal_ne_zero.mpr hm)]
    norm_cast; rw [integrableCouplingRealMinus_def]; linear_combination (4 / 3 : ℝ) * hsq

private lemma threeParticle_yangBaxter_aux {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : ℝ → ℂ} {α β : ℂ} {zR z₁ z₂ : ℝ}
    (h₁ : gnCouplingParam g (z₁ - zR) = α * (z₁ - zR : ℂ) + β)
    (h₂ : gnCouplingParam g (z₂ - zR) = α * (z₂ - zR : ℂ) + β) :
    gnSMatrix g zR z₁ i j * gnSMatrix g zR z₂ i k * sameChiralitySMatrix α z₁ z₂ j k =
      sameChiralitySMatrix α z₁ z₂ j k * gnSMatrix g zR z₂ i k * gnSMatrix g zR z₁ i j := by
  by_cases hα : α = 0
  · subst hα; simp only [zero_mul, zero_add] at h₁ h₂
    rw [gnSMatrix_def, gnSMatrix_def, h₁, h₂, sameChiralitySMatrix_zero]
    have hyb := xxxRPoly_yangBaxter hij hik hjk (Complex.I * β) (Complex.I * β) (-1)
    rw [sub_self, xxxRPoly_zero, neg_neg, one_smul] at hyb
    simp only [xxxRPoly_def, neg_smul, one_smul, sub_neg_eq_add] at hyb
    simp only [smul_mul_assoc, mul_smul_comm]; rw [hyb]; simp only [smul_smul]; congr 1; ring
  · rw [gnSMatrix_eq_xxxRMatrix i j hα h₁, gnSMatrix_eq_xxxRMatrix i k hα h₂,
      sameChiralitySMatrix_eq_xxxRMatrix hα z₁ z₂ j k]
    have hdiff : ((z₂ - zR : ℂ) + β / α) - ((z₁ - zR : ℂ) + β / α) = ((z₂ - z₁ : ℝ) : ℂ) := by
      push_cast; ring
    simp only [smul_mul_assoc, mul_smul_comm]; rw [← hdiff, xxxRMatrix_yangBaxter hij hik hjk]
    module

/-- **Yang-Baxter Sufficiency (`eq:YB`, L288)**: if $f(x) = \alpha x + \beta$ (both $\alpha \ne 0$
and constant $\alpha = 0$), `gnSMatrix` and `sameChiralitySMatrix` satisfy the Yang-Baxter
algebra $S^{12} S^{13} S'^{23} = S'^{23} S^{13} S^{12}$. -/
theorem threeParticle_yangBaxter {g : ℝ → ℂ} {α β : ℂ} {z₁ zbar₂ zbar₃ : ℝ}
    (h₁₂ : gnCouplingParam g (zbar₂ - z₁) = α * (zbar₂ - z₁ : ℂ) + β)
    (h₁₃ : gnCouplingParam g (zbar₃ - z₁) = α * (zbar₃ - z₁ : ℂ) + β) :
    gnSMatrix g z₁ zbar₂ (0 : Fin 3) 1 * gnSMatrix g z₁ zbar₃ 0 2 *
        sameChiralitySMatrix α zbar₂ zbar₃ 1 2 =
      sameChiralitySMatrix α zbar₂ zbar₃ 1 2 * gnSMatrix g z₁ zbar₃ 0 2 *
        gnSMatrix g z₁ zbar₂ 0 1 :=
  threeParticle_yangBaxter_aux (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) h₁₂ h₁₃

private lemma threeParticle_yangBaxter_nec_aux {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} {zR z₁ z₂ : ℝ}
    (hω₁ : gnPhaseFactor g (z₁ - zR) ≠ 0) (hω₂ : gnPhaseFactor g (z₂ - zR) ≠ 0)
    (hd₁ : Complex.I * gnCouplingParam g (z₁ - zR) + 1 ≠ 0)
    (hd₂ : Complex.I * gnCouplingParam g (z₂ - zR) + 1 ≠ 0) (hd' : Complex.I * h z₁ z₂ + 1 ≠ 0)
    (hybe : gnSMatrix g zR z₁ i j * gnSMatrix g zR z₂ i k * ((Complex.I * h z₁ z₂ + 1)⁻¹ •
        ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp j k)) =
      ((Complex.I * h z₁ z₂ + 1)⁻¹ •
        ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp j k)) *
        gnSMatrix g zR z₂ i k * gnSMatrix g zR z₁ i j) :
    gnCouplingParam g (z₂ - zR) - gnCouplingParam g (z₁ - zR) = h z₁ z₂ := by
  have hS : ∀ (z : ℝ) (l m : Fin N), gnSMatrix g zR z l m = (gnPhaseFactor g (z - zR) *
      (Complex.I * gnCouplingParam g (z - zR) + 1)⁻¹) •
      xxxRPoly (Complex.I * gnCouplingParam g (z - zR)) (-1) l m := fun z l m ↦ by
    rw [gnSMatrix_def, xxxRPoly_def, smul_smul]; simp [sub_neg_eq_add, one_smul]
  have hS' : ((Complex.I * h z₁ z₂ + 1)⁻¹ •
      ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp j k)) =
      (Complex.I * h z₁ z₂ + 1)⁻¹ • xxxRPoly (Complex.I * h z₁ z₂) (-1) j k := by
    rw [xxxRPoly_def]; simp [sub_neg_eq_add, one_smul]
  rw [hS z₁ i j, hS z₂ i k, hS'] at hybe; simp only [smul_mul_assoc, mul_smul_comm] at hybe
  let C : ℂ := gnPhaseFactor g (z₁ - zR) * (Complex.I * gnCouplingParam g (z₁ - zR) + 1)⁻¹ *
    (gnPhaseFactor g (z₂ - zR) * (Complex.I * gnCouplingParam g (z₂ - zR) + 1)⁻¹) *
    (Complex.I * h z₁ z₂ + 1)⁻¹
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hω₁ (inv_ne_zero hd₁))
    (mul_ne_zero hω₂ (inv_ne_zero hd₂))) (inv_ne_zero hd')
  have hybe' : C • (xxxRPoly (Complex.I * gnCouplingParam g (z₁ - zR)) (-1) i j *
        xxxRPoly (Complex.I * gnCouplingParam g (z₂ - zR)) (-1) i k *
        xxxRPoly (Complex.I * h z₁ z₂) (-1) j k) =
      C • (xxxRPoly (Complex.I * h z₁ z₂) (-1) j k *
        xxxRPoly (Complex.I * gnCouplingParam g (z₂ - zR)) (-1) i k *
        xxxRPoly (Complex.I * gnCouplingParam g (z₁ - zR)) (-1) i j) := by
    simpa only [C, smul_smul, mul_assoc, mul_comm, mul_left_comm] using hybe
  have hiff := (xxxRPoly_yangBaxter_iff hij hik hjk _ _ _ _).mp ((smul_right_inj hC).mp hybe')
  have h0 : Complex.I * (gnCouplingParam g (z₁ - zR) + h z₁ z₂ -
      gnCouplingParam g (z₂ - zR)) = 0 := by linear_combination hiff
  linear_combination -(mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

/-- **Pointwise Yang-Baxter Necessity (`arXiv:2510.14764v1`, L289)**: away from poles, YBE with
any swap-linear operator depending only on $(\bar{z}_2, \bar{z}_3)$ forces
$f(\bar{z}_3 - z_1) - f(\bar{z}_2 - z_1) = h(\bar{z}_2, \bar{z}_3)$. -/
theorem threeParticle_yangBaxter_nec_pointwise {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} {z₁ zbar₂ zbar₃ : ℝ}
    (hω₂ : gnPhaseFactor g (zbar₂ - z₁) ≠ 0) (hω₃ : gnPhaseFactor g (zbar₃ - z₁) ≠ 0)
    (hd₂ : Complex.I * gnCouplingParam g (zbar₂ - z₁) + 1 ≠ 0)
    (hd₃ : Complex.I * gnCouplingParam g (zbar₃ - z₁) + 1 ≠ 0)
    (hd' : Complex.I * h zbar₂ zbar₃ + 1 ≠ 0)
    (hybe : gnSMatrix g z₁ zbar₂ 0 1 * gnSMatrix g z₁ zbar₃ 0 2 *
        ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ •
          ((Complex.I * h zbar₂ zbar₃) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) =
      ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ •
        ((Complex.I * h zbar₂ zbar₃) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) *
        gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₁ zbar₂ 0 1) :
    gnCouplingParam g (zbar₃ - z₁) - gnCouplingParam g (zbar₂ - z₁) = h zbar₂ zbar₃ :=
  threeParticle_yangBaxter_nec_aux (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
    hω₂ hω₃ hd₂ hd₃ hd' hybe

private lemma affine_of_cauchy_continuous {f : ℝ → ℂ} (hcont : Continuous f)
    (hcauchy : ∀ x y : ℝ, f (x + y) - f x = f y - f 0) :
    ∃ α β : ℂ, ∀ x : ℝ, f x = α * (x : ℂ) + β := by
  let φ : ℝ →+ ℂ :=
    { toFun := fun x ↦ f x - f 0, map_zero' := sub_self _,
      map_add' := fun x y ↦ by linear_combination hcauchy x y }
  let Lφ : ℝ →L[ℝ] ℂ := φ.toRealLinearMap (hcont.sub continuous_const)
  refine ⟨f 1 - f 0, f 0, fun x ↦ ?_⟩
  have hx : Lφ x = x • Lφ 1 := by simpa [smul_eq_mul] using Lφ.map_smul x (1 : ℝ)
  change φ x = (x : ℝ) • φ 1 at hx; rw [Complex.real_smul] at hx
  dsimp [φ] at hx; linear_combination hx

/-- Global Yang-Baxter necessity (Cauchy functional equation and $\mathbb{Q}$-affinity). -/
theorem gnCouplingParam_cauchy_of_yangBaxter {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ}
    (hω : ∀ x, gnPhaseFactor g x ≠ 0) (hd : ∀ x, Complex.I * gnCouplingParam g x + 1 ≠ 0)
    (hd' : ∀ zbar₂ zbar₃, Complex.I * h zbar₂ zbar₃ + 1 ≠ 0)
    (hybe : ∀ z₁ zbar₂ zbar₃ : ℝ, gnSMatrix g z₁ zbar₂ 0 1 * gnSMatrix g z₁ zbar₃ 0 2 *
        ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ • ((Complex.I * h zbar₂ zbar₃) •
          (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) =
      ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ • ((Complex.I * h zbar₂ zbar₃) •
        (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) *
        gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₁ zbar₂ 0 1) :
    (∀ x y : ℝ, gnCouplingParam g (x + y) - gnCouplingParam g x =
      gnCouplingParam g y - gnCouplingParam g 0) ∧
    (∀ q : ℚ, gnCouplingParam g q =
      (gnCouplingParam g 1 - gnCouplingParam g 0) * (q : ℂ) + gnCouplingParam g 0) := by
  have hcauchy : ∀ x y : ℝ, gnCouplingParam g (x + y) - gnCouplingParam g x =
      gnCouplingParam g y - gnCouplingParam g 0 := fun x y ↦ by
    have h1 := threeParticle_yangBaxter_nec_pointwise (hω _) (hω _) (hd _) (hd _) (hd' _ _)
      (hybe 0 0 y)
    have h2 := threeParticle_yangBaxter_nec_pointwise (hω _) (hω _) (hd _) (hd _) (hd' _ _)
      (hybe (-x) 0 y)
    simp only [sub_zero, sub_neg_eq_add, zero_add] at h1 h2
    rw [add_comm x y]; linear_combination h2 - h1
  refine ⟨hcauchy, fun q ↦ ?_⟩
  let φ : ℝ →+ ℂ :=
    { toFun := fun x ↦ gnCouplingParam g x - gnCouplingParam g 0, map_zero' := sub_self _,
      map_add' := fun x y ↦ by linear_combination hcauchy x y }
  have hq : φ (q : ℝ) = (q : ℂ) * φ 1 := by
    simpa [φ, Rat.smul_def, smul_eq_mul, mul_comm] using map_rat_smul φ q (1 : ℝ)
  dsimp [φ] at hq; linear_combination hq

/-- **Continuous Yang-Baxter Necessity (`arXiv:2510.14764v1`, L289)**: continuity plus YBE
forces $f(x) = \alpha x + \beta$ for constants $\alpha, \beta \in \mathbb{C}$. -/
theorem gnCouplingParam_affine_of_yangBaxter_continuous {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ}
    (hcont : Continuous (gnCouplingParam g)) (hω : ∀ x, gnPhaseFactor g x ≠ 0)
    (hd : ∀ x, Complex.I * gnCouplingParam g x + 1 ≠ 0)
    (hd' : ∀ zbar₂ zbar₃, Complex.I * h zbar₂ zbar₃ + 1 ≠ 0)
    (hybe : ∀ z₁ zbar₂ zbar₃ : ℝ, gnSMatrix g z₁ zbar₂ 0 1 * gnSMatrix g z₁ zbar₃ 0 2 *
        ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ • ((Complex.I * h zbar₂ zbar₃) •
          (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) =
      ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ • ((Complex.I * h zbar₂ zbar₃) •
        (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) *
        gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₁ zbar₂ 0 1) :
    ∃ α β : ℂ, ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β :=
  affine_of_cauchy_continuous hcont (gnCouplingParam_cauchy_of_yangBaxter hω hd hd' hybe).1

/-- Real continuous nonvanishing coupling specialization of Yang-Baxter necessity (`L289`). -/
theorem gnCouplingParam_affine_of_yangBaxter_real {g : ℝ → ℝ} (hgcont : Continuous g)
    (hgnz : ∀ t : ℝ, g t ≠ 0) {h : ℝ → ℝ → ℂ}
    (hd' : ∀ zbar₂ zbar₃, Complex.I * h zbar₂ zbar₃ + 1 ≠ 0)
    (hybe : ∀ z₁ zbar₂ zbar₃ : ℝ,
      gnSMatrix (fun s ↦ (g s : ℂ)) z₁ zbar₂ 0 1 * gnSMatrix (fun s ↦ (g s : ℂ)) z₁ zbar₃ 0 2 *
        ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ •
          ((Complex.I * h zbar₂ zbar₃) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) =
      ((Complex.I * h zbar₂ zbar₃ + 1)⁻¹ •
        ((Complex.I * h zbar₂ zbar₃) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 1 2)) *
        gnSMatrix (fun s ↦ (g s : ℂ)) z₁ zbar₃ 0 2 * gnSMatrix (fun s ↦ (g s : ℂ)) z₁ zbar₂ 0 1) :
    ∃ α β : ℝ, ∀ x : ℝ,
      gnCouplingParam (fun s ↦ (g s : ℂ)) x = (α : ℂ) * (x : ℂ) + (β : ℂ) := by
  have hfcont : Continuous (gnCouplingParam (fun s ↦ (g s : ℂ))) := by
    rw [funext (gnCouplingParam_def (fun s ↦ (g s : ℂ)))]
    have hcomp : Continuous (fun x : ℝ ↦ (g (x / 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (hgcont.comp (continuous_id.div_const 2))
    exact Continuous.div ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ)).sub
      (((continuous_const : Continuous fun _ : ℝ ↦ (3 : ℂ)).mul (hcomp.pow 2)).div_const 4))
      ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℂ)).mul hcomp) fun x ↦
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hgnz (x / 2)))
  have hω : ∀ x, gnPhaseFactor (fun s ↦ (g s : ℂ)) x ≠ 0 := fun x ↦
    norm_ne_zero_iff.mp (by rw [norm_gnPhaseFactor_real]; exact one_ne_zero)
  have hd : ∀ x, Complex.I * gnCouplingParam (fun s ↦ (g s : ℂ)) x + 1 ≠ 0 := fun x eq0 ↦ by
    have hre := congrArg Complex.re eq0; simp [Complex.mul_re, gnCouplingParam_real_im] at hre
  obtain ⟨αC, βC, haff⟩ := gnCouplingParam_affine_of_yangBaxter_continuous hfcont hω hd hd' hybe
  have him0 : βC.im = 0 := by
    simpa [gnCouplingParam_real_im] using (congrArg Complex.im (haff 0)).symm
  have him1 : (αC + βC).im = 0 := by
    simpa [gnCouplingParam_real_im] using (congrArg Complex.im (haff 1)).symm
  have hαim : αC.im = 0 := by simpa [Complex.add_im, him0] using him1
  exact ⟨αC.re, βC.re, fun x ↦ by
    simpa [← (Complex.ext rfl hαim : αC = (αC.re : ℂ)),
      ← (Complex.ext rfl him0 : βC = (βC.re : ℂ))] using haff x⟩

/-- Opposite-chirality jump relations for the $(1, 2)$ sector (`eq:3prelLR`, L264). -/
def ThreeParticleRelLR (g : ℝ → ℂ) (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) :
    Prop :=
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₂₁₃ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₂ 0 1 (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₂₃₁ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₃ 0 2 (f₂₁₃ z₁ zbar₂ zbar₃)) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₃₁₂ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₃ 0 2 (f₁₃₂ z₁ zbar₂ zbar₃)) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₃₂₁ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₂ 0 1 (f₃₁₂ z₁ zbar₂ zbar₃))

lemma threeParticleRelLR_def (g : ℝ → ℂ)
    (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) :
    ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ ↔
      (∀ z₁ zbar₂ zbar₃, f₂₁₃ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₂ 0 1 (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
      (∀ z₁ zbar₂ zbar₃, f₂₃₁ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₃ 0 2 (f₂₁₃ z₁ zbar₂ zbar₃)) ∧
      (∀ z₁ zbar₂ zbar₃, f₃₁₂ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₃ 0 2 (f₁₃₂ z₁ zbar₂ zbar₃)) ∧
      (∀ z₁ zbar₂ zbar₃, f₃₂₁ z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₂ 0 1 (f₃₁₂ z₁ zbar₂ zbar₃)) :=
  Iff.rfl

/-- Same-chirality jump relations for the $(1, 2)$ sector (`eq:3prelLL`, L279-L282). -/
def ThreeParticleRelLL (α : ℂ) (f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) : Prop :=
  (∀ z₁ zbar₂ zbar₃ : ℝ,
    f₁₃₂ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ,
    f₃₂₁ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₂₃₁ z₁ zbar₂ zbar₃))

lemma threeParticleRelLL_def (α : ℂ) (f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) :
    ThreeParticleRelLL α f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁ ↔
      (∀ z₁ zbar₂ zbar₃,
        f₁₃₂ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
      (∀ z₁ zbar₂ zbar₃,
        f₃₂₁ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₂₃₁ z₁ zbar₂ zbar₃)) :=
  Iff.rfl

/-- Three-particle periodic boundary conditions (`eq:3ppbc`, L293). -/
def ThreeParticlePBC (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) (L : ℝ) : Prop :=
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₁₂₃ z₁ zbar₂ zbar₃ = f₂₃₁ (z₁ + L) zbar₂ zbar₃) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₂₁₃ z₁ zbar₂ zbar₃ = f₁₃₂ z₁ (zbar₂ + L) zbar₃) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₃₁₂ z₁ zbar₂ zbar₃ = f₁₂₃ z₁ zbar₂ (zbar₃ + L)) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₂₃₁ z₁ zbar₂ zbar₃ = f₃₁₂ z₁ (zbar₂ + L) zbar₃) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₃₂₁ z₁ zbar₂ zbar₃ = f₂₁₃ z₁ zbar₂ (zbar₃ + L)) ∧
  (∀ z₁ zbar₂ zbar₃ : ℝ, f₁₃₂ z₁ zbar₂ zbar₃ = f₃₂₁ (z₁ + L) zbar₂ zbar₃)

lemma threeParticlePBC_def (f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3) (L : ℝ) :
    ThreeParticlePBC f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L ↔
      (∀ z₁ zbar₂ zbar₃, f₁₂₃ z₁ zbar₂ zbar₃ = f₂₃₁ (z₁ + L) zbar₂ zbar₃) ∧
      (∀ z₁ zbar₂ zbar₃, f₂₁₃ z₁ zbar₂ zbar₃ = f₁₃₂ z₁ (zbar₂ + L) zbar₃) ∧
      (∀ z₁ zbar₂ zbar₃, f₃₁₂ z₁ zbar₂ zbar₃ = f₁₂₃ z₁ zbar₂ (zbar₃ + L)) ∧
      (∀ z₁ zbar₂ zbar₃, f₂₃₁ z₁ zbar₂ zbar₃ = f₃₁₂ z₁ (zbar₂ + L) zbar₃) ∧
      (∀ z₁ zbar₂ zbar₃, f₃₂₁ z₁ zbar₂ zbar₃ = f₂₁₃ z₁ zbar₂ (zbar₃ + L)) ∧
      (∀ z₁ zbar₂ zbar₃, f₁₃₂ z₁ zbar₂ zbar₃ = f₃₂₁ (z₁ + L) zbar₂ zbar₃) := Iff.rfl

/-- Route consistency to $f^{321}$ and deduction of the sixth relation from the five defining
relations (`hLR`, `hLL₁`) via `eq:YB` (`arXiv:2510.14764v1`, L288-L291). -/
theorem threeParticle_rel_consistency {g : ℝ → ℂ} {α β : ℂ}
    {f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3}
    (hLR : ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁)
    (hLL₁ : ∀ z₁ zbar₂ zbar₃ : ℝ,
      f₁₃₂ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₁₂₃ z₁ zbar₂ zbar₃))
    {z₁ zbar₂ zbar₃ : ℝ} (h₁₂ : gnCouplingParam g (zbar₂ - z₁) = α * (zbar₂ - z₁ : ℂ) + β)
    (h₁₃ : gnCouplingParam g (zbar₃ - z₁) = α * (zbar₃ - z₁ : ℂ) + β) :
    ((sameChiralitySMatrix α zbar₂ zbar₃ 1 2 * gnSMatrix g z₁ zbar₃ 0 2 *
        gnSMatrix g z₁ zbar₂ 0 1 : Module.End ℂ (QubitSpace 3)) (f₁₂₃ z₁ zbar₂ zbar₃)) =
      f₃₂₁ z₁ zbar₂ zbar₃ ∧
    ((gnSMatrix g z₁ zbar₂ 0 1 * gnSMatrix g z₁ zbar₃ 0 2 *
        sameChiralitySMatrix α zbar₂ zbar₃ 1 2 : Module.End ℂ (QubitSpace 3))
        (f₁₂₃ z₁ zbar₂ zbar₃)) = f₃₂₁ z₁ zbar₂ zbar₃ ∧
    f₃₂₁ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₂₃₁ z₁ zbar₂ zbar₃) := by
  have p2 : ((gnSMatrix g z₁ zbar₂ 0 1 * gnSMatrix g z₁ zbar₃ 0 2 *
      sameChiralitySMatrix α zbar₂ zbar₃ 1 2 : Module.End ℂ (QubitSpace 3))
      (f₁₂₃ z₁ zbar₂ zbar₃)) = f₃₂₁ z₁ zbar₂ zbar₃ := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, ← hLL₁, ← hLR.2.2.1, ← hLR.2.2.2]
  have p1 : ((sameChiralitySMatrix α zbar₂ zbar₃ 1 2 * gnSMatrix g z₁ zbar₃ 0 2 *
      gnSMatrix g z₁ zbar₂ 0 1 : Module.End ℂ (QubitSpace 3)) (f₁₂₃ z₁ zbar₂ zbar₃)) =
      f₃₂₁ z₁ zbar₂ zbar₃ := by rw [← threeParticle_yangBaxter h₁₂ h₁₃, p2]
  have p3 : f₃₂₁ z₁ zbar₂ zbar₃ =
      sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₂₃₁ z₁ zbar₂ zbar₃) := by
    rw [← p1]; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, ← hLR.1, ← hLR.2.1]
  exact ⟨p1, p2, p3⟩

/-- Full `ThreeParticleRelLL` (`eq:3prelLL`, L279-L282) deduced from `ThreeParticleRelLR`, `hLL₁`,
and affine `gnCouplingParam g x = α * x + β` (`eq:intconst`, L271; `eq:YB`, L288-L291). -/
theorem threeParticleRelLL_of_threeParticleRelLR {g : ℝ → ℂ} {α β : ℂ}
    {f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3}
    (hLR : ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁)
    (hLL₁ : ∀ z₁ zbar₂ zbar₃ : ℝ,
      f₁₃₂ z₁ zbar₂ zbar₃ = sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₁₂₃ z₁ zbar₂ zbar₃))
    (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β) :
    ThreeParticleRelLL α f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁ :=
  ⟨hLL₁, fun z₁ zbar₂ zbar₃ ↦ (threeParticle_rel_consistency hLR hLL₁ (z₁ := z₁)
    (zbar₂ := zbar₂) (zbar₃ := zbar₃) (by rw [haff _, Complex.ofReal_sub])
    (by rw [haff _, Complex.ofReal_sub])).2.2⟩

/-- Inverse opposite-chirality two-particle $S$-matrix
$S^{ji}(\bar{z}, z) = (S^{ij}(z, \bar{z}))^{-1}$ (`arXiv:2510.14764v1`, L308). -/
noncomputable def gnSMatrixInv {N : ℕ} (g : ℝ → ℂ) (zL zR : ℝ) (i j : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  (gnPhaseFactor g (zL - zR))⁻¹ • ((1 - Complex.I * gnCouplingParam g (zL - zR))⁻¹ •
    ((-Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) +
      siteSwapOp i j))

lemma gnSMatrixInv_def {N : ℕ} (g : ℝ → ℂ) (zL zR : ℝ) (i j : Fin N) :
    gnSMatrixInv g zL zR i j = (gnPhaseFactor g (zL - zR))⁻¹ •
      ((1 - Complex.I * gnCouplingParam g (zL - zR))⁻¹ •
        ((-Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) +
          siteSwapOp i j)) := by rfl

theorem gnSMatrixInv_comm_indices {N : ℕ} (g : ℝ → ℂ) (zL zR : ℝ) (i j : Fin N) :
    gnSMatrixInv g zL zR i j = gnSMatrixInv g zL zR j i := by
  simp only [gnSMatrixInv_def, siteSwapOp_comm_indices]

/-- Two-sided inverse laws for `gnSMatrix` and `gnSMatrixInv` away from poles. -/
theorem gnSMatrix_mul_gnSMatrixInv {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} (i j : Fin N)
    (hω : gnPhaseFactor g (zL - zR) ≠ 0) (h1 : Complex.I * gnCouplingParam g (zL - zR) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zL - zR) ≠ 0) :
    gnSMatrix g zR zL i j * gnSMatrixInv g zL zR j i = 1 ∧
      gnSMatrixInv g zL zR j i * gnSMatrix g zR zL i j = 1 := by
  rw [← gnSMatrixInv_comm_indices]; exact gnSMatrix_unitarity i j hω h1 h2

private lemma sameChiralitySMatrix_mul_inv_shift {N : ℕ} (α : ℂ) (L z₁ z₂ : ℝ) (i j : Fin N)
    (ha1 : Complex.I * α * ((z₂ - L) - z₁ : ℂ) + 1 ≠ 0)
    (ha2 : Complex.I * α * (z₁ - (z₂ - L) : ℂ) + 1 ≠ 0) :
    sameChiralitySMatrix α z₁ (z₂ - L) i j * sameChiralitySMatrix α z₂ (z₁ + L) j i = 1 ∧
      sameChiralitySMatrix α z₂ (z₁ + L) j i * sameChiralitySMatrix α z₁ (z₂ - L) i j = 1 := by
  have hs : sameChiralitySMatrix α z₂ (z₁ + L) j i = sameChiralitySMatrix α (z₂ - L) z₁ i j := by
    rw [sameChiralitySMatrix_comm_indices]; simp only [sameChiralitySMatrix_def]
    rw [show (((z₁ + L : ℝ) : ℂ) - (z₂ : ℂ)) = ((z₁ : ℂ) - ((z₂ - L : ℝ) : ℂ)) by push_cast; ring]
  rw [hs]
  have ha1' : Complex.I * α * ((z₂ - L : ℝ) - z₁ : ℂ) + 1 ≠ 0 := by push_cast at ha1 ⊢; exact ha1
  have ha2' : Complex.I * α * (z₁ - (z₂ - L : ℝ) : ℂ) + 1 ≠ 0 := by push_cast at ha2 ⊢; exact ha2
  exact ⟨sameChiralitySMatrix_mul_swap i j ha1' ha2', sameChiralitySMatrix_mul_swap i j ha2' ha1'⟩

/-- First three-particle transport operator $Z_1$ in the $(1, 2)$ sector (`L301`). -/
noncomputable def transportOp3Z1 (g : ℝ → ℂ) (z₁ zbar₂ zbar₃ : ℝ) : Module.End ℂ (QubitSpace 3) :=
  gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₁ zbar₂ 0 1

/-- Second three-particle transport operator $Z_2$ in the $(1, 2)$ sector (`L308`). -/
noncomputable def transportOp3Z2 (g : ℝ → ℂ) (α : ℂ) (L z₁ zbar₂ zbar₃ : ℝ) :
    Module.End ℂ (QubitSpace 3) :=
  gnSMatrixInv g zbar₂ (z₁ + L) 1 0 * sameChiralitySMatrix α zbar₂ zbar₃ 1 2

/-- Third three-particle transport operator $Z_3$ in the $(1, 2)$ sector (`L308`). -/
noncomputable def transportOp3Z3 (g : ℝ → ℂ) (α : ℂ) (L z₁ zbar₂ zbar₃ : ℝ) :
    Module.End ℂ (QubitSpace 3) :=
  sameChiralitySMatrix α zbar₃ (zbar₂ + L) 2 1 * gnSMatrixInv g zbar₃ (z₁ + L) 2 0

lemma transportOp3Z1_def (g : ℝ → ℂ) (z₁ zbar₂ zbar₃ : ℝ) :
    transportOp3Z1 g z₁ zbar₂ zbar₃ = gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₁ zbar₂ 0 1 := by rfl

lemma transportOp3Z2_def (g : ℝ → ℂ) (α : ℂ) (L z₁ zbar₂ zbar₃ : ℝ) :
    transportOp3Z2 g α L z₁ zbar₂ zbar₃ =
      gnSMatrixInv g zbar₂ (z₁ + L) 1 0 * sameChiralitySMatrix α zbar₂ zbar₃ 1 2 := by rfl

lemma transportOp3Z3_def (g : ℝ → ℂ) (α : ℂ) (L z₁ zbar₂ zbar₃ : ℝ) :
    transportOp3Z3 g α L z₁ zbar₂ zbar₃ =
      sameChiralitySMatrix α zbar₃ (zbar₂ + L) 2 1 * gnSMatrixInv g zbar₃ (z₁ + L) 2 0 := by rfl

/-- First three-particle matrix difference equation (`eq:3pme1`, L298). -/
theorem threeParticle_matrixDiffEq1 {g : ℝ → ℂ}
    {f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3} {L : ℝ}
    (hLR : ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁)
    (hpbc : ThreeParticlePBC f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L) (z₁ zbar₂ zbar₃ : ℝ) :
    f₁₂₃ (z₁ - L) zbar₂ zbar₃ = transportOp3Z1 g z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃) := by
  rw [hpbc.1 (z₁ - L) zbar₂ zbar₃, sub_add_cancel, hLR.2.1, hLR.1, transportOp3Z1_def]; rfl

/-- Second three-particle matrix difference equation (repaired `eq:3pme2`, L305). -/
theorem threeParticle_matrixDiffEq2 {g : ℝ → ℂ} {α : ℂ}
    {f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3} {L : ℝ}
    (hLR : ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁)
    (hLL : ThreeParticleRelLL α f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁)
    (hpbc : ThreeParticlePBC f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L) {z₁ zbar₂ zbar₃ : ℝ}
    (hω : gnPhaseFactor g (zbar₂ - (z₁ + L)) ≠ 0)
    (h1 : Complex.I * gnCouplingParam g (zbar₂ - (z₁ + L)) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zbar₂ - (z₁ + L)) ≠ 0) :
    f₁₂₃ z₁ (zbar₂ - L) zbar₃ = transportOp3Z2 g α L z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃) := by
  have heq : gnSMatrix g (z₁ + L) zbar₂ (0 : Fin 3) 1 (f₁₂₃ z₁ (zbar₂ - L) zbar₃) =
      sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₁₂₃ z₁ zbar₂ zbar₃) := by
    rw [gnSMatrix_shift_left, ← hLR.1, hpbc.2.1 z₁ (zbar₂ - L) zbar₃, sub_add_cancel, hLL.1]
  have hinv := (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 1 hω h1 h2).2
  calc f₁₂₃ z₁ (zbar₂ - L) zbar₃
      = ((gnSMatrixInv g zbar₂ (z₁ + L) 1 0 * gnSMatrix g (z₁ + L) zbar₂ 0 1 :
          Module.End ℂ (QubitSpace 3)) (f₁₂₃ z₁ (zbar₂ - L) zbar₃)) := by rw [hinv]; rfl
    _ = transportOp3Z2 g α L z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃) := by
          change gnSMatrixInv g zbar₂ (z₁ + L) 1 0
            (gnSMatrix g (z₁ + L) zbar₂ (0 : Fin 3) 1 (f₁₂₃ z₁ (zbar₂ - L) zbar₃)) = _
          rw [heq, transportOp3Z2_def]; rfl

/-- Third three-particle matrix difference equation (repaired `eq:3pme2`, L305). -/
theorem threeParticle_matrixDiffEq3 {g : ℝ → ℂ} {α : ℂ}
    {f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ : ℝ → ℝ → ℝ → QubitSpace 3} {L : ℝ}
    (hLR : ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁)
    (hLL : ThreeParticleRelLL α f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁)
    (hpbc : ThreeParticlePBC f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L) {z₁ zbar₂ zbar₃ : ℝ}
    (hω : gnPhaseFactor g (zbar₃ - (z₁ + L)) ≠ 0)
    (h1 : Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) ≠ 0)
    (ha1 : Complex.I * α * ((zbar₃ - L) - zbar₂ : ℂ) + 1 ≠ 0)
    (ha2 : Complex.I * α * (zbar₂ - (zbar₃ - L) : ℂ) + 1 ≠ 0) :
    f₁₂₃ z₁ zbar₂ (zbar₃ - L) = transportOp3Z3 g α L z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃) := by
  have hrel : gnSMatrix g (z₁ + L) zbar₃ (0 : Fin 3) 2
      (sameChiralitySMatrix α zbar₂ (zbar₃ - L) 1 2 (f₁₂₃ z₁ zbar₂ (zbar₃ - L))) =
      f₁₂₃ z₁ zbar₂ zbar₃ := by
    rw [gnSMatrix_shift_left, ← hLL.1, ← hLR.2.2.1, hpbc.2.2.1 z₁ zbar₂ (zbar₃ - L), sub_add_cancel]
  have hinvS := (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hω h1 h2).2
  have hinvS' := (sameChiralitySMatrix_mul_inv_shift α L zbar₂ zbar₃ (1 : Fin 3) 2 ha1 ha2).2
  calc f₁₂₃ z₁ zbar₂ (zbar₃ - L)
      = ((sameChiralitySMatrix α zbar₃ (zbar₂ + L) 2 1 *
          sameChiralitySMatrix α zbar₂ (zbar₃ - L) 1 2 : Module.End ℂ (QubitSpace 3))
          (f₁₂₃ z₁ zbar₂ (zbar₃ - L))) := by rw [hinvS']; rfl
    _ = sameChiralitySMatrix α zbar₃ (zbar₂ + L) 2 1
          (((gnSMatrixInv g zbar₃ (z₁ + L) 2 0 * gnSMatrix g (z₁ + L) zbar₃ 0 2 :
              Module.End ℂ (QubitSpace 3))
            (sameChiralitySMatrix α zbar₂ (zbar₃ - L) 1 2 (f₁₂₃ z₁ zbar₂ (zbar₃ - L))))) := by
          rw [hinvS]; rfl
    _ = transportOp3Z3 g α L z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃) := by
          change sameChiralitySMatrix α zbar₃ (zbar₂ + L) 2 1 (gnSMatrixInv g zbar₃ (z₁ + L) 2 0
            (gnSMatrix g (z₁ + L) zbar₃ (0 : Fin 3) 2
              (sameChiralitySMatrix α zbar₂ (zbar₃ - L) 1 2 (f₁₂₃ z₁ zbar₂ (zbar₃ - L))))) = _
          rw [hrel, transportOp3Z3_def]; rfl

private lemma transport_comm12_alg {M : Type*} [Monoid M] {A Ainv B C A' A'inv : M}
    (hyb : A * B * C = C * B * A) (hAinv : Ainv * A = 1) (hA' : A' * A'inv = 1) :
    (B * A') * (A'inv * C) = (Ainv * C) * (B * A) := by
  calc (B * A') * (A'inv * C) = B * (A' * A'inv) * C := by simp only [mul_assoc]
    _ = (Ainv * A) * B * C := by rw [hA', mul_one, hAinv, one_mul]
    _ = Ainv * (A * B * C) := by simp only [mul_assoc]
    _ = (Ainv * C) * (B * A) := by rw [hyb]; simp only [mul_assoc]

private lemma transport_comm13_alg {M : Type*} [Monoid M] {A B B' Binv B'inv C' C'inv : M}
    (hyb : A * B' * C' = C' * B' * A) (hBinv : Binv * B = 1) (hB' : B' * B'inv = 1)
    (hC'L : C'inv * C' = 1) (hC'R : C' * C'inv = 1) :
    (B' * A) * (C'inv * B'inv) = (C'inv * Binv) * (B * A) := by
  have hlhs : (B' * A) * (C'inv * B'inv) = C'inv * A := by
    calc (B' * A) * (C'inv * B'inv)
        = (C'inv * C') * (B' * A) * (C'inv * B'inv) := by rw [hC'L, one_mul]
      _ = C'inv * (C' * B' * A) * (C'inv * B'inv) := by simp only [mul_assoc]
      _ = C'inv * (A * B' * C') * (C'inv * B'inv) := by rw [hyb]
      _ = C'inv * A * (B' * (C' * C'inv) * B'inv) := by simp only [mul_assoc]
      _ = C'inv * A := by rw [hC'R, mul_one, hB', mul_one]
  rw [hlhs]; simp only [mul_assoc, ← mul_assoc Binv B A, hBinv, one_mul]

private lemma transport_comm23_alg {M : Type*} [Monoid M] {A Ainv B Binv C Cinv C' C'inv : M}
    (hyb : A * B * C = C * B * A) (hAL : Ainv * A = 1) (hAR : A * Ainv = 1)
    (hBL : Binv * B = 1) (hBR : B * Binv = 1) (hCinv : Cinv * C = 1) (hC' : C' * C'inv = 1) :
    (Ainv * C') * (C'inv * Binv) = (Cinv * Binv) * (Ainv * C) := by
  have h1 : (Cinv * Binv * Ainv * C) * (B * A) = 1 := by
    calc (Cinv * Binv * Ainv * C) * (B * A) = Cinv * Binv * Ainv * (C * B * A) := by
          simp only [mul_assoc]
      _ = Cinv * Binv * Ainv * (A * B * C) := by rw [hyb]
      _ = Cinv * (Binv * ((Ainv * A) * B) * C) := by simp only [mul_assoc]
      _ = 1 := by rw [hAL, one_mul, hBL, one_mul, hCinv]
  have hBA : (B * A) * (Ainv * Binv) = 1 := by
    simp only [mul_assoc, ← mul_assoc A Ainv, hAR, one_mul, hBR]
  calc (Ainv * C') * (C'inv * Binv) = Ainv * (C' * C'inv) * Binv := by simp only [mul_assoc]
    _ = ((Cinv * Binv * Ainv * C) * (B * A)) * (Ainv * Binv) := by rw [hC', mul_one, h1, one_mul]
    _ = (Cinv * Binv * Ainv * C) * ((B * A) * (Ainv * Binv)) := by simp only [mul_assoc]
    _ = (Cinv * Binv) * (Ainv * C) := by rw [hBA, mul_one]; simp only [mul_assoc]

/-- First transport compatibility relation (`eq:comm3p`, L311). -/
theorem transportOp3_comm_12 {g : ℝ → ℂ} {α β : ℂ} (L z₁ zbar₂ zbar₃ : ℝ)
    (hf₁₂ : gnCouplingParam g (zbar₂ - z₁) = α * (zbar₂ - z₁ : ℂ) + β)
    (hf₁₃ : gnCouplingParam g (zbar₃ - z₁) = α * (zbar₃ - z₁ : ℂ) + β)
    (hω : gnPhaseFactor g (zbar₂ - z₁) ≠ 0)
    (h1 : Complex.I * gnCouplingParam g (zbar₂ - z₁) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zbar₂ - z₁) ≠ 0)
    (hωL : gnPhaseFactor g (zbar₂ - (z₁ + L)) ≠ 0)
    (h1L : Complex.I * gnCouplingParam g (zbar₂ - (z₁ + L)) + 1 ≠ 0)
    (h2L : 1 - Complex.I * gnCouplingParam g (zbar₂ - (z₁ + L)) ≠ 0) :
    transportOp3Z1 g z₁ (zbar₂ - L) zbar₃ * transportOp3Z2 g α L z₁ zbar₂ zbar₃ =
      transportOp3Z2 g α L (z₁ - L) zbar₂ zbar₃ * transportOp3Z1 g z₁ zbar₂ zbar₃ := by
  have hA' := (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 1 hωL h1L h2L).1
  rw [gnSMatrix_shift_left] at hA'
  simpa only [transportOp3Z1_def, transportOp3Z2_def, sub_add_cancel] using
    transport_comm12_alg (threeParticle_yangBaxter hf₁₂ hf₁₃)
      (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 1 hω h1 h2).2 hA'

/-- Second transport compatibility relation (`eq:comm3p`, L311). -/
theorem transportOp3_comm_13 {g : ℝ → ℂ} {α β : ℂ} (L z₁ zbar₂ zbar₃ : ℝ)
    (hf₁₂ : gnCouplingParam g (zbar₂ - z₁) = α * (zbar₂ - z₁ : ℂ) + β)
    (hf₁₃L : gnCouplingParam g (zbar₃ - L - z₁) = α * (zbar₃ - L - z₁ : ℂ) + β)
    (hω : gnPhaseFactor g (zbar₃ - z₁) ≠ 0)
    (h1 : Complex.I * gnCouplingParam g (zbar₃ - z₁) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zbar₃ - z₁) ≠ 0)
    (hωL : gnPhaseFactor g (zbar₃ - (z₁ + L)) ≠ 0)
    (h1L : Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) + 1 ≠ 0)
    (h2L : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) ≠ 0)
    (ha1 : Complex.I * α * ((zbar₃ - L) - zbar₂ : ℂ) + 1 ≠ 0)
    (ha2 : Complex.I * α * (zbar₂ - (zbar₃ - L) : ℂ) + 1 ≠ 0) :
    transportOp3Z1 g z₁ zbar₂ (zbar₃ - L) * transportOp3Z3 g α L z₁ zbar₂ zbar₃ =
      transportOp3Z3 g α L (z₁ - L) zbar₂ zbar₃ * transportOp3Z1 g z₁ zbar₂ zbar₃ := by
  have hB' := (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hωL h1L h2L).1
  have hC' := sameChiralitySMatrix_mul_inv_shift α L zbar₂ zbar₃ (1 : Fin 3) 2 ha1 ha2
  rw [gnSMatrix_shift_left] at hB'
  have hf₁₃L' : gnCouplingParam g (zbar₃ - L - z₁) = α * ((zbar₃ - L : ℝ) - z₁ : ℂ) + β := by
    push_cast at hf₁₃L ⊢; exact hf₁₃L
  simpa only [transportOp3Z1_def, transportOp3Z3_def, sub_add_cancel] using
    transport_comm13_alg (threeParticle_yangBaxter hf₁₂ hf₁₃L')
      (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hω h1 h2).2 hB' hC'.2 hC'.1

/-- Third transport compatibility relation (`eq:comm3p`, L311). -/
theorem transportOp3_comm_23 {g : ℝ → ℂ} {α β : ℂ} (L z₁ zbar₂ zbar₃ : ℝ)
    (hf₁₂L : gnCouplingParam g (zbar₂ - (z₁ + L)) = α * (zbar₂ - (z₁ + L) : ℂ) + β)
    (hf₁₃L : gnCouplingParam g (zbar₃ - (z₁ + L)) = α * (zbar₃ - (z₁ + L) : ℂ) + β)
    (hω₂ : gnPhaseFactor g (zbar₂ - (z₁ + L)) ≠ 0)
    (h1₂ : Complex.I * gnCouplingParam g (zbar₂ - (z₁ + L)) + 1 ≠ 0)
    (h2₂ : 1 - Complex.I * gnCouplingParam g (zbar₂ - (z₁ + L)) ≠ 0)
    (hω₃ : gnPhaseFactor g (zbar₃ - (z₁ + L)) ≠ 0)
    (h1₃ : Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) + 1 ≠ 0)
    (h2₃ : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) ≠ 0)
    (ha1 : Complex.I * α * (zbar₃ - zbar₂ : ℂ) + 1 ≠ 0)
    (ha2 : Complex.I * α * (zbar₂ - zbar₃ : ℂ) + 1 ≠ 0)
    (ha1L : Complex.I * α * ((zbar₃ - L) - zbar₂ : ℂ) + 1 ≠ 0)
    (ha2L : Complex.I * α * (zbar₂ - (zbar₃ - L) : ℂ) + 1 ≠ 0) :
    transportOp3Z2 g α L z₁ zbar₂ (zbar₃ - L) * transportOp3Z3 g α L z₁ zbar₂ zbar₃ =
      transportOp3Z3 g α L z₁ (zbar₂ - L) zbar₃ * transportOp3Z2 g α L z₁ zbar₂ zbar₃ := by
  have hA := gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 1 hω₂ h1₂ h2₂
  have hB := gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hω₃ h1₃ h2₃
  have hCinv : sameChiralitySMatrix α zbar₃ zbar₂ (2 : Fin 3) 1 *
      sameChiralitySMatrix α zbar₂ zbar₃ 1 2 = 1 := by
    rw [sameChiralitySMatrix_comm_indices]
    exact sameChiralitySMatrix_mul_swap (1 : Fin 3) 2 ha2 ha1
  simpa only [transportOp3Z2_def, transportOp3Z3_def, sub_add_cancel] using
    transport_comm23_alg (threeParticle_yangBaxter
        (by push_cast at hf₁₂L ⊢; exact hf₁₂L) (by push_cast at hf₁₃L ⊢; exact hf₁₃L))
      hA.2 hA.1 hB.2 hB.1 hCinv
      (sameChiralitySMatrix_mul_inv_shift α L zbar₂ zbar₃ (1 : Fin 3) 2 ha1L ha2L).1

/-- **Literal `eq:3pme2` counterexample (L305)**: for `L = 1`, `g = -2`, `α = 0`, and
explicit non-degenerate amplitudes satisfying `ThreeParticleRelLR`, `ThreeParticleRelLL`,
`ThreeParticlePBC`, and all three repaired equations (`eq:3pme1` and repaired `eq:3pme2`), both
literal equations of `eq:3pme2` fail at `z₁ = z₂ = \bar{z}_2 = \bar{z}_3 = 0`. -/
theorem threeParticle_matrixDiffEq2_literal_counterexample :
    let g : ℝ → ℂ := fun _ ↦ -2; let α : ℂ := 0; let L : ℝ := 1
    let v0 : QubitSpace 3 := ket (fun _ ↦ false)
    let f₁₂₃ : ℝ → ℝ → ℝ → QubitSpace 3 := fun z₁ zbar₂ zbar₃ ↦
      (Complex.exp (Complex.I * Real.pi * (z₁ : ℂ)) * Complex.exp (Complex.I * (Real.pi / 2) *
        (zbar₂ : ℂ)) * Complex.exp (Complex.I * (Real.pi / 2) * (zbar₃ : ℂ))) • v0
    let f₁₃₂ := fun z₁ zbar₂ zbar₃ ↦ sameChiralitySMatrix α zbar₂ zbar₃ 1 2 (f₁₂₃ z₁ zbar₂ zbar₃)
    let f₂₁₃ := fun z₁ zbar₂ zbar₃ ↦ gnSMatrix g z₁ zbar₂ 0 1 (f₁₂₃ z₁ zbar₂ zbar₃)
    let f₂₃₁ := fun z₁ zbar₂ zbar₃ ↦ gnSMatrix g z₁ zbar₃ 0 2 (f₂₁₃ z₁ zbar₂ zbar₃)
    let f₃₁₂ := fun z₁ zbar₂ zbar₃ ↦ gnSMatrix g z₁ zbar₃ 0 2 (f₁₃₂ z₁ zbar₂ zbar₃)
    let f₃₂₁ := fun z₁ zbar₂ zbar₃ ↦ gnSMatrix g z₁ zbar₂ 0 1 (f₃₁₂ z₁ zbar₂ zbar₃)
    ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ ∧
      ThreeParticleRelLL α f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁ ∧
      ThreeParticlePBC f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L ∧
      (∀ z₁ zbar₂ zbar₃, f₁₂₃ (z₁ - L) zbar₂ zbar₃ =
        transportOp3Z1 g z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
      (∀ z₁ zbar₂ zbar₃, f₁₂₃ z₁ (zbar₂ - L) zbar₃ =
        transportOp3Z2 g α L z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
      (∀ z₁ zbar₂ zbar₃, f₁₂₃ z₁ zbar₂ (zbar₃ - L) =
        transportOp3Z3 g α L z₁ zbar₂ zbar₃ (f₁₂₃ z₁ zbar₂ zbar₃)) ∧
      f₁₂₃ 0 (0 - L) 0 ≠ transportOp3Z1 g 0 0 0 (f₁₂₃ 0 0 0) ∧
      f₁₂₃ 0 0 (0 - L) ≠ transportOp3Z1 g 0 0 0 (f₁₂₃ 0 0 0) := by
  intro g α L v0 f₁₂₃ f₁₃₂ f₂₁₃ f₂₃₁ f₃₁₂ f₃₂₁
  have hω : ∀ x : ℝ, gnPhaseFactor g x ≠ 0 := fun x ↦ by
    rw [show g = fun _ ↦ -2 from rfl, gnPhaseFactor_neg_two]; exact Complex.I_ne_zero
  have hden : ∀ x : ℝ, Complex.I * gnCouplingParam g x + 1 ≠ 0 := fun x ↦
    complex_re_ne_zero (by simp [gnCouplingParam_def, g]; norm_num)
  have hden' : ∀ x : ℝ, 1 - Complex.I * gnCouplingParam g x ≠ 0 := fun x ↦
    complex_re_ne_zero (by simp [gnCouplingParam_def, g]; norm_num)
  have hSf : ∀ a b i j x y z, gnSMatrix g a b i j (f₁₂₃ x y z) = Complex.I • f₁₂₃ x y z :=
    fun a b i j x y z ↦ by
      dsimp only [f₁₂₃, v0]; rw [map_smul, gnSMatrix_neg_two_ket_false, smul_comm]
  have hS'f : ∀ a b i j x y z, sameChiralitySMatrix α a b i j (f₁₂₃ x y z) = f₁₂₃ x y z :=
    fun a b i j x y z ↦ by
      dsimp only [f₁₂₃, v0, α]; rw [sameChiralitySMatrix_zero, map_smul, siteSwapOp_ket_false]
  have hexp_half : ∀ r : ℝ, Complex.exp (Complex.I * (Real.pi / 2) * ((r - 1 : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (Real.pi / 2) * (r : ℂ)) := fun r ↦ by
    push_cast
    rw [show Complex.I * (Real.pi / 2) * ((r : ℂ) - 1) =
      Complex.I * (Real.pi / 2) * (r : ℂ) + -(Real.pi / 2 * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring
  have hs1 : ∀ a b c, f₁₂₃ (a - L) b c = (-1 : ℂ) • f₁₂₃ a b c := fun a b c ↦ by
    dsimp only [f₁₂₃, L]; rw [smul_smul]; congr 1; push_cast
    rw [show Complex.I * Real.pi * ((a : ℂ) - 1) =
      Complex.I * Real.pi * (a : ℂ) + -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hs2 : ∀ a b c, f₁₂₃ a (b - L) c = (-Complex.I) • f₁₂₃ a b c := fun a b c ↦ by
    dsimp only [f₁₂₃, L]; rw [smul_smul, hexp_half b]; congr 1; ring
  have hs3 : ∀ a b c, f₁₂₃ a b (c - L) = (-Complex.I) • f₁₂₃ a b c := fun a b c ↦ by
    dsimp only [f₁₂₃, L]; rw [smul_smul, hexp_half c]; congr 1; ring
  have hp1 : ∀ a b c, f₁₂₃ (a + L) b c = (-1 : ℂ) • f₁₂₃ a b c := fun a b c ↦ by
    simpa [smul_smul] using (congrArg (fun u : QubitSpace 3 ↦ (-1 : ℂ) • u) (hs1 (a + L) b c)).symm
  have hp2 : ∀ a b c, f₁₂₃ a (b + L) c = Complex.I • f₁₂₃ a b c := fun a b c ↦ by
    simpa [smul_smul, Complex.I_mul_I] using
      (congrArg (fun u : QubitSpace 3 ↦ Complex.I • u) (hs2 a (b + L) c)).symm
  have hp3 : ∀ a b c, f₁₂₃ a b (c + L) = Complex.I • f₁₂₃ a b c := fun a b c ↦ by
    simpa [smul_smul, Complex.I_mul_I] using
      (congrArg (fun u : QubitSpace 3 ↦ Complex.I • u) (hs3 a b (c + L))).symm
  have hLR : ThreeParticleRelLR g f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ :=
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hLL : ThreeParticleRelLL α f₁₂₃ f₁₃₂ f₂₃₁ f₃₂₁ := ⟨fun _ _ _ ↦ rfl, fun a b c ↦ by
    simp only [f₃₂₁, f₃₁₂, f₁₃₂, f₂₃₁, f₂₁₃, map_smul, hS'f, hSf]⟩
  have hpbc : ThreeParticlePBC f₁₂₃ f₁₃₂ f₂₁₃ f₃₁₂ f₂₃₁ f₃₂₁ L := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b c
    · simp only [f₂₃₁, f₂₁₃, hp1, map_smul, hSf, smul_smul, Complex.I_mul_I]; ring_nf; simp
    · simp only [f₂₁₃, f₁₃₂, hSf, hS'f, hp2]
    · simp only [f₃₁₂, f₁₃₂, hS'f, hSf, hp3]
    · simp only [f₂₃₁, f₂₁₃, f₃₁₂, f₁₃₂, hp2, map_smul, hS'f, hSf, smul_smul]
    · simp only [f₃₂₁, f₃₁₂, f₁₃₂, f₂₁₃, hp3, map_smul, hS'f, hSf, smul_smul]
    · simp only [f₁₃₂, f₃₂₁, f₃₁₂, hp1, hS'f, map_smul, hSf, smul_smul, Complex.I_mul_I]
      ring_nf; simp
  have hZ1 : transportOp3Z1 g 0 0 0 (f₁₂₃ 0 0 0) = (-1 : ℂ) • f₁₂₃ 0 0 0 := by
    rw [transportOp3Z1_def, Module.End.mul_eq_comp, LinearMap.comp_apply, hSf, map_smul, hSf,
      smul_smul, Complex.I_mul_I]
  have hneq : (-Complex.I) • f₁₂₃ 0 0 0 ≠ transportOp3Z1 g 0 0 0 (f₁₂₃ 0 0 0) := fun h ↦ by
    rw [hZ1] at h; have heq := congrArg (fun ψ : QubitSpace 3 ↦ ψ.ofLp (fun _ ↦ false)) h
    have hpt : (f₁₂₃ 0 0 0).ofLp (fun _ ↦ false) = 1 := by simp [f₁₂₃, v0, ket_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, hpt, mul_one] at heq; norm_num [Complex.ext_iff] at heq
  refine ⟨hLR, hLL, hpbc, threeParticle_matrixDiffEq1 hLR hpbc,
    fun z₁ zbar₂ zbar₃ ↦ threeParticle_matrixDiffEq2 hLR hLL hpbc (hω _) (hden _) (hden' _),
    fun z₁ zbar₂ zbar₃ ↦ threeParticle_matrixDiffEq3 hLR hLL hpbc (hω _) (hden _) (hden' _)
      (by simp [α]) (by simp [α]), by rw [hs2]; exact hneq, by rw [hs3]; exact hneq⟩

section SectorTwoOne

/-- Yang-Baxter sufficiency in the $(2, 1)$ sector (`N_L = 1`, `N_R = 2`; `arXiv:2510.14764v1`,
L315, `eq:YBn2` L355). -/
theorem threeParticleRRL_yangBaxter {g : ℝ → ℂ} {α β : ℂ} {z₁ z₂ zbar₃ : ℝ}
    (h₂₃ : gnCouplingParam g (zbar₃ - z₂) = α * (zbar₃ - z₂ : ℂ) + β)
    (h₁₃ : gnCouplingParam g (zbar₃ - z₁) = α * (zbar₃ - z₁ : ℂ) + β) :
    gnSMatrix g z₂ zbar₃ (1 : Fin 3) 2 * gnSMatrix g z₁ zbar₃ 0 2 *
        sameChiralitySMatrix α z₁ z₂ 0 1 =
      sameChiralitySMatrix α z₁ z₂ 0 1 * gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₂ zbar₃ 1 2 := by
  have hshS : sameChiralitySMatrix α z₁ z₂ (0 : Fin 3) 1 =
      sameChiralitySMatrix α (-z₂) (-z₁) 1 0 := by
    rw [sameChiralitySMatrix_comm_indices]; simp only [sameChiralitySMatrix_def]
    rw [show ((-z₁ : ℝ) : ℂ) - ((-z₂ : ℝ) : ℂ) = ((z₂ : ℝ) : ℂ) - ((z₁ : ℝ) : ℂ) by push_cast; ring]
  have h₂₃' : gnCouplingParam g ((-z₂) - (-zbar₃)) =
      α * (((-z₂ : ℝ) : ℂ) - ((-zbar₃ : ℝ) : ℂ)) + β := by
    rw [show (-z₂) - (-zbar₃) = zbar₃ - z₂ by ring,
      show (((-z₂ : ℝ) : ℂ) - ((-zbar₃ : ℝ) : ℂ)) = (zbar₃ : ℂ) - (z₂ : ℂ) by push_cast; ring]
    exact h₂₃
  have h₁₃' : gnCouplingParam g ((-z₁) - (-zbar₃)) =
      α * (((-z₁ : ℝ) : ℂ) - ((-zbar₃ : ℝ) : ℂ)) + β := by
    rw [show (-z₁) - (-zbar₃) = zbar₃ - z₁ by ring,
      show (((-z₁ : ℝ) : ℂ) - ((-zbar₃ : ℝ) : ℂ)) = (zbar₃ : ℂ) - (z₁ : ℂ) by push_cast; ring]
    exact h₁₃
  rw [gnSMatrix_neg_swap g z₂ zbar₃ 1 2, gnSMatrix_neg_swap g z₁ zbar₃ 0 2, hshS]
  exact threeParticle_yangBaxter_aux (i := (2 : Fin 3)) (j := 1) (k := 0)
    (by decide) (by decide) (by decide) h₂₃' h₁₃'

/-- Pointwise Yang-Baxter necessity in the $(2, 1)$ sector (`arXiv:2510.14764v1`, L315). -/
theorem threeParticleRRL_yangBaxter_nec_pointwise {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} {z₁ z₂ zbar₃ : ℝ}
    (hω₂ : gnPhaseFactor g (zbar₃ - z₂) ≠ 0) (hω₁ : gnPhaseFactor g (zbar₃ - z₁) ≠ 0)
    (hd₂ : Complex.I * gnCouplingParam g (zbar₃ - z₂) + 1 ≠ 0)
    (hd₁ : Complex.I * gnCouplingParam g (zbar₃ - z₁) + 1 ≠ 0) (hd' : Complex.I * h z₁ z₂ + 1 ≠ 0)
    (hybe : gnSMatrix g z₂ zbar₃ 1 2 * gnSMatrix g z₁ zbar₃ 0 2 * ((Complex.I * h z₁ z₂ + 1)⁻¹ •
        ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 0 1)) =
      ((Complex.I * h z₁ z₂ + 1)⁻¹ •
        ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 0 1)) *
        gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₂ zbar₃ 1 2) :
    gnCouplingParam g (zbar₃ - z₁) - gnCouplingParam g (zbar₃ - z₂) = h z₁ z₂ := by
  rw [gnSMatrix_neg_swap g z₂ zbar₃ 1 2, gnSMatrix_neg_swap g z₁ zbar₃ 0 2,
    siteSwapOp_comm_indices (0 : Fin 3) 1] at hybe
  have haux := threeParticle_yangBaxter_nec_aux (i := (2 : Fin 3)) (j := 1) (k := 0)
    (by decide) (by decide) (by decide) (g := g) (h := fun a b ↦ h (-b) (-a))
    (zR := -zbar₃) (z₁ := -z₂) (z₂ := -z₁)
    (by simpa [show (-z₂) - (-zbar₃) = zbar₃ - z₂ by ring] using hω₂)
    (by simpa [show (-z₁) - (-zbar₃) = zbar₃ - z₁ by ring] using hω₁)
    (by simpa [show (-z₂) - (-zbar₃) = zbar₃ - z₂ by ring] using hd₂)
    (by simpa [show (-z₁) - (-zbar₃) = zbar₃ - z₁ by ring] using hd₁)
    (by simpa [neg_neg] using hd') (by simpa [neg_neg] using hybe)
  simpa only [neg_neg, show (-z₁) - (-zbar₃) = zbar₃ - z₁ by ring,
    show (-z₂) - (-zbar₃) = zbar₃ - z₂ by ring] using haux

/-- Continuous Yang-Baxter necessity in the $(2, 1)$ sector (`arXiv:2510.14764v1`, L315). -/
theorem gnCouplingParam_affine_of_yangBaxterRRL_continuous {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ}
    (hcont : Continuous (gnCouplingParam g)) (hω : ∀ x, gnPhaseFactor g x ≠ 0)
    (hd : ∀ x, Complex.I * gnCouplingParam g x + 1 ≠ 0)
    (hd' : ∀ z₁ z₂, Complex.I * h z₁ z₂ + 1 ≠ 0)
    (hybe : ∀ z₁ z₂ zbar₃ : ℝ,
      gnSMatrix g z₂ zbar₃ 1 2 * gnSMatrix g z₁ zbar₃ 0 2 * ((Complex.I * h z₁ z₂ + 1)⁻¹ •
        ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 0 1)) =
      ((Complex.I * h z₁ z₂ + 1)⁻¹ •
        ((Complex.I * h z₁ z₂) • (1 : Module.End ℂ (QubitSpace 3)) + siteSwapOp 0 1)) *
        gnSMatrix g z₁ zbar₃ 0 2 * gnSMatrix g z₂ zbar₃ 1 2) :
    ∃ α β : ℂ, ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β := by
  refine affine_of_cauchy_continuous hcont fun x y ↦ ?_
  have h1 := threeParticleRRL_yangBaxter_nec_pointwise (hω _) (hω _) (hd _) (hd _) (hd' _ _)
    (hybe (-y) 0 0)
  have h2 := threeParticleRRL_yangBaxter_nec_pointwise (hω _) (hω _) (hd _) (hd _) (hd' _ _)
    (hybe (-y) 0 x)
  simp only [sub_zero, sub_neg_eq_add, zero_add] at h1 h2; linear_combination h2 - h1

/-- First three-particle transport operator $Z_1^{RRL}$ in the $(2, 1)$ sector (`L315`). -/
noncomputable def transportOp3RRLZ1 (g : ℝ → ℂ) (α : ℂ) (z₁ z₂ zbar₃ : ℝ) :
    Module.End ℂ (QubitSpace 3) :=
  gnSMatrix g z₁ zbar₃ 0 2 * sameChiralitySMatrix α z₁ z₂ 0 1

/-- Second three-particle transport operator $Z_2^{RRL}$ in the $(2, 1)$ sector (`L315`). -/
noncomputable def transportOp3RRLZ2 (g : ℝ → ℂ) (α : ℂ) (L z₁ z₂ zbar₃ : ℝ) :
    Module.End ℂ (QubitSpace 3) :=
  sameChiralitySMatrix α z₂ (z₁ + L) 1 0 * gnSMatrix g z₂ zbar₃ 1 2

/-- Third three-particle transport operator $Z_3^{RRL}$ in the $(2, 1)$ sector (`L315`). -/
@[nolint defsWithUnderscore] noncomputable def transportOp3RRLZ3 (g : ℝ → ℂ) (L z₁ z₂ zbar₃ : ℝ) :
    Module.End ℂ (QubitSpace 3) :=
  gnSMatrixInv g zbar₃ (z₂ + L) 2 1 * gnSMatrixInv g zbar₃ (z₁ + L) 2 0

lemma transportOp3RRLZ1_def (g : ℝ → ℂ) (α : ℂ) (z₁ z₂ zbar₃ : ℝ) :
    transportOp3RRLZ1 g α z₁ z₂ zbar₃ =
      gnSMatrix g z₁ zbar₃ 0 2 * sameChiralitySMatrix α z₁ z₂ 0 1 := by rfl

lemma transportOp3RRLZ2_def (g : ℝ → ℂ) (α : ℂ) (L z₁ z₂ zbar₃ : ℝ) :
    transportOp3RRLZ2 g α L z₁ z₂ zbar₃ =
      sameChiralitySMatrix α z₂ (z₁ + L) 1 0 * gnSMatrix g z₂ zbar₃ 1 2 := by rfl

lemma transportOp3RRLZ3_def (g : ℝ → ℂ) (L z₁ z₂ zbar₃ : ℝ) :
    transportOp3RRLZ3 g L z₁ z₂ zbar₃ =
      gnSMatrixInv g zbar₃ (z₂ + L) 2 1 * gnSMatrixInv g zbar₃ (z₁ + L) 2 0 := by rfl

/-- First transport compatibility relation in the $(2, 1)$ sector (`arXiv:2510.14764v1`, L315). -/
theorem transportOp3RRL_comm_12 {g : ℝ → ℂ} {α β : ℂ} (L z₁ z₂ zbar₃ : ℝ)
    (hf₂₃ : gnCouplingParam g (zbar₃ - z₂) = α * (zbar₃ - z₂ : ℂ) + β)
    (hf₁₃ : gnCouplingParam g (zbar₃ - z₁) = α * (zbar₃ - z₁ : ℂ) + β)
    (ha1 : Complex.I * α * (z₂ - z₁ : ℂ) + 1 ≠ 0) (ha2 : Complex.I * α * (z₁ - z₂ : ℂ) + 1 ≠ 0)
    (ha1L : Complex.I * α * ((z₂ - L) - z₁ : ℂ) + 1 ≠ 0)
    (ha2L : Complex.I * α * (z₁ - (z₂ - L) : ℂ) + 1 ≠ 0) :
    transportOp3RRLZ1 g α z₁ (z₂ - L) zbar₃ * transportOp3RRLZ2 g α L z₁ z₂ zbar₃ =
      transportOp3RRLZ2 g α L (z₁ - L) z₂ zbar₃ * transportOp3RRLZ1 g α z₁ z₂ zbar₃ := by
  have hAinv : sameChiralitySMatrix α z₂ z₁ (1 : Fin 3) 0 *
      sameChiralitySMatrix α z₁ z₂ 0 1 = 1 := by
    rw [sameChiralitySMatrix_comm_indices]
    exact sameChiralitySMatrix_mul_swap (0 : Fin 3) 1 ha2 ha1
  simpa only [transportOp3RRLZ1_def, transportOp3RRLZ2_def, sub_add_cancel] using
    transport_comm12_alg (threeParticleRRL_yangBaxter hf₂₃ hf₁₃).symm hAinv
      (sameChiralitySMatrix_mul_inv_shift α L z₁ z₂ (0 : Fin 3) 1 ha1L ha2L).1

/-- Second transport compatibility relation in the $(2, 1)$ sector (`arXiv:2510.14764v1`, L315). -/
theorem transportOp3RRL_comm_13 {g : ℝ → ℂ} {α β : ℂ} (L z₁ z₂ zbar₃ : ℝ)
    (hf₂₃L : gnCouplingParam g ((zbar₃ - L) - z₂) = α * ((zbar₃ - L) - z₂ : ℂ) + β)
    (hf₁₃L : gnCouplingParam g ((zbar₃ - L) - z₁) = α * ((zbar₃ - L) - z₁ : ℂ) + β)
    (hω₁ : gnPhaseFactor g (zbar₃ - z₁) ≠ 0)
    (h1₁ : Complex.I * gnCouplingParam g (zbar₃ - z₁) + 1 ≠ 0)
    (h2₁ : 1 - Complex.I * gnCouplingParam g (zbar₃ - z₁) ≠ 0)
    (hω₁L : gnPhaseFactor g (zbar₃ - (z₁ + L)) ≠ 0)
    (h1₁L : Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) + 1 ≠ 0)
    (h2₁L : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) ≠ 0)
    (hω₂L : gnPhaseFactor g (zbar₃ - (z₂ + L)) ≠ 0)
    (h1₂L : Complex.I * gnCouplingParam g (zbar₃ - (z₂ + L)) + 1 ≠ 0)
    (h2₂L : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₂ + L)) ≠ 0) :
    transportOp3RRLZ1 g α z₁ z₂ (zbar₃ - L) * transportOp3RRLZ3 g L z₁ z₂ zbar₃ =
      transportOp3RRLZ3 g L (z₁ - L) z₂ zbar₃ * transportOp3RRLZ1 g α z₁ z₂ zbar₃ := by
  have hB' := (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hω₁L h1₁L h2₁L).1
  have hC' := gnSMatrix_mul_gnSMatrixInv (1 : Fin 3) 2 hω₂L h1₂L h2₂L
  rw [gnSMatrix_shift_left] at hB' hC'
  simpa only [transportOp3RRLZ1_def, transportOp3RRLZ3_def, sub_add_cancel] using
    transport_comm13_alg (threeParticleRRL_yangBaxter
        (by push_cast at hf₂₃L ⊢; exact hf₂₃L) (by push_cast at hf₁₃L ⊢; exact hf₁₃L)).symm
      (gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hω₁ h1₁ h2₁).2 hB' hC'.2 hC'.1

/-- Third transport compatibility relation in the $(2, 1)$ sector (`arXiv:2510.14764v1`, L315). -/
theorem transportOp3RRL_comm_23 {g : ℝ → ℂ} {α β : ℂ} (L z₁ z₂ zbar₃ : ℝ)
    (hf₂₃ : gnCouplingParam g (zbar₃ - z₂) = α * (zbar₃ - z₂ : ℂ) + β)
    (hf₁₃L : gnCouplingParam g (zbar₃ - (z₁ + L)) = α * (zbar₃ - (z₁ + L) : ℂ) + β)
    (hω₂ : gnPhaseFactor g (zbar₃ - z₂) ≠ 0)
    (h1₂ : Complex.I * gnCouplingParam g (zbar₃ - z₂) + 1 ≠ 0)
    (h2₂ : 1 - Complex.I * gnCouplingParam g (zbar₃ - z₂) ≠ 0)
    (hω₂L : gnPhaseFactor g (zbar₃ - (z₂ + L)) ≠ 0)
    (h1₂L : Complex.I * gnCouplingParam g (zbar₃ - (z₂ + L)) + 1 ≠ 0)
    (h2₂L : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₂ + L)) ≠ 0)
    (hω₁L : gnPhaseFactor g (zbar₃ - (z₁ + L)) ≠ 0)
    (h1₁L : Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) + 1 ≠ 0)
    (h2₁L : 1 - Complex.I * gnCouplingParam g (zbar₃ - (z₁ + L)) ≠ 0)
    (ha1 : Complex.I * α * (z₂ - (z₁ + L) : ℂ) + 1 ≠ 0)
    (ha2 : Complex.I * α * ((z₁ + L) - z₂ : ℂ) + 1 ≠ 0) :
    transportOp3RRLZ2 g α L z₁ z₂ (zbar₃ - L) * transportOp3RRLZ3 g L z₁ z₂ zbar₃ =
      transportOp3RRLZ3 g L z₁ (z₂ - L) zbar₃ * transportOp3RRLZ2 g α L z₁ z₂ zbar₃ := by
  have ha1' : Complex.I * α * (z₂ - (z₁ + L : ℝ) : ℂ) + 1 ≠ 0 := by push_cast at ha1 ⊢; exact ha1
  have ha2' : Complex.I * α * ((z₁ + L : ℝ) - z₂ : ℂ) + 1 ≠ 0 := by push_cast at ha2 ⊢; exact ha2
  have hA1 : sameChiralitySMatrix α z₂ (z₁ + L) (1 : Fin 3) 0 *
      sameChiralitySMatrix α (z₁ + L) z₂ 0 1 = 1 := by
    rw [sameChiralitySMatrix_comm_indices]
    exact sameChiralitySMatrix_mul_swap (0 : Fin 3) 1 ha2' ha1'
  have hA2 : sameChiralitySMatrix α (z₁ + L) z₂ (0 : Fin 3) 1 *
      sameChiralitySMatrix α z₂ (z₁ + L) 1 0 = 1 := by
    rw [sameChiralitySMatrix_comm_indices α z₂ (z₁ + L) 1 0]
    exact sameChiralitySMatrix_mul_swap (0 : Fin 3) 1 ha1' ha2'
  have hB := gnSMatrix_mul_gnSMatrixInv (0 : Fin 3) 2 hω₁L h1₁L h2₁L
  have hC' := (gnSMatrix_mul_gnSMatrixInv (1 : Fin 3) 2 hω₂L h1₂L h2₂L).1
  rw [gnSMatrix_shift_left] at hC'
  have hf₁₃L' : gnCouplingParam g (zbar₃ - (z₁ + L)) = α * (zbar₃ - (z₁ + L : ℝ) : ℂ) + β := by
    push_cast at hf₁₃L ⊢; exact hf₁₃L
  simpa only [transportOp3RRLZ2_def, transportOp3RRLZ3_def, sub_add_cancel] using
    transport_comm23_alg (threeParticleRRL_yangBaxter hf₂₃ hf₁₃L').symm hA1 hA2 hB.2 hB.1
      (gnSMatrix_mul_gnSMatrixInv (1 : Fin 3) 2 hω₂ h1₂ h2₂).2 hC'

end SectorTwoOne

end ThreeParticle

attribute [nolint defsWithUnderscore]
  oneParticleAnsatzR oneParticleAnsatzL oneParticlePlaneWaveR oneParticlePlaneWaveL
  twoParticleAnsatz twoParticleKineticAction twoParticleJumpResidual TwoParticleJumpRel
  ThreeParticleRelLR ThreeParticleRelLL ThreeParticlePBC gnSMatrixInv transportOp3Z1
  transportOp3Z2 transportOp3Z3 transportOp3RRLZ1 transportOp3RRLZ2

end Papers.arxiv_2510_14764

end
