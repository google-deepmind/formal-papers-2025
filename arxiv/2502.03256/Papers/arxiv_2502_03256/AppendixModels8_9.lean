module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.CosmologyEquations
public import Papers.arxiv_2502_03256.PhaseSpaceAttractor

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Appendix A: Linear Combination Models 8 (`Γ = Γ₀ + Γ₁ H`) and 9 (`Γ = Γ₀ + Γ₃ H⁻¹`)
Appendix A (`\label{sec-appendix}`, Eqs. (`\ref{DS-8}`)–(`\ref{RG-DS-9}`)) and Table 8
(`\label{tab:gen-2}`, `F₀`–`F₇`, `G₀`–`G₇`) of Halder, de Haro, Pan, Saha, Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`,
`Main_Rev.tex` 1001–1038, 1118–1143). Errata: `F₀`, `F₅`, `F₆`, `G₄`, `G₇`.
* Model 8: `model8RHS_def`, `model8Reg_def`, `model8Decel_def`, `model8RHS_eq_inv_mul_model8Reg`,
  `model8_autonomous_reduction`, `model8Reg_wellPosed`, `existsUnique_globalForward_model8Reg`,
  `model8Z₄_def`, `model8Z₄_mem_Ioo`, `model8Z₄_rel`, `model8F₀_def`, `model8F₁_def`,
  `model8F₂_def`, `model8F₃_def`, `model8F₄_def`, `model8F₅_def`, `model8F₆_def`, `model8F₇_def`,
  `model8F₄_mem_unitSquare`, `model8Reg_eq_zero_iff_of_mem_unitSquare`, `model8_table8_params`,
  `model8Decel_model8F₃_tendsto_atBot`, `model8_table8_jacobians`,
  `model8_F₁_isLyapunovStableIn_of_beta_eq_three`, `model8_table8_stability`,
  `model8_F0_accel_erratum`, `model8_F5_stability_sign_erratum`,
  `model8_F6_boundary_beta3_erratum`.
* Model 9: `model9RHS_def`, `model9Reg_def`, `model9Decel_def`,
  `model9RHS_eq_inv_sq_mul_model9Reg`, `model9_autonomous_reduction`, `model9Reg_wellPosed`,
  `existsUnique_globalForward_model9Reg`, `model9Z₄_def`, `model9Z₄_mem_Ioo`,
  `model9Z₄_poly_factor`, `model9Z₄_sq_rel`, `model9G₀_def`, `model9G₁_def`, `model9G₂_def`,
  `model9G₃_def`, `model9G₄_def`, `model9G₅_def`, `model9G₆_def`, `model9G₇_def`,
  `model9G₄_mem_unitSquare`, `model9Reg_eq_zero_iff_of_mem_unitSquare`, `model9_table8_params`,
  `model9Decel_model9G₃_tendsto_atBot`, `model9_table8_jacobians`, `model9_table8_stability`,
  `model9_G4_always_stable_erratum`, `model9_G7_stability_condition_erratum`.
-/

public section
namespace Papers.arxiv_2502_03256
open Filter Matrix Metric ODE Set Topology

/-! ### 0. Shared Creation-Model Infrastructure -/

private lemma noninc_Icc_a89 {V V' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn V (Icc 0 T))
    (hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s) (hle : ∀ s ∈ Ico 0 T, V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t ≤ V 0 := fun _ ht ↦ by simpa using
  le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hc hd (lam := 0) (by simpa using hle) ht
private lemma d_fst_a89 {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ} (h : HasDerivWithinAt γ v (Ici u) u) :
    HasDerivWithinAt (fun s ↦ (γ s).1) v.1 (Ici u) u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u h
private lemma d_snd_a89 {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ} (h : HasDerivWithinAt γ v (Ici u) u) :
    HasDerivWithinAt (fun s ↦ (γ s).2) v.2 (Ici u) u :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u h
private noncomputable def creationReg (a c : ℝ → ℝ) (w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * a p.2 + c p.2),
    (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * a p.2 - p.1 / 3 * c p.2))
private lemma cr_eq_zero_z4 {a c : ℝ → ℝ} {w x z : ℝ} (hz : c z = 3 * a z)
    (hx : x = 1 ∨ w = -1) : creationReg a c w (x, z) = 0 := by
  ext <;> simp only [creationReg, Prod.fst_zero, Prod.snd_zero] <;>
    rcases hx with rfl | rfl <;> rw [hz] <;> ring
private lemma creationReg_wellPosed {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    (w : ℝ) : (ContDiff ℝ 1 (creationReg a c w) ∧ LocallyLipschitzOn univ (creationReg a c w) ∧
      IsPositivelyInvariant (creationReg a c w) unitSquare ∧
      IsPositivelyInvariant (creationReg a c w) interiorUnitSquare) ∧
    (∀ {p₀}, p₀ ∈ unitSquare → ∃ s, IsGlobalForwardODESol (creationReg a c w) univ p₀ s ∧
      (∀ t ∈ Ici 0, s t ∈ unitSquare) ∧ ∀ δ,
        IsGlobalForwardODESol (creationReg a c w) univ p₀ δ → EqOn δ s (Ici 0)) ∧
    (∀ {x₀ T γ}, IsLocalForwardODESol (creationReg a c w) univ x₀ T γ → x₀ ∈ unitSquare →
      ∀ t ∈ Icc 0 T, γ t ∈ unitSquare) := by
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have := ha.comp hs; have := hc.comp hs; have := ha.continuous; have := hc.continuous
  have hcd : ContDiff ℝ 1 (creationReg a c w) := by unfold creationReg; fun_prop
  have hl := locallyLipschitzOn_univ_of_contDiff hcd
  have h2 (p : ℝ × ℝ) : (creationReg a c w p).2 = p.2 * (1 - p.2) * ((3 / 2) *
      ((1 + w * (1 - p.1)) * a p.2 - p.1 / 3 * c p.2)) := by dsimp [creationReg]; ring
  exact ⟨⟨hcd, hl, unitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
    (fun _ ↦ rfl) h2, interiorUnitSquare_positivelyInvariant_of_factored (by fun_prop)
    (by fun_prop) (fun _ ↦ rfl) h2⟩, existsUnique_globalForward_unitSquare hl (by fun_prop)
    (by fun_prop) (fun _ ↦ rfl) h2, fun hγ hx₀ ↦ local_unitSquare_invariant_of_factored hγ hx₀
    (by fun_prop) (by fun_prop) (fun _ _ ↦ rfl) fun p _ ↦ h2 p⟩
private lemma hasFDerivAt_creationReg {a c : ℝ → ℝ} {w x z a' c' : ℝ} (ha : HasDerivAt a a' z)
    (hc : HasDerivAt c c' z) : let g := 3 * w * a z + c z; let d := (3 / 2) * ((1 - 2 * z) *
      ((1 + w * (1 - x)) * a z - x / 3 * c z) + z * (1 - z) * ((1 + w * (1 - x)) * a' -
      x / 3 * c'))
    HasFDerivAt (creationReg a c w) (prodMatrixCLM !![(1 - 2 * x) * g,
      x * (1 - x) * (3 * w * a' + c'); -(1 / 2) * z * (1 - z) * g, d]) (x, z) := by
  intro g d; let dx := ContinuousLinearMap.fst ℝ ℝ ℝ; let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdx := dx.hasFDerivAt (x := (x, z)); have hdz := dz.hasFDerivAt (x := (x, z))
  have hmp {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' z) : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.2)
      (f' • dz) (x, z) := (hf.comp_hasFDerivAt (x, z) hdz).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [dz])
  have ha_p := hmp ha; have hc_p := hmp hc
  exact hasFDerivAt_prodMatrixCLM (((hdx.fun_mul (hdx.const_sub 1)).fun_mul ((ha_p.const_mul
    (3 * w)).add hc_p)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [g, dx, dz]; ring))
    (((((hdz.const_mul (3 / 2)).fun_mul (hdz.const_sub 1)).fun_mul ((((hdx.const_sub 1).const_mul
      w).const_add 1).fun_mul ha_p |>.sub ((hdx.mul_const (3 : ℝ)⁻¹).fun_mul hc_p))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [g, d, dx, dz]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, dx, dz]))
private lemma jac_tri_a89 {f : ℝ × ℝ → ℝ × ℝ} {p₀ p₁ : ℝ × ℝ} {a b c d m₁₁ m₁₂ m₂₁ m₂₂ : ℝ}
    (htri : m₂₁ = 0 ∨ m₁₂ = 0) (hp : p₀ = p₁)
    (hd : HasFDerivAt f (prodMatrixCLM !![a, b; c, d]) p₁) (h₁₁ : a = m₁₁ := by ring)
    (h₁₂ : b = m₁₂ := by ring) (h₂₁ : c = m₂₁ := by ring) (h₂₂ : d = m₂₂ := by ring) :
    HasFDerivAt f (prodMatrixCLM !![m₁₁, m₁₂; m₂₁, m₂₂]) p₀ ∧ ∀ μ : ℂ,
      ((!![m₁₁, m₁₂; m₂₁, m₂₂] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).charpoly.eval μ =
        0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ) :=
  ⟨hp ▸ hd.congr_fderiv (congrArg prodMatrixCLM (by subst h₁₁ h₁₂ h₂₁ h₂₂; rfl)),
    fun μ ↦ charpoly_roots_of_diag_zero htri μ⟩
private lemma creationReg_eq_zero_iff (a c : ℝ → ℝ) {w : ℝ} {p : ℝ × ℝ} {P : Prop} {z₄ : ℝ}
    (hp : p ∈ unitSquare) (ha1 : a 1 = 0) (ha_ne : ∀ z ∈ Ioo 0 1, a z ≠ 0) (hc1 : c 1 ≠ 0)
    (hz_fwd : ∀ z ∈ Ioo 0 1, 3 * a z - c z = 0 → P ∧ z = z₄) (hz_bwd : P → 3 * a z₄ - c z₄ = 0) :
    creationReg a c w p = 0 ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨
      (P ∧ p = (1, z₄)) ∨ (w = -1 ∧ p = (0, p.2)) ∨ (w = -1 ∧ P ∧ p = (p.1, z₄)) ∨
      (3 * w * a 0 + c 0 = 0 ∧ p = (p.1, 0)) := by
  constructor
  · rcases p with ⟨x, z⟩; obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp hp; intro heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    simp only [creationReg, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hxm (h0 : x ≠ 0) (h1' : x ≠ 1) := (mul_eq_zero.mp h1).resolve_left
      (mul_pos (hx0.lt_of_ne' h0) (sub_pos.mpr (hx1.lt_of_ne h1'))).ne'
    rcases hz0.eq_or_lt with rfl | hz0
    · rcases hx0.eq_or_lt with rfl | hx0; · tauto
      rcases hx1.eq_or_lt with rfl | hx1 <;> [tauto; (have := hxm hx0.ne' hx1.ne; tauto)]
    rcases hz1.eq_or_lt with rfl | hz1
    · rcases hx0.eq_or_lt with rfl | hx0; · tauto
      rcases hx1.eq_or_lt with rfl | hx1
      · tauto
      · have hl := hxm hx0.ne' hx1.ne; rw [ha1, mul_zero, zero_add] at hl; exact absurd hl hc1
    have h2' := (mul_eq_zero.mp h2).resolve_left (by nlinarith [mul_pos hz0 (sub_pos.mpr hz1)])
    rcases hx0.eq_or_lt with rfl | hx0
    · simp only [sub_zero, mul_one, zero_div, zero_mul, mul_eq_zero] at h2'
      have hw : w = -1 := by linarith [h2'.resolve_right (ha_ne z ⟨hz0, hz1⟩)]
      tauto
    rcases hx1.eq_or_lt with rfl | hx1
    · simp only [sub_self, mul_zero, add_zero, one_mul] at h2'
      obtain ⟨_, rfl⟩ := hz_fwd z ⟨hz0, hz1⟩ (by linarith); tauto
    have h1' := hxm hx0.ne' hx1.ne
    have hw : w = -1 := by linarith [(mul_eq_zero.mp (by linear_combination h2' + x / 3 * h1' :
      (1 + w) * a z = 0)).resolve_right (ha_ne z ⟨hz0, hz1⟩)]
    rw [hw] at h1'; obtain ⟨_, rfl⟩ := hz_fwd z ⟨hz0, hz1⟩ (by linarith); tauto
  · rintro (rfl | rfl | rfl | rfl | ⟨hP, rfl⟩ | ⟨rfl, hp⟩ | ⟨rfl, hP, hp⟩ | ⟨h0, hp⟩) <;>
      try rw [hp]
    all_goals first
      | exact cr_eq_zero_z4 (by linarith [hz_bwd hP]) (Or.inl rfl)
      | exact cr_eq_zero_z4 (by linarith [hz_bwd hP]) (Or.inr rfl)
      | (ext <;> simp [creationReg]; done) | (ext <;> simp [creationReg, h0])
private lemma creation_aut_red {a ad add ρ_dm ρ_f Γ : ℝ → ℝ} {κ w H₀ t ρdmd r : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - Γ t / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t)) (hfried2 :
      2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 = -κ ^ 2 *
      (creationPressure (Γ t) (ad t / a t) (ρ_dm t) + w * ρ_f t)) (hr : ∀ z, z = dimlessZ H₀
      (ad t / a t) → ad t / a t = H₀ * (1 - z) / z → z ≠ 0 → 1 - z ≠ 0 → Γ t / (ad t / a t) = r) :
    let H := fun u ↦ ad u / a u; let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
    let x := fun u ↦ dimlessX κ (ρ_dm u) (H u); let z := fun u ↦ dimlessZ H₀ (H u)
    HasDerivAt x (H t * (x t * (1 - x t) * (3 * w + r))) t ∧ HasDerivAt z (H t * ((3 / 2) *
      z t * (1 - z t) * (1 + w * (1 - x t) - r * x t / 3))) t ∧ decelerationParam (H t) Hdot =
      (1 + 3 * w * (1 - x t) - r * x t) / 2 ∧ effectiveDMEoS (Γ t) (H t) = -(r / 3) := by
  intro H Hdot x z
  obtain ⟨hx', hz'⟩ := autonomous_ode_reduction ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1
    hfried2
  obtain ⟨hz1', hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀; dsimp only [H, Hdot, x, z] at *
  set zt := dimlessZ H₀ (ad t / a t); have hz1 : 1 - zt ≠ 0 := sub_ne_zero.mpr hz1'.symm
  have hz0 : zt ≠ 0 := by dsimp [zt]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hΓH := hr zt rfl hHz hz0 hz1
  have hΓz : Γ t * dimlessX κ (ρ_dm t) (ad t / a t) * zt / ((1 - zt) * H₀) =
      r * dimlessX κ (ρ_dm t) (ad t / a t) := by rw [← hΓH, hHz]; field_simp [hH, hH₀, hz1, hz0]
  refine ⟨hx'.congr_deriv (by rw [hΓH]), hz'.congr_deriv (by rw [show Γ t * x t /
    (3 * (ad t / a t)) = (Γ t / (ad t / a t)) * x t / 3 by ring, hΓH]), ?_, ?_⟩
  · have hdec := decelerationParam_two_fluid hH hH₀ hsum hfried1 hfried2
    dsimp only at hdec; rw [hdec, hΓz]
  · rw [effectiveDMEoS_def, show Γ t / (3 * (ad t / a t)) =
      (Γ t / (ad t / a t)) / 3 by ring, hΓH]
private lemma chetaev_fst_unitSquare {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ}
    (hf : LocallyLipschitzOn univ f) (hg : Continuous g)
    (hf1 : ∀ p, (f p).1 = p.1 * (1 - p.1) * g p) {z₀ : ℝ} (b : Bool) (hz₀ : z₀ ∈ Icc 0 1)
    (hg0 : 0 < (if b then -1 else 1 : ℝ) * g (if b then 1 else 0, z₀)) :
    ¬ IsLyapunovStableIn f unitSquare (if b then 1 else 0, z₀) := by
  let x₀ : ℝ := if b then 1 else 0; let s : ℝ := if b then -1 else 1
  obtain ⟨r₁, hr₁, hr⟩ := Metric.mem_nhds_iff.mp
    ((continuous_const.mul hg).continuousAt (x := (x₀, z₀)) (Ioi_mem_nhds hg0))
  refine not_isLyapunovStableIn_of_chetaev (r₀ := min (1 / 2) (r₁ / 2)) isOpen_univ
    (lt_min (by norm_num) (half_pos hr₁)) (subset_univ _) hf (by fun_prop) continuousOn_const
    (fun p hcb hp ↦ ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const x₀).const_mul s, by
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq] at hcb
      have hx := abs_le.mp ((le_max_left _ _).trans (hcb.trans (min_le_left _ _)))
      have hpx : 0 < p.1 * (1 - p.1) := by
        cases b <;> dsimp [x₀, s] at hx hp ⊢ <;> exact mul_pos (by linarith) (by linarith)
      rw [show (s • ContinuousLinearMap.fst ℝ ℝ ℝ) (f p) = s * (f p).1 from rfl, hf1]
      nlinarith [show 0 < s * g p from hr (mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp
        hcb).trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))))]⟩) fun δ hδ ↦
    let d := min (δ / 2) (1 / 2); have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
    have hlt : d < δ := (min_le_left (δ / 2) (1 / 2)).trans_lt (half_lt_self hδ)
    ⟨(x₀ + s * d, z₀), ⟨mem_ball_iff_norm.mpr (by cases b <;>
      simpa [x₀, s, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hd, hd.le] using hlt),
      mem_unitSquare_iff.mpr (by cases b <;> dsimp [x₀, s] <;> exact ⟨by
        linarith [min_le_right (δ / 2) (1 / 2)], by linarith [min_le_right (δ / 2) (1 / 2)],
        hz₀.1, hz₀.2⟩)⟩, by cases b <;> dsimp [x₀, s] <;> nlinarith⟩
private lemma cr_chetaev_x {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {w z₀ : ℝ}
    (b : Bool) (hz₀ : z₀ ∈ Icc 0 1) (hg : 0 < (if b then -1 else 1 : ℝ) * (3 * w * a z₀ + c z₀)) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (if b then 1 else 0, z₀) :=
  chetaev_fst_unitSquare (creationReg_wellPosed ha hc w).1.2.1
    (by have := ha.continuous; have := hc.continuous; fun_prop) (fun _ ↦ rfl) b hz₀ hg
private lemma cr_chetaev_z {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {w x₀ : ℝ}
    (b : Bool) (hx₀ : x₀ ∈ Icc 0 1) (hg : 0 < (if b then -1 else 1 : ℝ) *
      ((1 + w * (1 - x₀)) * a (if b then 1 else 0) - x₀ / 3 * c (if b then 1 else 0))) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (x₀, if b then 1 else 0) := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ; have := ha.continuous; have := hc.continuous
  refine not_isLyapunovStableIn_of_injective (ι := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) e.injective
    (fun _ ↦ (e.apply_symm_apply _).symm) (fun _ ⟨⟨z, x⟩, hz, h⟩ ↦ h ▸ by
      simp only [ContinuousLinearEquiv.coe_coe, mem_unitSquare_iff] at hz ⊢; tauto)
    (mem_unitSquare_iff.mpr <| by cases b <;> simp [hx₀.1, hx₀.2]) (chetaev_fst_unitSquare
      (locallyLipschitzOn_univ_of_contDiff (e.symm.toContinuousLinearMap.contDiff.comp
        ((creationReg_wellPosed ha hc w).1.1.comp e.toContinuousLinearMap.contDiff)))
      (g := fun p ↦ (3 / 2) * ((1 + w * (1 - p.2)) * a p.1 - p.2 / 3 * c p.1)) (by fun_prop)
      (fun p ↦ by simp [e, creationReg]; ring) b hx₀
      (by rw [mul_left_comm]; exact mul_pos (by norm_num) hg))
private lemma cr_instab_top {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) (w : ℝ)
    (ha1 : a 1 = 0) (hc1 : 0 < c 1) : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (0, 1) ∧
    (¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, 1) ∧
      ¬ IsLyapunovStable (creationReg a c w) (1, 1)) :=
  let h1 := cr_chetaev_z ha hc true ⟨zero_le_one, le_rfl⟩ (by simp [ha1]; linarith)
  ⟨cr_chetaev_x ha hc false ⟨zero_le_one, le_rfl⟩ (by simp [ha1]; linarith),
    ⟨h1, not_isLyapunovStable_of_not_isLyapunovStableIn (by simp) h1⟩⟩
private lemma cr_instab_1z {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {w z₄ : ℝ}
    (hz : z₄ ∈ Ioo 0 1) (haz : 0 < a z₄) (hcz : c z₄ = 3 * a z₄) (hw : w < -1) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₄) ∧
    ¬ IsLyapunovStable (creationReg a c w) (1, z₄) :=
  let h := cr_chetaev_x ha hc true ⟨hz.1.le, hz.2.le⟩ (by simp [hcz]; nlinarith)
  ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hz.1.le, hz.2.le⟩) h⟩
private lemma cr_las_1z {a c : ℝ → ℝ} {w z₄ m₁₁ m₂₁ m₂₂ : ℝ} (hz : c z₄ = 3 * a z₄)
    (hd : HasFDerivAt (creationReg a c w) (prodMatrixCLM !![m₁₁, 0; m₂₁, m₂₂]) (1, z₄))
    (hm1 : m₁₁ < 0) (hm2 : m₂₂ < 0) :
    IsLocallyAsymptoticallyStable (creationReg a c w) (1, z₄) :=
  isLocallyAsymptoticallyStable_of_diag_neg (cr_eq_zero_z4 hz (Or.inl rfl)) hd (Or.inr rfl) hm1 hm2
private lemma center_prep_a89 {gz q : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} (hgz : Continuous gz)
    (hq : Continuous q) (h0 : 0 < gz p₀) :
    ∃ r₀ > 0, ∃ C ≥ 0, ∀ p ∈ closedBall p₀ r₀, gz p₀ / 2 ≤ gz p ∧ |q p| ≤ C := by
  obtain ⟨r₁, hr₁, hm⟩ := Metric.mem_nhds_iff.mp (hgz.continuousAt
    (Ioi_mem_nhds (half_lt_self h0)))
  obtain ⟨C, hC⟩ := (isCompact_closedBall p₀ (r₁ / 2)).exists_bound_of_continuousOn hq.continuousOn
  exact ⟨r₁ / 2, half_pos hr₁, C, (norm_nonneg _).trans
    (hC p₀ (mem_closedBall_self (half_pos hr₁).le)), fun p hp ↦ ⟨(hm ((mem_closedBall.mp
    hp).trans_lt (half_lt_self hr₁))).le, by simpa [Real.norm_eq_abs] using hC p hp⟩⟩
private lemma cr_center_0z {a c : ℝ → ℝ} (ha : Continuous a) (hc : Continuous c) {z₀ : ℝ}
    (hpos : 0 < 3 * a z₀ - c z₀) : IsLyapunovStable (creationReg a c (-1)) (0, z₀) :=
  let g : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * (3 * a p.2 - c p.2)
  let h : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * p.2 * (1 - p.2) * (3 * a p.2 - c p.2)
  let ⟨_, hr₀, _, hC0, hp⟩ := center_prep_a89 (p₀ := (0, z₀))
    (by fun_prop : Continuous g) (by fun_prop : Continuous h) (by simpa [g] using hpos)
  isLyapunovStable_center_x (by ext <;> simp [creationReg]) hr₀ (c₁ := g (0, z₀) / 2)
    (half_pos (by simpa [g] using hpos)) hC0 fun p hpb ↦ ⟨⟨g p, by simp [creationReg, g]; ring,
      (hp p hpb).1⟩, by
    rw [show (creationReg a c (-1) p).2 = h p * (p.1 - 0) by simp [creationReg, h]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp p hpb).2 (abs_nonneg _)⟩
private lemma center_z_stable_a89 {f : ℝ × ℝ → ℝ × ℝ} {q₁ gz : ℝ × ℝ → ℝ} {x₀ z₀ : ℝ}
    (hf0 : f (x₀, z₀) = 0) (hgz0 : 0 < gz (x₀, z₀)) (hf1 : ∀ p, (f p).1 = q₁ p * (p.2 - z₀))
    (hf2 : ∀ p, (f p).2 = -(p.2 - z₀) * gz p)
    (hq : Continuous q₁ := by fun_prop) (hgz : Continuous gz := by fun_prop) :
    IsLyapunovStable f (x₀, z₀) :=
  let ⟨_, hr₀, _, hC0, hp⟩ := center_prep_a89 hgz hq hgz0
  isLyapunovStable_center_z hf0 hr₀ (c₁ := gz (x₀, z₀) / 2) (half_pos hgz0) hC0 fun p hpb ↦
    ⟨⟨gz p, hf2 p, (hp p hpb).1⟩,
      by rw [hf1 p, abs_mul]; exact mul_le_mul_of_nonneg_right (hp p hpb).2 (abs_nonneg _)⟩
private lemma cr_center_xz {a c L : ℝ → ℝ} {x₀ z₄ : ℝ} (hz : z₄ ∈ Ioo 0 1) (hx : 0 < x₀)
    (hLz : 0 < L z₄) (hfac : ∀ z, c z - 3 * a z = L z * (z - z₄))
    (hL : Continuous L := by fun_prop) : IsLyapunovStable (creationReg a c (-1)) (x₀, z₄) :=
  center_z_stable_a89 (q₁ := fun p ↦ p.1 * (1 - p.1) * L p.2)
    (gz := fun p ↦ (1 / 2) * p.1 * p.2 * (1 - p.2) * L p.2)
    (cr_eq_zero_z4 (by linarith [hfac z₄]) (Or.inr rfl)) (by positivity [sub_pos.mpr hz.2, hz.1])
    (fun p ↦ by simp only [creationReg]; linear_combination p.1 * (1 - p.1) * hfac p.2)
    (fun p ↦ by
      simp only [creationReg]; linear_combination -(1 / 2) * p.1 * p.2 * (1 - p.2) * hfac p.2)
private lemma tendsto_atBot_1_sub {f : ℝ → ℝ} {C₀ c : ℝ} (hc : 0 < c)
    (hbound : ∀ z ∈ Ioo (1 / 2) 1, f z ≤ (C₀ - c / (1 - z)) / 2) : Tendsto f (𝓝[<] 1) atBot := by
  rw [tendsto_atBot]; intro B; let M := max (C₀ - 2 * B) 1; have hM : 0 < M := by positivity
  filter_upwards [Ioo_mem_nhdsLT (a := 1 - min (c / M) (1 / 2)) (b := 1)
    (by linarith [lt_min (div_pos hc hM) (by norm_num : (0 : ℝ) < 1 / 2)])] with z hz
  have : M < c / (1 - z) := (lt_div_iff₀ (sub_pos.mpr hz.2)).mpr (by
    nlinarith [mul_lt_mul_of_pos_left (by linarith [hz.1, min_le_left (c / M) (1 / 2)] :
      1 - z < c / M) hM, mul_div_cancel₀ c hM.ne'])
  exact (hbound z ⟨by linarith [hz.1, min_le_right (c / M) (1 / 2)], hz.2⟩).trans
    (by linarith [le_max_left (C₀ - 2 * B) 1])

/-! ## Part 1: Model 8 (`Γ = Γ₀ + Γ₁ H`, `\ref{DS-8}`, `\ref{RG-DS-8}`, `F₀`–`F₇`) -/

/-- Autonomous vector field (`\ref{DS-8}`) for Model 8 (`Γ = Γ₀ + Γ₁ H`). -/
noncomputable def model8RHS (w α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (1 - p.1) *
  (3 * w + α * p.2 / (1 - p.2) + β), (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) -
  (p.1 / 3) * (α * p.2 / (1 - p.2) + β)))
theorem model8RHS_def (w α β : ℝ) : model8RHS w α β = fun p ↦ (p.1 * (1 - p.1) * (3 * w +
    α * p.2 / (1 - p.2) + β), (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) - (p.1 / 3) *
    (α * p.2 / (1 - p.2) + β))) := by rfl
@[simp] theorem model8RHS_apply (w α β : ℝ) (p : ℝ × ℝ) : model8RHS w α β p = (p.1 * (1 - p.1) *
    (3 * w + α * p.2 / (1 - p.2) + β), (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) -
    (p.1 / 3) * (α * p.2 / (1 - p.2) + β))) := by rfl
/-- Regularized vector field (`\ref{RG-DS-8}`) in rescaled time `dN = (1 - z) dτ`. -/
noncomputable def model8Reg (w α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (1 - p.1) * (3 * w *
  (1 - p.2) + α * p.2 + β * (1 - p.2)), (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) *
  (1 - p.2) - (p.1 / 3) * (α * p.2 + β * (1 - p.2))))
theorem model8Reg_def (w α β : ℝ) : model8Reg w α β = fun p ↦ (p.1 * (1 - p.1) * (3 * w *
    (1 - p.2) + α * p.2 + β * (1 - p.2)), (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) *
    (1 - p.2) - (p.1 / 3) * (α * p.2 + β * (1 - p.2)))) := by rfl
@[simp] theorem model8Reg_apply (w α β : ℝ) (p : ℝ × ℝ) : model8Reg w α β p = (p.1 * (1 - p.1) *
    (3 * w * (1 - p.2) + α * p.2 + β * (1 - p.2)), (3 / 2) * p.2 * (1 - p.2) *
    ((1 + w * (1 - p.1)) * (1 - p.2) - (p.1 / 3) * (α * p.2 + β * (1 - p.2)))) := by rfl
/-- Deceleration parameter `q` for Model 8. -/
noncomputable def model8Decel (w α β x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - (α * z / (1 - z) + β) * x) / 2
theorem model8Decel_def (w α β : ℝ) : model8Decel w α β = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - (α * z / (1 - z) + β) * x) / 2 := by rfl
@[simp] theorem model8Decel_apply (w α β x z : ℝ) :
    model8Decel w α β x z = (1 + 3 * w * (1 - x) - (α * z / (1 - z) + β) * x) / 2 := by rfl
private lemma model8Reg_eq (w α β : ℝ) :
    model8Reg w α β = creationReg (fun z ↦ 1 - z) (fun z ↦ α * z + β * (1 - z)) w := by
  funext p; ext <;> simp only [model8Reg_apply, creationReg]; ring
theorem model8RHS_eq_inv_mul_model8Reg {w α β : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    model8RHS w α β p = (1 - p.2)⁻¹ • model8Reg w α β p := by
  have hz1 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> (simp only [model8RHS_apply, model8Reg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]; field_simp [hz1])
theorem model8_autonomous_reduction {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ Γ₁ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ + Γ₁ * (ad t / a t)) / (3 * (ad t / a t))) *
      ρ_dm t = 0) (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t)) (hfried2 :
      2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 = -κ ^ 2 *
      (creationPressure (Γ₀ + Γ₁ * (ad t / a t)) (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H := fun u ↦ ad u / a u; let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
    let x := fun u ↦ dimlessX κ (ρ_dm u) (H u); let z := fun u ↦ dimlessZ H₀ (H u)
    let α := Γ₀ / H₀; let β := Γ₁
    HasDerivAt x (H t * (model8RHS w α β (x t, z t)).1) t ∧ HasDerivAt z (H t *
      (model8RHS w α β (x t, z t)).2) t ∧ decelerationParam (H t) Hdot = model8Decel w α β (x t)
      (z t) ∧ effectiveDMEoS (Γ₀ + Γ₁ * H t) (H t) = -((α * z t / (1 - z t) + β) / 3) := by
  intro H Hdot x z α β
  obtain ⟨h1, h2, h3, h4⟩ := creation_aut_red (Γ := fun u ↦ Γ₀ + Γ₁ * (ad u / a u))
    (r := α * z t / (1 - z t) + β) ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
    fun z₀ hz₀ hHz h0 h1 ↦ by rw [hHz]; dsimp [α, β, z]; rw [← hz₀]; field_simp [hH₀, h0, h1]
  exact ⟨h1.congr_deriv (by simp [model8RHS_apply]; ring),
    h2.congr_deriv (by simp [model8RHS_apply]; ring), h3, h4⟩
theorem model8Reg_wellPosed (w α β : ℝ) : ContDiff ℝ 1 (model8Reg w α β) ∧
    LocallyLipschitzOn univ (model8Reg w α β) ∧ IsPositivelyInvariant (model8Reg w α β)
    unitSquare ∧ IsPositivelyInvariant (model8Reg w α β) interiorUnitSquare :=
  model8Reg_eq w α β ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).1
theorem existsUnique_globalForward_model8Reg (w α β : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model8Reg w α β) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧ ∀ δ : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (model8Reg w α β) univ p₀ δ → EqOn δ sol (Ici 0) :=
  model8Reg_eq w α β ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.1 hp₀
/-- Critical point `F₀ = (0, 0)` of Model 8. -/
def model8F₀ : ℝ × ℝ := (0, 0)
theorem model8F₀_def : model8F₀ = (0, 0) := by rfl
/-- Critical point `F₁ = (1, 0)` of Model 8. -/
def model8F₁ : ℝ × ℝ := (1, 0)
theorem model8F₁_def : model8F₁ = (1, 0) := by rfl
/-- Critical point `F₂ = (0, 1)` of Model 8. -/
def model8F₂ : ℝ × ℝ := (0, 1)
theorem model8F₂_def : model8F₂ = (0, 1) := by rfl
/-- Critical point `F₃ = (1, 1)` of Model 8. -/
def model8F₃ : ℝ × ℝ := (1, 1)
theorem model8F₃_def : model8F₃ = (1, 1) := by rfl
/-- Interior threshold `z₄ = (3 - β) / (3 - β + α)` for Model 8. -/
noncomputable def model8Z₄ (α β : ℝ) : ℝ := (3 - β) / (3 - β + α)
theorem model8Z₄_def : model8Z₄ = fun α β : ℝ ↦ (3 - β) / (3 - β + α) := by rfl
@[simp] theorem model8Z₄_apply (α β : ℝ) : model8Z₄ α β = (3 - β) / (3 - β + α) := by rfl
/-- Critical point `F₄ = (1, z₄)` of Model 8. -/
noncomputable def model8F₄ (α β : ℝ) : ℝ × ℝ := (1, model8Z₄ α β)
theorem model8F₄_def : model8F₄ = fun α β : ℝ ↦ (1, model8Z₄ α β) := by rfl
@[simp] theorem model8F₄_apply (α β : ℝ) : model8F₄ α β = (1, model8Z₄ α β) := by rfl
/-- Critical point line `F₅ = (0, z)` of Model 8 (`w = -1`). -/
def model8F₅ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model8F₅_def : model8F₅ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model8F₅_apply (z : ℝ) : model8F₅ z = (0, z) := by rfl
/-- Critical point line `F₆ = (x, z₄)` of Model 8 (`w = -1`). -/
noncomputable def model8F₆ (α β x : ℝ) : ℝ × ℝ := (x, model8Z₄ α β)
theorem model8F₆_def : model8F₆ = fun α β x : ℝ ↦ (x, model8Z₄ α β) := by rfl
@[simp] theorem model8F₆_apply (α β x : ℝ) : model8F₆ α β x = (x, model8Z₄ α β) := by rfl
/-- Critical point line `F₇ = (x, 0)` of Model 8 (`β + 3w = 0`). -/
def model8F₇ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model8F₇_def : model8F₇ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model8F₇_apply (x : ℝ) : model8F₇ x = (x, 0) := by rfl
theorem model8Z₄_mem_Ioo {α β : ℝ} (hα : 0 < α) (hβ : β < 3) : model8Z₄ α β ∈ Ioo 0 1 := by
  rw [model8Z₄_apply]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
theorem model8Z₄_rel {α β : ℝ} (hden : 3 - β + α ≠ 0) :
    (3 - β) * (1 - model8Z₄ α β) = α * model8Z₄ α β := by
  rw [model8Z₄_apply]; field_simp [hden]; ring
theorem model8F₄_mem_unitSquare {α β : ℝ} (hα : 0 < α) (hβ : β ≤ 3) :
    model8F₄ α β ∈ unitSquare := by
  rw [model8F₄_apply, mem_unitSquare_iff]; rcases hβ.eq_or_lt with rfl | hlt; · simp
  · have hm := model8Z₄_mem_Ioo hα hlt; exact ⟨by norm_num, le_rfl, hm.1.le, hm.2.le⟩
theorem model8Reg_eq_zero_iff_of_mem_unitSquare {w α β : ℝ} (hα : 0 < α) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : model8Reg w α β p = 0 ↔ p = model8F₀ ∨ p = model8F₁ ∨ p = model8F₂ ∨
      p = model8F₃ ∨ (β ≤ 3 ∧ p = model8F₄ α β) ∨ (w = -1 ∧ p = model8F₅ p.2) ∨
      (w = -1 ∧ β ≤ 3 ∧ p = model8F₆ α β p.1) ∨ (3 * w + β = 0 ∧ p = model8F₇ p.1) := by
  rw [model8Reg_eq, creationReg_eq_zero_iff (fun z ↦ 1 - z) (fun z ↦ α * z + β * (1 - z)) hp
    (by simp) (fun z hz ↦ (sub_pos.mpr hz.2).ne') (by simpa using hα.ne') (P := β ≤ 3)
    (z₄ := model8Z₄ α β) (fun z hz _ ↦
      have hβ3 : β < 3 := not_le.mp fun _ ↦ by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 3 - β ≤ 0)
          (sub_pos.mpr hz.2).le, hz.1]
      ⟨hβ3.le, by rw [model8Z₄_apply, eq_div_iff (by linarith)]; linarith⟩)
    (fun _ ↦ by linarith [model8Z₄_rel (by linarith : 3 - β + α ≠ 0)])]
  simp [model8F₀_def, model8F₁_def, model8F₂_def, model8F₃_def]
theorem model8_table8_params {w α β x_c z_c : ℝ} (hα : 0 < α) :
    (model8Decel w α β model8F₀.1 model8F₀.2 = (1 + 3 * w) / 2 ∧
      (model8Decel w α β model8F₀.1 model8F₀.2 < 0 ↔ w < -(1 / 3)) ∧
      model8Decel w α β model8F₁.1 model8F₁.2 = (1 - β) / 2 ∧
      (model8Decel w α β model8F₁.1 model8F₁.2 < 0 ↔ 1 < β) ∧ 1 - model8F₂.2 = 0 ∧
      (β ≤ 3 → model8Decel w α β (model8F₄ α β).1 (model8F₄ α β).2 = -1) ∧
      (z_c ≠ 1 → model8Decel (-1) α β (model8F₅ z_c).1 (model8F₅ z_c).2 = -1) ∧
      (β ≤ 3 → model8Decel (-1) α β (model8F₆ α β x_c).1 (model8F₆ α β x_c).2 = -1) ∧
      (3 * w + β = 0 → model8Decel w α β (model8F₇ x_c).1 (model8F₇ x_c).2 = (1 - β) / 2 ∧
        (model8Decel w α β (model8F₇ x_c).1 (model8F₇ x_c).2 < 0 ↔ 1 < β))) ∧
    ((1 - model8F₀.1 = 1 ∧ model8F₀.1 = 0) ∧ (1 - model8F₁.1 = 0 ∧ model8F₁.1 = 1) ∧
      (1 - model8F₂.1 = 1 ∧ model8F₂.1 = 0) ∧ (1 - model8F₃.1 = 0 ∧ model8F₃.1 = 1) ∧
      (1 - (model8F₄ α β).1 = 0 ∧ (model8F₄ α β).1 = 1) ∧
      (1 - (model8F₅ z_c).1 = 1 ∧ (model8F₅ z_c).1 = 0) ∧
      (1 - (model8F₆ α β x_c).1 = 1 - x_c ∧ (model8F₆ α β x_c).1 = x_c) ∧
      (1 - (model8F₇ x_c).1 = 1 - x_c ∧ (model8F₇ x_c).1 = x_c)) := by
  have hαz4 (hβ3 : β ≤ 3) : α * model8Z₄ α β / (1 - model8Z₄ α β) + β = 3 := by
    have hden : 3 - β + α ≠ 0 := by linarith
    have h1z4 : 1 - model8Z₄ α β ≠ 0 := fun h ↦ by
      have := model8Z₄_rel hden; rw [h, mul_zero] at this; nlinarith
    field_simp [h1z4]; linarith [model8Z₄_rel hden]
  simp only [model8Decel_apply, model8F₀_def, model8F₁_def, model8F₂_def, model8F₃_def,
    model8F₄_apply, model8F₅_apply, model8F₆_apply, model8F₇_apply]
  refine ⟨⟨by ring, by constructor <;> intro <;> linarith, by ring,
    by constructor <;> intro <;> linarith, sub_self 1,
    fun hβ3 ↦ by rw [hαz4 hβ3]; ring,
    fun hz ↦ by
      have h1z : 1 - z_c ≠ 0 := sub_ne_zero.mpr hz.symm
      field_simp [h1z]; ring,
    fun hβ3 ↦ by rw [hαz4 hβ3]; ring,
    fun h3w ↦ by
      have hβw : β = -3 * w := by linarith
      rw [hβw]; exact ⟨by ring, by constructor <;> intro <;> linarith⟩⟩, by norm_num⟩
theorem model8Decel_model8F₃_tendsto_atBot {w α β : ℝ} (hα : 0 < α) :
    Tendsto (fun z ↦ model8Decel w α β 1 z) (𝓝[<] 1) atBot :=
  tendsto_atBot_1_sub (C₀ := 1 - β) (c := α / 2) (half_pos hα) fun z hz ↦ by
    rw [model8Decel_apply]; have : α / 2 / (1 - z) ≤ α * z / (1 - z) :=
      div_le_div_of_nonneg_right (by nlinarith [hz.1]) (sub_pos.mpr hz.2).le; linarith
theorem model8_table8_jacobians (w α β x_c z_c : ℝ) :
    (let M := !![3 * w + β, 0; 0, (3 / 2) * (1 + w)]; HasFDerivAt (model8Reg w α β)
      (prodMatrixCLM M) model8F₀ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(3 * w + β) ∨ μ = ↑((3 / 2) * (1 + w))) ∧
    (let M := !![-(3 * w + β), 0; 0, (3 - β) / 2]; HasFDerivAt (model8Reg w α β)
      (prodMatrixCLM M) model8F₁ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(-(3 * w + β)) ∨ μ = ↑((3 - β) / 2)) ∧
    (let M := !![α, 0; 0, 0]; HasFDerivAt (model8Reg w α β) (prodMatrixCLM M) model8F₂ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (α : ℂ) ∨ μ = 0) ∧
    (let M := !![-α, 0; 0, α / 2]; HasFDerivAt (model8Reg w α β) (prodMatrixCLM M) model8F₃ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = ↑(-α) ∨ μ = ↑(α / 2)) ∧
    (3 - β + α ≠ 0 → let z₄ := model8Z₄ α β; let m₁₁ := -(3 * α * (1 + w) / (3 - β + α))
      let m₂₂ := -(1 / 2) * α * (3 - β) / (3 - β + α); let M := !![m₁₁, 0; -(3 / 2) * (1 + w) *
      z₄ * (1 - z₄) ^ 2, m₂₂]; HasFDerivAt (model8Reg w α β) (prodMatrixCLM M) (model8F₄ α β) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ)) ∧
    (let m₁₁ := β - 3 + (3 - β + α) * z_c; let M := !![m₁₁, 0; -(1 / 2) * z_c * (1 - z_c) *
      m₁₁, 0]; HasFDerivAt (model8Reg (-1) α β) (prodMatrixCLM M) (model8F₅ z_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = 0) ∧
    (3 - β + α ≠ 0 → let m₂₂ := -(1 / 2) * x_c * α * (3 - β) / (3 - β + α); let M := !![0,
      x_c * (1 - x_c) * (3 - β + α); 0, m₂₂]; HasFDerivAt (model8Reg (-1) α β) (prodMatrixCLM M)
      (model8F₆ α β x_c) ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨
      μ = (m₂₂ : ℂ)) ∧
    (3 * w + β = 0 → let M := !![0, α * x_c * (1 - x_c); 0, (3 - β) / 2]; HasFDerivAt
      (model8Reg w α β) (prodMatrixCLM M) (model8F₇ x_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = ↑((3 - β) / 2)) := by
  have hd (w' x z : ℝ) := (model8Reg_eq w' α β).symm ▸ hasFDerivAt_creationReg
    (a := fun z ↦ 1 - z) (c := fun z ↦ α * z + β * (1 - z)) (w := w') (x := x) (z := z)
    ((hasDerivAt_id' z).const_sub 1) (((hasDerivAt_id' z).const_mul α).add
      (((hasDerivAt_id' z).const_sub 1).const_mul β))
  refine ⟨jac_tri_a89 (Or.inl rfl) model8F₀_def (hd w 0 0), jac_tri_a89 (Or.inl rfl) model8F₁_def
    (hd w 1 0), jac_tri_a89 (Or.inr rfl) model8F₂_def (hd w 0 1), jac_tri_a89 (Or.inl rfl)
    model8F₃_def (hd w 1 1), (fun hden ↦ by
      refine jac_tri_a89 (Or.inr rfl) (model8F₄_apply α β) (hd w 1 (model8Z₄ α β)) ?_ (by ring)
        ?_ ?_ <;> (simp only [model8Z₄_apply]; field_simp [hden]; ring)),
    jac_tri_a89 (Or.inr rfl) (model8F₅_apply z_c) (hd (-1) 0 z_c), (fun hden ↦ by
      refine jac_tri_a89 (Or.inl rfl) (model8F₆_apply α β x_c) (hd (-1) x_c (model8Z₄ α β)) ?_
        (by ring) ?_ ?_ <;> (simp only [model8Z₄_apply]; field_simp [hden]; ring)),
    (fun h3w ↦ have hβ : β = -3 * w := (by linarith); jac_tri_a89 (Or.inl rfl)
      (model8F₇_apply x_c) (hd w x_c 0) (by rw [hβ]; ring) (by rw [hβ]; ring) (by ring)
      (by rw [hβ]; ring))⟩
private lemma model8_beta3_x_mono {w α T : ℝ} {x₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (hw : 0 ≤ 3 * w + 3)
    (hα : 0 < α) (hγ : IsLocalForwardODESol (model8Reg w α 3) univ x₀ T γ) (hx₀ : x₀ ∈ unitSquare) :
    (∀ s ∈ Icc 0 T, γ s ∈ unitSquare) ∧ ∀ t ∈ Icc 0 T, 1 - (γ t).1 ≤ 1 - (γ 0).1 :=
  have hsq := (model8Reg_eq w α 3 ▸ creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.2 hγ hx₀
  ⟨hsq, noninc_Icc_a89 (continuousOn_const.sub (continuous_fst.comp_continuousOn hγ.continuousOn))
    (fun u hu ↦ (d_fst_a89 (hγ.hasDerivWithinAt_Ici hu)).const_sub 1) fun u hu ↦ by
      obtain ⟨_, hx1, _, hz1⟩ := mem_unitSquare_iff.mp (hsq u (Ico_subset_Icc_self hu))
      rw [show -(model8Reg w α 3 (γ u)).1 = -((γ u).1 * (1 - (γ u).1) *
        ((3 * w + 3) * (1 - (γ u).2) + α * (γ u).2)) by simp only [model8Reg_apply]; ring]
      exact neg_nonpos.mpr (by positivity [sub_nonneg.mpr hx1, sub_nonneg.mpr hz1])⟩
theorem model8_F₁_isLyapunovStableIn_of_beta_eq_three {w α : ℝ} (hw : 0 < 3 * w + 3)
    (hα : 0 < α) : IsLyapunovStableIn (model8Reg w α 3) unitSquare model8F₁ := by
  rw [isLyapunovStableIn_iff]
  refine ⟨by ext <;> simp [model8F₁_def, model8Reg_apply], by simp [model8F₁_def], fun ε hε ↦
    ⟨min (ε / 2) (1 / 2), lt_min (by positivity) (by norm_num), fun T hT γ hγ h0S h0 t ht ↦ ?_⟩⟩
  obtain ⟨hsq, h1x⟩ := model8_beta3_x_mono hw.le hα hγ h0S
  simp only [model8F₁_def, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt, lt_min_iff,
    Prod.fst_sub, Prod.snd_sub] at h0
  have hV := noninc_Icc_a89 ((continuous_snd.comp_continuousOn hγ.continuousOn).add
    (continuousOn_const.sub (continuous_fst.comp_continuousOn hγ.continuousOn))) (fun u hu ↦
    (d_snd_a89 (hγ.hasDerivWithinAt_Ici hu)).add ((d_fst_a89
    (hγ.hasDerivWithinAt_Ici hu)).const_sub 1)) (fun u hu ↦ by
    obtain ⟨_, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hsq u (Ico_subset_Icc_self hu))
    have : 1 / 2 ≤ (γ u).1 := by linarith [h1x u (Ico_subset_Icc_self hu), h0.1.1.2]
    have : 0 ≤ 3 * (γ u).1 - (3 / 2) * (γ u).2 * (1 - (γ u).2) := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - (γ u).2 ≤ 1) hz0]
    have : 0 ≤ 1 + w := (by linarith)
    rw [show (model8Reg w α 3 (γ u)).2 + -(model8Reg w α 3 (γ u)).1 = -((1 / 2) * α * (γ u).1 *
      (γ u).2 ^ 2 * (1 - (γ u).2) + α * (γ u).1 * (1 - (γ u).1) * (γ u).2 + (1 - (γ u).1) *
      (1 + w) * (1 - (γ u).2) * (3 * (γ u).1 - (3 / 2) * (γ u).2 * (1 - (γ u).2))) by
      simp only [model8Reg_apply]; ring]
    exact neg_nonpos.mpr (by positivity [sub_nonneg.mpr hx1, sub_nonneg.mpr hz1])) t ht
  obtain ⟨_, hx1t, hzt0, _⟩ := mem_unitSquare_iff.mp (hsq t ht)
  change (γ t).2 + (1 - (γ t).1) ≤ (γ 0).2 + (1 - (γ 0).1) at hV
  simpa [model8F₁_def, Prod.norm_def, Real.norm_eq_abs, abs_of_nonpos (by linarith :
    (γ t).1 - 1 ≤ 0), abs_of_nonneg hzt0] using max_lt (by linarith [h1x t ht, h0.1.1.1])
    (by linarith [h1x t ht, h0.1.1.1, h0.2.2.1])
theorem model8_table8_stability (w α β x_c z_c : ℝ) :
    (3 * w + β < 0 → w < -1 → IsLocallyAsymptoticallyStable (model8Reg w α β) model8F₀) ∧
    (0 < 3 * w + β ∨ -1 < w → ¬ IsLyapunovStableIn (model8Reg w α β) unitSquare model8F₀) ∧
    (0 < 3 * w + β → 3 < β → IsLocallyAsymptoticallyStable (model8Reg w α β) model8F₁) ∧
    (0 < α → 0 < 3 * w + β → β = 3 → IsLyapunovStableIn (model8Reg w α β) unitSquare model8F₁) ∧
    (3 * w + β < 0 ∨ β < 3 → ¬ IsLyapunovStableIn (model8Reg w α β) unitSquare model8F₁) ∧
    (0 < α → ¬ IsLyapunovStableIn (model8Reg w α β) unitSquare model8F₂) ∧
    (0 < α → ¬ IsLyapunovStableIn (model8Reg w α β) unitSquare model8F₃ ∧
      ¬ IsLyapunovStable (model8Reg w α β) model8F₃) ∧
    (0 < α → β < 3 → -1 < w → IsLocallyAsymptoticallyStable (model8Reg w α β) (model8F₄ α β)) ∧
    (0 < α → β < 3 → w < -1 → ¬ IsLyapunovStableIn (model8Reg w α β) unitSquare (model8F₄ α β) ∧
      ¬ IsLyapunovStable (model8Reg w α β) (model8F₄ α β)) ∧
    (β - 3 + (3 - β + α) * z_c < 0 → IsLyapunovStable (model8Reg (-1) α β) (model8F₅ z_c)) ∧
    (0 < β - 3 + (3 - β + α) * z_c → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model8Reg (-1) α β) unitSquare (model8F₅ z_c)) ∧
    (0 < α → β < 3 → 0 < x_c → IsLyapunovStable (model8Reg (-1) α β) (model8F₆ α β x_c)) ∧
    (3 * w + β = 0 → w < -1 → IsLyapunovStable (model8Reg w α β) (model8F₇ x_c)) ∧
    (3 * w + β = 0 → -1 < w → x_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model8Reg w α β) unitSquare (model8F₇ x_c)) := by
  have hj := model8_table8_jacobians w α β x_c z_c
  have hca : ContDiff ℝ 1 (fun z : ℝ ↦ 1 - z) := by fun_prop
  have hcc : ContDiff ℝ 1 (fun z : ℝ ↦ α * z + β * (1 - z)) := by fun_prop
  refine ⟨fun h1 _ ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model8F₀_def]) hj.1.1
      (Or.inl rfl) h1 (by dsimp; linarith), fun h ↦ (model8Reg_eq w α β).symm ▸ model8F₀_def.symm ▸
      h.elim (fun _ ↦ cr_chetaev_x hca hcc false ⟨le_rfl, zero_le_one⟩ (by simp; linarith))
        (fun _ ↦ cr_chetaev_z hca hcc false ⟨le_rfl, zero_le_one⟩ (by simp; linarith)),
    fun _ _ ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model8F₁_def]) hj.2.1.1
      (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith),
    fun hα hw hβ ↦ by subst hβ; exact model8_F₁_isLyapunovStableIn_of_beta_eq_three hw hα,
    fun h ↦ (model8Reg_eq w α β).symm ▸ model8F₁_def.symm ▸ h.elim
      (fun _ ↦ cr_chetaev_x hca hcc true ⟨le_rfl, zero_le_one⟩ (by simp; linarith))
      (fun _ ↦ cr_chetaev_z hca hcc false ⟨zero_le_one, le_rfl⟩ (by simp; linarith)),
    fun _ ↦ (model8Reg_eq w α β).symm ▸ model8F₂_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).1,
    fun _ ↦ (model8Reg_eq w α β).symm ▸ model8F₃_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).2,
    fun hα hβ hw ↦ by
      have hd : 0 < 3 - β + α := (by linarith); have hder := (hj.2.2.2.2.1 hd.ne').1
      rw [model8Reg_eq, model8F₄_apply] at hder ⊢
      exact cr_las_1z (by linarith [model8Z₄_rel hd.ne']) hder
        (neg_neg_of_pos (div_pos (by nlinarith) hd)) (div_neg_of_neg_of_pos (by nlinarith) hd),
    fun hα hβ hw ↦ (model8Reg_eq w α β).symm ▸ (model8F₄_apply α β).symm ▸ cr_instab_1z hca hcc
      (model8Z₄_mem_Ioo hα hβ) (sub_pos.mpr (model8Z₄_mem_Ioo hα hβ).2)
      (by linarith [model8Z₄_rel (by linarith : 3 - β + α ≠ 0)]) hw,
    fun _ ↦ (model8Reg_eq (-1) α β).symm ▸ (model8F₅_apply z_c).symm ▸
      cr_center_0z hca.continuous hcc.continuous (by linarith),
    fun _ hz ↦ (model8Reg_eq (-1) α β).symm ▸ (model8F₅_apply z_c).symm ▸
      cr_chetaev_x hca hcc false hz (by simp; linarith),
    fun hα hβ hx ↦ (model8Reg_eq (-1) α β).symm ▸ (model8F₆_apply α β x_c).symm ▸ cr_center_xz
      (L := fun _ ↦ 3 - β + α) (model8Z₄_mem_Ioo hα hβ) hx (by linarith)
      fun z ↦ by
        rw [show α * z + β * (1 - z) - 3 * (1 - z) = (3 - β + α) * z - (3 - β) by ring,
          model8Z₄_apply]
        field_simp [(by linarith : 3 - β + α ≠ 0)],
    fun h3w hw ↦ by
      rcases (by linarith : β = -3 * w) with rfl; rw [model8F₇_apply]
      exact center_z_stable_a89 (q₁ := fun p ↦ α * p.1 * (1 - p.1))
        (gz := fun p ↦ (1 / 2) * (1 - p.2) * (-3 * (1 + w) * (1 - p.2) + α * p.1 * p.2))
        (by ext <;> simp [model8Reg_apply]) (by dsimp; linarith)
        (fun p ↦ by simp only [model8Reg_apply]; ring)
          (fun p ↦ by simp only [model8Reg_apply]; ring),
    fun h3w hw hx ↦ (model8Reg_eq w α β).symm ▸ (model8F₇_apply x_c).symm ▸
      cr_chetaev_z hca hcc false hx (by rw [show β = -3 * w by linarith]; simp; linarith)⟩
/-- Model 8 stability-sign erratum at `F₅`: stability requires `β - 3 + (3 - β + α) * z_c < 0`,
while `> 0` is unstable in `unitSquare` (witness `α = 1, β = 1`). -/
theorem model8_F5_stability_sign_erratum :
    (∀ {α β z_c : ℝ}, 0 < β - 3 + (3 - β + α) * z_c → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model8Reg (-1) α β) unitSquare (model8F₅ z_c)) ∧
    (∀ {α β z_c : ℝ}, β - 3 + (3 - β + α) * z_c < 0 →
      IsLyapunovStable (model8Reg (-1) α β) (model8F₅ z_c)) ∧
    (0 < (1 : ℝ) - 3 + (3 - 1 + 1) * 1 ∧ ¬ IsLyapunovStableIn (model8Reg (-1) 1 1)
      unitSquare (model8F₅ 1)) ∧ ((1 : ℝ) - 3 + (3 - 1 + 1) * 0 < 0 ∧
      IsLyapunovStable (model8Reg (-1) 1 1) (model8F₅ 0)) :=
  let s {α β z : ℝ} := (model8_table8_stability (-1) α β 0 z).2.2.2.2.2.2.2.2.2
  ⟨fun h0 hz ↦ s.2.1 h0 hz, fun h0 ↦ s.1 h0,
    ⟨by norm_num, s.2.1 (by norm_num) ⟨zero_le_one, le_rfl⟩⟩, ⟨by norm_num, s.1 (by norm_num)⟩⟩
/-- Model 8 acceleration-condition erratum at `F₀`: acceleration holds iff `w < -(1 / 3)`,
strictly weaker than `w < -1` (witness `w = -(1 / 2)`). -/
theorem model8_F0_accel_erratum (α β : ℝ) :
    (∀ w : ℝ, model8Decel w α β model8F₀.1 model8F₀.2 < 0 ↔ w < -(1 / 3)) ∧
    (-(1 : ℝ) < -(1 / 2) ∧ model8Decel (-(1 / 2)) α β model8F₀.1 model8F₀.2 = -(1 / 4) ∧
      model8Decel (-(1 / 2)) α β model8F₀.1 model8F₀.2 < 0) :=
  ⟨fun _ ↦ by
      simp only [model8Decel_apply, model8F₀_def, sub_zero, mul_zero, zero_div, mul_one]
      constructor <;> intro h <;> linarith,
    ⟨by norm_num, by simp [model8F₀_def]; norm_num, by simp [model8F₀_def]; norm_num⟩⟩
/-- Model 8 boundary instability erratum at `F₆` (`β = 3`): for `0 ≤ x_c < 1` and `α > 0`,
`F₆(x_c, 0)` is unstable in `unitSquare`. -/
theorem model8_F6_boundary_beta3_erratum {α x_c : ℝ} (hα : 0 < α) (hx0 : 0 ≤ x_c)
    (hx1 : x_c < 1) : model8F₆ α 3 x_c = (x_c, 0) ∧
    model8Reg (-1) α 3 (model8F₆ α 3 x_c) = 0 ∧
    ¬ IsLyapunovStableIn (model8Reg (-1) α 3) unitSquare (model8F₆ α 3 x_c) := by
  have hF6 : model8F₆ α 3 x_c = (x_c, 0) := by simp
  refine ⟨hF6, by rw [hF6]; ext <;> simp [model8Reg_apply], ?_⟩; rw [hF6]; intro hstab
  obtain ⟨δ, hδ, hδs⟩ := hstab.2.2 ((1 - x_c) / 2) (by linarith)
  let d := min (δ / 2) ((1 - x_c) / 4); have hd : 0 < d := lt_min (half_pos hδ) (by linarith)
  have hdl := min_le_right (δ / 2) ((1 - x_c) / 4)
  have hp₀ : (x_c + d, d) ∈ interiorUnitSquare := mem_interiorUnitSquare_iff.mpr
    ⟨by linarith, by linarith, hd, by linarith⟩
  obtain ⟨γ, hγ, _, _⟩ := existsUnique_globalForward_model8Reg (-1) α 3
    (interiorUnitSquare_subset_unitSquare hp₀)
  have hγ' : IsGlobalForwardODESol (model8Reg (-1) α 3) univ (γ 0) γ := hγ.apply_zero.symm ▸ hγ
  have hγ0s : γ 0 ∈ unitSquare := hγ.apply_zero.symm ▸ interiorUnitSquare_subset_unitSquare hp₀
  have hγi : ∀ t ≥ 0, γ t ∈ interiorUnitSquare :=
    (model8Reg_wellPosed (-1) α 3).2.2.2 γ hγ' (hγ.apply_zero.symm ▸ hp₀)
  have hx_lt (t) (ht : 0 ≤ t) : (γ t).1 < (1 + x_c) / 2 := by
    have hb := hδs t ht γ (hγ'.restrict_Icc ht) hγ0s (by
      rw [hγ.apply_zero]
      have hdd : ‖(x_c + d, d) - (x_c, (0 : ℝ))‖ = d := by
        simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hd]
      rw [hdd]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ⟨ht, le_rfl⟩
    linarith [(abs_lt.mp ((le_max_left _ _).trans_lt (by simpa [Prod.norm_def,
      Real.norm_eq_abs] using hb))).2]
  have hx_ge (t) (ht : 0 ≤ t) : d ≤ (γ t).1 := by
    have := (model8_beta3_x_mono (w := -1) (by norm_num) hα (hγ'.restrict_Icc ht) hγ0s).2 t
      ⟨ht, le_rfl⟩; rw [hγ.apply_zero] at this; linarith
  let κ := α * d * ((1 - x_c) / 2); have hκ : 0 < κ := by positivity [sub_pos.mpr hx1]
  let T := ((1 - (x_c + d)) / d ^ 2 + 1) / κ
  have hT : 0 < T := by positivity [show 0 < 1 - (x_c + d) by linarith]
  have hV := noninc_Icc_a89 (V := fun u ↦ (1 - (γ u).1) / (γ u).2 ^ 2 + κ * u)
    (V' := fun s ↦ -(α * (γ s).1 * (1 - (γ s).1)) + κ) ((((continuousOn_const.sub
      (continuous_fst.comp_continuousOn hγ.continuousOn)).div ((continuous_snd.comp_continuousOn
      hγ.continuousOn).pow 2) fun s hs ↦ pow_ne_zero 2 (mem_interiorUnitSquare_iff.mp
      (hγi s hs)).2.2.1.ne').add (continuousOn_const.mul continuousOn_id)).mono
      Icc_subset_Ici_self) (fun s hs ↦ by
      obtain ⟨_, _, hz0, _⟩ := mem_interiorUnitSquare_iff.mp (hγi s hs.1)
      exact ((((d_fst_a89 (hγ.hasDerivWithinAt_Ici hs.1)).const_sub 1).fun_div ((d_snd_a89
        (hγ.hasDerivWithinAt_Ici hs.1)).fun_pow 2) (pow_ne_zero 2 hz0.ne')).add
        ((hasDerivWithinAt_id s (Ici s)).const_mul κ)).congr_deriv (by
          simp only [model8Reg_apply]; dsimp; field_simp [hz0.ne']; ring)) (fun s hs ↦ by
      have hm := mul_le_mul (hx_ge s hs.1) (by linarith [hx_lt s hs.1] : (1 - x_c) / 2 ≤
        1 - (γ s).1) (by linarith [hx1]) (by linarith [hx_ge s hs.1, hd])
      nlinarith [show κ = α * (d * ((1 - x_c) / 2)) by ring]) T ⟨hT.le, le_rfl⟩
  obtain ⟨_, hx1T, hz0T, _⟩ := mem_interiorUnitSquare_iff.mp (hγi T hT.le)
  have : κ * T = (1 - (x_c + d)) / d ^ 2 + 1 := by dsimp [T]; field_simp [hκ.ne']
  rw [hγ.apply_zero] at hV; linarith [div_pos (sub_pos.mpr hx1T) (sq_pos_of_pos hz0T)]

/-! ## Part 2: Model 9 (`Γ = Γ₀ + Γ₃ H⁻¹`, `\ref{DS-9}`, `\ref{RG-DS-9}`, `G₀`–`G₇`) -/

/-- Autonomous vector field (`\ref{DS-9}`) for Model 9 (`Γ = Γ₀ + Γ₃ H⁻¹`). -/
noncomputable def model9RHS (w α μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (1 - p.1) * (3 * w +
  (α * p.2 * (1 - p.2) + μ * p.2 ^ 2) / (1 - p.2) ^ 2), (3 / 2) * p.2 * (1 - p.2) *
  (1 + w * (1 - p.1) - (p.1 / 3) * ((α * p.2 * (1 - p.2) + μ * p.2 ^ 2) / (1 - p.2) ^ 2)))
theorem model9RHS_def (w α μ : ℝ) : model9RHS w α μ = fun p ↦ (p.1 * (1 - p.1) * (3 * w +
    (α * p.2 * (1 - p.2) + μ * p.2 ^ 2) / (1 - p.2) ^ 2), (3 / 2) * p.2 * (1 - p.2) * (1 +
    w * (1 - p.1) - (p.1 / 3) * ((α * p.2 * (1 - p.2) + μ * p.2 ^ 2) / (1 - p.2) ^ 2))) := by rfl
@[simp] theorem model9RHS_apply (w α μ : ℝ) (p : ℝ × ℝ) : model9RHS w α μ p = (p.1 * (1 - p.1) *
    (3 * w + (α * p.2 * (1 - p.2) + μ * p.2 ^ 2) / (1 - p.2) ^ 2), (3 / 2) * p.2 * (1 - p.2) *
    (1 + w * (1 - p.1) - (p.1 / 3) *
      ((α * p.2 * (1 - p.2) + μ * p.2 ^ 2) / (1 - p.2) ^ 2))) := by rfl
/-- Regularized vector field (`\ref{RG-DS-9}`) in rescaled time `dN = (1 - z)² dτ`. -/
noncomputable def model9Reg (w α μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (1 - p.1) *
  (3 * w * (1 - p.2) ^ 2 + α * p.2 * (1 - p.2) + μ * p.2 ^ 2), (3 / 2) * p.2 * (1 - p.2) *
  ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - (p.1 / 3) * (α * p.2 * (1 - p.2) + μ * p.2 ^ 2)))
theorem model9Reg_def (w α μ : ℝ) : model9Reg w α μ = fun p ↦ (p.1 * (1 - p.1) *
    (3 * w * (1 - p.2) ^ 2 + α * p.2 * (1 - p.2) + μ * p.2 ^ 2), (3 / 2) * p.2 * (1 - p.2) *
    ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - (p.1 / 3) *
      (α * p.2 * (1 - p.2) + μ * p.2 ^ 2))) := by rfl
@[simp] theorem model9Reg_apply (w α μ : ℝ) (p : ℝ × ℝ) : model9Reg w α μ p = (p.1 * (1 - p.1) *
    (3 * w * (1 - p.2) ^ 2 + α * p.2 * (1 - p.2) + μ * p.2 ^ 2), (3 / 2) * p.2 * (1 - p.2) *
    ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - (p.1 / 3) *
      (α * p.2 * (1 - p.2) + μ * p.2 ^ 2))) := by rfl
/-- Deceleration parameter `q` for Model 9. -/
noncomputable def model9Decel (w α μ x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - ((α * z * (1 - z) + μ * z ^ 2) / (1 - z) ^ 2) * x) / 2
theorem model9Decel_def (w α μ : ℝ) : model9Decel w α μ = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - ((α * z * (1 - z) + μ * z ^ 2) / (1 - z) ^ 2) * x) / 2 := by rfl
@[simp] theorem model9Decel_apply (w α μ x z : ℝ) : model9Decel w α μ x z =
    (1 + 3 * w * (1 - x) - ((α * z * (1 - z) + μ * z ^ 2) / (1 - z) ^ 2) * x) / 2 := by rfl
private lemma model9Reg_eq (w α μ : ℝ) : model9Reg w α μ =
    creationReg (fun z ↦ (1 - z) ^ 2) (fun z ↦ α * z * (1 - z) + μ * z ^ 2) w := by
  funext p; ext <;> simp only [model9Reg_apply, creationReg]; ring
theorem model9RHS_eq_inv_sq_mul_model9Reg {w α μ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    model9RHS w α μ p = ((1 - p.2) ^ 2)⁻¹ • model9Reg w α μ p := by
  have hz1 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> (simp only [model9RHS_apply, model9Reg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]; field_simp [hz1]); ring
theorem model9_autonomous_reduction {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ Γ₃ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ + Γ₃ * (ad t / a t)⁻¹) / (3 * (ad t / a t))) *
      ρ_dm t = 0) (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t)) (hfried2 :
      2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 = -κ ^ 2 *
      (creationPressure (Γ₀ + Γ₃ * (ad t / a t)⁻¹) (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H := fun u ↦ ad u / a u; let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
    let x := fun u ↦ dimlessX κ (ρ_dm u) (H u); let z := fun u ↦ dimlessZ H₀ (H u)
    let α := Γ₀ / H₀; let μ := Γ₃ / H₀ ^ 2
    HasDerivAt x (H t * (model9RHS w α μ (x t, z t)).1) t ∧ HasDerivAt z (H t *
      (model9RHS w α μ (x t, z t)).2) t ∧ decelerationParam (H t) Hdot = model9Decel w α μ (x t)
      (z t) ∧ effectiveDMEoS (Γ₀ + Γ₃ * (H t)⁻¹) (H t) =
      -((α * z t * (1 - z t) + μ * z t ^ 2) / (3 * (1 - z t) ^ 2)) := by
  intro H Hdot x z α μ
  obtain ⟨h1, h2, h3, h4⟩ := creation_aut_red (Γ := fun u ↦ Γ₀ + Γ₃ * (ad u / a u)⁻¹)
    (r := (α * z t * (1 - z t) + μ * z t ^ 2) / (1 - z t) ^ 2) ha hH hH₀ hsum ha' had' hdm'
    hcons_dm hfried1 hfried2 fun z₀ hz₀ hHz h0 h1 ↦ by
      rw [hHz]; dsimp [α, μ, z]; rw [← hz₀]; field_simp [hH₀, h0, h1]
  exact ⟨h1.congr_deriv (by simp [model9RHS_apply]; ring),
    h2.congr_deriv (by simp [model9RHS_apply]; ring), h3, by rw [h4, div_div, mul_comm _ 3]⟩
theorem model9Reg_wellPosed (w α μ : ℝ) : ContDiff ℝ 1 (model9Reg w α μ) ∧
    LocallyLipschitzOn univ (model9Reg w α μ) ∧ IsPositivelyInvariant (model9Reg w α μ)
    unitSquare ∧ IsPositivelyInvariant (model9Reg w α μ) interiorUnitSquare :=
  model9Reg_eq w α μ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).1
theorem existsUnique_globalForward_model9Reg (w α μ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model9Reg w α μ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧ ∀ δ : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (model9Reg w α μ) univ p₀ δ → EqOn δ sol (Ici 0) :=
  model9Reg_eq w α μ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.1 hp₀
/-- Critical point `G₀ = (0, 0)` of Model 9. -/
def model9G₀ : ℝ × ℝ := (0, 0)
theorem model9G₀_def : model9G₀ = (0, 0) := by rfl
/-- Critical point `G₁ = (1, 0)` of Model 9. -/
def model9G₁ : ℝ × ℝ := (1, 0)
theorem model9G₁_def : model9G₁ = (1, 0) := by rfl
/-- Critical point `G₂ = (0, 1)` of Model 9. -/
def model9G₂ : ℝ × ℝ := (0, 1)
theorem model9G₂_def : model9G₂ = (0, 1) := by rfl
/-- Critical point `G₃ = (1, 1)` of Model 9. -/
def model9G₃ : ℝ × ℝ := (1, 1)
theorem model9G₃_def : model9G₃ = (1, 1) := by rfl
/-- Interior threshold `z₄ = 6 / (6 + α + √(α² + 12 μ))` for Model 9. -/
noncomputable def model9Z₄ (α μ : ℝ) : ℝ := 6 / (6 + α + Real.sqrt (α ^ 2 + 12 * μ))
theorem model9Z₄_def : model9Z₄ = fun α μ : ℝ ↦ 6 / (6 + α + Real.sqrt (α ^ 2 + 12 * μ)) := by rfl
@[simp] theorem model9Z₄_apply (α μ : ℝ) :
    model9Z₄ α μ = 6 / (6 + α + Real.sqrt (α ^ 2 + 12 * μ)) := by rfl
/-- Critical point `G₄ = (1, z₄)` of Model 9. -/
noncomputable def model9G₄ (α μ : ℝ) : ℝ × ℝ := (1, model9Z₄ α μ)
theorem model9G₄_def : model9G₄ = fun α μ : ℝ ↦ (1, model9Z₄ α μ) := by rfl
@[simp] theorem model9G₄_apply (α μ : ℝ) : model9G₄ α μ = (1, model9Z₄ α μ) := by rfl
/-- Critical point line `G₅ = (x, 0)` of Model 9 (`w = 0`). -/
def model9G₅ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model9G₅_def : model9G₅ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model9G₅_apply (x : ℝ) : model9G₅ x = (x, 0) := by rfl
/-- Critical point line `G₆ = (x, z₄)` of Model 9 (`w = -1`). -/
noncomputable def model9G₆ (α μ x : ℝ) : ℝ × ℝ := (x, model9Z₄ α μ)
theorem model9G₆_def : model9G₆ = fun α μ x : ℝ ↦ (x, model9Z₄ α μ) := by rfl
@[simp] theorem model9G₆_apply (α μ x : ℝ) : model9G₆ α μ x = (x, model9Z₄ α μ) := by rfl
/-- Critical point line `G₇ = (0, z)` of Model 9 (`w = -1`). -/
def model9G₇ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model9G₇_def : model9G₇ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model9G₇_apply (z : ℝ) : model9G₇ z = (0, z) := by rfl
theorem model9Z₄_mem_Ioo {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) : model9Z₄ α μ ∈ Ioo 0 1 := by
  have hs : 0 < Real.sqrt (α ^ 2 + 12 * μ) := Real.sqrt_pos.mpr (by positivity)
  rw [model9Z₄_apply]
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
private lemma model9Z₄_clear {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    6 + α + Real.sqrt (α ^ 2 + 12 * μ) ≠ 0 ∧ (6 + α + Real.sqrt (α ^ 2 + 12 * μ)) *
    model9Z₄ α μ = 6 ∧ Real.sqrt (α ^ 2 + 12 * μ) ^ 2 = α ^ 2 + 12 * μ :=
  have hd : 6 + α + Real.sqrt (α ^ 2 + 12 * μ) ≠ 0 := by
    linarith [Real.sqrt_nonneg (α ^ 2 + 12 * μ)]
  ⟨hd, by rw [model9Z₄_apply]; field_simp [hd], Real.sq_sqrt (by positivity)⟩
theorem model9Z₄_poly_factor {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (z : ℝ) :
    α * z * (1 - z) + μ * z ^ 2 - 3 * (1 - z) ^ 2 = ((6 + α + Real.sqrt (α ^ 2 + 12 * μ)) / 12) *
      (6 * (1 - z) + (Real.sqrt (α ^ 2 + 12 * μ) - α) * z) * (z - model9Z₄ α μ) := by
  obtain ⟨hd, hclr, hs2⟩ := model9Z₄_clear hα hμ; apply mul_left_cancel₀ hd
  linear_combination ((6 + α + Real.sqrt (α ^ 2 + 12 * μ)) * (6 * (1 - z) +
    (Real.sqrt (α ^ 2 + 12 * μ) - α) * z) / 12) * hclr -
    ((6 + α + Real.sqrt (α ^ 2 + 12 * μ)) * z ^ 2 / 12) * hs2
theorem model9Z₄_sq_rel {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) : 3 * (1 - model9Z₄ α μ) ^ 2 =
    α * model9Z₄ α μ * (1 - model9Z₄ α μ) + μ * model9Z₄ α μ ^ 2 := by
  linarith [model9Z₄_poly_factor hα hμ (model9Z₄ α μ)]
private lemma model9Z₄_deriv_eq {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    6 * (1 - model9Z₄ α μ) + α * (1 - 2 * model9Z₄ α μ) + 2 * μ * model9Z₄ α μ =
      Real.sqrt (α ^ 2 + 12 * μ) := by
  obtain ⟨hd, hclr, hs2⟩ := model9Z₄_clear hα hμ
  apply mul_left_cancel₀ hd; linear_combination (-6 - 2 * α + 2 * μ) * hclr - hs2
private lemma model9Z₄_cofactor_pos {α μ z : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : 0 < ((6 + α + Real.sqrt (α ^ 2 + 12 * μ)) / 12) *
      (6 * (1 - z) + (Real.sqrt (α ^ 2 + 12 * μ) - α) * z) := by
  set s := Real.sqrt (α ^ 2 + 12 * μ); have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = α ^ 2 + 12 * μ := Real.sq_sqrt (by positivity); have : α < s := by nlinarith
  exact mul_pos (by linarith) (by rcases hz0.eq_or_lt with rfl | hgt <;> nlinarith)
theorem model9G₄_mem_unitSquare {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    model9G₄ α μ ∈ unitSquare := by
  have hm := model9Z₄_mem_Ioo hα hμ
  rw [model9G₄_apply, mem_unitSquare_iff]; exact ⟨by norm_num, le_rfl, hm.1.le, hm.2.le⟩
theorem model9Reg_eq_zero_iff_of_mem_unitSquare {w α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : model9Reg w α μ p = 0 ↔ p = model9G₀ ∨ p = model9G₁ ∨ p = model9G₂ ∨
      p = model9G₃ ∨ p = model9G₄ α μ ∨ (w = 0 ∧ p = model9G₅ p.1) ∨
      (w = -1 ∧ (p = model9G₆ α μ p.1 ∨ p = model9G₇ p.2)) := by
  rw [model9Reg_eq, creationReg_eq_zero_iff (fun z ↦ (1 - z) ^ 2)
    (fun z ↦ α * z * (1 - z) + μ * z ^ 2) hp (by simp) (fun z hz ↦ pow_ne_zero 2
    (sub_pos.mpr hz.2).ne') (by simpa using hμ.ne') (P := True) (z₄ := model9Z₄ α μ)
    (fun z hz _ ↦ ⟨trivial, sub_eq_zero.mp ((mul_eq_zero.mp (by
      linarith [model9Z₄_poly_factor hα.le hμ.le z])).resolve_left
      (model9Z₄_cofactor_pos hα hμ hz.1.le hz.2.le).ne')⟩)
    (fun _ ↦ by linarith [model9Z₄_sq_rel hα.le hμ.le])]
  simp [model9G₀_def, model9G₁_def, model9G₂_def, model9G₃_def]; tauto
theorem model9_table8_params {w α μ x_c z_c : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    (model9Decel w α μ model9G₀.1 model9G₀.2 = (1 + 3 * w) / 2 ∧
      (model9Decel w α μ model9G₀.1 model9G₀.2 < 0 ↔ w < -(1 / 3)) ∧
      model9Decel w α μ model9G₁.1 model9G₁.2 = 1 / 2 ∧ 1 - model9G₂.2 = 0 ∧
      model9Decel w α μ (model9G₄ α μ).1 (model9G₄ α μ).2 = -1 ∧
      model9Decel 0 α μ (model9G₅ x_c).1 (model9G₅ x_c).2 = 1 / 2 ∧
      model9Decel (-1) α μ (model9G₆ α μ x_c).1 (model9G₆ α μ x_c).2 = -1 ∧
      (z_c ≠ 1 → model9Decel (-1) α μ (model9G₇ z_c).1 (model9G₇ z_c).2 = -1)) ∧
    ((1 - model9G₀.1 = 1 ∧ model9G₀.1 = 0) ∧ (1 - model9G₁.1 = 0 ∧ model9G₁.1 = 1) ∧
      (1 - model9G₂.1 = 1 ∧ model9G₂.1 = 0) ∧ (1 - model9G₃.1 = 0 ∧ model9G₃.1 = 1) ∧
      (1 - (model9G₄ α μ).1 = 0 ∧ (model9G₄ α μ).1 = 1) ∧
      (1 - (model9G₅ x_c).1 = 1 - x_c ∧ (model9G₅ x_c).1 = x_c) ∧
      (1 - (model9G₆ α μ x_c).1 = 1 - x_c ∧ (model9G₆ α μ x_c).1 = x_c) ∧
      (1 - (model9G₇ z_c).1 = 1 ∧ (model9G₇ z_c).1 = 0)) := by
  have h1z4 : 1 - model9Z₄ α μ ≠ 0 := sub_ne_zero.mpr (model9Z₄_mem_Ioo hα hμ).2.ne'
  have hfrac : (α * model9Z₄ α μ * (1 - model9Z₄ α μ) + μ * model9Z₄ α μ ^ 2) /
      (1 - model9Z₄ α μ) ^ 2 = 3 := by field_simp [h1z4]; linarith [model9Z₄_sq_rel hα.le hμ.le]
  simp only [model9Decel_apply, model9G₀_def, model9G₁_def, model9G₂_def, model9G₃_def,
    model9G₄_apply, model9G₅_apply, model9G₆_apply, model9G₇_apply, hfrac]
  refine ⟨⟨by ring, by constructor <;> intro <;> linarith, by ring, sub_self 1,
    by ring, by ring, by ring, fun hz1 ↦ by
      have h1z : (1 - z_c) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz1.symm)
      field_simp [h1z]; ring⟩, by norm_num⟩
theorem model9Decel_model9G₃_tendsto_atBot {w α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) :
    Tendsto (fun z ↦ model9Decel w α μ 1 z) (𝓝[<] 1) atBot :=
  tendsto_atBot_1_sub (C₀ := 1) (c := μ / 4) (by positivity) fun z hz ↦ by
    rw [model9Decel_apply]; have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have hnum : μ / 4 * (1 - z) ≤ α * z * (1 - z) + μ * z ^ 2 := by
      have : 0 ≤ α * z * (1 - z) := by positivity [hz.1]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith [hz.1] : 1 - z ≤ 1 / 2) hμ.le,
        mul_le_mul_of_nonneg_left (by nlinarith [hz.1] : (1 : ℝ) / 4 ≤ z ^ 2) hμ.le]
    have := (div_le_div_iff₀ h1z (sq_pos_of_pos h1z)).mpr (by nlinarith :
      μ / 4 * (1 - z) ^ 2 ≤ (α * z * (1 - z) + μ * z ^ 2) * (1 - z))
    linarith
theorem model9_table8_jacobians (w α μ x_c z_c : ℝ) :
    (let M := !![3 * w, 0; 0, (3 / 2) * (1 + w)]; HasFDerivAt (model9Reg w α μ)
      (prodMatrixCLM M) model9G₀ ∧ ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔
      z = ↑(3 * w) ∨ z = ↑((3 / 2) * (1 + w))) ∧
    (let M := !![-3 * w, 0; 0, 3 / 2]; HasFDerivAt (model9Reg w α μ) (prodMatrixCLM M)
      model9G₁ ∧ ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔ z = ↑(-3 * w) ∨
      z = ↑((3 : ℝ) / 2)) ∧
    (let M := !![μ, 0; 0, 0]; HasFDerivAt (model9Reg w α μ) (prodMatrixCLM M) model9G₂ ∧
      ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔ z = (μ : ℂ) ∨ z = 0) ∧
    (let M := !![-μ, 0; 0, μ / 2]; HasFDerivAt (model9Reg w α μ) (prodMatrixCLM M) model9G₃ ∧
      ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔ z = ↑(-μ) ∨ z = ↑(μ / 2)) ∧
    (0 ≤ α → 0 ≤ μ → let z₄ := model9Z₄ α μ; let m₁₁ := -3 * (1 + w) * (1 - z₄) ^ 2
      let m₂₂ := -(1 / 2) * z₄ * (1 - z₄) * Real.sqrt (α ^ 2 + 12 * μ); let M := !![m₁₁, 0;
      -(3 / 2) * (1 + w) * z₄ * (1 - z₄) ^ 3, m₂₂]; HasFDerivAt (model9Reg w α μ)
      (prodMatrixCLM M) (model9G₄ α μ) ∧ ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔
      z = (m₁₁ : ℂ) ∨ z = (m₂₂ : ℂ)) ∧
    (let M := !![0, x_c * (1 - x_c) * α; 0, 3 / 2]; HasFDerivAt (model9Reg 0 α μ)
      (prodMatrixCLM M) (model9G₅ x_c) ∧ ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔
      z = 0 ∨ z = ↑((3 : ℝ) / 2)) ∧
    (0 ≤ α → 0 ≤ μ → let z₄ := model9Z₄ α μ; let s := Real.sqrt (α ^ 2 + 12 * μ)
      let m₂₂ := -(1 / 2) * x_c * z₄ * (1 - z₄) * s; let M := !![0, x_c * (1 - x_c) * s; 0, m₂₂]
      HasFDerivAt (model9Reg (-1) α μ) (prodMatrixCLM M) (model9G₆ α μ x_c) ∧ ∀ z : ℂ,
      (M.map Complex.ofReal).charpoly.eval z = 0 ↔ z = 0 ∨ z = (m₂₂ : ℂ)) ∧
    (let m₁₁ := α * z_c * (1 - z_c) + μ * z_c ^ 2 - 3 * (1 - z_c) ^ 2; let M := !![m₁₁, 0;
      -(1 / 2) * z_c * (1 - z_c) * m₁₁, 0]; HasFDerivAt (model9Reg (-1) α μ) (prodMatrixCLM M)
      (model9G₇ z_c) ∧ ∀ z : ℂ, (M.map Complex.ofReal).charpoly.eval z = 0 ↔ z = (m₁₁ : ℂ) ∨
      z = 0) := by
  have hd (w' x z : ℝ) := (model9Reg_eq w' α μ).symm ▸ hasFDerivAt_creationReg
    (a := fun z ↦ (1 - z) ^ 2) (c := fun z ↦ α * z * (1 - z) + μ * z ^ 2) (w := w') (x := x)
    ((((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv (show _ = -2 * (1 - z) by simp))
    (((((hasDerivAt_id' z).const_mul α).fun_mul ((hasDerivAt_id' z).const_sub 1)).add
      (((hasDerivAt_id' z).pow 2).const_mul μ)).congr_deriv
      (show _ = α * (1 - 2 * z) + 2 * μ * z by simp; ring))
  refine ⟨jac_tri_a89 (Or.inl rfl) model9G₀_def (hd w 0 0), jac_tri_a89 (Or.inl rfl) model9G₁_def
    (hd w 1 0), jac_tri_a89 (Or.inr rfl) model9G₂_def (hd w 0 1), jac_tri_a89 (Or.inl rfl)
    model9G₃_def (hd w 1 1), (fun hα hμ ↦ by
      have hsq := model9Z₄_sq_rel hα hμ; have hder := model9Z₄_deriv_eq hα hμ
      let z₄ := model9Z₄ α μ
      exact jac_tri_a89 (Or.inr rfl) (model9G₄_apply α μ) (hd w 1 z₄) (by linear_combination hsq)
        (by ring) (by linear_combination (1 / 2) * z₄ * (1 - z₄) * hsq)
        (by linear_combination ((1 - 2 * z₄) / 2) * hsq - ((1 / 2) * z₄ * (1 - z₄)) * hder)),
    jac_tri_a89 (Or.inl rfl) (model9G₅_apply x_c) (hd 0 x_c 0), (fun hα hμ ↦ by
      have hsq := model9Z₄_sq_rel hα hμ; have hder := model9Z₄_deriv_eq hα hμ
      let z₄ := model9Z₄ α μ
      exact jac_tri_a89 (Or.inl rfl) (model9G₆_apply α μ x_c) (hd (-1) x_c z₄)
        (by linear_combination -(1 - 2 * x_c) * hsq) (by linear_combination x_c * (1 - x_c) * hder)
        (by linear_combination (1 / 2) * z₄ * (1 - z₄) * hsq)
        (by linear_combination ((1 - 2 * z₄) * x_c / 2) * hsq -
          ((1 / 2) * x_c * z₄ * (1 - z₄)) * hder)),
    jac_tri_a89 (Or.inr rfl) (model9G₇_apply z_c) (hd (-1) 0 z_c)⟩
theorem model9_table8_stability (w α μ x_c z_c : ℝ) :
    (w < -1 → IsLocallyAsymptoticallyStable (model9Reg w α μ) model9G₀) ∧
    (-1 < w → ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare model9G₀) ∧
    ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare model9G₁ ∧
    (w ≠ 0 → ¬ IsLyapunovStable (model9Reg w α μ) model9G₁) ∧
    (0 < μ → ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare model9G₂) ∧
    (0 < μ → ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare model9G₃ ∧
      ¬ IsLyapunovStable (model9Reg w α μ) model9G₃) ∧
    (0 < α → 0 < μ → -1 < w → IsLocallyAsymptoticallyStable (model9Reg w α μ) (model9G₄ α μ)) ∧
    (0 < α → 0 < μ → w < -1 → ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare (model9G₄ α μ) ∧
      ¬ IsLyapunovStable (model9Reg w α μ) (model9G₄ α μ)) ∧
    (x_c ∈ Icc 0 1 → ¬ IsLyapunovStableIn (model9Reg 0 α μ) unitSquare (model9G₅ x_c)) ∧
    (0 < α → 0 < μ → 0 < x_c → IsLyapunovStable (model9Reg (-1) α μ) (model9G₆ α μ x_c)) ∧
    (0 < α → 0 < μ → 0 ≤ z_c → z_c < model9Z₄ α μ →
      IsLyapunovStable (model9Reg (-1) α μ) (model9G₇ z_c)) ∧
    (0 < α → 0 < μ → model9Z₄ α μ < z_c → z_c ≤ 1 →
      ¬ IsLyapunovStableIn (model9Reg (-1) α μ) unitSquare (model9G₇ z_c)) := by
  have hj := model9_table8_jacobians w α μ x_c z_c
  have hca : ContDiff ℝ 1 (fun z : ℝ ↦ (1 - z) ^ 2) := by fun_prop
  have hcc : ContDiff ℝ 1 (fun z : ℝ ↦ α * z * (1 - z) + μ * z ^ 2) := by fun_prop
  refine ⟨fun _ ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model9G₀_def]) hj.1.1
      (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith),
    fun _ ↦ (model9Reg_eq w α μ).symm ▸ model9G₀_def.symm ▸
      cr_chetaev_z hca hcc false ⟨le_rfl, zero_le_one⟩ (by simp; linarith),
    (model9Reg_eq w α μ).symm ▸ model9G₁_def.symm ▸
      cr_chetaev_z hca hcc false ⟨zero_le_one, le_rfl⟩ (by simp),
    fun hw ↦ hw.lt_or_gt.elim (fun _ ↦ not_isLyapunovStable_of_diag_pos (by simp [model9G₁_def])
        ((model9Reg_wellPosed w α μ).1.contDiffAt (x := model9G₁)) hj.2.1.1 (Or.inl rfl)
        (by dsimp; linarith) (by dsimp; norm_num))
      (fun _ ↦ not_isLyapunovStable_of_diag_opp (by simp [model9G₁_def])
        ((model9Reg_wellPosed w α μ).1.contDiffAt (x := model9G₁)) hj.2.1.1 (Or.inl rfl)
        (by dsimp; nlinarith)),
    fun _ ↦ (model9Reg_eq w α μ).symm ▸ model9G₂_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).1,
    fun _ ↦ (model9Reg_eq w α μ).symm ▸ model9G₃_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).2,
    fun hα hμ _ ↦ by
      have hm := model9Z₄_mem_Ioo hα hμ; have : 0 < Real.sqrt (α ^ 2 + 12 * μ) := by positivity
      have hder := (hj.2.2.2.2.1 hα.le hμ.le).1; rw [model9Reg_eq, model9G₄_apply] at hder ⊢
      exact cr_las_1z (by linarith [model9Z₄_sq_rel hα.le hμ.le]) hder
        (by nlinarith [sq_pos_of_pos (sub_pos.mpr hm.2)])
        (by nlinarith [mul_pos hm.1 (sub_pos.mpr hm.2)]),
    fun hα hμ hw ↦ (model9Reg_eq w α μ).symm ▸ (model9G₄_apply α μ).symm ▸ cr_instab_1z hca hcc
      (model9Z₄_mem_Ioo hα hμ) (sq_pos_of_pos (sub_pos.mpr (model9Z₄_mem_Ioo hα hμ).2))
      (by linarith [model9Z₄_sq_rel hα.le hμ.le]) hw,
    fun hx ↦ (model9Reg_eq 0 α μ).symm ▸ (model9G₅_apply x_c).symm ▸
      cr_chetaev_z hca hcc false hx (by simp),
    fun hα hμ hx ↦ have hm := model9Z₄_mem_Ioo hα hμ; (model9Reg_eq (-1) α μ).symm ▸
      (model9G₆_apply α μ x_c).symm ▸ cr_center_xz (L := fun z ↦ ((6 + α + Real.sqrt
        (α ^ 2 + 12 * μ)) / 12) * (6 * (1 - z) + (Real.sqrt (α ^ 2 + 12 * μ) - α) * z))
        hm hx (model9Z₄_cofactor_pos hα hμ hm.1.le hm.2.le)
        (model9Z₄_poly_factor hα.le hμ.le),
    fun hα hμ hz0 hz ↦ (model9Reg_eq (-1) α μ).symm ▸ (model9G₇_apply z_c).symm ▸
      cr_center_0z hca.continuous hcc.continuous (by
        linarith [mul_neg_of_pos_of_neg (model9Z₄_cofactor_pos hα hμ hz0
          (hz.trans (model9Z₄_mem_Ioo hα hμ).2).le) (sub_neg.mpr hz),
          model9Z₄_poly_factor hα.le hμ.le z_c]),
    fun hα hμ hz hz1 ↦ have hm := model9Z₄_mem_Ioo hα hμ; (model9Reg_eq (-1) α μ).symm ▸
      (model9G₇_apply z_c).symm ▸ cr_chetaev_x hca hcc false ⟨(hm.1.trans hz).le, hz1⟩ (by
        simp; linarith [mul_pos (model9Z₄_cofactor_pos hα hμ (hm.1.trans hz).le hz1)
          (sub_pos.mpr hz), model9Z₄_poly_factor hα.le hμ.le z_c])⟩
/-- Model 9 stability erratum at `G₄`: `G₄` is not always stable, as it is a saddle and unstable
in `unitSquare` whenever `w < -1` (witness `w = -2, α = 1, μ = 1`). -/
theorem model9_G4_always_stable_erratum :
    (∀ {w α μ : ℝ}, 0 < α → 0 < μ → w < -1 → ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare
      (model9G₄ α μ) ∧ ¬ IsLyapunovStable (model9Reg w α μ) (model9G₄ α μ)) ∧
    (¬ IsLyapunovStableIn (model9Reg (-2) 1 1) unitSquare (model9G₄ 1 1) ∧
      ¬ IsLyapunovStable (model9Reg (-2) 1 1) (model9G₄ 1 1)) :=
  ⟨fun hα hμ hw ↦ (model9_table8_stability _ _ _ 0 0).2.2.2.2.2.2.2.1 hα hμ hw,
    (model9_table8_stability (-2) 1 1 0 0).2.2.2.2.2.2.2.1 one_pos one_pos (by norm_num)⟩
/-- Model 9 stability-condition erratum at `G₇`: for all `α > 0, μ > 0`, `G₇(0, z_c)` is stable
for `0 ≤ z_c < z₄` and unstable for `z₄ < z_c ≤ 1` regardless of the sign of `3 + α - μ`
(witness `α = 1, μ = 1`, where `3 + α - μ > 0`). -/
theorem model9_G7_stability_condition_erratum :
    (∀ {α μ z_c : ℝ}, 0 < α → 0 < μ → 0 ≤ z_c → z_c < model9Z₄ α μ →
      IsLyapunovStable (model9Reg (-1) α μ) (model9G₇ z_c)) ∧
    (∀ {α μ z_c : ℝ}, 0 < α → 0 < μ → model9Z₄ α μ < z_c → z_c ≤ 1 →
      ¬ IsLyapunovStableIn (model9Reg (-1) α μ) unitSquare (model9G₇ z_c)) ∧
    (0 < (3 : ℝ) + 1 - 1 ∧ (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < model9Z₄ 1 1 ∧
        IsLyapunovStable (model9Reg (-1) 1 1) (model9G₇ (1 / 2))) ∧
      (model9Z₄ 1 1 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1 ∧
        ¬ IsLyapunovStableIn (model9Reg (-1) 1 1) unitSquare (model9G₇ (3 / 4)))) := by
  have hs_lt : Real.sqrt 13 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_gt : 3 < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hz_lo : (1 / 2 : ℝ) < model9Z₄ 1 1 := by
    rw [model9Z₄_apply, lt_div_iff₀ (by positivity)]
    norm_num; linarith
  have hz_hi : model9Z₄ 1 1 < 3 / 4 := by
    rw [model9Z₄_apply, div_lt_iff₀ (by positivity)]
    norm_num; linarith
  let f {α μ z : ℝ} := (model9_table8_stability (-1) α μ 0 z).2.2.2.2.2.2.2.2.2.2
  exact ⟨fun hα hμ hz0 hz ↦ f.1 hα hμ hz0 hz, fun hα hμ hz hz1 ↦ f.2 hα hμ hz hz1,
    ⟨by norm_num, ⟨by norm_num, hz_lo, f.1 one_pos one_pos (by norm_num) hz_lo⟩,
    ⟨hz_hi, by norm_num, f.2 one_pos one_pos hz_hi (by norm_num)⟩⟩⟩

end Papers.arxiv_2502_03256
