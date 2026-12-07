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
# Appendix A: Linear Combination Model 12 (`Γ = Γ₁ H + Γ₃ H⁻¹`)

Formalization of Appendix A (`\label{sec-appendix}`, Eqs. (`\ref{DS-12}`)–(`\ref{RG-DS-12}`)) and
Table 9 (`\label{tab:gen-3}`, `L₀`–`L₇`) of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`, `Main_Rev.tex`
lines 1079–1097, 1180–1187).

## Main declarations

* Model 12 (`Γ = Γ₁ H + Γ₃ H⁻¹`): `model12RHS_def`, `model12Reg_def`, `model12Decel_def`,
  `model12RHS_eq_inv_sq_mul_model12Reg`, `model12_autonomous_reduction`, `model12Reg_wellPosed`,
  `existsUnique_globalForward_model12Reg`, `model12Z₄_def`, `model12Z₄_eq_table9_formula`,
  `model12L₀_def`, `model12L₁_def`, `model12L₂_def`, `model12L₃_def`, `model12L₄_def`,
  `model12L₅_def`, `model12L₆_def`, `model12L₇_def`, `model12Z₄_mem_Ioo`, `model12Z₄_sq_rel`,
  `model12L₄_mem_unitSquare`, `model12Reg_eq_zero_iff_of_mem_unitSquare`, `model12_table9_params`,
  `model12Decel_model12L₃_tendsto_atBot`, `model12_table9_jacobians`,
  `model12_L₀_isLyapunovStableIn_of_eq`, `model12_L₁_isLyapunovStableIn_of_beta_eq_three`,
  `model12_table9_stability`, `model12_L4_L5_removable_singularity_erratum`,
  `model12_L6_ge_three_erratum`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Appendix A, Eqs. (`\ref{DS-12}`)–(`\ref{RG-DS-12}`).
  - Table 9 (`\label{tab:gen-3}`, `L₀`–`L₇`).

## Source notes

- Table 9 (`L₄`, `L₅`, `Main_Rev.tex:1184-1185`): stability holds for all `β < 3, μ > 0`
  without excluding `β + μ = 3`, where `z₄ = √(3 - β) / (√(3 - β) + √μ)` is smooth (`z₄ = 1/2`
  at `β = 1, μ = 2`). Proved in `model12_L4_L5_removable_singularity_erratum`.
- Table 9 (`L₆`, `Main_Rev.tex:1186`): for `β ≥ 3, μ > 0`, `L₆(0, z_c)` is unstable in
  `unitSquare` for all `z_c ∈ [0, 1]` (unlike `β < 3`, where stability holds for `z_c < z₄`;
  at `β = 4, μ = 1` the radicand `(3 - β) * μ < 0` and at `β = 3, μ = 1` the threshold is `0`).
  Proved in `model12_L6_ge_three_erratum`.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric ODE Set Topology

/-! ### 0. Shared Creation-Model Infrastructure -/

private lemma noninc_Icc_a12 {V V' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn V (Icc 0 T))
    (hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s) (hle : ∀ s ∈ Ico 0 T, V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t ≤ V 0 := fun _ ht ↦ by
  simpa using le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hc hd (lam := 0)
    (by simpa using hle) ht

private lemma d_fst_a12 {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ}
    (h : HasDerivWithinAt γ v (Ici u) u) :
    HasDerivWithinAt (fun s ↦ (γ s).1) v.1 (Ici u) u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u h

private lemma d_snd_a12 {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ}
    (h : HasDerivWithinAt γ v (Ici u) u) :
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
    (w : ℝ) :
    (ContDiff ℝ 1 (creationReg a c w) ∧ LocallyLipschitzOn univ (creationReg a c w) ∧
      IsPositivelyInvariant (creationReg a c w) unitSquare ∧
      IsPositivelyInvariant (creationReg a c w) interiorUnitSquare) ∧
    (∀ {p₀}, p₀ ∈ unitSquare → ∃ s, IsGlobalForwardODESol (creationReg a c w) univ p₀ s ∧
      (∀ t ∈ Ici 0, s t ∈ unitSquare) ∧
      ∀ δ, IsGlobalForwardODESol (creationReg a c w) univ p₀ δ → EqOn δ s (Ici 0)) ∧
    (∀ {x₀ T γ}, IsLocalForwardODESol (creationReg a c w) univ x₀ T γ → x₀ ∈ unitSquare →
      ∀ t ∈ Icc 0 T, γ t ∈ unitSquare) := by
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have := ha.comp hs; have := hc.comp hs; have := ha.continuous; have := hc.continuous
  have hcd : ContDiff ℝ 1 (creationReg a c w) := by unfold creationReg; fun_prop
  have hl := locallyLipschitzOn_univ_of_contDiff hcd
  have h2 (p : ℝ × ℝ) : (creationReg a c w p).2 = p.2 * (1 - p.2) *
      ((3 / 2) * ((1 + w * (1 - p.1)) * a p.2 - p.1 / 3 * c p.2)) := by
    dsimp [creationReg]; ring
  exact ⟨⟨hcd, hl, unitSquare_positivelyInvariant_of_factored (by fun_prop) (by fun_prop)
      (fun _ ↦ rfl) h2, interiorUnitSquare_positivelyInvariant_of_factored (by fun_prop)
      (by fun_prop) (fun _ ↦ rfl) h2⟩,
    existsUnique_globalForward_unitSquare hl (by fun_prop) (by fun_prop) (fun _ ↦ rfl) h2,
    fun hγ hx₀ ↦ local_unitSquare_invariant_of_factored hγ hx₀ (by fun_prop) (by fun_prop)
      (fun _ _ ↦ rfl) fun p _ ↦ h2 p⟩

private lemma hasFDerivAt_creationReg {a c : ℝ → ℝ} {w x z a' c' : ℝ} (ha : HasDerivAt a a' z)
    (hc : HasDerivAt c c' z) :
    let g := 3 * w * a z + c z
    let d := (3 / 2) * ((1 - 2 * z) * ((1 + w * (1 - x)) * a z - x / 3 * c z) +
      z * (1 - z) * ((1 + w * (1 - x)) * a' - x / 3 * c'))
    HasFDerivAt (creationReg a c w) (prodMatrixCLM !![(1 - 2 * x) * g,
      x * (1 - x) * (3 * w * a' + c'); -(1 / 2) * z * (1 - z) * g, d]) (x, z) := by
  intro g d; let dx := ContinuousLinearMap.fst ℝ ℝ ℝ; let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdx := dx.hasFDerivAt (x := (x, z)); have hdz := dz.hasFDerivAt (x := (x, z))
  have hmp {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' z) :
      HasFDerivAt (fun p : ℝ × ℝ ↦ f p.2) (f' • dz) (x, z) :=
    (hf.comp_hasFDerivAt (x, z) hdz).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [dz])
  have ha_p := hmp ha; have hc_p := hmp hc
  exact hasFDerivAt_prodMatrixCLM
    (((hdx.fun_mul (hdx.const_sub 1)).fun_mul ((ha_p.const_mul (3 * w)).add hc_p)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [g, dx, dz]; ring))
    (((((hdz.const_mul (3 / 2)).fun_mul (hdz.const_sub 1)).fun_mul
      ((((hdx.const_sub 1).const_mul w).const_add 1).fun_mul ha_p |>.sub
        ((hdx.mul_const (3 : ℝ)⁻¹).fun_mul hc_p))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [g, d, dx, dz]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, dx, dz]))

private lemma jac_tri_a12 {f : ℝ × ℝ → ℝ × ℝ} {p₀ p₁ : ℝ × ℝ} {a b c d m₁₁ m₁₂ m₂₁ m₂₂ : ℝ}
    (htri : m₂₁ = 0 ∨ m₁₂ = 0) (hp : p₀ = p₁)
    (hd : HasFDerivAt f (prodMatrixCLM !![a, b; c, d]) p₁) (h₁₁ : a = m₁₁ := by ring)
    (h₁₂ : b = m₁₂ := by ring) (h₂₁ : c = m₂₁ := by ring) (h₂₂ : d = m₂₂ := by ring) :
    HasFDerivAt f (prodMatrixCLM !![m₁₁, m₁₂; m₂₁, m₂₂]) p₀ ∧ ∀ μ : ℂ,
      ((!![m₁₁, m₁₂; m₂₁, m₂₂] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).charpoly.eval μ =
        0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ) :=
  ⟨hp ▸ hd.congr_fderiv (congrArg prodMatrixCLM (by subst h₁₁ h₁₂ h₂₁ h₂₂; rfl)),
    fun μ ↦ charpoly_roots_of_diag_zero htri μ⟩

private lemma creationReg_eq_zero_iff_two {a c : ℝ → ℝ} {w : ℝ} {p : ℝ × ℝ} {P : Prop}
    {zPlus zMinus : ℝ} (hp : p ∈ unitSquare) (ha1 : a 1 = 0) (ha_ne : ∀ z ∈ Ioo 0 1, a z ≠ 0)
    (hc1 : c 1 ≠ 0)
    (hz_fwd : ∀ z ∈ Ioo 0 1, 3 * a z - c z = 0 → P ∧ (z = zPlus ∨ z = zMinus))
    (hz_bwd : P → 3 * a zPlus - c zPlus = 0 ∧ 3 * a zMinus - c zMinus = 0) :
    creationReg a c w p = 0 ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨
      (P ∧ (p = (1, zPlus) ∨ p = (1, zMinus))) ∨ (w = -1 ∧ p = (0, p.2)) ∨
      (w = -1 ∧ P ∧ (p = (p.1, zPlus) ∨ p = (p.1, zMinus))) ∨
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
      have : w = -1 := by linarith [h2'.resolve_right (ha_ne z ⟨hz0, hz1⟩)]
      tauto
    rcases hx1.eq_or_lt with rfl | hx1
    · simp only [sub_self, mul_zero, add_zero, one_mul] at h2'
      obtain ⟨_, rfl | rfl⟩ := hz_fwd z ⟨hz0, hz1⟩ (by linarith) <;> tauto
    have h1' := hxm hx0.ne' hx1.ne
    have hw : w = -1 := by linarith [(mul_eq_zero.mp (by linear_combination h2' + x / 3 * h1' :
      (1 + w) * a z = 0)).resolve_right (ha_ne z ⟨hz0, hz1⟩)]
    rw [hw] at h1'
    obtain ⟨hP, rfl | rfl⟩ := hz_fwd z ⟨hz0, hz1⟩ (by linarith)
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hw, hP, Or.inl rfl⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hw, hP, Or.inr rfl⟩
  · rintro (rfl | rfl | rfl | rfl | ⟨hP, rfl | rfl⟩ | ⟨rfl, hp⟩ |
        ⟨rfl, hP, hp | hp⟩ | ⟨h0, hp⟩) <;> try rw [hp]
    all_goals first
      | exact cr_eq_zero_z4 (by linarith [(hz_bwd hP).1]) (Or.inl rfl)
      | exact cr_eq_zero_z4 (by linarith [(hz_bwd hP).2]) (Or.inl rfl)
      | exact cr_eq_zero_z4 (by linarith [(hz_bwd hP).1]) (Or.inr rfl)
      | exact cr_eq_zero_z4 (by linarith [(hz_bwd hP).2]) (Or.inr rfl)
      | (ext <;> simp [creationReg]; done)
      | (ext <;> simp [creationReg, h0])

private lemma creation_aut_red {a ad add ρ_dm ρ_f Γ : ℝ → ℝ} {κ w H₀ t ρdmd r : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - Γ t / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ t) (ad t / a t) (ρ_dm t) + w * ρ_f t))
    (hr : ∀ z, z = dimlessZ H₀ (ad t / a t) → ad t / a t = H₀ * (1 - z) / z → z ≠ 0 →
      1 - z ≠ 0 → Γ t / (ad t / a t) = r) :
    let H := fun u ↦ ad u / a u; let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
    let x := fun u ↦ dimlessX κ (ρ_dm u) (H u); let z := fun u ↦ dimlessZ H₀ (H u)
    HasDerivAt x (H t * (x t * (1 - x t) * (3 * w + r))) t ∧
    HasDerivAt z (H t * ((3 / 2) * z t * (1 - z t) * (1 + w * (1 - x t) - r * x t / 3))) t ∧
    decelerationParam (H t) Hdot = (1 + 3 * w * (1 - x t) - r * x t) / 2 ∧
    effectiveDMEoS (Γ t) (H t) = -(r / 3) := by
  intro H Hdot x z
  obtain ⟨hx', hz'⟩ :=
    autonomous_ode_reduction ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
  obtain ⟨hz1', hHz⟩ := hubble_eq_of_dimlessZ hH hsum hH₀; dsimp only [H, Hdot, x, z] at *
  set zt := dimlessZ H₀ (ad t / a t); have hz1 : 1 - zt ≠ 0 := sub_ne_zero.mpr hz1'.symm
  have hz0 : zt ≠ 0 := by dsimp [zt]; rw [dimlessZ_def]; exact div_ne_zero hH₀ hsum
  have hΓH := hr zt rfl hHz hz0 hz1
  have hΓz : Γ t * dimlessX κ (ρ_dm t) (ad t / a t) * zt / ((1 - zt) * H₀) =
      r * dimlessX κ (ρ_dm t) (ad t / a t) := by
    rw [← hΓH, hHz]; field_simp [hH, hH₀, hz1, hz0]
  refine ⟨hx'.congr_deriv (by rw [hΓH]), hz'.congr_deriv (by
    rw [show Γ t * x t / (3 * (ad t / a t)) = (Γ t / (ad t / a t)) * x t / 3 by ring, hΓH]),
    ?_, ?_⟩
  · have hdec := decelerationParam_two_fluid hH hH₀ hsum hfried1 hfried2
    dsimp only at hdec; rw [hdec, hΓz]
  · rw [effectiveDMEoS_def, show Γ t / (3 * (ad t / a t)) = (Γ t / (ad t / a t)) / 3 by ring, hΓH]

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
    ⟨(x₀ + s * d, z₀), ⟨mem_ball_iff_norm.mpr (by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
        sub_self, abs_zero, max_lt_iff]
      refine ⟨?_, hδ⟩
      cases b <;> dsimp [x₀, s]
      · simp [abs_of_pos hd, hlt]
      · simp [abs_of_pos hd, hlt]),
      mem_unitSquare_iff.mpr (by cases b <;> dsimp [x₀, s] <;> exact ⟨by
        linarith [min_le_right (δ / 2) (1 / 2)], by linarith [min_le_right (δ / 2) (1 / 2)],
        hz₀.1, hz₀.2⟩)⟩, by cases b <;> dsimp [x₀, s] <;> nlinarith⟩

private lemma cr_chetaev_x {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {w z₀ : ℝ}
    (b : Bool) (hz₀ : z₀ ∈ Icc 0 1) (hg : 0 < (if b then -1 else 1 : ℝ) * (3 * w * a z₀ + c z₀)) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (if b then 1 else 0, z₀) ∧
    ¬ IsLyapunovStable (creationReg a c w) (if b then 1 else 0, z₀) :=
  let h := chetaev_fst_unitSquare (creationReg_wellPosed ha hc w).1.2.1
    (by have := ha.continuous; have := hc.continuous; fun_prop) (fun _ ↦ rfl) b hz₀ hg
  ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr (by cases b <;> simp [hz₀.1, hz₀.2])) h⟩

private lemma cr_chetaev_z {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {w x₀ : ℝ}
    (b : Bool) (hx₀ : x₀ ∈ Icc 0 1) (hg : 0 < (if b then -1 else 1 : ℝ) *
      ((1 + w * (1 - x₀)) * a (if b then 1 else 0) - x₀ / 3 * c (if b then 1 else 0))) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (x₀, if b then 1 else 0) := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ; have := ha.continuous; have := hc.continuous
  exact not_isLyapunovStableIn_of_injective (ι := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) e.injective
    (fun _ ↦ (e.apply_symm_apply _).symm) (fun _ ⟨⟨z, x⟩, hz, h⟩ ↦ h ▸ by
      simp only [ContinuousLinearEquiv.coe_coe, mem_unitSquare_iff] at hz ⊢; tauto)
    (mem_unitSquare_iff.mpr <| by cases b <;> simp [hx₀.1, hx₀.2]) (chetaev_fst_unitSquare
      (locallyLipschitzOn_univ_of_contDiff (e.symm.toContinuousLinearMap.contDiff.comp
        ((creationReg_wellPosed ha hc w).1.1.comp e.toContinuousLinearMap.contDiff)))
      (g := fun p ↦ (3 / 2) * ((1 + w * (1 - p.2)) * a p.1 - p.2 / 3 * c p.1)) (by fun_prop)
      (fun p ↦ by simp [e, creationReg]; ring) b hx₀
      (by rw [mul_left_comm]; exact mul_pos (by norm_num) hg))

private lemma cr_instab_edge_z_add {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {w z₀ r₀ : ℝ} (hz : z₀ ∈ Ioo 0 1) (hr₀ : 0 < r₀) (h1z : r₀ < 1 - z₀)
    (hdrift : ∀ z ∈ Ioc z₀ (z₀ + r₀), 0 < 3 * a z - c z) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) ∧
    ¬ IsLyapunovStable (creationReg a c w) (1, z₀) := by
  have := ha.continuous; have := hc.continuous
  let g : ℝ → ℝ := fun z ↦ (1 / 2) * z * (1 - z) * (3 * a z - c z)
  have hg : LocallyLipschitzOn univ g :=
    locallyLipschitzOn_univ_of_contDiff (by dsimp [g]; fun_prop)
  have h : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) :=
    not_isLyapunovStableIn_edge_z_add hr₀ hg
      (fun z ↦ by ext <;> simp [creationReg, g]; ring)
      (fun z hz_cb hz_gt ↦ by
        rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz_gt)] at hz_cb
        have hz_lt1 : z < 1 := by linarith
        exact mul_pos (mul_pos (mul_pos (by norm_num) (hz.1.trans hz_gt)) (sub_pos.mpr hz_lt1))
          (hdrift z ⟨hz_gt, by linarith⟩))
      (fun δ hδ ↦
        let d := min (δ / 2) (r₀ / 2)
        have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₀)
        ⟨z₀ + d, mem_ball_iff_norm.mpr (by
          rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hd]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)),
          mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, (hz.1.trans (lt_add_of_pos_right _ hd)).le,
            by linarith [min_le_right (δ / 2) (r₀ / 2)]⟩, lt_add_of_pos_right _ hd⟩)
  exact ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hz.1.le, hz.2.le⟩) h⟩

private lemma cr_instab_edge_z_sub {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {w z₀ r₀ : ℝ} (hz : z₀ ∈ Ioo 0 1) (hr₀ : 0 < r₀) (hz₀ : r₀ < z₀)
    (hdrift : ∀ z ∈ Ico (z₀ - r₀) z₀, 3 * a z - c z < 0) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) ∧
    ¬ IsLyapunovStable (creationReg a c w) (1, z₀) := by
  have := ha.continuous; have := hc.continuous
  let g : ℝ → ℝ := fun z ↦ (1 / 2) * z * (1 - z) * (3 * a z - c z)
  have hg : LocallyLipschitzOn univ g :=
    locallyLipschitzOn_univ_of_contDiff (by dsimp [g]; fun_prop)
  have h : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) :=
    not_isLyapunovStableIn_edge_z_sub hr₀ hg
      (fun z ↦ by ext <;> simp [creationReg, g]; ring)
      (fun z hz_cb hz_lt ↦ by
        rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_sub_comm,
          abs_of_pos (sub_pos.mpr hz_lt)] at hz_cb
        have hz_pos : 0 < z := by linarith
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hz_pos)
          (sub_pos.mpr (hz_lt.trans hz.2))) (hdrift z ⟨by linarith, hz_lt⟩))
      (fun δ hδ ↦
        let d := min (δ / 2) (r₀ / 2)
        have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₀)
        ⟨z₀ - d, mem_ball_iff_norm.mpr (by
          rw [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)),
          mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl,
            by linarith [min_le_right (δ / 2) (r₀ / 2)], (sub_lt_self z₀ hd).le.trans hz.2.le⟩,
          sub_lt_self z₀ hd⟩)
  exact ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hz.1.le, hz.2.le⟩) h⟩

private lemma cr_instab_top {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) (w : ℝ)
    (ha1 : a 1 = 0) (hc1 : 0 < c 1) : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (0, 1) ∧
    (¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, 1) ∧
      ¬ IsLyapunovStable (creationReg a c w) (1, 1)) :=
  let h1 := cr_chetaev_z ha hc true ⟨zero_le_one, le_rfl⟩ (by simp [ha1]; linarith)
  ⟨(cr_chetaev_x ha hc false ⟨zero_le_one, le_rfl⟩ (by simp [ha1]; linarith)).1,
    ⟨h1, not_isLyapunovStable_of_not_isLyapunovStableIn (by simp) h1⟩⟩

private lemma cr_instab_1z {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {w z₄ : ℝ}
    (hz : z₄ ∈ Ioo 0 1) (haz : 0 < a z₄) (hcz : c z₄ = 3 * a z₄) (hw : w < -1) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₄) ∧
    ¬ IsLyapunovStable (creationReg a c w) (1, z₄) :=
  cr_chetaev_x ha hc true ⟨hz.1.le, hz.2.le⟩ (by simp [hcz]; nlinarith)

private lemma cr_las_1z {a c : ℝ → ℝ} {w z₄ m₁₁ m₂₁ m₂₂ : ℝ} (hz : c z₄ = 3 * a z₄)
    (hd : HasFDerivAt (creationReg a c w) (prodMatrixCLM !![m₁₁, 0; m₂₁, m₂₂]) (1, z₄))
    (hm1 : m₁₁ < 0) (hm2 : m₂₂ < 0) :
    IsLocallyAsymptoticallyStable (creationReg a c w) (1, z₄) :=
  isLocallyAsymptoticallyStable_of_diag_neg (cr_eq_zero_z4 hz (Or.inl rfl)) hd (Or.inr rfl) hm1 hm2

private lemma center_prep_a12 {gz q : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} (hgz : Continuous gz)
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
  let ⟨_, hr₀, _, hC0, hp⟩ := center_prep_a12 (p₀ := (0, z₀))
    (by fun_prop : Continuous g) (by fun_prop : Continuous h) (by simpa [g] using hpos)
  isLyapunovStable_center_x (by ext <;> simp [creationReg]) hr₀ (c₁ := g (0, z₀) / 2)
    (half_pos (by simpa [g] using hpos)) hC0 fun p hpb ↦ ⟨⟨g p, by simp [creationReg, g]; ring,
      (hp p hpb).1⟩, by
    rw [show (creationReg a c (-1) p).2 = h p * (p.1 - 0) by simp [creationReg, h]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp p hpb).2 (abs_nonneg _)⟩

private lemma center_z_stable_a12 {f : ℝ × ℝ → ℝ × ℝ} {q₁ gz : ℝ × ℝ → ℝ} {x₀ z₀ : ℝ}
    (hf0 : f (x₀, z₀) = 0) (hgz0 : 0 < gz (x₀, z₀)) (hf1 : ∀ p, (f p).1 = q₁ p * (p.2 - z₀))
    (hf2 : ∀ p, (f p).2 = -(p.2 - z₀) * gz p)
    (hq : Continuous q₁ := by fun_prop) (hgz : Continuous gz := by fun_prop) :
    IsLyapunovStable f (x₀, z₀) :=
  let ⟨_, hr₀, _, hC0, hp⟩ := center_prep_a12 hgz hq hgz0
  isLyapunovStable_center_z hf0 hr₀ (c₁ := gz (x₀, z₀) / 2) (half_pos hgz0) hC0 fun p hpb ↦
    ⟨⟨gz p, hf2 p, (hp p hpb).1⟩,
      by rw [hf1 p, abs_mul]; exact mul_le_mul_of_nonneg_right (hp p hpb).2 (abs_nonneg _)⟩

private lemma cr_center_xz {a c L : ℝ → ℝ} {x₀ z₄ : ℝ} (hz : z₄ ∈ Ioo 0 1) (hx : 0 < x₀)
    (hLz : 0 < L z₄) (hfac : ∀ z, c z - 3 * a z = L z * (z - z₄))
    (hL : Continuous L := by fun_prop) : IsLyapunovStable (creationReg a c (-1)) (x₀, z₄) :=
  center_z_stable_a12 (q₁ := fun p ↦ p.1 * (1 - p.1) * L p.2)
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

private lemma tendsto_atBot_zero_gt {f : ℝ → ℝ} {C₀ c : ℝ} (hc : 0 < c)
    (hbound : ∀ z ∈ Ioo 0 (1 / 2), f z ≤ (C₀ - c / z) / 2) : Tendsto f (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]; intro B; let M := max (C₀ - 2 * B) 1; have hM : 0 < M := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hc hM) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
  have : M < c / z := (lt_div_iff₀ hz.1).mpr (by
    nlinarith [mul_lt_mul_of_pos_left (by linarith [hz.2, min_le_left (c / M) (1 / 2)] :
      z < c / M) hM, mul_div_cancel₀ c hM.ne'])
  exact (hbound z ⟨hz.1, by linarith [hz.2, min_le_right (c / M) (1 / 2)]⟩).trans
    (by linarith [le_max_left (C₀ - 2 * B) 1])

/-! ## Part 1: Model 12 (`Γ = Γ₁ H + Γ₃ H⁻¹`, `\ref{DS-12}`, `\ref{RG-DS-12}`, `L₀`–`L₇`) -/

/-- Autonomous vector field (`\ref{DS-12}`) for Model 12 (`Γ = Γ₁ H + Γ₃ H⁻¹`). -/
noncomputable def model12RHS (w β μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + β + μ * p.2 ^ 2 / (1 - p.2) ^ 2),
    (3 / 2) * p.2 * (1 - p.2) *
      (1 + w * (1 - p.1) - (p.1 / 3) * (β + μ * p.2 ^ 2 / (1 - p.2) ^ 2)))

theorem model12RHS_def (w β μ : ℝ) : model12RHS w β μ = fun p ↦
    (p.1 * (1 - p.1) * (3 * w + β + μ * p.2 ^ 2 / (1 - p.2) ^ 2),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - (p.1 / 3) * (β + μ * p.2 ^ 2 / (1 - p.2) ^ 2))) := by rfl

@[simp] theorem model12RHS_apply (w β μ : ℝ) (p : ℝ × ℝ) : model12RHS w β μ p =
    (p.1 * (1 - p.1) * (3 * w + β + μ * p.2 ^ 2 / (1 - p.2) ^ 2),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - (p.1 / 3) * (β + μ * p.2 ^ 2 / (1 - p.2) ^ 2))) := by rfl

/-- Regularized vector field (`\ref{RG-DS-12}`) in rescaled time `dN = (1 - z)² dτ`. -/
noncomputable def model12Reg (w β μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * ((3 * w + β) * (1 - p.2) ^ 2 + μ * p.2 ^ 2),
    (3 / 2) * p.2 * (1 - p.2) *
      ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 - (p.1 / 3) * (β * (1 - p.2) ^ 2 + μ * p.2 ^ 2)))

theorem model12Reg_def (w β μ : ℝ) : model12Reg w β μ = fun p ↦
    (p.1 * (1 - p.1) * ((3 * w + β) * (1 - p.2) ^ 2 + μ * p.2 ^ 2),
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 -
        (p.1 / 3) * (β * (1 - p.2) ^ 2 + μ * p.2 ^ 2))) := by rfl

@[simp] theorem model12Reg_apply (w β μ : ℝ) (p : ℝ × ℝ) : model12Reg w β μ p =
    (p.1 * (1 - p.1) * ((3 * w + β) * (1 - p.2) ^ 2 + μ * p.2 ^ 2),
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) ^ 2 -
        (p.1 / 3) * (β * (1 - p.2) ^ 2 + μ * p.2 ^ 2))) := by rfl

/-- Deceleration parameter `q` for Model 12. -/
noncomputable def model12Decel (w β μ x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - (β + μ * z ^ 2 / (1 - z) ^ 2) * x) / 2

theorem model12Decel_def (w β μ : ℝ) : model12Decel w β μ = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - (β + μ * z ^ 2 / (1 - z) ^ 2) * x) / 2 := by rfl

@[simp] theorem model12Decel_apply (w β μ x z : ℝ) : model12Decel w β μ x z =
    (1 + 3 * w * (1 - x) - (β + μ * z ^ 2 / (1 - z) ^ 2) * x) / 2 := by rfl

private lemma model12Reg_eq (w β μ : ℝ) : model12Reg w β μ =
    creationReg (fun z ↦ (1 - z) ^ 2) (fun z ↦ β * (1 - z) ^ 2 + μ * z ^ 2) w := by
  funext p; ext <;> simp only [model12Reg_apply, creationReg]; ring

/-- Time-reparametrization relation `model12RHS w β μ p = ((1 - p.2) ^ 2)⁻¹ • model12Reg w β μ p`
for `p.2 ≠ 1`. -/
theorem model12RHS_eq_inv_sq_mul_model12Reg {w β μ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 1) :
    model12RHS w β μ p = ((1 - p.2) ^ 2)⁻¹ • model12Reg w β μ p := by
  have hz1 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz.symm
  ext <;> simp only [model12RHS_apply, model12Reg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hz1]

/-- Reduction of flat two-fluid FLRW cosmology with `Γ = Γ₁ H + Γ₃ H⁻¹` (`β = Γ₁`,
`μ = Γ₃ / H₀²`) to `model12RHS` and `model12Decel`. -/
theorem model12_autonomous_reduction {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₁ Γ₃ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) *
      (1 - (Γ₁ * (ad t / a t) + Γ₃ * (ad t / a t)⁻¹) / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₁ * (ad t / a t) + Γ₃ * (ad t / a t)⁻¹)
        (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H := fun u ↦ ad u / a u; let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
    let x := fun u ↦ dimlessX κ (ρ_dm u) (H u); let z := fun u ↦ dimlessZ H₀ (H u)
    let β := Γ₁; let μ := Γ₃ / H₀ ^ 2
    HasDerivAt x (H t * (model12RHS w β μ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model12RHS w β μ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model12Decel w β μ (x t) (z t) ∧
    effectiveDMEoS (Γ₁ * H t + Γ₃ * (H t)⁻¹) (H t) =
      -((β + μ * z t ^ 2 / (1 - z t) ^ 2) / 3) := by
  intro H Hdot x z β μ
  obtain ⟨h1, h2, h3, h4⟩ := creation_aut_red (Γ := fun u ↦ Γ₁ * (ad u / a u) + Γ₃ * (ad u / a u)⁻¹)
    (r := β + μ * z t ^ 2 / (1 - z t) ^ 2) ha hH hH₀ hsum ha' had' hdm' hcons_dm hfried1 hfried2
    fun z₀ hz₀ hHz h0 h1 ↦ by
      rw [hHz]; dsimp [β, μ, z]; rw [← hz₀]; field_simp [hH₀, h0, h1]
  exact ⟨h1.congr_deriv (by simp [model12RHS_apply]; ring),
    h2.congr_deriv (by simp [model12RHS_apply]; ring), h3, h4⟩

/-- Smoothness, local Lipschitzness, and positive invariance of `[0, 1]²` and `(0, 1)²` for
`model12Reg`. -/
theorem model12Reg_wellPosed (w β μ : ℝ) : ContDiff ℝ 1 (model12Reg w β μ) ∧
    LocallyLipschitzOn univ (model12Reg w β μ) ∧ IsPositivelyInvariant (model12Reg w β μ)
    unitSquare ∧ IsPositivelyInvariant (model12Reg w β μ) interiorUnitSquare :=
  model12Reg_eq w β μ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).1

/-- Global forward existence and uniqueness on `[0, 1]²` for `model12Reg`. -/
theorem existsUnique_globalForward_model12Reg (w β μ : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model12Reg w β μ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model12Reg w β μ) univ p₀ δ → EqOn δ sol (Ici 0) :=
  model12Reg_eq w β μ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.1 hp₀

/-- Smooth threshold `z₄ = √(3 - β) / (√(3 - β) + √μ)` for Model 12 (removing the `β + μ = 3`
coordinate singularity). -/
noncomputable def model12Z₄ (β μ : ℝ) : ℝ :=
  Real.sqrt (3 - β) / (Real.sqrt (3 - β) + Real.sqrt μ)

theorem model12Z₄_def : model12Z₄ = fun β μ : ℝ ↦
    Real.sqrt (3 - β) / (Real.sqrt (3 - β) + Real.sqrt μ) := by rfl

@[simp] theorem model12Z₄_apply (β μ : ℝ) :
    model12Z₄ β μ = Real.sqrt (3 - β) / (Real.sqrt (3 - β) + Real.sqrt μ) := by rfl

/-- Equivalence of `model12Z₄` with Table 9's rationalized expression away from `β + μ = 3`. -/
theorem model12Z₄_eq_table9_formula {β μ : ℝ} (hβ : β ≤ 3) (hμ : 0 < μ) (hden : 3 - β - μ ≠ 0) :
    model12Z₄ β μ = (3 - β - Real.sqrt ((3 - β) * μ)) / (3 - β - μ) := by
  set s := Real.sqrt (3 - β); set t := Real.sqrt μ
  have hs2 : s ^ 2 = 3 - β := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = μ := Real.sq_sqrt hμ.le
  have hst : Real.sqrt ((3 - β) * μ) = s * t := Real.sqrt_mul (by linarith) μ
  have hprod : (s - t) * (s + t) ≠ 0 := by
    have : (s - t) * (s + t) = 3 - β - μ := by linear_combination hs2 - ht2
    rw [this]; exact hden
  have hst_sub : s - t ≠ 0 := left_ne_zero_of_mul hprod
  have hst_add : s + t ≠ 0 := right_ne_zero_of_mul hprod
  have hnum : 3 - β - Real.sqrt ((3 - β) * μ) = s * (s - t) := by
    rw [hst, ← hs2]; ring
  have hden' : 3 - β - μ = (s - t) * (s + t) := by linear_combination -hs2 + ht2
  rw [model12Z₄_apply, hnum, hden']
  change s / (s + t) = s * (s - t) / ((s - t) * (s + t))
  field_simp [hst_sub, hst_add]

/-- Critical point `L₀ = (0, 0)` of Model 12. -/
def model12L₀ : ℝ × ℝ := (0, 0)
theorem model12L₀_def : model12L₀ = (0, 0) := by rfl
/-- Critical point `L₁ = (1, 0)` of Model 12. -/
def model12L₁ : ℝ × ℝ := (1, 0)
theorem model12L₁_def : model12L₁ = (1, 0) := by rfl
/-- Critical point `L₂ = (0, 1)` of Model 12. -/
def model12L₂ : ℝ × ℝ := (0, 1)
theorem model12L₂_def : model12L₂ = (0, 1) := by rfl
/-- Critical point `L₃ = (1, 1)` of Model 12. -/
def model12L₃ : ℝ × ℝ := (1, 1)
theorem model12L₃_def : model12L₃ = (1, 1) := by rfl
/-- Critical point `L₄ = (1, z₄)` of Model 12. -/
noncomputable def model12L₄ (β μ : ℝ) : ℝ × ℝ := (1, model12Z₄ β μ)
theorem model12L₄_def : model12L₄ = fun β μ : ℝ ↦ (1, model12Z₄ β μ) := by rfl
@[simp] theorem model12L₄_apply (β μ : ℝ) : model12L₄ β μ = (1, model12Z₄ β μ) := by rfl
/-- Critical point line `L₅ = (x, z₄)` of Model 12 (`w = -1`). -/
noncomputable def model12L₅ (β μ x : ℝ) : ℝ × ℝ := (x, model12Z₄ β μ)
theorem model12L₅_def : model12L₅ = fun β μ x : ℝ ↦ (x, model12Z₄ β μ) := by rfl
@[simp] theorem model12L₅_apply (β μ x : ℝ) : model12L₅ β μ x = (x, model12Z₄ β μ) := by rfl
/-- Critical point line `L₆ = (0, z)` of Model 12 (`w = -1`). -/
def model12L₆ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model12L₆_def : model12L₆ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model12L₆_apply (z : ℝ) : model12L₆ z = (0, z) := by rfl
/-- Critical point line `L₇ = (x, 0)` of Model 12 (`3w + β = 0`). -/
def model12L₇ (x : ℝ) : ℝ × ℝ := (x, 0)
theorem model12L₇_def : model12L₇ = fun x : ℝ ↦ (x, 0) := by rfl
@[simp] theorem model12L₇_apply (x : ℝ) : model12L₇ x = (x, 0) := by rfl

theorem model12Z₄_mem_Ioo {β μ : ℝ} (hβ : β < 3) (hμ : 0 < μ) : model12Z₄ β μ ∈ Ioo 0 1 := by
  have hs : 0 < Real.sqrt (3 - β) := Real.sqrt_pos.mpr (by linarith)
  have ht : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  rw [model12Z₄_apply]
  exact ⟨div_pos hs (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma model12Z₄_poly_factor {β μ : ℝ} (hβ : β ≤ 3) (hμ : 0 ≤ μ) (z : ℝ) :
    μ * z ^ 2 - (3 - β) * (1 - z) ^ 2 = (Real.sqrt (3 - β) + Real.sqrt μ) *
      (Real.sqrt μ * z + Real.sqrt (3 - β) * (1 - z)) * (z - model12Z₄ β μ) := by
  set s := Real.sqrt (3 - β); set t := Real.sqrt μ; set z₄ := model12Z₄ β μ
  have hs2 : s ^ 2 = 3 - β := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = μ := Real.sq_sqrt hμ
  rcases (add_nonneg (Real.sqrt_nonneg (3 - β)) (Real.sqrt_nonneg μ)).eq_or_lt with h0 | hpos
  · have hs0 : s = 0 := by linarith [Real.sqrt_nonneg (3 - β), Real.sqrt_nonneg μ]
    have ht0 : t = 0 := by linarith [Real.sqrt_nonneg (3 - β), Real.sqrt_nonneg μ]
    rw [← hs2, ← ht2, hs0, ht0]; simp
  · have hclr : (s + t) * z₄ = s := by
      dsimp [z₄]; rw [model12Z₄_apply]; exact mul_div_cancel₀ s hpos.ne'
    change μ * z ^ 2 - (3 - β) * (1 - z) ^ 2 = (s + t) * (t * z + s * (1 - z)) * (z - z₄)
    rw [show 3 - β = s ^ 2 from hs2.symm, show μ = t ^ 2 from ht2.symm]
    linear_combination (t * z + s * (1 - z)) * hclr

theorem model12Z₄_sq_rel {β μ : ℝ} (hβ : β ≤ 3) (hμ : 0 ≤ μ) :
    (3 - β) * (1 - model12Z₄ β μ) ^ 2 = μ * model12Z₄ β μ ^ 2 := by
  linarith [model12Z₄_poly_factor hβ hμ (model12Z₄ β μ)]

theorem model12L₄_mem_unitSquare {β μ : ℝ} (hβ : β ≤ 3) (hμ : 0 < μ) :
    model12L₄ β μ ∈ unitSquare := by
  rw [model12L₄_apply, mem_unitSquare_iff]
  rcases hβ.eq_or_lt with rfl | hlt
  · simp [model12Z₄_apply]
  · have hm := model12Z₄_mem_Ioo hlt hμ
    exact ⟨zero_le_one, le_rfl, hm.1.le, hm.2.le⟩

theorem model12Reg_eq_zero_iff_of_mem_unitSquare {w β μ : ℝ} (hμ : 0 < μ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    model12Reg w β μ p = 0 ↔ p = model12L₀ ∨ p = model12L₁ ∨ p = model12L₂ ∨ p = model12L₃ ∨
      (β ≤ 3 ∧ p = model12L₄ β μ) ∨ (w = -1 ∧ β ≤ 3 ∧ p = model12L₅ β μ p.1) ∨
      (w = -1 ∧ p = model12L₆ p.2) ∨ (3 * w + β = 0 ∧ p = model12L₇ p.1) := by
  rw [model12Reg_eq, creationReg_eq_zero_iff_two (a := fun z ↦ (1 - z) ^ 2)
    (c := fun z ↦ β * (1 - z) ^ 2 + μ * z ^ 2) hp (by simp)
    (fun z hz ↦ pow_ne_zero 2 (sub_pos.mpr hz.2).ne') (by simpa using hμ.ne')
    (P := β ≤ 3) (zPlus := model12Z₄ β μ) (zMinus := model12Z₄ β μ)
    (fun z hz heq ↦ by
      have hβ3 : β ≤ 3 := by
        by_contra hlt; rw [not_le] at hlt
        nlinarith [sq_pos_of_pos (sub_pos.mpr hz.2), sq_pos_of_pos hz.1]
      have hfac := model12Z₄_poly_factor hβ3 hμ.le z
      have hpos1 : 0 < Real.sqrt (3 - β) + Real.sqrt μ := by
        linarith [Real.sqrt_nonneg (3 - β), Real.sqrt_pos.mpr hμ]
      have hpos2 : 0 < Real.sqrt μ * z + Real.sqrt (3 - β) * (1 - z) := by
        nlinarith [Real.sqrt_pos.mpr hμ, Real.sqrt_nonneg (3 - β), hz.1, sub_pos.mpr hz.2]
      have hsub : z - model12Z₄ β μ = 0 := by
        have hmul0 : (Real.sqrt (3 - β) + Real.sqrt μ) *
            (Real.sqrt μ * z + Real.sqrt (3 - β) * (1 - z)) * (z - model12Z₄ β μ) = 0 := by
          linear_combination -heq - hfac
        exact (mul_eq_zero.mp hmul0).resolve_left (mul_pos hpos1 hpos2).ne'
      exact ⟨hβ3, Or.inl (sub_eq_zero.mp hsub)⟩)
    (fun hβ3 ↦ ⟨by linarith [model12Z₄_sq_rel hβ3 hμ.le],
      by linarith [model12Z₄_sq_rel hβ3 hμ.le]⟩)]
  have h0 : 3 * w * (1 - (0 : ℝ)) ^ 2 + (β * (1 - 0) ^ 2 + μ * 0 ^ 2) = 3 * w + β := by ring
  simp only [model12L₀_def, model12L₁_def, model12L₂_def, model12L₃_def, model12L₄_apply,
    model12L₅_apply, model12L₆_apply, model12L₇_apply, h0, or_self]
  tauto

/-- Cosmological parameters (`q`, `Ω_f`, `Ω_dm^eff`) at the critical points of Model 12. -/
theorem model12_table9_params {w β μ x_c z_c : ℝ} (hμ : 0 < μ) :
    (model12Decel w β μ model12L₀.1 model12L₀.2 = (1 + 3 * w) / 2 ∧
      (model12Decel w β μ model12L₀.1 model12L₀.2 < 0 ↔ w < -(1 / 3)) ∧
      model12Decel w β μ model12L₁.1 model12L₁.2 = (1 - β) / 2 ∧
      (model12Decel w β μ model12L₁.1 model12L₁.2 < 0 ↔ 1 < β) ∧ 1 - model12L₂.2 = 0 ∧
      (β ≤ 3 → model12Decel w β μ (model12L₄ β μ).1 (model12L₄ β μ).2 = -1) ∧
      (β ≤ 3 → model12Decel (-1) β μ (model12L₅ β μ x_c).1 (model12L₅ β μ x_c).2 = -1) ∧
      (z_c ≠ 1 → model12Decel (-1) β μ (model12L₆ z_c).1 (model12L₆ z_c).2 = -1) ∧
      (3 * w + β = 0 →
        model12Decel w β μ (model12L₇ x_c).1 (model12L₇ x_c).2 = (1 - β) / 2 ∧
        (model12Decel w β μ (model12L₇ x_c).1 (model12L₇ x_c).2 < 0 ↔ 1 < β))) ∧
    ((1 - model12L₀.1 = 1 ∧ model12L₀.1 = 0) ∧ (1 - model12L₁.1 = 0 ∧ model12L₁.1 = 1) ∧
      (1 - model12L₂.1 = 1 ∧ model12L₂.1 = 0) ∧ (1 - model12L₃.1 = 0 ∧ model12L₃.1 = 1) ∧
      (1 - (model12L₄ β μ).1 = 0 ∧ (model12L₄ β μ).1 = 1) ∧
      (1 - (model12L₅ β μ x_c).1 = 1 - x_c ∧ (model12L₅ β μ x_c).1 = x_c) ∧
      (1 - (model12L₆ z_c).1 = 1 ∧ (model12L₆ z_c).1 = 0) ∧
      (1 - (model12L₇ x_c).1 = 1 - x_c ∧ (model12L₇ x_c).1 = x_c)) := by
  have hfrac (hβ3 : β ≤ 3) : β + μ * model12Z₄ β μ ^ 2 / (1 - model12Z₄ β μ) ^ 2 = 3 := by
    have hz4_lt : model12Z₄ β μ < 1 := by
      have hden : 0 < Real.sqrt (3 - β) + Real.sqrt μ := by
        linarith [Real.sqrt_nonneg (3 - β), Real.sqrt_pos.mpr hμ]
      rw [model12Z₄_apply, div_lt_one hden]
      linarith [Real.sqrt_pos.mpr hμ]
    have h1z4 : 1 - model12Z₄ β μ ≠ 0 := sub_ne_zero.mpr hz4_lt.ne'
    field_simp [h1z4]; linarith [model12Z₄_sq_rel hβ3 hμ.le]
  simp only [model12Decel_apply, model12L₀_def, model12L₁_def, model12L₂_def, model12L₃_def,
    model12L₄_apply, model12L₅_apply, model12L₆_apply, model12L₇_apply]
  refine ⟨⟨by ring, by constructor <;> intro <;> linarith, by norm_num,
    by norm_num; constructor <;> intro <;> linarith, sub_self 1,
    fun hβ3 ↦ by rw [hfrac hβ3]; ring, fun hβ3 ↦ by rw [hfrac hβ3]; ring,
    fun _ ↦ by ring, fun h3w ↦ ?_⟩, by norm_num⟩
  have hβw : β = -3 * w := by linarith
  rw [hβw]
  exact ⟨by ring, by constructor <;> intro <;> linarith⟩

/-- Phantom super-acceleration limit `q → -∞` along `x = 1` as `z → 1⁻` near `L₃(1, 1)`. -/
theorem model12Decel_model12L₃_tendsto_atBot {w β μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun z ↦ model12Decel w β μ 1 z) (𝓝[<] 1) atBot :=
  tendsto_atBot_1_sub (C₀ := 1 - β) (c := μ / 4) (by positivity) fun z hz ↦ by
    rw [model12Decel_apply]
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have hnum : μ / 4 * (1 - z) ≤ μ * z ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith [hz.1] : 1 - z ≤ 1 / 2) hμ.le,
        mul_le_mul_of_nonneg_left (by nlinarith [hz.1] : (1 : ℝ) / 4 ≤ z ^ 2) hμ.le]
    have hdiv : μ / 4 / (1 - z) ≤ μ * z ^ 2 / (1 - z) ^ 2 := by
      rw [div_le_div_iff₀ h1z (sq_pos_of_pos h1z)]
      nlinarith
    linarith

private lemma model12Z₄_deriv_eq {β μ : ℝ} (hβ : β ≤ 3) (hμ : 0 ≤ μ) :
    (3 - β) * (1 - model12Z₄ β μ) + μ * model12Z₄ β μ = Real.sqrt ((3 - β) * μ) := by
  set s := Real.sqrt (3 - β); set t := Real.sqrt μ; set z₄ := model12Z₄ β μ
  have hs2 : s ^ 2 = 3 - β := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = μ := Real.sq_sqrt hμ
  rw [Real.sqrt_mul (by linarith) μ]
  rcases (add_nonneg (Real.sqrt_nonneg (3 - β)) (Real.sqrt_nonneg μ)).eq_or_lt with h0 | hpos
  · have hs0 : s = 0 := by linarith [Real.sqrt_nonneg (3 - β), Real.sqrt_nonneg μ]
    have ht0 : t = 0 := by linarith [Real.sqrt_nonneg (3 - β), Real.sqrt_nonneg μ]
    rw [← hs2, ← ht2, hs0, ht0]; simp
  · have hclr : (s + t) * z₄ = s := by
      dsimp [z₄]; rw [model12Z₄_apply]; exact mul_div_cancel₀ s hpos.ne'
    change (3 - β) * (1 - z₄) + μ * z₄ = s * t
    rw [show 3 - β = s ^ 2 from hs2.symm, show μ = t ^ 2 from ht2.symm]
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (t ^ 2 - s ^ 2) * hclr

/-- Jacobian matrices and characteristic roots at all eight critical points/lines of Model 12. -/
theorem model12_table9_jacobians (w β μ x_c z_c : ℝ) :
    (let M := !![3 * w + β, 0; 0, (3 / 2) * (1 + w)];
      HasFDerivAt (model12Reg w β μ) (prodMatrixCLM M) model12L₀ ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔
          r = ((3 * w + β : ℝ) : ℂ) ∨ r = (((3 / 2) * (1 + w) : ℝ) : ℂ)) ∧
    (let M := !![-(3 * w + β), 0; 0, (3 - β) / 2];
      HasFDerivAt (model12Reg w β μ) (prodMatrixCLM M) model12L₁ ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔
          r = ((-(3 * w + β) : ℝ) : ℂ) ∨ r = (((3 - β) / 2 : ℝ) : ℂ)) ∧
    (let M := !![μ, 0; 0, 0];
      HasFDerivAt (model12Reg w β μ) (prodMatrixCLM M) model12L₂ ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔ r = (μ : ℂ) ∨ r = 0) ∧
    (let M := !![-μ, 0; 0, μ / 2];
      HasFDerivAt (model12Reg w β μ) (prodMatrixCLM M) model12L₃ ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔ r = ((-μ : ℝ) : ℂ) ∨ r = ((μ / 2 : ℝ) : ℂ)) ∧
    (β ≤ 3 → 0 ≤ μ → let z₄ := model12Z₄ β μ; let m₁₁ := -3 * (1 + w) * (1 - z₄) ^ 2
      let m₂₂ := -z₄ * (1 - z₄) * Real.sqrt ((3 - β) * μ)
      let M := !![m₁₁, 0; -(3 / 2) * (1 + w) * z₄ * (1 - z₄) ^ 3, m₂₂];
      HasFDerivAt (model12Reg w β μ) (prodMatrixCLM M) (model12L₄ β μ) ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔ r = (m₁₁ : ℂ) ∨ r = (m₂₂ : ℂ)) ∧
    (β ≤ 3 → 0 ≤ μ → let z₄ := model12Z₄ β μ; let s := Real.sqrt ((3 - β) * μ)
      let m₂₂ := -x_c * z₄ * (1 - z₄) * s
      let M := !![0, 2 * x_c * (1 - x_c) * s; 0, m₂₂];
      HasFDerivAt (model12Reg (-1) β μ) (prodMatrixCLM M) (model12L₅ β μ x_c) ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔ r = 0 ∨ r = (m₂₂ : ℂ)) ∧
    (let m₁₁ := μ * z_c ^ 2 - (3 - β) * (1 - z_c) ^ 2
      let M := !![m₁₁, 0; -(1 / 2) * z_c * (1 - z_c) * m₁₁, 0];
      HasFDerivAt (model12Reg (-1) β μ) (prodMatrixCLM M) (model12L₆ z_c) ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔ r = (m₁₁ : ℂ) ∨ r = 0) ∧
    (3 * w + β = 0 → let M := !![0, 0; 0, (3 - β) / 2];
      HasFDerivAt (model12Reg w β μ) (prodMatrixCLM M) (model12L₇ x_c) ∧ ∀ r : ℂ,
        (M.map Complex.ofReal).charpoly.eval r = 0 ↔ r = 0 ∨ r = (((3 - β) / 2 : ℝ) : ℂ)) := by
  have hd (w' x z : ℝ) := (model12Reg_eq w' β μ).symm ▸ hasFDerivAt_creationReg
    (a := fun z ↦ (1 - z) ^ 2) (c := fun z ↦ β * (1 - z) ^ 2 + μ * z ^ 2) (w := w') (x := x)
    ((((hasDerivAt_id' z).const_sub 1).pow 2).congr_deriv (show _ = -2 * (1 - z) by simp))
    (((((hasDerivAt_id' z).const_sub 1).pow 2).const_mul β).add
      (((hasDerivAt_id' z).pow 2).const_mul μ) |>.congr_deriv
      (show _ = -2 * β * (1 - z) + 2 * μ * z by simp; ring))
  refine ⟨jac_tri_a12 (Or.inl rfl) model12L₀_def (hd w 0 0),
    jac_tri_a12 (Or.inl rfl) model12L₁_def (hd w 1 0),
    jac_tri_a12 (Or.inr rfl) model12L₂_def (hd w 0 1),
    jac_tri_a12 (Or.inl rfl) model12L₃_def (hd w 1 1),
    (fun hβ hμ ↦ have hsq := model12Z₄_sq_rel hβ hμ; have hder := model12Z₄_deriv_eq hβ hμ
      let z₄ := model12Z₄ β μ
      jac_tri_a12 (Or.inr rfl) (model12L₄_apply β μ) (hd w 1 z₄)
        (by linear_combination hsq) (by ring)
        (by linear_combination (1 / 2) * z₄ * (1 - z₄) * hsq)
        (by linear_combination ((1 - 2 * z₄) / 2) * hsq - z₄ * (1 - z₄) * hder)),
    (fun hβ hμ ↦ have hsq := model12Z₄_sq_rel hβ hμ; have hder := model12Z₄_deriv_eq hβ hμ
      let z₄ := model12Z₄ β μ
      jac_tri_a12 (Or.inl rfl) (model12L₅_apply β μ x_c) (hd (-1) x_c z₄)
        (by linear_combination -(1 - 2 * x_c) * hsq)
        (by linear_combination 2 * x_c * (1 - x_c) * hder)
        (by linear_combination (1 / 2) * z₄ * (1 - z₄) * hsq)
        (by linear_combination ((1 - 2 * z₄) * x_c / 2) * hsq - x_c * z₄ * (1 - z₄) * hder)),
    jac_tri_a12 (Or.inr rfl) (model12L₆_apply z_c) (hd (-1) 0 z_c),
    (fun h3w ↦ have hβ : β = -3 * w := by linarith
      jac_tri_a12 (Or.inl rfl) (model12L₇_apply x_c) (hd w x_c 0)
        (by rw [hβ]; ring) (by rw [hβ]; ring) (by rw [hβ]; ring) (by rw [hβ]; ring))⟩

private lemma model12_L₇_isLyapunovStable {w β μ : ℝ} (h3w : 3 * w + β = 0) (hβ : 3 < β)
    (x_c : ℝ) : IsLyapunovStable (model12Reg w β μ) (model12L₇ x_c) := by
  have hβw : β = -3 * w := by linarith
  rw [model12L₇_apply]
  exact center_z_stable_a12 (q₁ := fun p ↦ μ * p.1 * (1 - p.1) * p.2)
    (gz := fun p ↦ (1 / 2) * (1 - p.2) * ((β - 3) * (1 - p.2) ^ 2 + μ * p.1 * p.2 ^ 2))
    (by ext <;> simp [model12Reg_apply, hβw]) (by dsimp; linarith)
    (fun p ↦ by simp only [model12Reg_apply, hβw]; ring)
    (fun p ↦ by simp only [model12Reg_apply, hβw]; ring)

/-- Boundary Lyapunov stability of `L₀(0, 0)` in `unitSquare` on the critical line
`3 * w + β = 0` with `w < -1` (where `L₀ = L₇(0)`). -/
theorem model12_L₀_isLyapunovStableIn_of_eq {w β μ : ℝ} (h3w : 3 * w + β = 0) (hw : w < -1) :
    IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₀ :=
  (isLyapunovStableIn_univ_iff.mpr (model12L₀_def ▸ model12L₇_apply 0 ▸
    model12_L₇_isLyapunovStable h3w (by linarith) 0)).mono_set (subset_univ _)
    (by simp [model12L₀_def])

private lemma model12_beta3_x_mono {w μ T : ℝ} {x₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (hw : 0 ≤ 3 * w + 3)
    (hμ : 0 ≤ μ) (hγ : IsLocalForwardODESol (model12Reg w 3 μ) univ x₀ T γ)
    (hx₀ : x₀ ∈ unitSquare) :
    (∀ s ∈ Icc 0 T, γ s ∈ unitSquare) ∧ ∀ t ∈ Icc 0 T, 1 - (γ t).1 ≤ 1 - (γ 0).1 :=
  have hsq := (model12Reg_eq w 3 μ ▸ creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.2 hγ hx₀
  ⟨hsq, noninc_Icc_a12 (continuousOn_const.sub (continuous_fst.comp_continuousOn hγ.continuousOn))
    (fun u hu ↦ (d_fst_a12 (hγ.hasDerivWithinAt_Ici hu)).const_sub 1) fun u hu ↦ by
      obtain ⟨hx0, hx1, _, _⟩ := mem_unitSquare_iff.mp (hsq u (Ico_subset_Icc_self hu))
      rw [show -(model12Reg w 3 μ (γ u)).1 = -((γ u).1 * (1 - (γ u).1) *
        ((3 * w + 3) * (1 - (γ u).2) ^ 2 + μ * (γ u).2 ^ 2)) by
        simp only [model12Reg_apply]]
      exact neg_nonpos.mpr (by positivity)⟩

/-- Boundary Lyapunov stability of `L₁(1, 0)` in `unitSquare` when `β = 3` and `w > -1`. -/
theorem model12_L₁_isLyapunovStableIn_of_beta_eq_three {w μ : ℝ} (hw : -1 < w) (hμ : 0 < μ) :
    IsLyapunovStableIn (model12Reg w 3 μ) unitSquare model12L₁ := by
  rw [isLyapunovStableIn_iff]
  refine ⟨by ext <;> simp [model12L₁_def, model12Reg_apply], by simp [model12L₁_def], fun ε hε ↦
    ⟨min (ε / 2) (1 / 2), lt_min (by positivity) (by norm_num), fun T hT γ hγ h0S h0 t ht ↦ ?_⟩⟩
  obtain ⟨hsq, h1x⟩ := model12_beta3_x_mono (by linarith) hμ.le hγ h0S
  simp only [model12L₁_def, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt, lt_min_iff,
    Prod.fst_sub, Prod.snd_sub] at h0
  have hV := noninc_Icc_a12 ((continuous_snd.comp_continuousOn hγ.continuousOn).add
    (continuousOn_const.sub (continuous_fst.comp_continuousOn hγ.continuousOn))) (fun u hu ↦
    (d_snd_a12 (hγ.hasDerivWithinAt_Ici hu)).add ((d_fst_a12
    (hγ.hasDerivWithinAt_Ici hu)).const_sub 1)) (fun u hu ↦ by
    obtain ⟨_, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hsq u (Ico_subset_Icc_self hu))
    have : 1 / 2 ≤ (γ u).1 := by linarith [h1x u (Ico_subset_Icc_self hu), h0.1.1.2]
    have : 0 ≤ 3 * (γ u).1 - (3 / 2) * (γ u).2 * (1 - (γ u).2) := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - (γ u).2 ≤ 1) hz0]
    have : 0 ≤ 1 + w := by linarith
    rw [show (model12Reg w 3 μ (γ u)).2 + -(model12Reg w 3 μ (γ u)).1 = -((1 / 2) * μ * (γ u).1 *
      (γ u).2 ^ 3 * (1 - (γ u).2) + μ * (γ u).1 * (1 - (γ u).1) * (γ u).2 ^ 2 +
      (1 - (γ u).1) * (1 + w) * (1 - (γ u).2) ^ 2 *
        (3 * (γ u).1 - (3 / 2) * (γ u).2 * (1 - (γ u).2))) by
      simp only [model12Reg_apply]; ring]
    exact neg_nonpos.mpr (by positivity [sub_nonneg.mpr hx1, sub_nonneg.mpr hz1])) t ht
  obtain ⟨_, hx1t, hzt0, _⟩ := mem_unitSquare_iff.mp (hsq t ht)
  change (γ t).2 + (1 - (γ t).1) ≤ (γ 0).2 + (1 - (γ 0).1) at hV
  simpa [model12L₁_def, Prod.norm_def, Real.norm_eq_abs, abs_of_nonpos (by linarith :
    (γ t).1 - 1 ≤ 0), abs_of_nonneg hzt0] using max_lt (by linarith [h1x t ht, h0.1.1.1])
    (by linarith [h1x t ht, h0.1.1.1, h0.2.2.1])

private lemma model12_L₆_beta3_zero_unstable {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsLyapunovStableIn (model12Reg (-1) 3 μ) unitSquare (model12L₆ 0) := by
  rw [model12L₆_apply]; intro hstab
  obtain ⟨δ, hδ, hδs⟩ := hstab.2.2 (1 / 2) (by norm_num)
  let d := min (δ / 2) (1 / 4); have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  have hd4 : d ≤ 1 / 4 := min_le_right _ _
  have hp₀ : (d, d) ∈ interiorUnitSquare :=
    mem_interiorUnitSquare_iff.mpr ⟨hd, by linarith, hd, by linarith⟩
  obtain ⟨γ, hγ, _, _⟩ := existsUnique_globalForward_model12Reg (-1) 3 μ
    (interiorUnitSquare_subset_unitSquare hp₀)
  have hγ' : IsGlobalForwardODESol (model12Reg (-1) 3 μ) univ (γ 0) γ := hγ.apply_zero.symm ▸ hγ
  have hγ0s : γ 0 ∈ unitSquare := hγ.apply_zero.symm ▸ interiorUnitSquare_subset_unitSquare hp₀
  have hγi : ∀ t ≥ 0, γ t ∈ interiorUnitSquare :=
    (model12Reg_wellPosed (-1) 3 μ).2.2.2 γ hγ' (hγ.apply_zero.symm ▸ hp₀)
  have hlt_half (t) (ht : 0 ≤ t) : (γ t).1 < 1 / 2 ∧ (γ t).2 < 1 / 2 := by
    have hb := hδs t ht γ (hγ'.restrict_Icc ht) hγ0s (by
      rw [hγ.apply_zero]
      have hd_lt : d < δ := (min_le_left (δ / 2) (1 / 4)).trans_lt (half_lt_self hδ)
      simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hd] using hd_lt) t ⟨ht, le_rfl⟩
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at hb
    rw [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_zero] at hb
    exact ⟨(abs_lt.mp hb.1).2, (abs_lt.mp hb.2).2⟩
  have hx_ge (t) (ht : 0 ≤ t) : d ≤ (γ t).1 := by
    have hnx := noninc_Icc_a12 (V := fun u ↦ -(γ u).1)
      ((continuous_fst.comp_continuousOn hγ.continuousOn).neg.mono Icc_subset_Ici_self)
      (fun s hs ↦ (d_fst_a12 (hγ.hasDerivWithinAt_Ici hs.1)).neg)
      (fun s hs ↦ by
        obtain ⟨hx0, hx1, hz0, _⟩ := mem_interiorUnitSquare_iff.mp (hγi s hs.1)
        rw [show -(model12Reg (-1) 3 μ (γ s)).1 = -(μ * (γ s).1 * (1 - (γ s).1) * (γ s).2 ^ 2) by
          simp only [model12Reg_apply]; ring]
        exact neg_nonpos.mpr (by positivity [sub_pos.mpr hx1])) t ⟨ht, le_rfl⟩
    rw [hγ.apply_zero] at hnx; linarith
  have hW_le (t) (ht : 0 ≤ t) :
      (1 - (γ t).1) * (1 - (γ t).2) ^ 2 / (γ t).2 ^ 2 ≤ 1 / d ^ 2 := by
    have hW := noninc_Icc_a12 (V := fun u ↦ (1 - (γ u).1) * (1 - (γ u).2) ^ 2 / (γ u).2 ^ 2)
      (V' := fun _ ↦ 0)
      ((((continuousOn_const.sub (continuous_fst.comp_continuousOn hγ.continuousOn)).mul
        ((continuousOn_const.sub (continuous_snd.comp_continuousOn hγ.continuousOn)).pow 2)).div
        ((continuous_snd.comp_continuousOn hγ.continuousOn).pow 2) fun s hs ↦
        pow_ne_zero 2 (mem_interiorUnitSquare_iff.mp (hγi s hs)).2.2.1.ne').mono
        Icc_subset_Ici_self)
      (fun s hs ↦ by
        obtain ⟨_, _, hz0, _⟩ := mem_interiorUnitSquare_iff.mp (hγi s hs.1)
        exact ((((d_fst_a12 (hγ.hasDerivWithinAt_Ici hs.1)).const_sub 1).fun_mul
          (((d_snd_a12 (hγ.hasDerivWithinAt_Ici hs.1)).const_sub 1).fun_pow 2)).fun_div
          ((d_snd_a12 (hγ.hasDerivWithinAt_Ici hs.1)).fun_pow 2)
          (pow_ne_zero 2 hz0.ne')).congr_deriv (by
            simp only [model12Reg_apply]; field_simp [hz0.ne']; ring))
      (fun _ _ ↦ le_rfl) t ⟨ht, le_rfl⟩
    rw [hγ.apply_zero] at hW
    have h0_le : (1 - d) * (1 - d) ^ 2 / d ^ 2 ≤ 1 / d ^ 2 := by
      gcongr; nlinarith
    exact hW.trans h0_le
  have hz_sq_ge (t) (ht : 0 ≤ t) : d ^ 2 / 8 ≤ (γ t).2 ^ 2 := by
    obtain ⟨hx_lt, hz_lt⟩ := hlt_half t ht
    obtain ⟨_, _, hz0, _⟩ := mem_interiorUnitSquare_iff.mp (hγi t ht)
    have hnum : (1 : ℝ) / 8 ≤ (1 - (γ t).1) * (1 - (γ t).2) ^ 2 := by
      have h1 : (1 : ℝ) / 2 ≤ 1 - (γ t).1 := by linarith
      have h2 : (1 : ℝ) / 4 ≤ (1 - (γ t).2) ^ 2 := by nlinarith
      nlinarith
    have hdiv1 : 1 / (8 * (γ t).2 ^ 2) ≤ (1 - (γ t).1) * (1 - (γ t).2) ^ 2 / (γ t).2 ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hz0)]; nlinarith
    have hdiv2 : 1 / (8 * (γ t).2 ^ 2) ≤ 1 / d ^ 2 := hdiv1.trans (hW_le t ht)
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hd)] at hdiv2
    linarith
  let κ := μ * d ^ 3 / 16; have hκ : 0 < κ := by positivity
  let T := 1 / κ; have hT : 0 < T := by positivity
  have hlin := noninc_Icc_a12 (V := fun u ↦ -(γ u).1 + κ * u)
    (V' := fun s ↦ -(model12Reg (-1) 3 μ (γ s)).1 + κ)
    (((continuous_fst.comp_continuousOn hγ.continuousOn).neg).add
      (continuousOn_const.mul continuousOn_id) |>.mono Icc_subset_Ici_self)
    (fun s hs ↦ (d_fst_a12 (hγ.hasDerivWithinAt_Ici hs.1)).neg.add
      (((hasDerivWithinAt_id s (Ici s)).const_mul κ).congr_deriv (by ring)))
    (fun s hs ↦ by
      have h1 : d ≤ (γ s).1 := hx_ge s hs.1
      have h2 : (1 : ℝ) / 2 ≤ 1 - (γ s).1 := by linarith [(hlt_half s hs.1).1]
      have h3 : d ^ 2 / 8 ≤ (γ s).2 ^ 2 := hz_sq_ge s hs.1
      have hmul : μ * (d * (1 / 2) * (d ^ 2 / 8)) ≤
          μ * ((γ s).1 * (1 - (γ s).1) * (γ s).2 ^ 2) := by
        have h12 : d * (1 / 2) ≤ (γ s).1 * (1 - (γ s).1) :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
        have h12_nonneg : 0 ≤ (γ s).1 * (1 - (γ s).1) := le_trans (by positivity) h12
        exact mul_le_mul_of_nonneg_left (mul_le_mul h12 h3 (by positivity) h12_nonneg) hμ.le
      rw [show (model12Reg (-1) 3 μ (γ s)).1 = μ * ((γ s).1 * (1 - (γ s).1) * (γ s).2 ^ 2) by
        simp only [model12Reg_apply]; ring]
      dsimp [κ]; linarith) T ⟨hT.le, le_rfl⟩
  have hκT : κ * T = 1 := by dsimp [T]; field_simp [hκ.ne']
  rw [hγ.apply_zero] at hlin
  linarith [(hlt_half T hT.le).1]

/-- Complete stability and instability classification for all critical points `L₀`–`L₇` of
Model 12 (Table 9). -/
theorem model12_table9_stability (w β μ x_c z_c : ℝ) :
    (3 * w + β < 0 → w < -1 → IsLocallyAsymptoticallyStable (model12Reg w β μ) model12L₀) ∧
    (3 * w + β ≤ 0 → w < -1 → IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₀) ∧
    (0 < 3 * w + β ∨ -1 < w → ¬ IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₀) ∧
    (0 < 3 * w + β → 3 < β → IsLocallyAsymptoticallyStable (model12Reg w β μ) model12L₁) ∧
    (0 < μ → 0 < 3 * w + β → 3 ≤ β →
      IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₁) ∧
    (3 * w + β < 0 ∨ β < 3 → ¬ IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₁) ∧
    (0 < μ → ¬ IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₂) ∧
    (0 < μ → ¬ IsLyapunovStableIn (model12Reg w β μ) unitSquare model12L₃ ∧
      ¬ IsLyapunovStable (model12Reg w β μ) model12L₃) ∧
    (β < 3 → 0 < μ → -1 < w →
      IsLocallyAsymptoticallyStable (model12Reg w β μ) (model12L₄ β μ)) ∧
    (β < 3 → 0 < μ → w < -1 →
      ¬ IsLyapunovStableIn (model12Reg w β μ) unitSquare (model12L₄ β μ) ∧
      ¬ IsLyapunovStable (model12Reg w β μ) (model12L₄ β μ)) ∧
    (β < 3 → 0 < μ → 0 < x_c →
      IsLyapunovStable (model12Reg (-1) β μ) (model12L₅ β μ x_c)) ∧
    (β < 3 → 0 < μ → 0 ≤ z_c → z_c < model12Z₄ β μ →
      IsLyapunovStable (model12Reg (-1) β μ) (model12L₆ z_c)) ∧
    (β < 3 → 0 < μ → model12Z₄ β μ < z_c → z_c ≤ 1 →
      ¬ IsLyapunovStableIn (model12Reg (-1) β μ) unitSquare (model12L₆ z_c)) ∧
    (3 ≤ β → 0 < μ → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model12Reg (-1) β μ) unitSquare (model12L₆ z_c)) ∧
    (3 * w + β = 0 → 3 < β → IsLyapunovStable (model12Reg w β μ) (model12L₇ x_c)) ∧
    (3 * w + β = 0 → β < 3 → x_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model12Reg w β μ) unitSquare (model12L₇ x_c)) := by
  have hj := model12_table9_jacobians w β μ x_c z_c
  have hca : ContDiff ℝ 1 (fun z : ℝ ↦ (1 - z) ^ 2) := by fun_prop
  have hcc : ContDiff ℝ 1 (fun z : ℝ ↦ β * (1 - z) ^ 2 + μ * z ^ 2) := by fun_prop
  have hL₀_las : 3 * w + β < 0 → w < -1 →
      IsLocallyAsymptoticallyStable (model12Reg w β μ) model12L₀ := fun h1 _ ↦
    isLocallyAsymptoticallyStable_of_diag_neg (by simp [model12L₀_def]) hj.1.1 (Or.inl rfl)
      h1 (by dsimp; linarith)
  have hL₁_las : 0 < 3 * w + β → 3 < β →
      IsLocallyAsymptoticallyStable (model12Reg w β μ) model12L₁ := fun h1 _ ↦
    isLocallyAsymptoticallyStable_of_diag_neg (by simp [model12L₁_def]) hj.2.1.1 (Or.inl rfl)
      (by dsimp; linarith) (by dsimp; linarith)
  refine ⟨hL₀_las,
    (fun hle hw ↦ hle.lt_or_eq.elim
      (fun hlt ↦ (isLyapunovStableIn_univ_iff.mpr (hL₀_las hlt hw).isLyapunovStable).mono_set
        (subset_univ _) (by simp [model12L₀_def]))
      (fun heq ↦ model12_L₀_isLyapunovStableIn_of_eq heq hw)),
    (fun h ↦ (model12Reg_eq w β μ).symm ▸ model12L₀_def.symm ▸ h.elim
      (fun _ ↦ (cr_chetaev_x hca hcc false ⟨le_rfl, zero_le_one⟩ (by simp; linarith)).1)
      (fun _ ↦ cr_chetaev_z hca hcc false ⟨le_rfl, zero_le_one⟩ (by simp; linarith))),
    hL₁_las,
    (fun hμ hw hβ ↦ hβ.lt_or_eq.elim
      (fun hlt ↦ (isLyapunovStableIn_univ_iff.mpr (hL₁_las hw hlt).isLyapunovStable).mono_set
        (subset_univ _) (by simp [model12L₁_def]))
      (fun heq ↦ heq ▸ model12_L₁_isLyapunovStableIn_of_beta_eq_three (by linarith) hμ)),
    (fun h ↦ (model12Reg_eq w β μ).symm ▸ model12L₁_def.symm ▸ h.elim
      (fun _ ↦ (cr_chetaev_x hca hcc true ⟨le_rfl, zero_le_one⟩ (by simp; linarith)).1)
      (fun _ ↦ cr_chetaev_z hca hcc false ⟨zero_le_one, le_rfl⟩ (by simp; linarith))),
    (fun _ ↦ (model12Reg_eq w β μ).symm ▸ model12L₂_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).1),
    (fun _ ↦ (model12Reg_eq w β μ).symm ▸ model12L₃_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).2),
    (fun hβ hμ hw ↦ by
      have hm := model12Z₄_mem_Ioo hβ hμ
      have hsq1 : 0 < (1 - model12Z₄ β μ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hm.2)
      have hrt : 0 < Real.sqrt ((3 - β) * μ) := Real.sqrt_pos.mpr (mul_pos (by linarith) hμ)
      have hder := (hj.2.2.2.2.1 hβ.le hμ.le).1
      rw [model12Reg_eq, model12L₄_apply] at hder ⊢
      exact cr_las_1z (by linarith [model12Z₄_sq_rel hβ.le hμ.le]) hder
        (by nlinarith) (by nlinarith [mul_pos hm.1 (sub_pos.mpr hm.2)])),
    (fun hβ hμ hw ↦ (model12Reg_eq w β μ).symm ▸ (model12L₄_apply β μ).symm ▸ cr_instab_1z hca hcc
      (model12Z₄_mem_Ioo hβ hμ) (sq_pos_of_pos (sub_pos.mpr (model12Z₄_mem_Ioo hβ hμ).2))
      (by linarith [model12Z₄_sq_rel hβ.le hμ.le]) hw),
    (fun hβ hμ hx ↦ have hm := model12Z₄_mem_Ioo hβ hμ; (model12Reg_eq (-1) β μ).symm ▸
      (model12L₅_apply β μ x_c).symm ▸ cr_center_xz
        (L := fun z ↦ (Real.sqrt (3 - β) + Real.sqrt μ) *
          (Real.sqrt μ * z + Real.sqrt (3 - β) * (1 - z)))
        hm hx (by positivity [Real.sqrt_pos.mpr (by linarith : 0 < 3 - β), Real.sqrt_pos.mpr hμ,
          hm.1, sub_pos.mpr hm.2])
        (fun z ↦ by linear_combination model12Z₄_poly_factor hβ.le hμ.le z)),
    (fun hβ hμ hz0 hz ↦ have hm := model12Z₄_mem_Ioo hβ hμ; (model12Reg_eq (-1) β μ).symm ▸
      (model12L₆_apply z_c).symm ▸ cr_center_0z hca.continuous hcc.continuous (by
        have hcof : 0 < (Real.sqrt (3 - β) + Real.sqrt μ) *
            (Real.sqrt μ * z_c + Real.sqrt (3 - β) * (1 - z_c)) :=
          by positivity [Real.sqrt_pos.mpr (by linarith : 0 < 3 - β), Real.sqrt_pos.mpr hμ,
            hz0, sub_pos.mpr (hz.trans hm.2)]
        linarith [mul_neg_of_pos_of_neg hcof (sub_neg.mpr hz),
          model12Z₄_poly_factor hβ.le hμ.le z_c])),
    (fun hβ hμ hz hz1 ↦ have hm := model12Z₄_mem_Ioo hβ hμ; (model12Reg_eq (-1) β μ).symm ▸
      (model12L₆_apply z_c).symm ▸ (cr_chetaev_x hca hcc false ⟨(hm.1.trans hz).le, hz1⟩ (by
        have hcof : 0 < (Real.sqrt (3 - β) + Real.sqrt μ) *
            (Real.sqrt μ * z_c + Real.sqrt (3 - β) * (1 - z_c)) :=
          by positivity [Real.sqrt_pos.mpr (by linarith : 0 < 3 - β), Real.sqrt_pos.mpr hμ,
            hm.1.trans hz, sub_nonneg.mpr hz1]
        simp; linarith [mul_pos hcof (sub_pos.mpr hz), model12Z₄_poly_factor hβ.le hμ.le z_c])).1),
    (fun hβ hμ hz ↦ by
      rcases hβ.eq_or_lt with rfl | hgt
      · rcases hz.1.eq_or_lt with rfl | hz0
        · exact model12_L₆_beta3_zero_unstable hμ
        · exact (model12Reg_eq (-1) 3 μ).symm ▸ (model12L₆_apply z_c).symm ▸
            (cr_chetaev_x hca hcc false hz (by
              simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_mul,
                neg_add_cancel_left, one_mul]
              positivity)).1
      · exact (model12Reg_eq (-1) β μ).symm ▸ (model12L₆_apply z_c).symm ▸
          (cr_chetaev_x hca hcc false hz (by
            have h1 : 0 ≤ (β - 3) * (1 - z_c) ^ 2 :=
              mul_nonneg (sub_nonneg.mpr hgt.le) (sq_nonneg _)
            rcases hz.1.eq_or_lt with rfl | hz0
            · simp; linarith
            · have h2 : 0 < μ * z_c ^ 2 := mul_pos hμ (sq_pos_of_pos hz0)
              simp; linarith)).1),
    (fun h3w hβ ↦ model12_L₇_isLyapunovStable h3w hβ x_c),
    (fun h3w hβ hx ↦ (model12Reg_eq w β μ).symm ▸ (model12L₇_apply x_c).symm ▸
      cr_chetaev_z hca hcc false hx (by rw [show β = -3 * w by linarith]; simp; linarith))⟩

/-- Model 12 removable-singularity erratum at `L₄` and `L₅`: at `β = 1, μ = 2` (`β + μ = 3`),
`model12Z₄ 1 2 = 1 / 2`, `L₄(1, 1/2)` is LAS for `w > -1`, and `L₅(x_c, 1/2)` (`x_c > 0`) is
Lyapunov stable for `w = -1`, refuting Table 9's `β + μ ≠ 3` exclusion. -/
theorem model12_L4_L5_removable_singularity_erratum :
    model12Z₄ 1 2 = 1 / 2 ∧ model12L₄ 1 2 = (1, 1 / 2) ∧
    (∀ w : ℝ, -1 < w → IsLocallyAsymptoticallyStable (model12Reg w 1 2) (model12L₄ 1 2)) ∧
    (∀ x_c : ℝ, 0 < x_c → IsLyapunovStable (model12Reg (-1) 1 2) (model12L₅ 1 2 x_c)) := by
  have hz : model12Z₄ 1 2 = 1 / 2 := by
    rw [model12Z₄_apply]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc Real.sqrt (3 - 1) / (Real.sqrt (3 - 1) + Real.sqrt 2)
        = Real.sqrt 2 / (2 * Real.sqrt 2) := by norm_num; ring
      _ = 1 / 2 := by field_simp [hs]
  refine ⟨hz, by rw [model12L₄_apply, hz],
    fun w hw ↦ (model12_table9_stability w 1 2 0 0).2.2.2.2.2.2.2.2.1 (by norm_num)
      (by norm_num) hw,
    fun x_c hx ↦ (model12_table9_stability (-1) 1 2 x_c 0).2.2.2.2.2.2.2.2.2.2.1
      (by norm_num) (by norm_num) hx⟩

/-- Model 12 boundary instability erratum at `L₆`: for all `β ≥ 3, μ > 0`, `L₆(0, z_c)` is
unstable in `unitSquare` for every `z_c ∈ [0, 1]`, with concrete witnesses at `β = 4, μ = 1,
z_c = 1/4` (negative radicand `(3 - β) * μ < 0`) and `β = 3, μ = 1, z_c = 1/2` (nonzero
denominator `3 - β - μ ≠ 0`). -/
theorem model12_L6_ge_three_erratum :
    (∀ {β μ z_c : ℝ}, 3 ≤ β → 0 < μ → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model12Reg (-1) β μ) unitSquare (model12L₆ z_c)) ∧
    ((((3 : ℝ) - 4) * 1 < 0 ∧
        ¬ IsLyapunovStableIn (model12Reg (-1) 4 1) unitSquare (model12L₆ (1 / 4))) ∧
      ((3 : ℝ) - 3 - 1 ≠ 0 ∧
        ¬ IsLyapunovStableIn (model12Reg (-1) 3 1) unitSquare (model12L₆ (1 / 2)))) := by
  refine ⟨fun hβ hμ hz ↦ (model12_table9_stability (-1) _ _ 0 _).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hβ hμ hz,
    ⟨⟨by norm_num,
        (model12_table9_stability (-1) 4 1 0 (1 / 4)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (by norm_num) one_pos ⟨by norm_num, by norm_num⟩⟩,
      ⟨by norm_num,
        (model12_table9_stability (-1) 3 1 0 (1 / 2)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          le_rfl one_pos ⟨by norm_num, by norm_num⟩⟩⟩⟩

end Papers.arxiv_2502_03256
