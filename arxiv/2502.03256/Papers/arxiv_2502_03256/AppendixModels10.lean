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
# Appendix A (Part 1): Linear Combination Model 10 (`Γ = Γ₀ + Γ₂ H²`)

Formalization of Appendix A (`\label{sec-appendix}`, Eqs. (`\ref{DS-10}`), (`\ref{RG-DS-10}`))
and Table 8 (`\label{tab:gen-2}`, `I₀`–`I₆`) of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`, `Main_Rev.tex`
lines 1040–1077, 1145–1160).

## Main declarations

* Model 10 (`Γ = Γ₀ + Γ₂ H²`): `model10RHS_def`, `model10Reg_def`, `model10Decel_def`,
  `model10RHS_eq_inv_mul_model10Reg`, `model10_autonomous_reduction`, `model10Reg_wellPosed`,
  `existsUnique_globalForward_model10Reg`, `model10Z₄Plus_def`, `model10Z₄Minus_def`,
  `model10I₀_def`, `model10I₁_def`, `model10I₂_def`, `model10I₃_def`, `model10I₄Plus_def`,
  `model10I₄Minus_def`, `model10I₅Plus_def`, `model10I₅Minus_def`, `model10I₆_def`,
  `model10Z₄_poly_factor`, `model10Z₄_poly_eq_zero`, `model10Z₄_mem_Ioo`, `model10Z₄_le`,
  `model10Z₄_lt`, `model10I₄_mem_unitSquare`, `model10Reg_eq_zero_iff_of_mem_unitSquare`,
  `model10_table8_params`, `model10Decel_model10I₁_tendsto_atBot`,
  `model10Decel_model10I₃_tendsto_atBot`, `model10_table8_jacobians`,
  `model10_table8_stability`, `model10_I6_upper_bound_erratum`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Appendix A, Eqs. (`\ref{DS-10}`), (`\ref{RG-DS-10}`).
  - Table 8 (`\label{tab:gen-2}`, `I₀`–`I₆`).

## Formalization Notes

- Table 8 (`I₆`, `Main_Rev.tex:1152-1153`): line 1153 writes `z_c > z_-` (with `-` instead of
  `+`) for the upper instability region of `I₆(0, z_c)`, and line 1152 omits `4 α γ ≤ 9`
  (when `4 α γ > 9`, `I₆` is unstable for all `z_c ∈ [0, 1]`). Proved in
  `model10_I6_upper_bound_erratum`.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric ODE Set Topology

/-! ### 0. Shared Creation-Model Infrastructure -/

private lemma noninc_Icc_a10 {V V' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn V (Icc 0 T))
    (hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s) (hle : ∀ s ∈ Ico 0 T, V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t ≤ V 0 := fun _ ht ↦ by
  simpa using le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hc hd (lam := 0)
    (by simpa using hle) ht

private lemma noninc_Icc_of_le_barrier_a10 {y y' : ℝ → ℝ} {T B : ℝ}
    (hy : ContinuousOn y (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : y 0 < B) (hdec : ∀ s ∈ Ico 0 T, y s ≤ B → y' s ≤ 0) :
    ∀ t ∈ Icc 0 T, y t ≤ y 0 := by
  have hleB : ∀ t ∈ Icc 0 T, y t ≤ B := by
    intro t ht; by_contra hgt; rw [not_le] at hgt
    let S : Set ℝ := {s ∈ Icc 0 T | B ≤ y s}
    have hS_closed : IsClosed S :=
      hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar : ℝ := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ht, hgt.le⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne hmem.1.1 fun h ↦ by rw [← h] at hmem; linarith [hmem.2]
    have hsub := noninc_Icc_a10 (hy.mono (Icc_subset_Icc_right hmem.1.2))
      (fun s hs ↦ hyd s ⟨hs.1, hs.2.trans_le hmem.1.2⟩)
      (fun s hs ↦ hdec s ⟨hs.1, hs.2.trans_le hmem.1.2⟩ (by
        by_contra hnot; rw [not_le] at hnot
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hnot.le⟩)))
      tstar ⟨htstar_pos.le, le_rfl⟩
    linarith [hmem.2]
  exact noninc_Icc_a10 hy hyd (fun s hs ↦ hdec s hs (hleB s (Ico_subset_Icc_self hs)))

private lemma d_fst_a10 {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ}
    (h : HasDerivWithinAt γ v (Ici u) u) :
    HasDerivWithinAt (fun s ↦ (γ s).1) v.1 (Ici u) u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u h

private lemma d_snd_a10 {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {u : ℝ}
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
    fun hγ hx₀ ↦ local_unitSquare_invariant_of_factored hγ hx₀
      (by fun_prop) (by fun_prop) (fun _ _ ↦ rfl) fun p _ ↦ h2 p⟩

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

private lemma jac_tri_a10 {f : ℝ × ℝ → ℝ × ℝ} {p₀ p₁ : ℝ × ℝ} {a b c d m₁₁ m₁₂ m₂₁ m₂₂ : ℝ}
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
    · simp only [sub_zero, mul_one, zero_div, zero_mul, sub_zero, mul_eq_zero] at h2'
      have : w = -1 := by linarith [h2'.resolve_right (ha_ne z ⟨hz0, hz1⟩)]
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
    have hdl := min_le_right (δ / 2) (1 / 2)
    have hlt : d < δ := (min_le_left (δ / 2) (1 / 2)).trans_lt (half_lt_self hδ)
    ⟨(x₀ + s * d, z₀), ⟨mem_ball_iff_norm.mpr (by
      change max |(x₀ + s * d) - x₀| |z₀ - z₀| < δ
      rw [add_sub_cancel_left, sub_self, abs_zero, abs_mul, abs_of_pos hd]
      have hs1 : |s| = 1 := by cases b <;> simp [s]
      rw [hs1, one_mul, max_eq_left hd.le]; exact hlt),
      mem_unitSquare_iff.mpr (by cases b <;> dsimp [x₀, s] <;>
        exact ⟨by linarith, by linarith, hz₀.1, hz₀.2⟩)⟩,
      by cases b <;> dsimp [x₀, s] <;> nlinarith⟩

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
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (x₀, if b then 1 else 0) ∧
    ¬ IsLyapunovStable (creationReg a c w) (x₀, if b then 1 else 0) := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ; have := ha.continuous; have := hc.continuous
  have h : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (x₀, if b then 1 else 0) :=
    not_isLyapunovStableIn_of_injective (ι := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) e.injective
      (fun _ ↦ (e.apply_symm_apply _).symm) (fun _ ⟨⟨z, x⟩, hz, h⟩ ↦ h ▸ by
        simp only [ContinuousLinearEquiv.coe_coe, mem_unitSquare_iff] at hz ⊢; tauto)
      (mem_unitSquare_iff.mpr <| by cases b <;> simp [hx₀.1, hx₀.2]) (chetaev_fst_unitSquare
        (locallyLipschitzOn_univ_of_contDiff (e.symm.toContinuousLinearMap.contDiff.comp
          ((creationReg_wellPosed ha hc w).1.1.comp e.toContinuousLinearMap.contDiff)))
        (g := fun p ↦ (3 / 2) * ((1 + w * (1 - p.2)) * a p.1 - p.2 / 3 * c p.1)) (by fun_prop)
        (fun p ↦ by simp [e, creationReg]; ring) b hx₀
        (by rw [mul_left_comm]; exact mul_pos (by norm_num) hg))
  exact ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr (by cases b <;> simp [hx₀.1, hx₀.2])) h⟩

private lemma cr_instab_top {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) (w : ℝ)
    (ha1 : a 1 = 0) (hc1 : 0 < c 1) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (0, 1) ∧
    (¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, 1) ∧
      ¬ IsLyapunovStable (creationReg a c w) (1, 1)) :=
  ⟨(cr_chetaev_x ha hc false ⟨zero_le_one, le_rfl⟩ (by simp [ha1]; linarith)).1,
    cr_chetaev_z ha hc true ⟨zero_le_one, le_rfl⟩ (by simp [ha1]; linarith)⟩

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

private lemma center_prep_a10 {gz q : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} (hgz : Continuous gz)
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
  let ⟨_, hr₀, _, hC0, hp⟩ := center_prep_a10 (p₀ := (0, z₀))
    (by fun_prop : Continuous g) (by fun_prop : Continuous h) (by simpa [g] using hpos)
  isLyapunovStable_center_x (by ext <;> simp [creationReg]) hr₀ (c₁ := g (0, z₀) / 2)
    (half_pos (by simpa [g] using hpos)) hC0 fun p hpb ↦ ⟨⟨g p, by simp [creationReg, g]; ring,
      (hp p hpb).1⟩, by
    rw [show (creationReg a c (-1) p).2 = h p * (p.1 - 0) by simp [creationReg, h]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp p hpb).2 (abs_nonneg _)⟩

private lemma center_z_stable_a10 {f : ℝ × ℝ → ℝ × ℝ} {q₁ gz : ℝ × ℝ → ℝ} {x₀ z₀ : ℝ}
    (hf0 : f (x₀, z₀) = 0) (hgz0 : 0 < gz (x₀, z₀)) (hf1 : ∀ p, (f p).1 = q₁ p * (p.2 - z₀))
    (hf2 : ∀ p, (f p).2 = -(p.2 - z₀) * gz p)
    (hq : Continuous q₁ := by fun_prop) (hgz : Continuous gz := by fun_prop) :
    IsLyapunovStable f (x₀, z₀) :=
  let ⟨_, hr₀, _, hC0, hp⟩ := center_prep_a10 hgz hq hgz0
  isLyapunovStable_center_z hf0 hr₀ (c₁ := gz (x₀, z₀) / 2) (half_pos hgz0) hC0 fun p hpb ↦
    ⟨⟨gz p, hf2 p, (hp p hpb).1⟩,
      by rw [hf1 p, abs_mul]; exact mul_le_mul_of_nonneg_right (hp p hpb).2 (abs_nonneg _)⟩

private lemma cr_center_xz {a c L : ℝ → ℝ} {x₀ z₄ : ℝ} (hz : z₄ ∈ Ioo 0 1) (hx : 0 < x₀)
    (hLz : 0 < L z₄) (hfac : ∀ z, c z - 3 * a z = L z * (z - z₄))
    (hL : Continuous L := by fun_prop) : IsLyapunovStable (creationReg a c (-1)) (x₀, z₄) :=
  center_z_stable_a10 (q₁ := fun p ↦ p.1 * (1 - p.1) * L p.2)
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

private lemma cr_instab_edge_z_add {a c : ℝ → ℝ} {w z₀ r₀ : ℝ} (hz : z₀ ∈ Ioo 0 1) (hr₀ : 0 < r₀)
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    (hdrift : ∀ z ∈ Ioc z₀ (z₀ + r₀), 0 < 3 * a z - c z) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) ∧
    ¬ IsLyapunovStable (creationReg a c w) (1, z₀) := by
  let g : ℝ → ℝ := fun z ↦ (1 / 2) * z * (1 - z) * (3 * a z - c z)
  have hg : LocallyLipschitzOn univ g :=
    locallyLipschitzOn_univ_of_contDiff (by dsimp [g]; fun_prop)
  let r₁ := min r₀ ((1 - z₀) / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos (sub_pos.mpr hz.2))
  have h : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) := by
    refine not_isLyapunovStableIn_edge_z_add hr₁ hg (fun z ↦ ?_) (fun z hz_cb hz_gt ↦ ?_)
      (fun δ hδ ↦ ?_)
    · ext <;> simp only [creationReg, g] <;> ring
    · rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz_gt)] at hz_cb
      have hr1_le : r₁ ≤ r₀ := min_le_left _ _
      have hr1_hi : r₁ ≤ (1 - z₀) / 2 := min_le_right _ _
      have hz_pos : 0 < z := hz.1.trans hz_gt
      have hz_lt1 : z < 1 := by linarith [hz.2]
      have hpos : 0 < 3 * a z - c z := hdrift z ⟨hz_gt, by linarith⟩
      dsimp only [g]
      exact mul_pos (mul_pos (mul_pos (by norm_num) hz_pos) (sub_pos.mpr hz_lt1)) hpos
    · let d := min (δ / 2) (r₁ / 2)
      have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₁)
      have hr1_hi : r₁ ≤ (1 - z₀) / 2 := min_le_right _ _
      refine ⟨z₀ + d, ?_, ?_, by linarith⟩
      · rw [mem_ball_iff_norm, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · rw [mem_unitSquare_iff]
        exact ⟨zero_le_one, le_rfl, (hz.1.trans (by linarith)).le,
          by linarith [min_le_right (δ / 2) (r₁ / 2), hz.2]⟩
  exact ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hz.1.le, hz.2.le⟩) h⟩

private lemma cr_instab_edge_z_sub {a c : ℝ → ℝ} {w z₀ r₀ : ℝ} (hz : z₀ ∈ Ioo 0 1) (hr₀ : 0 < r₀)
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    (hdrift : ∀ z ∈ Ico (z₀ - r₀) z₀, 3 * a z - c z < 0) :
    ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) ∧
    ¬ IsLyapunovStable (creationReg a c w) (1, z₀) := by
  let g : ℝ → ℝ := fun z ↦ (1 / 2) * z * (1 - z) * (3 * a z - c z)
  have hg : LocallyLipschitzOn univ g :=
    locallyLipschitzOn_univ_of_contDiff (by dsimp [g]; fun_prop)
  let r₁ := min r₀ (z₀ / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hz.1)
  have h : ¬ IsLyapunovStableIn (creationReg a c w) unitSquare (1, z₀) := by
    refine not_isLyapunovStableIn_edge_z_sub hr₁ hg (fun z ↦ ?_) (fun z hz_cb hz_lt ↦ ?_)
      (fun δ hδ ↦ ?_)
    · ext <;> simp only [creationReg, g] <;> ring
    · rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hz_lt)] at hz_cb
      have hr1_le : r₁ ≤ r₀ := min_le_left _ _
      have hr1_lo : r₁ ≤ z₀ / 2 := min_le_right _ _
      have hz_pos : 0 < z := by linarith [hz.1]
      have hz_lt1 : z < 1 := hz_lt.trans hz.2
      have hneg : 3 * a z - c z < 0 := hdrift z ⟨by linarith, hz_lt⟩
      dsimp only [g]
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (by norm_num) hz_pos) (sub_pos.mpr hz_lt1)) hneg
    · let d := min (δ / 2) (r₁ / 2)
      have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₁)
      have hr1_lo : r₁ ≤ z₀ / 2 := min_le_right _ _
      refine ⟨z₀ - d, ?_, ?_, by linarith⟩
      · rw [mem_ball_iff_norm, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · rw [mem_unitSquare_iff]
        exact ⟨zero_le_one, le_rfl, by linarith [min_le_right (δ / 2) (r₁ / 2), hz.1],
          (by linarith [hz.2] : z₀ - d < 1).le⟩
  exact ⟨h, not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hz.1.le, hz.2.le⟩) h⟩

/-! ## Part 1: Model 10 (`Γ = Γ₀ + Γ₂ H²`, `\ref{DS-10}`, `\ref{RG-DS-10}`, `I₀`–`I₆`) -/

/-- Autonomous vector field (`\ref{DS-10}`) for Model 10 (`Γ = Γ₀ + Γ₂ H²`, `α = Γ₀ / H₀`,
`γ = Γ₂ H₀`). -/
noncomputable def model10RHS (w α γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) / (p.2 * (1 - p.2))),
    (3 / 2) * p.2 * (1 - p.2) *
      (1 + w * (1 - p.1) - (p.1 / 3) * ((α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) / (p.2 * (1 - p.2)))))

theorem model10RHS_def (w α γ : ℝ) : model10RHS w α γ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w + (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) / (p.2 * (1 - p.2))),
      (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) -
        (p.1 / 3) * ((α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) / (p.2 * (1 - p.2))))) := by rfl

@[simp] theorem model10RHS_apply (w α γ : ℝ) (p : ℝ × ℝ) : model10RHS w α γ p =
    (p.1 * (1 - p.1) * (3 * w + (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) / (p.2 * (1 - p.2))),
      (3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) -
        (p.1 / 3) * ((α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) / (p.2 * (1 - p.2))))) := by rfl

/-- Regularized vector field (`\ref{RG-DS-10}`) in rescaled time `dN = z (1 - z) dτ`. -/
noncomputable def model10Reg (w α γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * p.2 * (1 - p.2) + α * p.2 ^ 2 + γ * (1 - p.2) ^ 2),
    (3 / 2) * p.2 * (1 - p.2) *
      ((1 + w * (1 - p.1)) * p.2 * (1 - p.2) - (p.1 / 3) * (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2)))

theorem model10Reg_def (w α γ : ℝ) : model10Reg w α γ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w * p.2 * (1 - p.2) + α * p.2 ^ 2 + γ * (1 - p.2) ^ 2),
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * p.2 * (1 - p.2) -
        (p.1 / 3) * (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2))) := by rfl

@[simp] theorem model10Reg_apply (w α γ : ℝ) (p : ℝ × ℝ) : model10Reg w α γ p =
    (p.1 * (1 - p.1) * (3 * w * p.2 * (1 - p.2) + α * p.2 ^ 2 + γ * (1 - p.2) ^ 2),
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * p.2 * (1 - p.2) -
        (p.1 / 3) * (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2))) := by rfl

/-- Deceleration parameter `q` for Model 10. -/
noncomputable def model10Decel (w α γ x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - ((α * z ^ 2 + γ * (1 - z) ^ 2) / (z * (1 - z))) * x) / 2

theorem model10Decel_def (w α γ : ℝ) : model10Decel w α γ = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - ((α * z ^ 2 + γ * (1 - z) ^ 2) / (z * (1 - z))) * x) / 2 := by rfl

@[simp] theorem model10Decel_apply (w α γ x z : ℝ) : model10Decel w α γ x z =
    (1 + 3 * w * (1 - x) - ((α * z ^ 2 + γ * (1 - z) ^ 2) / (z * (1 - z))) * x) / 2 := by rfl

private lemma model10Reg_eq (w α γ : ℝ) : model10Reg w α γ =
    creationReg (fun z ↦ z * (1 - z)) (fun z ↦ α * z ^ 2 + γ * (1 - z) ^ 2) w := by
  funext p; ext
  · simp only [model10Reg_apply, creationReg]; ring
  · simp only [model10Reg_apply, creationReg]; ring

theorem model10RHS_eq_inv_mul_model10Reg {w α γ : ℝ} {p : ℝ × ℝ} (hz0 : p.2 ≠ 0)
    (hz1 : p.2 ≠ 1) :
    model10RHS w α γ p = (p.2 * (1 - p.2))⁻¹ • model10Reg w α γ p := by
  have hden : p.2 * (1 - p.2) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm)
  ext
  · simp only [model10RHS_apply, model10Reg_apply, Prod.smul_fst, smul_eq_mul]
    field_simp [hden]; ring
  · simp only [model10RHS_apply, model10Reg_apply, Prod.smul_snd, smul_eq_mul]
    field_simp [hden]

theorem model10_autonomous_reduction {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₀ Γ₂ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - (Γ₀ + Γ₂ * (ad t / a t) ^ 2) /
      (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₀ + Γ₂ * (ad t / a t) ^ 2) (ad t / a t) (ρ_dm t) +
        w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let α : ℝ := Γ₀ / H₀
    let γ : ℝ := Γ₂ * H₀
    HasDerivAt x (H t * (model10RHS w α γ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model10RHS w α γ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model10Decel w α γ (x t) (z t) ∧
    effectiveDMEoS (Γ₀ + Γ₂ * H t ^ 2) (H t) =
      -((α * z t ^ 2 + γ * (1 - z t) ^ 2) / (3 * (z t * (1 - z t)))) := by
  intro H Hdot x z α γ
  obtain ⟨h1, h2, h3, h4⟩ := creation_aut_red (Γ := fun u ↦ Γ₀ + Γ₂ * (ad u / a u) ^ 2)
    (r := (α * z t ^ 2 + γ * (1 - z t) ^ 2) / (z t * (1 - z t))) ha hH hH₀ hsum ha' had' hdm'
    hcons_dm hfried1 hfried2 fun z₀ hz₀ hHz h0 h1 ↦ by
      rw [hHz]; dsimp [α, γ, z]; rw [← hz₀]; field_simp [hH₀, h0, h1]
  exact ⟨h1.congr_deriv (by simp [model10RHS_apply]; ring),
    h2.congr_deriv (by simp [model10RHS_apply]; ring), h3, by rw [h4, div_div, mul_comm _ 3]⟩

theorem model10Reg_wellPosed (w α γ : ℝ) : ContDiff ℝ 1 (model10Reg w α γ) ∧
    LocallyLipschitzOn univ (model10Reg w α γ) ∧
    IsPositivelyInvariant (model10Reg w α γ) unitSquare ∧
    IsPositivelyInvariant (model10Reg w α γ) interiorUnitSquare :=
  model10Reg_eq w α γ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).1

theorem existsUnique_globalForward_model10Reg (w α γ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model10Reg w α γ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model10Reg w α γ) univ p₀ δ → EqOn δ sol (Ici 0) :=
  model10Reg_eq w α γ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.1 hp₀

/-- Larger root `z_+ = (3 + 2 γ + √(9 - 4 α γ)) / (2 (3 + α + γ))` of
`α z² + γ (1 - z)² = 3 z (1 - z)`. -/
noncomputable def model10Z₄Plus (α γ : ℝ) : ℝ :=
  (3 + 2 * γ + Real.sqrt (9 - 4 * α * γ)) / (2 * (3 + α + γ))

theorem model10Z₄Plus_def : model10Z₄Plus = fun α γ : ℝ ↦
    (3 + 2 * γ + Real.sqrt (9 - 4 * α * γ)) / (2 * (3 + α + γ)) := by rfl

@[simp] theorem model10Z₄Plus_apply (α γ : ℝ) :
    model10Z₄Plus α γ = (3 + 2 * γ + Real.sqrt (9 - 4 * α * γ)) / (2 * (3 + α + γ)) := by rfl

/-- Smaller root `z_- = (3 + 2 γ - √(9 - 4 α γ)) / (2 (3 + α + γ))` of
`α z² + γ (1 - z)² = 3 z (1 - z)`. -/
noncomputable def model10Z₄Minus (α γ : ℝ) : ℝ :=
  (3 + 2 * γ - Real.sqrt (9 - 4 * α * γ)) / (2 * (3 + α + γ))

theorem model10Z₄Minus_def : model10Z₄Minus = fun α γ : ℝ ↦
    (3 + 2 * γ - Real.sqrt (9 - 4 * α * γ)) / (2 * (3 + α + γ)) := by rfl

@[simp] theorem model10Z₄Minus_apply (α γ : ℝ) :
    model10Z₄Minus α γ = (3 + 2 * γ - Real.sqrt (9 - 4 * α * γ)) / (2 * (3 + α + γ)) := by rfl

/-- Critical point `I₀ = (0, 0)`. -/
def model10I₀ : ℝ × ℝ := (0, 0)
theorem model10I₀_def : model10I₀ = (0, 0) := by rfl
/-- Critical point `I₁ = (1, 0)`. -/
def model10I₁ : ℝ × ℝ := (1, 0)
theorem model10I₁_def : model10I₁ = (1, 0) := by rfl
/-- Critical point `I₂ = (0, 1)`. -/
def model10I₂ : ℝ × ℝ := (0, 1)
theorem model10I₂_def : model10I₂ = (0, 1) := by rfl
/-- Critical point `I₃ = (1, 1)`. -/
def model10I₃ : ℝ × ℝ := (1, 1)
theorem model10I₃_def : model10I₃ = (1, 1) := by rfl
/-- Critical point `I₄+ = (1, z_+)`. -/
noncomputable def model10I₄Plus (α γ : ℝ) : ℝ × ℝ := (1, model10Z₄Plus α γ)
theorem model10I₄Plus_def : model10I₄Plus = fun α γ : ℝ ↦ (1, model10Z₄Plus α γ) := by rfl
@[simp] theorem model10I₄Plus_apply (α γ : ℝ) :
    model10I₄Plus α γ = (1, model10Z₄Plus α γ) := by rfl
/-- Critical point `I₄- = (1, z_-)`. -/
noncomputable def model10I₄Minus (α γ : ℝ) : ℝ × ℝ := (1, model10Z₄Minus α γ)
theorem model10I₄Minus_def : model10I₄Minus = fun α γ : ℝ ↦ (1, model10Z₄Minus α γ) := by rfl
@[simp] theorem model10I₄Minus_apply (α γ : ℝ) :
    model10I₄Minus α γ = (1, model10Z₄Minus α γ) := by rfl
/-- Critical line `I₅+(x_c) = (x_c, z_+)` (`w = -1`). -/
noncomputable def model10I₅Plus (α γ x : ℝ) : ℝ × ℝ := (x, model10Z₄Plus α γ)
theorem model10I₅Plus_def : model10I₅Plus = fun α γ x : ℝ ↦ (x, model10Z₄Plus α γ) := by rfl
@[simp] theorem model10I₅Plus_apply (α γ x : ℝ) :
    model10I₅Plus α γ x = (x, model10Z₄Plus α γ) := by rfl
/-- Critical line `I₅-(x_c) = (x_c, z_-)` (`w = -1`). -/
noncomputable def model10I₅Minus (α γ x : ℝ) : ℝ × ℝ := (x, model10Z₄Minus α γ)
theorem model10I₅Minus_def : model10I₅Minus = fun α γ x : ℝ ↦ (x, model10Z₄Minus α γ) := by rfl
@[simp] theorem model10I₅Minus_apply (α γ x : ℝ) :
    model10I₅Minus α γ x = (x, model10Z₄Minus α γ) := by rfl
/-- Critical line `I₆(z_c) = (0, z_c)` (`w = -1`). -/
def model10I₆ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model10I₆_def : model10I₆ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model10I₆_apply (z : ℝ) : model10I₆ z = (0, z) := by rfl

theorem model10Z₄_poly_factor {α γ : ℝ} (hden : 3 + α + γ ≠ 0) (hΔ : 4 * α * γ ≤ 9) (z : ℝ) :
    α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * z * (1 - z) =
      (3 + α + γ) * (z - model10Z₄Minus α γ) * (z - model10Z₄Plus α γ) := by
  have hs2 : Real.sqrt (9 - 4 * α * γ) ^ 2 = 9 - 4 * α * γ := Real.sq_sqrt (by linarith)
  have h2d : 2 * (3 + α + γ) ≠ 0 := mul_ne_zero two_ne_zero hden
  rw [model10Z₄Minus_apply, model10Z₄Plus_apply]
  field_simp [h2d]
  rw [show 9 - α * γ * 4 = 9 - 4 * α * γ by ring]
  rw [show (z * (3 + α + γ) * 2 - (3 + γ * 2 - Real.sqrt (9 - 4 * α * γ))) *
      (z * (3 + α + γ) * 2 - (3 + γ * 2 + Real.sqrt (9 - 4 * α * γ))) =
      (z * (3 + α + γ) * 2 - (3 + γ * 2)) ^ 2 - Real.sqrt (9 - 4 * α * γ) ^ 2 by ring, hs2]
  ring

theorem model10Z₄_poly_eq_zero {α γ : ℝ} (hden : 3 + α + γ ≠ 0) (hΔ : 4 * α * γ ≤ 9) :
    α * model10Z₄Plus α γ ^ 2 + γ * (1 - model10Z₄Plus α γ) ^ 2 -
      3 * model10Z₄Plus α γ * (1 - model10Z₄Plus α γ) = 0 ∧
    α * model10Z₄Minus α γ ^ 2 + γ * (1 - model10Z₄Minus α γ) ^ 2 -
      3 * model10Z₄Minus α γ * (1 - model10Z₄Minus α γ) = 0 :=
  ⟨by rw [model10Z₄_poly_factor hden hΔ, sub_self, mul_zero],
   by rw [model10Z₄_poly_factor hden hΔ, sub_self, mul_zero, zero_mul]⟩

theorem model10Z₄_le {α γ : ℝ} (hden : 0 < 3 + α + γ) :
    model10Z₄Minus α γ ≤ model10Z₄Plus α γ := by
  rw [model10Z₄Minus_apply, model10Z₄Plus_apply]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.sqrt_nonneg (9 - 4 * α * γ)]) (by linarith)

theorem model10Z₄_lt {α γ : ℝ} (hden : 0 < 3 + α + γ) (hΔ : 4 * α * γ < 9) :
    model10Z₄Minus α γ < model10Z₄Plus α γ := by
  have hs : 0 < Real.sqrt (9 - 4 * α * γ) := Real.sqrt_pos.mpr (by linarith)
  rw [model10Z₄Minus_apply, model10Z₄Plus_apply]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

theorem model10Z₄_mem_Ioo {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hΔ : 4 * α * γ ≤ 9) :
    model10Z₄Minus α γ ∈ Ioo 0 1 ∧ model10Z₄Plus α γ ∈ Ioo 0 1 := by
  have hden : 0 < 3 + α + γ := by linarith
  have hs2 : Real.sqrt (9 - 4 * α * γ) ^ 2 = 9 - 4 * α * γ := Real.sq_sqrt (by linarith)
  have hs_nn : 0 ≤ Real.sqrt (9 - 4 * α * γ) := Real.sqrt_nonneg _
  have hs_lt_add : Real.sqrt (9 - 4 * α * γ) < 3 + 2 * γ := by nlinarith
  have hs_lt_sub : Real.sqrt (9 - 4 * α * γ) < 3 + 2 * α := by nlinarith
  rw [model10Z₄Minus_apply, model10Z₄Plus_apply]
  refine ⟨⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩⟩

theorem model10I₄_mem_unitSquare {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hΔ : 4 * α * γ ≤ 9) :
    model10I₄Plus α γ ∈ unitSquare ∧ model10I₄Minus α γ ∈ unitSquare := by
  obtain ⟨hm, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ
  exact ⟨mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hp.1.le, hp.2.le⟩,
    mem_unitSquare_iff.mpr ⟨zero_le_one, le_rfl, hm.1.le, hm.2.le⟩⟩

private lemma model10_disc_neg_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hΔ : 9 < 4 * α * γ)
    (z : ℝ) : 0 < α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * z * (1 - z) := by
  have hden : 0 < 3 + α + γ := by linarith
  have hid : 4 * (3 + α + γ) * (α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * z * (1 - z)) =
      (2 * (3 + α + γ) * z - (3 + 2 * γ)) ^ 2 + (4 * α * γ - 9) := by ring
  have hrhs : 0 < (2 * (3 + α + γ) * z - (3 + 2 * γ)) ^ 2 + (4 * α * γ - 9) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by linarith)
  nlinarith

private lemma model10_poly_eq_zero_iff {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (z : ℝ) :
    α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * z * (1 - z) = 0 ↔
      4 * α * γ ≤ 9 ∧ (z = model10Z₄Plus α γ ∨ z = model10Z₄Minus α γ) := by
  constructor
  · intro hz
    have hΔ : 4 * α * γ ≤ 9 := not_lt.mp fun hgt ↦ (model10_disc_neg_pos hα hγ hgt z).ne' hz
    refine ⟨hΔ, ?_⟩
    rw [model10Z₄_poly_factor (by linarith) hΔ z] at hz
    rcases mul_eq_zero.mp hz with h1 | hp
    · rcases mul_eq_zero.mp h1 with hden | hm
      · linarith
      · exact Or.inr (sub_eq_zero.mp hm)
    · exact Or.inl (sub_eq_zero.mp hp)
  · rintro ⟨hΔ, rfl | rfl⟩
    · exact (model10Z₄_poly_eq_zero (by linarith) hΔ).1
    · exact (model10Z₄_poly_eq_zero (by linarith) hΔ).2

private lemma creationReg_eq_zero_iff_roots (a c : ℝ → ℝ) {w : ℝ} {p : ℝ × ℝ} {R : ℝ → Prop}
    (hp : p ∈ unitSquare) (ha0 : a 0 = 0) (hc0 : c 0 ≠ 0) (ha1 : a 1 = 0)
    (ha_ne : ∀ z ∈ Ioo 0 1, a z ≠ 0) (hc1 : c 1 ≠ 0)
    (hz_iff : ∀ z ∈ Ioo 0 1, 3 * a z - c z = 0 ↔ R z)
    (hz_mem : ∀ z, R z → z ∈ Ioo 0 1) :
    creationReg a c w p = 0 ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨
      (R p.2 ∧ p = (1, p.2)) ∨ (w = -1 ∧ p = (0, p.2)) ∨ (w = -1 ∧ R p.2) := by
  constructor
  · rcases p with ⟨x, z⟩; obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp hp; intro heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    simp only [creationReg, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hxm (h0 : x ≠ 0) (h1' : x ≠ 1) := (mul_eq_zero.mp h1).resolve_left
      (mul_pos (hx0.lt_of_ne' h0) (sub_pos.mpr (hx1.lt_of_ne h1'))).ne'
    rcases hz0.eq_or_lt with rfl | hz0
    · rcases hx0.eq_or_lt with rfl | hx0; · tauto
      rcases hx1.eq_or_lt with rfl | hx1
      · tauto
      · have hl := hxm hx0.ne' hx1.ne; rw [ha0, mul_zero, zero_add] at hl; exact absurd hl hc0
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
      have hR := (hz_iff z ⟨hz0, hz1⟩).mp (by linarith)
      tauto
    have h1' := hxm hx0.ne' hx1.ne
    have hw : w = -1 := by
      linarith [(mul_eq_zero.mp (by linear_combination h2' + x / 3 * h1' :
        (1 + w) * a z = 0)).resolve_right (ha_ne z ⟨hz0, hz1⟩)]
    rw [hw] at h1'
    have hR := (hz_iff z ⟨hz0, hz1⟩).mp (by linarith)
    tauto
  · rintro (rfl | rfl | rfl | rfl | ⟨hR, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hR⟩)
    · ext <;> simp [creationReg]
    · ext <;> simp [creationReg]
    · ext <;> simp [creationReg]
    · ext <;> simp [creationReg]
    · rw [hp]; exact cr_eq_zero_z4
        (by linarith [(hz_iff p.2 (hz_mem p.2 hR)).mpr hR]) (Or.inl rfl)
    · rw [hp]; ext <;> simp [creationReg]
    · exact cr_eq_zero_z4 (by linarith [(hz_iff p.2 (hz_mem p.2 hR)).mpr hR]) (Or.inr rfl)

theorem model10Reg_eq_zero_iff_of_mem_unitSquare {w α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    model10Reg w α γ p = 0 ↔
      p = model10I₀ ∨ p = model10I₁ ∨ p = model10I₂ ∨ p = model10I₃ ∨
      (4 * α * γ ≤ 9 ∧ (p = model10I₄Plus α γ ∨ p = model10I₄Minus α γ)) ∨
      (w = -1 ∧ 4 * α * γ ≤ 9 ∧ (p = model10I₅Plus α γ p.1 ∨ p = model10I₅Minus α γ p.1)) ∨
      (w = -1 ∧ p = model10I₆ p.2) := by
  let R : ℝ → Prop := fun z ↦ 4 * α * γ ≤ 9 ∧ (z = model10Z₄Plus α γ ∨ z = model10Z₄Minus α γ)
  have hz_iff : ∀ z ∈ Ioo (0 : ℝ) 1,
      3 * (z * (1 - z)) - (α * z ^ 2 + γ * (1 - z) ^ 2) = 0 ↔ R z := fun z _ ↦ by
    rw [show 3 * (z * (1 - z)) - (α * z ^ 2 + γ * (1 - z) ^ 2) =
      -(α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * z * (1 - z)) by ring, neg_eq_zero]
    exact model10_poly_eq_zero_iff hα hγ z
  have hz_mem : ∀ z, R z → z ∈ Ioo (0 : ℝ) 1 := by
    rintro z ⟨hΔ, rfl | rfl⟩
    · exact (model10Z₄_mem_Ioo hα hγ hΔ).2
    · exact (model10Z₄_mem_Ioo hα hγ hΔ).1
  rw [model10Reg_eq, creationReg_eq_zero_iff_roots (fun z ↦ z * (1 - z))
    (fun z ↦ α * z ^ 2 + γ * (1 - z) ^ 2) hp (by simp) (by simpa using hγ.ne') (by simp)
    (fun z hz ↦ (mul_pos hz.1 (sub_pos.mpr hz.2)).ne') (by simpa using hα.ne') hz_iff hz_mem]
  simp only [R, model10I₀_def, model10I₁_def, model10I₂_def, model10I₃_def,
    model10I₄Plus_apply, model10I₄Minus_apply, model10I₅Plus_apply, model10I₅Minus_apply,
    model10I₆_apply]
  constructor
  · rintro (h | h | h | h | ⟨⟨hΔ, hz | hz⟩, hp⟩ | ⟨hw, hp⟩ | ⟨hw, hΔ, hz | hz⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hΔ, Or.inl (by rw [hp, hz])⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hΔ, Or.inr (by rw [hp, hz])⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hp⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hΔ, Or.inl (by rw [← hz])⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hΔ, Or.inr (by rw [← hz])⟩)))))
  · rintro (h | h | h | h | ⟨hΔ, rfl | rfl⟩ | ⟨hw, hΔ, hp | hp⟩ | ⟨hw, hp⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hΔ, Or.inl rfl⟩, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hΔ, Or.inr rfl⟩, rfl⟩))))
    · have hz : p.2 = model10Z₄Plus α γ := by simpa using congrArg Prod.snd hp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hΔ, Or.inl hz⟩)))))
    · have hz : p.2 = model10Z₄Minus α γ := by simpa using congrArg Prod.snd hp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hΔ, Or.inr hz⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hp⟩)))))

theorem model10_table8_params {w α γ x_c z_c : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    (model10I₀.2 = 0 ∧ model10I₁.2 = 0 ∧ 1 - model10I₂.2 = 0 ∧ 1 - model10I₃.2 = 0 ∧
      (4 * α * γ ≤ 9 → model10Decel w α γ (model10I₄Plus α γ).1 (model10I₄Plus α γ).2 = -1) ∧
      (4 * α * γ ≤ 9 →
        model10Decel w α γ (model10I₄Minus α γ).1 (model10I₄Minus α γ).2 = -1) ∧
      (4 * α * γ ≤ 9 →
        model10Decel (-1) α γ (model10I₅Plus α γ x_c).1 (model10I₅Plus α γ x_c).2 = -1) ∧
      (4 * α * γ ≤ 9 →
        model10Decel (-1) α γ (model10I₅Minus α γ x_c).1 (model10I₅Minus α γ x_c).2 = -1) ∧
      (z_c ∈ Ioo 0 1 → model10Decel (-1) α γ (model10I₆ z_c).1 (model10I₆ z_c).2 = -1)) ∧
    ((1 - model10I₀.1 = 1 ∧ model10I₀.1 = 0) ∧ (1 - model10I₁.1 = 0 ∧ model10I₁.1 = 1) ∧
      (1 - model10I₂.1 = 1 ∧ model10I₂.1 = 0) ∧ (1 - model10I₃.1 = 0 ∧ model10I₃.1 = 1) ∧
      (1 - (model10I₄Plus α γ).1 = 0 ∧ (model10I₄Plus α γ).1 = 1) ∧
      (1 - (model10I₄Minus α γ).1 = 0 ∧ (model10I₄Minus α γ).1 = 1) ∧
      (1 - (model10I₅Plus α γ x_c).1 = 1 - x_c ∧ (model10I₅Plus α γ x_c).1 = x_c) ∧
      (1 - (model10I₅Minus α γ x_c).1 = 1 - x_c ∧ (model10I₅Minus α γ x_c).1 = x_c) ∧
      (1 - (model10I₆ z_c).1 = 1 ∧ (model10I₆ z_c).1 = 0)) := by
  have hp_frac (hΔ : 4 * α * γ ≤ 9) :
      (α * model10Z₄Plus α γ ^ 2 + γ * (1 - model10Z₄Plus α γ) ^ 2) /
        (model10Z₄Plus α γ * (1 - model10Z₄Plus α γ)) = 3 := by
    obtain ⟨_, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ
    have hp0 : model10Z₄Plus α γ * (1 - model10Z₄Plus α γ) ≠ 0 :=
      (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'
    rw [div_eq_iff hp0]; linarith [(model10Z₄_poly_eq_zero (by linarith) hΔ).1]
  have hm_frac (hΔ : 4 * α * γ ≤ 9) :
      (α * model10Z₄Minus α γ ^ 2 + γ * (1 - model10Z₄Minus α γ) ^ 2) /
        (model10Z₄Minus α γ * (1 - model10Z₄Minus α γ)) = 3 := by
    obtain ⟨hm, _⟩ := model10Z₄_mem_Ioo hα hγ hΔ
    have hm0 : model10Z₄Minus α γ * (1 - model10Z₄Minus α γ) ≠ 0 :=
      (mul_pos hm.1 (sub_pos.mpr hm.2)).ne'
    rw [div_eq_iff hm0]; linarith [(model10Z₄_poly_eq_zero (by linarith) hΔ).2]
  simp only [model10Decel_apply, model10I₀_def, model10I₁_def, model10I₂_def, model10I₃_def,
    model10I₄Plus_apply, model10I₄Minus_apply, model10I₅Plus_apply, model10I₅Minus_apply,
    model10I₆_apply]
  refine ⟨⟨by simp, by simp, by simp, by simp,
    fun hΔ ↦ by rw [hp_frac hΔ]; ring,
    fun hΔ ↦ by rw [hm_frac hΔ]; ring,
    fun hΔ ↦ by rw [hp_frac hΔ]; ring,
    fun hΔ ↦ by rw [hm_frac hΔ]; ring,
    fun hz ↦ by
      have hden : z_c * (1 - z_c) ≠ 0 := (mul_pos hz.1 (sub_pos.mpr hz.2)).ne'
      field_simp [hden]; ring⟩, by simp⟩

theorem model10Decel_model10I₁_tendsto_atBot {w α γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun z ↦ model10Decel w α γ 1 z) (𝓝[>] 0) atBot := by
  have hg : Tendsto (fun u ↦ model10Decel w α γ 1 (1 - u)) (𝓝[<] 1) atBot :=
    tendsto_atBot_1_sub (C₀ := 1 + |α|) (c := γ / 2) (half_pos hγ) fun u hu ↦ by
      rw [model10Decel_apply]
      have hz0 : 0 < 1 - u := sub_pos.mpr hu.2
      have hu0 : 0 < u := by linarith [hu.1]
      have h1z : 1 - (1 - u) = u := sub_sub_cancel 1 u
      have hsplit : (α * (1 - u) ^ 2 + γ * u ^ 2) / ((1 - u) * u) =
          α * ((1 - u) / u) + γ * u / (1 - u) := by
        field_simp [hz0.ne', hu0.ne']
      have hα_bd : -|α| ≤ α * ((1 - u) / u) := by
        have hratio : (1 - u) / u ≤ 1 := (div_le_one hu0).mpr (by linarith [hu.1])
        nlinarith [neg_abs_le α, abs_nonneg α, div_nonneg hz0.le hu0.le]
      have hγ_bd : (γ / 2) / (1 - u) ≤ γ * u / (1 - u) :=
        div_le_div_of_nonneg_right (by nlinarith [hu.1]) hz0.le
      rw [h1z, hsplit]; linarith
  have h1 : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hmap : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h1.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz ↦ sub_lt_self 1 hz⟩
  simpa only [Function.comp_def, sub_sub_cancel] using hg.comp hmap

theorem model10Decel_model10I₃_tendsto_atBot {w α γ : ℝ} (hα : 0 < α) :
    Tendsto (fun z ↦ model10Decel w α γ 1 z) (𝓝[<] 1) atBot :=
  tendsto_atBot_1_sub (C₀ := 1 + |γ|) (c := α / 2) (half_pos hα) fun z hz ↦ by
    rw [model10Decel_apply]
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have hz0 : 0 < z := by linarith [hz.1]
    have hsplit : (α * z ^ 2 + γ * (1 - z) ^ 2) / (z * (1 - z)) =
        α * z / (1 - z) + γ * ((1 - z) / z) := by
      field_simp [hz0.ne', h1z.ne']
    have hγ_bd : -|γ| ≤ γ * ((1 - z) / z) := by
      have hratio : (1 - z) / z ≤ 1 := (div_le_one hz0).mpr (by linarith [hz.1])
      nlinarith [neg_abs_le γ, abs_nonneg γ, div_nonneg h1z.le hz0.le]
    have hα_bd : (α / 2) / (1 - z) ≤ α * z / (1 - z) :=
      div_le_div_of_nonneg_right (by nlinarith [hz.1]) h1z.le
    rw [hsplit]; linarith

theorem model10_table8_jacobians (w α γ x_c z_c : ℝ) :
    (let M := !![γ, 0; 0, 0]; HasFDerivAt (model10Reg w α γ) (prodMatrixCLM M) model10I₀ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (γ : ℂ) ∨ μ = 0) ∧
    (let M := !![-γ, 0; 0, -(γ / 2)]; HasFDerivAt (model10Reg w α γ)
      (prodMatrixCLM M) model10I₁ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(-γ) ∨ μ = ↑(-(γ / 2))) ∧
    (let M := !![α, 0; 0, 0]; HasFDerivAt (model10Reg w α γ) (prodMatrixCLM M) model10I₂ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (α : ℂ) ∨ μ = 0) ∧
    (let M := !![-α, 0; 0, α / 2]; HasFDerivAt (model10Reg w α γ)
      (prodMatrixCLM M) model10I₃ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(-α) ∨ μ = ↑(α / 2)) ∧
    (3 + α + γ ≠ 0 → 4 * α * γ ≤ 9 →
      let zp := model10Z₄Plus α γ; let s := Real.sqrt (9 - 4 * α * γ)
      let m₁₁ := -3 * (1 + w) * zp * (1 - zp)
      let m₂₁ := -(3 / 2) * (1 + w) * zp ^ 2 * (1 - zp) ^ 2
      let m₂₂ := -(1 / 2) * zp * (1 - zp) * s
      let M := !![m₁₁, 0; m₂₁, m₂₂]
      HasFDerivAt (model10Reg w α γ) (prodMatrixCLM M) (model10I₄Plus α γ) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ)) ∧
    (3 + α + γ ≠ 0 → 4 * α * γ ≤ 9 →
      let zm := model10Z₄Minus α γ; let s := Real.sqrt (9 - 4 * α * γ)
      let m₁₁ := -3 * (1 + w) * zm * (1 - zm)
      let m₂₁ := -(3 / 2) * (1 + w) * zm ^ 2 * (1 - zm) ^ 2
      let m₂₂ := (1 / 2) * zm * (1 - zm) * s
      let M := !![m₁₁, 0; m₂₁, m₂₂]
      HasFDerivAt (model10Reg w α γ) (prodMatrixCLM M) (model10I₄Minus α γ) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ)) ∧
    (3 + α + γ ≠ 0 → 4 * α * γ ≤ 9 →
      let zp := model10Z₄Plus α γ; let s := Real.sqrt (9 - 4 * α * γ)
      let m₁₂ := x_c * (1 - x_c) * s
      let m₂₂ := -(1 / 2) * x_c * zp * (1 - zp) * s
      let M := !![0, m₁₂; 0, m₂₂]
      HasFDerivAt (model10Reg (-1) α γ) (prodMatrixCLM M) (model10I₅Plus α γ x_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (m₂₂ : ℂ)) ∧
    (3 + α + γ ≠ 0 → 4 * α * γ ≤ 9 →
      let zm := model10Z₄Minus α γ; let s := Real.sqrt (9 - 4 * α * γ)
      let m₁₂ := -(x_c * (1 - x_c) * s)
      let m₂₂ := (1 / 2) * x_c * zm * (1 - zm) * s
      let M := !![0, m₁₂; 0, m₂₂]
      HasFDerivAt (model10Reg (-1) α γ) (prodMatrixCLM M) (model10I₅Minus α γ x_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (m₂₂ : ℂ)) ∧
    (let m₁₁ := α * z_c ^ 2 + γ * (1 - z_c) ^ 2 - 3 * z_c * (1 - z_c)
      let M := !![m₁₁, 0; -(1 / 2) * z_c * (1 - z_c) * m₁₁, 0]
      HasFDerivAt (model10Reg (-1) α γ) (prodMatrixCLM M) (model10I₆ z_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = 0) := by
  have hd (w' x z : ℝ) := (model10Reg_eq w' α γ).symm ▸ hasFDerivAt_creationReg
    (a := fun z ↦ z * (1 - z)) (c := fun z ↦ α * z ^ 2 + γ * (1 - z) ^ 2) (w := w') (x := x)
    (((hasDerivAt_id' z).fun_mul ((hasDerivAt_id' z).const_sub 1)).congr_deriv
      (show _ = 1 - 2 * z by simp; ring))
    (((((hasDerivAt_id' z).pow 2).const_mul α).add
      ((((hasDerivAt_id' z).const_sub 1).pow 2).const_mul γ)).congr_deriv
      (show _ = 2 * α * z - 2 * γ * (1 - z) by simp; ring))
  refine ⟨jac_tri_a10 (Or.inl rfl) model10I₀_def (hd w 0 0),
    jac_tri_a10 (Or.inl rfl) model10I₁_def (hd w 1 0),
    jac_tri_a10 (Or.inr rfl) model10I₂_def (hd w 0 1),
    jac_tri_a10 (Or.inl rfl) model10I₃_def (hd w 1 1),
    fun hden hΔ ↦ ?_, fun hden hΔ ↦ ?_, fun hden hΔ ↦ ?_, fun hden hΔ ↦ ?_,
    jac_tri_a10 (Or.inr rfl) (model10I₆_apply z_c) (hd (-1) 0 z_c)⟩
  · have h2d : 2 * (3 + α + γ) ≠ 0 := mul_ne_zero two_ne_zero hden
    set zp := model10Z₄Plus α γ; set s := Real.sqrt (9 - 4 * α * γ)
    have hsq := (model10Z₄_poly_eq_zero hden hΔ).1
    have hder : 3 * (1 - 2 * zp) - (2 * α * zp - 2 * γ * (1 - zp)) = -s := by
      dsimp [zp, s]; rw [model10Z₄Plus_apply]; field_simp [h2d]; ring
    exact jac_tri_a10 (Or.inr rfl) (model10I₄Plus_apply α γ) (hd w 1 zp)
      (by linear_combination -hsq) (by ring)
      (by linear_combination -(1 / 2) * zp * (1 - zp) * hsq)
      (by linear_combination -((1 - 2 * zp) / 2) * hsq + ((1 / 2) * zp * (1 - zp)) * hder)
  · have h2d : 2 * (3 + α + γ) ≠ 0 := mul_ne_zero two_ne_zero hden
    set zm := model10Z₄Minus α γ; set s := Real.sqrt (9 - 4 * α * γ)
    have hsq := (model10Z₄_poly_eq_zero hden hΔ).2
    have hder : 3 * (1 - 2 * zm) - (2 * α * zm - 2 * γ * (1 - zm)) = s := by
      dsimp [zm, s]; rw [model10Z₄Minus_apply]; field_simp [h2d]; ring
    exact jac_tri_a10 (Or.inr rfl) (model10I₄Minus_apply α γ) (hd w 1 zm)
      (by linear_combination -hsq) (by ring)
      (by linear_combination -(1 / 2) * zm * (1 - zm) * hsq)
      (by linear_combination -((1 - 2 * zm) / 2) * hsq + ((1 / 2) * zm * (1 - zm)) * hder)
  · have h2d : 2 * (3 + α + γ) ≠ 0 := mul_ne_zero two_ne_zero hden
    set zp := model10Z₄Plus α γ; set s := Real.sqrt (9 - 4 * α * γ)
    have hsq := (model10Z₄_poly_eq_zero hden hΔ).1
    have hder : 3 * (1 - 2 * zp) - (2 * α * zp - 2 * γ * (1 - zp)) = -s := by
      dsimp [zp, s]; rw [model10Z₄Plus_apply]; field_simp [h2d]; ring
    exact jac_tri_a10 (Or.inl rfl) (model10I₅Plus_apply α γ x_c) (hd (-1) x_c zp)
      (by linear_combination (1 - 2 * x_c) * hsq)
      (by linear_combination -(x_c * (1 - x_c)) * hder)
      (by linear_combination -(1 / 2) * zp * (1 - zp) * hsq)
      (by linear_combination -((1 - 2 * zp) * x_c / 2) * hsq +
        ((1 / 2) * x_c * zp * (1 - zp)) * hder)
  · have h2d : 2 * (3 + α + γ) ≠ 0 := mul_ne_zero two_ne_zero hden
    set zm := model10Z₄Minus α γ; set s := Real.sqrt (9 - 4 * α * γ)
    have hsq := (model10Z₄_poly_eq_zero hden hΔ).2
    have hder : 3 * (1 - 2 * zm) - (2 * α * zm - 2 * γ * (1 - zm)) = s := by
      dsimp [zm, s]; rw [model10Z₄Minus_apply]; field_simp [h2d]; ring
    exact jac_tri_a10 (Or.inl rfl) (model10I₅Minus_apply α γ x_c) (hd (-1) x_c zm)
      (by linear_combination (1 - 2 * x_c) * hsq)
      (by linear_combination -(x_c * (1 - x_c)) * hder)
      (by linear_combination -(1 / 2) * zm * (1 - zm) * hsq)
      (by linear_combination -((1 - 2 * zm) * x_c / 2) * hsq +
        ((1 / 2) * x_c * zm * (1 - zm)) * hder)

theorem model10_table8_stability (w α γ x_c z_c : ℝ) :
    (0 < γ → ¬ IsLyapunovStableIn (model10Reg w α γ) unitSquare model10I₀) ∧
    (0 < γ → IsLocallyAsymptoticallyStable (model10Reg w α γ) model10I₁) ∧
    (0 < α → ¬ IsLyapunovStableIn (model10Reg w α γ) unitSquare model10I₂) ∧
    (0 < α → ¬ IsLyapunovStableIn (model10Reg w α γ) unitSquare model10I₃ ∧
      ¬ IsLyapunovStable (model10Reg w α γ) model10I₃) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 → -1 < w →
      IsLocallyAsymptoticallyStable (model10Reg w α γ) (model10I₄Plus α γ)) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 → w < -1 →
      ¬ IsLyapunovStableIn (model10Reg w α γ) unitSquare (model10I₄Plus α γ) ∧
        ¬ IsLyapunovStable (model10Reg w α γ) (model10I₄Plus α γ)) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 →
      ¬ IsLyapunovStableIn (model10Reg w α γ) unitSquare (model10I₄Minus α γ) ∧
        ¬ IsLyapunovStable (model10Reg w α γ) (model10I₄Minus α γ)) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 → 0 < x_c →
      IsLyapunovStable (model10Reg (-1) α γ) (model10I₅Plus α γ x_c)) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 → 0 < x_c → x_c ≤ 1 →
      ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₅Minus α γ x_c) ∧
        ¬ IsLyapunovStable (model10Reg (-1) α γ) (model10I₅Minus α γ x_c)) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 → model10Z₄Minus α γ < z_c → z_c < model10Z₄Plus α γ →
      IsLyapunovStable (model10Reg (-1) α γ) (model10I₆ z_c)) ∧
    (0 < α → 0 < γ → 4 * α * γ < 9 →
      ((0 ≤ z_c ∧ z_c < model10Z₄Minus α γ) ∨ (model10Z₄Plus α γ < z_c ∧ z_c ≤ 1)) →
      ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₆ z_c)) ∧
    (4 * α * γ = 9 → model10Z₄Plus α γ = model10Z₄Minus α γ) ∧
    (0 < α → 0 < γ → 4 * α * γ = 9 →
      ∀ z ≠ model10Z₄Plus α γ, 0 < α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * (z * (1 - z))) ∧
    (0 < α → 0 < γ → 4 * α * γ = 9 →
      ¬ IsLyapunovStableIn (model10Reg w α γ) unitSquare (model10I₄Plus α γ) ∧
        ¬ IsLyapunovStable (model10Reg w α γ) (model10I₄Plus α γ)) ∧
    (0 < α → 0 < γ → 4 * α * γ = 9 → 0 < x_c → x_c ≤ 1 →
      ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₅Plus α γ x_c) ∧
        ¬ IsLyapunovStable (model10Reg (-1) α γ) (model10I₅Plus α γ x_c)) ∧
    (0 < α → 0 < γ → 9 < 4 * α * γ →
      ∀ z : ℝ, 0 < α * z ^ 2 + γ * (1 - z) ^ 2 - 3 * (z * (1 - z))) ∧
    (0 < α → 0 < γ → 9 < 4 * α * γ → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₆ z_c)) := by
  have hj := model10_table8_jacobians w α γ x_c z_c
  have hca : ContDiff ℝ 1 (fun z : ℝ ↦ z * (1 - z)) := by fun_prop
  have hcc : ContDiff ℝ 1 (fun z : ℝ ↦ α * z ^ 2 + γ * (1 - z) ^ 2) := by fun_prop
  refine ⟨fun hγ ↦ (model10Reg_eq w α γ).symm ▸ model10I₀_def.symm ▸
      (cr_chetaev_x hca hcc false ⟨le_rfl, zero_le_one⟩ (by simpa using hγ)).1,
    fun hγ ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model10I₁_def]) hj.2.1.1
      (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith),
    fun hα ↦ (model10Reg_eq w α γ).symm ▸ model10I₂_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).1,
    fun hα ↦ (model10Reg_eq w α γ).symm ▸ model10I₃_def.symm ▸
      (cr_instab_top hca hcc w (by simp) (by simpa)).2,
    fun hα hγ hΔ hw ↦ ?_, fun hα hγ hΔ hw ↦ ?_, fun hα hγ hΔ ↦ ?_,
    fun hα hγ hΔ hx ↦ ?_, fun hα hγ hΔ hx0 hx1 ↦ ?_, fun hα hγ hΔ hz_lo hz_hi ↦ ?_,
    fun hα hγ hΔ hz ↦ ?_, fun hΔ ↦ ?_, fun hα hγ hΔ z hzne ↦ ?_,
    fun hα hγ hΔ ↦ ?_, fun hα hγ hΔ hx0 hx1 ↦ ?_,
    fun hα hγ hΔ z ↦ by rw [← mul_assoc]; exact model10_disc_neg_pos hα hγ hΔ z,
    fun hα hγ hΔ hz ↦ ?_⟩
  · have hden : 0 < 3 + α + γ := by linarith
    obtain ⟨_, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    have hs : 0 < Real.sqrt (9 - 4 * α * γ) := Real.sqrt_pos.mpr (by linarith)
    have hder := (hj.2.2.2.2.1 hden.ne' hΔ.le).1
    rw [model10Reg_eq, model10I₄Plus_apply] at hder ⊢
    exact cr_las_1z (by linarith [(model10Z₄_poly_eq_zero hden.ne' hΔ.le).1]) hder
      (by nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)])
      (by nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)])
  · obtain ⟨_, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    exact (model10Reg_eq w α γ).symm ▸ (model10I₄Plus_apply α γ).symm ▸ cr_instab_1z hca hcc hp
      (mul_pos hp.1 (sub_pos.mpr hp.2))
      (by linarith [(model10Z₄_poly_eq_zero (by linarith) hΔ.le).1]) hw
  · have hden : 0 < 3 + α + γ := by linarith
    obtain ⟨hm, _⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    have hlt := model10Z₄_lt hden hΔ
    rw [model10Reg_eq, model10I₄Minus_apply]
    refine cr_instab_edge_z_add hm (half_pos (sub_pos.mpr hlt)) hca hcc fun z hz ↦ ?_
    have hfac := model10Z₄_poly_factor hden.ne' hΔ.le z
    have hneg : (3 + α + γ) * (z - model10Z₄Minus α γ) * (z - model10Z₄Plus α γ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hden (sub_pos.mpr hz.1))
        (sub_neg.mpr (by linarith [hz.2, hlt]))
    linarith
  · have hden : 0 < 3 + α + γ := by linarith
    obtain ⟨_, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    have hlt := model10Z₄_lt hden hΔ
    exact (model10Reg_eq (-1) α γ).symm ▸ (model10I₅Plus_apply α γ x_c).symm ▸
      cr_center_xz (L := fun z ↦ (3 + α + γ) * (z - model10Z₄Minus α γ)) hp hx
        (mul_pos hden (sub_pos.mpr hlt))
        fun z ↦ by linear_combination model10Z₄_poly_factor hden.ne' hΔ.le z
  · have hden : 0 < 3 + α + γ := by linarith
    obtain ⟨hm, _⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    have hlt := model10Z₄_lt hden hΔ
    let r₀ := min (x_c / 2) (min (model10Z₄Minus α γ / 2)
      ((model10Z₄Plus α γ - model10Z₄Minus α γ) / 2))
    have hr₀ : 0 < r₀ := lt_min (half_pos hx0) (lt_min (half_pos hm.1) (half_pos (sub_pos.mpr hlt)))
    have hinst : ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare
        (model10I₅Minus α γ x_c) := by
      rw [model10I₅Minus_apply]
      refine not_isLyapunovStableIn_chetaev_z_add isOpen_univ hr₀ (subset_univ _)
        (model10Reg_wellPosed (-1) α γ).2.1 (fun p hp_cb hp_gt ↦ ?_) (fun δ hδ ↦ ?_)
      · rw [mem_closedBall_iff_norm] at hp_cb
        have hp1 : |p.1 - x_c| ≤ r₀ := (le_max_left _ _).trans hp_cb
        have hp2 : |p.2 - model10Z₄Minus α γ| ≤ r₀ := (le_max_right _ _).trans hp_cb
        have hxp : 0 < p.1 := by linarith [(abs_le.mp (hp1.trans (min_le_left _ _))).1]
        have hzp : 0 < p.2 := by
          linarith [(abs_le.mp (hp2.trans ((min_le_right _ _).trans (min_le_left _ _)))).1, hm.1]
        have hzl : p.2 < model10Z₄Plus α γ := by
          linarith [(abs_le.mp (hp2.trans ((min_le_right _ _).trans (min_le_right _ _)))).2]
        have h1z : 0 < 1 - p.2 := sub_pos.mpr (hzl.trans (model10Z₄_mem_Ioo hα hγ hΔ.le).2.2)
        have hfac := model10Z₄_poly_factor hden.ne' hΔ.le p.2
        have hpoly : 0 < 3 * (p.2 * (1 - p.2)) - (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) := by
          have := mul_neg_of_pos_of_neg (mul_pos hden (sub_pos.mpr hp_gt)) (sub_neg.mpr hzl)
          linarith
        rw [model10Reg_apply]; dsimp only
        have heq : (3 / 2) * p.2 * (1 - p.2) * ((1 + -1 * (1 - p.1)) * p.2 * (1 - p.2) -
            p.1 / 3 * (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2)) =
            (1 / 2) * p.1 * p.2 * (1 - p.2) *
              (3 * (p.2 * (1 - p.2)) - (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2)) := by ring
        rw [heq]; positivity
      · let d := min (δ / 2) (r₀ / 2)
        have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₀)
        have hr₀_le : r₀ ≤ (model10Z₄Plus α γ - model10Z₄Minus α γ) / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hd_le : d ≤ (model10Z₄Plus α γ - model10Z₄Minus α γ) / 4 := by
          linarith [min_le_right (δ / 2) (r₀ / 2), hr₀_le]
        refine ⟨(x_c, model10Z₄Minus α γ + d), ⟨?_, ?_⟩, by dsimp; linarith⟩
        · rw [mem_ball_iff_norm]; change max |x_c - x_c| |model10Z₄Minus α γ + d - _| < δ
          rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hd]
          exact max_lt hδ ((min_le_left _ _).trans_lt (half_lt_self hδ))
        · rw [mem_unitSquare_iff]
          exact ⟨hx0.le, hx1, (hm.1.trans (by linarith)).le,
            (by linarith [(model10Z₄_mem_Ioo hα hγ hΔ.le).2.2] : model10Z₄Minus α γ + d ≤ 1)⟩
    exact ⟨hinst, not_isLyapunovStable_of_not_isLyapunovStableIn
      (mem_unitSquare_iff.mpr ⟨hx0.le, hx1, hm.1.le, hm.2.le⟩) hinst⟩
  · have hden : 0 < 3 + α + γ := by linarith
    have hfac := model10Z₄_poly_factor hden.ne' hΔ.le z_c
    have hpos : 0 < 3 * (z_c * (1 - z_c)) - (α * z_c ^ 2 + γ * (1 - z_c) ^ 2) := by
      have := mul_neg_of_pos_of_neg (mul_pos hden (sub_pos.mpr hz_lo)) (sub_neg.mpr hz_hi)
      linarith
    exact (model10Reg_eq (-1) α γ).symm ▸ (model10I₆_apply z_c).symm ▸
      cr_center_0z hca.continuous hcc.continuous hpos
  · have hden : 0 < 3 + α + γ := by linarith
    have hfac := model10Z₄_poly_factor hden.ne' hΔ.le z_c
    rcases hz with ⟨hz0, hz_lt⟩ | ⟨hz_gt, hz1⟩
    · have hlt := model10Z₄_lt hden hΔ
      have hneg : 0 < α * z_c ^ 2 + γ * (1 - z_c) ^ 2 - 3 * (z_c * (1 - z_c)) := by
        rw [← mul_assoc, hfac]; exact mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg hden (sub_neg.mpr hz_lt)) (sub_neg.mpr (hz_lt.trans hlt))
      exact (model10Reg_eq (-1) α γ).symm ▸ (model10I₆_apply z_c).symm ▸
        (cr_chetaev_x hca hcc false ⟨hz0, hz_lt.le.trans (model10Z₄_mem_Ioo hα hγ hΔ.le).1.2.le⟩
          (by simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; linarith)).1
    · have hlt := model10Z₄_lt hden hΔ
      have hneg : 0 < α * z_c ^ 2 + γ * (1 - z_c) ^ 2 - 3 * (z_c * (1 - z_c)) := by
        rw [← mul_assoc, hfac]
        exact mul_pos (mul_pos hden (sub_pos.mpr (hlt.trans hz_gt))) (sub_pos.mpr hz_gt)
      exact (model10Reg_eq (-1) α γ).symm ▸ (model10I₆_apply z_c).symm ▸
        (cr_chetaev_x hca hcc false ⟨(model10Z₄_mem_Ioo hα hγ hΔ.le).2.1.le.trans hz_gt.le, hz1⟩
          (by simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; linarith)).1
  · rw [model10Z₄Plus_apply, model10Z₄Minus_apply, hΔ]; simp
  · have hden : 0 < 3 + α + γ := by linarith
    have hzeq : model10Z₄Minus α γ = model10Z₄Plus α γ := by
      rw [model10Z₄Minus_apply, model10Z₄Plus_apply, hΔ]; simp
    rw [← mul_assoc, model10Z₄_poly_factor hden.ne' hΔ.le z, hzeq, mul_assoc, ← sq]
    exact mul_pos hden (sq_pos_of_ne_zero (sub_ne_zero.mpr hzne))
  · have hden : 0 < 3 + α + γ := by linarith
    obtain ⟨_, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    have hzeq : model10Z₄Minus α γ = model10Z₄Plus α γ := by
      rw [model10Z₄Minus_apply, model10Z₄Plus_apply, hΔ]; simp
    rw [model10Reg_eq, model10I₄Plus_apply]
    refine cr_instab_edge_z_sub hp zero_lt_one hca hcc fun z hz ↦ ?_
    have hfac := model10Z₄_poly_factor hden.ne' hΔ.le z
    rw [hzeq] at hfac
    have hpos : 0 < (3 + α + γ) * (z - model10Z₄Plus α γ) * (z - model10Z₄Plus α γ) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hden (sub_neg.mpr hz.2)) (sub_neg.mpr hz.2)
    linarith
  · have hden : 0 < 3 + α + γ := by linarith
    obtain ⟨_, hp⟩ := model10Z₄_mem_Ioo hα hγ hΔ.le
    have hzeq : model10Z₄Minus α γ = model10Z₄Plus α γ := by
      rw [model10Z₄Minus_apply, model10Z₄Plus_apply, hΔ]; simp
    let r₀ := min (x_c / 2) (min (model10Z₄Plus α γ / 2) ((1 - model10Z₄Plus α γ) / 2))
    have hr₀ : 0 < r₀ :=
      lt_min (half_pos hx0) (lt_min (half_pos hp.1) (half_pos (sub_pos.mpr hp.2)))
    have hinst : ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare
        (model10I₅Plus α γ x_c) := by
      rw [model10I₅Plus_apply]
      refine not_isLyapunovStableIn_chetaev_z_sub isOpen_univ hr₀ (subset_univ _)
        (model10Reg_wellPosed (-1) α γ).2.1 (fun p hp_cb hp_lt ↦ ?_) (fun δ hδ ↦ ?_)
      · rw [mem_closedBall_iff_norm] at hp_cb
        have hp1 : |p.1 - x_c| ≤ r₀ := (le_max_left _ _).trans hp_cb
        have hp2 : |p.2 - model10Z₄Plus α γ| ≤ r₀ := (le_max_right _ _).trans hp_cb
        have hxp : 0 < p.1 := by linarith [(abs_le.mp (hp1.trans (min_le_left _ _))).1]
        have hzp : 0 < p.2 := by
          linarith [(abs_le.mp (hp2.trans ((min_le_right _ _).trans (min_le_left _ _)))).1, hp.1]
        have h1z : 0 < 1 - p.2 := sub_pos.mpr (hp_lt.trans hp.2)
        have hfac := model10Z₄_poly_factor hden.ne' hΔ.le p.2
        rw [hzeq] at hfac
        have hneg : 3 * (p.2 * (1 - p.2)) - (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2) < 0 := by
          have := mul_pos_of_neg_of_neg
            (mul_neg_of_pos_of_neg hden (sub_neg.mpr hp_lt)) (sub_neg.mpr hp_lt)
          linarith
        rw [model10Reg_apply]; dsimp only
        have heq : (3 / 2) * p.2 * (1 - p.2) * ((1 + -1 * (1 - p.1)) * p.2 * (1 - p.2) -
            p.1 / 3 * (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2)) =
            (1 / 2) * p.1 * p.2 * (1 - p.2) *
              (3 * (p.2 * (1 - p.2)) - (α * p.2 ^ 2 + γ * (1 - p.2) ^ 2)) := by ring
        rw [heq]; exact mul_neg_of_pos_of_neg (by positivity) hneg
      · let d := min (δ / 2) (r₀ / 2)
        have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₀)
        have hr₀_le : r₀ ≤ model10Z₄Plus α γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hd_le : d ≤ model10Z₄Plus α γ / 4 := by
          linarith [min_le_right (δ / 2) (r₀ / 2), hr₀_le]
        refine ⟨(x_c, model10Z₄Plus α γ - d), ⟨?_, ?_⟩, by dsimp; linarith⟩
        · rw [mem_ball_iff_norm]; change max |x_c - x_c| |model10Z₄Plus α γ - d - _| < δ
          rw [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
          exact max_lt hδ ((min_le_left _ _).trans_lt (half_lt_self hδ))
        · rw [mem_unitSquare_iff]
          exact ⟨hx0.le, hx1, by linarith [hp.1], (by linarith [hp.2] : model10Z₄Plus α γ - d ≤ 1)⟩
    exact ⟨hinst, not_isLyapunovStable_of_not_isLyapunovStableIn
      (mem_unitSquare_iff.mpr ⟨hx0.le, hx1, hp.1.le, hp.2.le⟩) hinst⟩
  · exact (model10Reg_eq (-1) α γ).symm ▸ (model10I₆_apply z_c).symm ▸
      (cr_chetaev_x hca hcc false hz
        (by simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
            linarith [model10_disc_neg_pos hα hγ hΔ z_c])).1

/-- Model 10 Table 8 `I₆(0, z_c)` errata (`Main_Rev.tex:1152-1153`):
(i) line 1153 writes `z_c > z_-` instead of `z_c > z_+` for the upper instability threshold
(witness `α = 1, γ = 1, z_c = 1/2`, where `z_- < 1/2 < z_+` and `I₆(0, 1/2)` is Lyapunov stable);
(ii) lines 1152–1153 omit `4 α γ ≤ 9` (witness `α = 2, γ = 2, z_c = 1/2`, where `4 α γ = 16 > 9`
and `I₆(0, 1/2)` is unstable in `unitSquare`). -/
theorem model10_I6_upper_bound_erratum :
    (∀ {α γ z_c : ℝ}, 0 < α → 0 < γ → 4 * α * γ < 9 →
      model10Z₄Minus α γ < z_c → z_c < model10Z₄Plus α γ →
      IsLyapunovStable (model10Reg (-1) α γ) (model10I₆ z_c)) ∧
    (∀ {α γ z_c : ℝ}, 0 < α → 0 < γ → 4 * α * γ < 9 →
      model10Z₄Plus α γ < z_c → z_c ≤ 1 →
      ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₆ z_c)) ∧
    (∀ {α γ z_c : ℝ}, 0 < α → 0 < γ → 9 < 4 * α * γ → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₆ z_c)) ∧
    (4 * (1 : ℝ) * 1 < 9 ∧ model10Z₄Minus 1 1 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < model10Z₄Plus 1 1 ∧
      IsLyapunovStable (model10Reg (-1) 1 1) (model10I₆ (1 / 2))) ∧
    (9 < 4 * (2 : ℝ) * 2 ∧ (1 / 2 : ℝ) ∈ Icc 0 1 ∧
      ¬ IsLyapunovStableIn (model10Reg (-1) 2 2) unitSquare (model10I₆ (1 / 2))) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : model10Z₄Minus 1 1 < (1 / 2 : ℝ) := by
    rw [model10Z₄Minus_apply]; norm_num; linarith
  have hhi : (1 / 2 : ℝ) < model10Z₄Plus 1 1 := by
    rw [model10Z₄Plus_apply]; norm_num; linarith
  let st {α γ z : ℝ} := (model10_table8_stability (-1) α γ 0 z).2.2.2.2.2.2.2.2.2
  exact ⟨fun hα hγ hΔ h1 h2 ↦ st.1 hα hγ hΔ h1 h2,
    fun hα hγ hΔ h1 h2 ↦ st.2.1 hα hγ hΔ (Or.inr ⟨h1, h2⟩),
    fun hα hγ hΔ hz ↦ st.2.2.2.2.2.2.2 hα hγ hΔ hz,
    ⟨by norm_num, hlo, hhi, st.1 one_pos one_pos (by norm_num) hlo hhi⟩,
    ⟨by norm_num, ⟨by norm_num, by norm_num⟩,
      st.2.2.2.2.2.2.2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩⟩⟩


end Papers.arxiv_2502_03256
