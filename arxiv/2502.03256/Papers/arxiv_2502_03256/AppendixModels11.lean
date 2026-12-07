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
# Appendix A (Part 2): Linear Combination Model 11 (`Γ = Γ₁ H + Γ₂ H²`)

Formalization of Appendix A (`\label{sec-appendix}`, Eqs. (`\ref{DS-11}`), (`\ref{RG-DS-11}`))
and Table 9 (`\label{tab:gen-3}`, `J₀`–`J₇`) of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`, `Main_Rev.tex`
lines 1040–1077, 1161–1179).

## Main declarations

* Model 11 (`Γ = Γ₁ H + Γ₂ H²`): `model11RHS_def`, `model11Reg_def`, `model11Decel_def`,
  `model11RHS_eq_inv_mul_model11Reg`, `model11_autonomous_reduction`, `model11Reg_wellPosed`,
  `existsUnique_globalForward_model11Reg`, `model11Z₄_def`, `model11J₀_def`, `model11J₁_def`,
  `model11J₂_def`, `model11J₃_def`, `model11J₄_def`, `model11J₅_def`, `model11J₆_def`,
  `model11J₇_def`, `model11Z₄_mem_Ioo`, `model11Z₄_rel`, `model11J₄_mem_unitSquare`,
  `model11Reg_eq_zero_iff_of_mem_unitSquare`, `model11_table9_params`,
  `model11Decel_model11J₁_tendsto_atBot`, `model11_table9_jacobians`,
  `model11_J₂_isLyapunovStableIn_of_eq`, `model11_table9_stability`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Appendix A, Eqs. (`\ref{DS-11}`), (`\ref{RG-DS-11}`).
  - Table 9 (`\label{tab:gen-3}`, `J₀`–`J₇`).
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


/-! ## Part 2: Model 11 (`Γ = Γ₁ H + Γ₂ H²`, `\ref{DS-11}`, `\ref{RG-DS-11}`, `J₀`–`J₇`) -/

/-- Autonomous vector field (`\ref{DS-11}`) for Model 11 (`Γ = Γ₁ H + Γ₂ H²`, `β = Γ₁`,
`γ = Γ₂ H₀`). -/
noncomputable def model11RHS (w β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w + (β * p.2 + γ * (1 - p.2)) / p.2),
    (3 / 2) * p.2 * (1 - p.2) *
      (1 + w * (1 - p.1) - (p.1 / 3) * ((β * p.2 + γ * (1 - p.2)) / p.2)))

theorem model11RHS_def (w β γ : ℝ) : model11RHS w β γ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w + (β * p.2 + γ * (1 - p.2)) / p.2),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - (p.1 / 3) * ((β * p.2 + γ * (1 - p.2)) / p.2))) := by rfl

@[simp] theorem model11RHS_apply (w β γ : ℝ) (p : ℝ × ℝ) : model11RHS w β γ p =
    (p.1 * (1 - p.1) * (3 * w + (β * p.2 + γ * (1 - p.2)) / p.2),
      (3 / 2) * p.2 * (1 - p.2) *
        (1 + w * (1 - p.1) - (p.1 / 3) * ((β * p.2 + γ * (1 - p.2)) / p.2))) := by rfl

/-- Regularized vector field (`\ref{RG-DS-11}`) in rescaled time `dN = z dτ`. -/
noncomputable def model11Reg (w β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (3 * w * p.2 + β * p.2 + γ * (1 - p.2)),
    (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * p.2 - (p.1 / 3) * (β * p.2 + γ * (1 - p.2))))

theorem model11Reg_def (w β γ : ℝ) : model11Reg w β γ = fun p : ℝ × ℝ ↦
    (p.1 * (1 - p.1) * (3 * w * p.2 + β * p.2 + γ * (1 - p.2)),
      (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * p.2 - (p.1 / 3) * (β * p.2 + γ * (1 - p.2)))) := by rfl

@[simp] theorem model11Reg_apply (w β γ : ℝ) (p : ℝ × ℝ) : model11Reg w β γ p =
    (p.1 * (1 - p.1) * (3 * w * p.2 + β * p.2 + γ * (1 - p.2)),
      (3 / 2) * p.2 * (1 - p.2) *
        ((1 + w * (1 - p.1)) * p.2 - (p.1 / 3) * (β * p.2 + γ * (1 - p.2)))) := by rfl

/-- Deceleration parameter `q` for Model 11. -/
noncomputable def model11Decel (w β γ x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - ((β * z + γ * (1 - z)) / z) * x) / 2

theorem model11Decel_def (w β γ : ℝ) : model11Decel w β γ = fun x z : ℝ ↦
    (1 + 3 * w * (1 - x) - ((β * z + γ * (1 - z)) / z) * x) / 2 := by rfl

@[simp] theorem model11Decel_apply (w β γ x z : ℝ) : model11Decel w β γ x z =
    (1 + 3 * w * (1 - x) - ((β * z + γ * (1 - z)) / z) * x) / 2 := by rfl

private lemma model11Reg_eq (w β γ : ℝ) :
    model11Reg w β γ = creationReg (fun z ↦ z) (fun z ↦ β * z + γ * (1 - z)) w := by
  funext p; ext
  · simp only [model11Reg_apply, creationReg]; ring
  · simp only [model11Reg_apply, creationReg]

theorem model11RHS_eq_inv_mul_model11Reg {w β γ : ℝ} {p : ℝ × ℝ} (hz : p.2 ≠ 0) :
    model11RHS w β γ p = (p.2)⁻¹ • model11Reg w β γ p := by
  ext
  · simp only [model11RHS_apply, model11Reg_apply, Prod.smul_fst, smul_eq_mul]
    field_simp [hz]; ring
  · simp only [model11RHS_apply, model11Reg_apply, Prod.smul_snd, smul_eq_mul]
    field_simp [hz]

theorem model11_autonomous_reduction {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ w Γ₁ Γ₂ H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t) (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - (Γ₁ * (ad t / a t) + Γ₂ * (ad t / a t) ^ 2) /
      (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ₁ * (ad t / a t) + Γ₂ * (ad t / a t) ^ 2) (ad t / a t) (ρ_dm t) +
        w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let Hdot : ℝ := (add t * a t - ad t * ad t) / a t ^ 2
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    let β : ℝ := Γ₁
    let γ : ℝ := Γ₂ * H₀
    HasDerivAt x (H t * (model11RHS w β γ (x t, z t)).1) t ∧
    HasDerivAt z (H t * (model11RHS w β γ (x t, z t)).2) t ∧
    decelerationParam (H t) Hdot = model11Decel w β γ (x t) (z t) ∧
    effectiveDMEoS (Γ₁ * H t + Γ₂ * H t ^ 2) (H t) =
      -(((β * z t + γ * (1 - z t)) / z t) / 3) := by
  intro H Hdot x z β γ
  obtain ⟨h1, h2, h3, h4⟩ := creation_aut_red
    (Γ := fun u ↦ Γ₁ * (ad u / a u) + Γ₂ * (ad u / a u) ^ 2)
    (r := (β * z t + γ * (1 - z t)) / z t) ha hH hH₀ hsum ha' had' hdm'
    hcons_dm hfried1 hfried2 fun z₀ hz₀ hHz h0 h1 ↦ by
      rw [hHz]; dsimp [β, γ, z]; rw [← hz₀]; field_simp [hH₀, h0, h1]
  exact ⟨h1.congr_deriv (by simp [model11RHS_apply]; ring),
    h2.congr_deriv (by simp [model11RHS_apply]; ring), h3, h4⟩

theorem model11Reg_wellPosed (w β γ : ℝ) : ContDiff ℝ 1 (model11Reg w β γ) ∧
    LocallyLipschitzOn univ (model11Reg w β γ) ∧
    IsPositivelyInvariant (model11Reg w β γ) unitSquare ∧
    IsPositivelyInvariant (model11Reg w β γ) interiorUnitSquare :=
  model11Reg_eq w β γ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).1

theorem existsUnique_globalForward_model11Reg (w β γ : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ sol : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model11Reg w β γ) univ p₀ sol ∧
      (∀ t ∈ Ici 0, sol t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, IsGlobalForwardODESol (model11Reg w β γ) univ p₀ δ → EqOn δ sol (Ici 0) :=
  model11Reg_eq w β γ ▸ (creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.1 hp₀

/-- Interior threshold `z₄ = γ / (γ + 3 - β)` for Model 11. -/
noncomputable def model11Z₄ (β γ : ℝ) : ℝ := γ / (γ + 3 - β)

theorem model11Z₄_def : model11Z₄ = fun β γ : ℝ ↦ γ / (γ + 3 - β) := by rfl

@[simp] theorem model11Z₄_apply (β γ : ℝ) : model11Z₄ β γ = γ / (γ + 3 - β) := by rfl

/-- Critical point `J₀ = (0, 0)`. -/
def model11J₀ : ℝ × ℝ := (0, 0)
theorem model11J₀_def : model11J₀ = (0, 0) := by rfl
/-- Critical point `J₁ = (1, 0)`. -/
def model11J₁ : ℝ × ℝ := (1, 0)
theorem model11J₁_def : model11J₁ = (1, 0) := by rfl
/-- Critical point `J₂ = (0, 1)`. -/
def model11J₂ : ℝ × ℝ := (0, 1)
theorem model11J₂_def : model11J₂ = (0, 1) := by rfl
/-- Critical point `J₃ = (1, 1)`. -/
def model11J₃ : ℝ × ℝ := (1, 1)
theorem model11J₃_def : model11J₃ = (1, 1) := by rfl
/-- Critical point `J₄ = (1, γ / (γ + 3 - β))`. -/
noncomputable def model11J₄ (β γ : ℝ) : ℝ × ℝ := (1, model11Z₄ β γ)
theorem model11J₄_def : model11J₄ = fun β γ : ℝ ↦ (1, model11Z₄ β γ) := by rfl
@[simp] theorem model11J₄_apply (β γ : ℝ) : model11J₄ β γ = (1, model11Z₄ β γ) := by rfl
/-- Critical line `J₅(x_c) = (x_c, γ / (γ + 3 - β))` (`w = -1`). -/
noncomputable def model11J₅ (β γ x : ℝ) : ℝ × ℝ := (x, model11Z₄ β γ)
theorem model11J₅_def : model11J₅ = fun β γ x : ℝ ↦ (x, model11Z₄ β γ) := by rfl
@[simp] theorem model11J₅_apply (β γ x : ℝ) : model11J₅ β γ x = (x, model11Z₄ β γ) := by rfl
/-- Critical line `J₆(z_c) = (0, z_c)` (`w = -1`). -/
def model11J₆ (z : ℝ) : ℝ × ℝ := (0, z)
theorem model11J₆_def : model11J₆ = fun z : ℝ ↦ (0, z) := by rfl
@[simp] theorem model11J₆_apply (z : ℝ) : model11J₆ z = (0, z) := by rfl
/-- Critical line `J₇(x_c) = (x_c, 1)` (`β + 3 w = 0`). -/
def model11J₇ (x : ℝ) : ℝ × ℝ := (x, 1)
theorem model11J₇_def : model11J₇ = fun x : ℝ ↦ (x, 1) := by rfl
@[simp] theorem model11J₇_apply (x : ℝ) : model11J₇ x = (x, 1) := by rfl

theorem model11Z₄_mem_Ioo {β γ : ℝ} (hβ : β < 3) (hγ : 0 < γ) : model11Z₄ β γ ∈ Ioo 0 1 := by
  rw [model11Z₄_apply]
  exact ⟨div_pos hγ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem model11Z₄_rel {β γ : ℝ} (hden : γ + 3 - β ≠ 0) :
    (3 - β) * model11Z₄ β γ = γ * (1 - model11Z₄ β γ) := by
  rw [model11Z₄_apply]; field_simp [hden]; ring

theorem model11J₄_mem_unitSquare {β γ : ℝ} (hβ : β ≤ 3) (hγ : 0 < γ) :
    model11J₄ β γ ∈ unitSquare := by
  rw [model11J₄_apply, mem_unitSquare_iff]
  rcases hβ.eq_or_lt with rfl | hlt
  · rw [model11Z₄_apply, show γ + 3 - 3 = γ by ring, div_self hγ.ne']; norm_num
  · have hm := model11Z₄_mem_Ioo hlt hγ; exact ⟨zero_le_one, le_rfl, hm.1.le, hm.2.le⟩

theorem model11Reg_eq_zero_iff_of_mem_unitSquare {w β γ : ℝ} (hγ : 0 < γ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    model11Reg w β γ p = 0 ↔
      p = model11J₀ ∨ p = model11J₁ ∨ p = model11J₂ ∨ p = model11J₃ ∨
      (β ≤ 3 ∧ p = model11J₄ β γ) ∨ (w = -1 ∧ β ≤ 3 ∧ p = model11J₅ β γ p.1) ∨
      (w = -1 ∧ p = model11J₆ p.2) ∨ (3 * w + β = 0 ∧ p = model11J₇ p.1) := by
  constructor
  · rcases p with ⟨x, z⟩; obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp hp; intro heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    simp only [model11Reg_apply, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hxm (h0 : x ≠ 0) (h1' : x ≠ 1) := (mul_eq_zero.mp h1).resolve_left
      (mul_pos (hx0.lt_of_ne' h0) (sub_pos.mpr (hx1.lt_of_ne h1'))).ne'
    rcases hz0.eq_or_lt with rfl | hz0
    · rcases hx0.eq_or_lt with rfl | hx0; · exact Or.inl (by rw [model11J₀_def])
      rcases hx1.eq_or_lt with rfl | hx1
      · exact Or.inr (Or.inl (by rw [model11J₁_def]))
      · have hl := hxm hx0.ne' hx1.ne; linarith
    rcases hz1.eq_or_lt with rfl | hz1
    · rcases hx0.eq_or_lt with rfl | hx0; · exact Or.inr (Or.inr (Or.inl (by rw [model11J₂_def])))
      rcases hx1.eq_or_lt with rfl | hx1
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [model11J₃_def]))))
      · have hl := hxm hx0.ne' hx1.ne
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by linarith, by rw [model11J₇_apply]⟩))))))
    have h2' := (mul_eq_zero.mp h2).resolve_left (by nlinarith [mul_pos hz0 (sub_pos.mpr hz1)])
    rcases hx0.eq_or_lt with rfl | hx0
    · simp only [sub_zero, mul_one, zero_div, zero_mul] at h2'
      have hw : w = -1 := by linarith [(mul_eq_zero.mp h2').resolve_right hz0.ne']
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw,
        by rw [model11J₆_apply]⟩))))))
    rcases hx1.eq_or_lt with rfl | hx1
    · simp only [sub_self, mul_zero, add_zero, one_mul] at h2'
      dsimp only at hz0 hz1
      have hden_pos : 0 < γ + 3 - β := by
        have hlt1 : γ * (1 - z) < γ := by nlinarith
        have hlin : (γ + 3 - β) * z = γ := by linarith
        by_contra hle; rw [not_lt] at hle
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hz0.le]
      have hβ3 : β ≤ 3 := by nlinarith
      have hz_eq : z = model11Z₄ β γ := by
        rw [model11Z₄_apply, eq_div_iff hden_pos.ne']; linarith
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hβ3, by rw [model11J₄_apply, hz_eq]⟩))))
    have h1' := hxm hx0.ne' hx1.ne
    have hw : w = -1 := by
      linarith [(mul_eq_zero.mp (by linear_combination h2' + x / 3 * h1' :
        (1 + w) * z = 0)).resolve_right hz0.ne']
    rw [hw] at h1'
    dsimp only at hz0 hz1
    have hden_pos : 0 < γ + 3 - β := by
      have hlin : (γ + 3 - β) * z = γ := by linarith
      by_contra hle; rw [not_lt] at hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hz0.le]
    have hz_eq : z = model11Z₄ β γ := by
      rw [model11Z₄_apply, eq_div_iff hden_pos.ne']; linarith
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hw, by nlinarith, by rw [model11J₅_apply, hz_eq]⟩)))))
  · rintro (rfl | rfl | rfl | rfl | ⟨hβ, rfl⟩ | ⟨rfl, hβ, hp⟩ | ⟨rfl, hp⟩ | ⟨h3w, hp⟩)
    · ext <;> simp [model11Reg_apply, model11J₀_def]
    · ext <;> simp [model11Reg_apply, model11J₁_def]
    · ext <;> simp [model11Reg_apply, model11J₂_def]
    · ext <;> simp [model11Reg_apply, model11J₃_def]
    · rw [model11Reg_eq, model11J₄_apply]
      exact cr_eq_zero_z4 (by linarith [model11Z₄_rel (by linarith : γ + 3 - β ≠ 0)]) (Or.inl rfl)
    · rw [hp, model11Reg_eq, model11J₅_apply]
      exact cr_eq_zero_z4 (by linarith [model11Z₄_rel (by linarith : γ + 3 - β ≠ 0)]) (Or.inr rfl)
    · rw [hp]; ext <;> simp [model11Reg_apply]
    · rw [hp]; ext <;> simp [model11Reg_apply, h3w]

theorem model11_table9_params {w β γ x_c z_c : ℝ} (hγ : 0 < γ) :
    (model11J₀.2 = 0 ∧ model11J₁.2 = 0 ∧
      model11Decel w β γ model11J₂.1 model11J₂.2 = (1 + 3 * w) / 2 ∧
      (model11Decel w β γ model11J₂.1 model11J₂.2 < 0 ↔ w < -(1 / 3)) ∧
      model11Decel w β γ model11J₃.1 model11J₃.2 = (1 - β) / 2 ∧
      (model11Decel w β γ model11J₃.1 model11J₃.2 < 0 ↔ 1 < β) ∧
      (β ≤ 3 → model11Decel w β γ (model11J₄ β γ).1 (model11J₄ β γ).2 = -1) ∧
      (β ≤ 3 → model11Decel (-1) β γ (model11J₅ β γ x_c).1 (model11J₅ β γ x_c).2 = -1) ∧
      (z_c ≠ 0 → model11Decel (-1) β γ (model11J₆ z_c).1 (model11J₆ z_c).2 = -1) ∧
      (β + 3 * w = 0 → model11Decel w β γ (model11J₇ x_c).1 (model11J₇ x_c).2 = (1 - β) / 2 ∧
        (model11Decel w β γ (model11J₇ x_c).1 (model11J₇ x_c).2 < 0 ↔ 1 < β))) ∧
    ((1 - model11J₀.1 = 1 ∧ model11J₀.1 = 0) ∧ (1 - model11J₁.1 = 0 ∧ model11J₁.1 = 1) ∧
      (1 - model11J₂.1 = 1 ∧ model11J₂.1 = 0) ∧ (1 - model11J₃.1 = 0 ∧ model11J₃.1 = 1) ∧
      (1 - (model11J₄ β γ).1 = 0 ∧ (model11J₄ β γ).1 = 1) ∧
      (1 - (model11J₅ β γ x_c).1 = 1 - x_c ∧ (model11J₅ β γ x_c).1 = x_c) ∧
      (1 - (model11J₆ z_c).1 = 1 ∧ (model11J₆ z_c).1 = 0) ∧
      (1 - (model11J₇ x_c).1 = 1 - x_c ∧ (model11J₇ x_c).1 = x_c)) := by
  have hfrac (hβ : β ≤ 3) :
      (β * model11Z₄ β γ + γ * (1 - model11Z₄ β γ)) / model11Z₄ β γ = 3 := by
    have hden : 0 < γ + 3 - β := by linarith
    have hz0 : model11Z₄ β γ ≠ 0 := by rw [model11Z₄_apply]; exact div_ne_zero hγ.ne' hden.ne'
    rw [div_eq_iff hz0]; linarith [model11Z₄_rel hden.ne']
  simp only [model11Decel_apply, model11J₀_def, model11J₁_def, model11J₂_def, model11J₃_def,
    model11J₄_apply, model11J₅_apply, model11J₆_apply, model11J₇_apply,
    mul_zero, sub_zero, sub_self, mul_one, div_one]
  refine ⟨⟨trivial, trivial, trivial, by constructor <;> intro <;> linarith, by ring,
    by constructor <;> intro <;> linarith,
    fun hβ ↦ by rw [hfrac hβ]; ring,
    fun hβ ↦ by rw [hfrac hβ]; ring,
    fun hz ↦ by field_simp [hz]; ring,
    fun h3w ↦ ?_⟩, by simp⟩
  have hβw : β = -3 * w := by linarith
  refine ⟨by rw [hβw]; ring, ?_⟩
  rw [show (1 + 3 * w * (1 - x_c) - (β + 0) * x_c) / 2 = (1 - β) / 2 by rw [hβw]; ring]
  constructor <;> intro <;> linarith

theorem model11Decel_model11J₁_tendsto_atBot {w β γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun z ↦ model11Decel w β γ 1 z) (𝓝[>] 0) atBot := by
  have hg : Tendsto (fun u ↦ model11Decel w β γ 1 (1 - u)) (𝓝[<] 1) atBot :=
    tendsto_atBot_1_sub (C₀ := 1 - β) (c := γ / 2) (half_pos hγ) fun u hu ↦ by
      rw [model11Decel_apply]
      have hz0 : 0 < 1 - u := sub_pos.mpr hu.2
      have hdiv : γ / 2 / (1 - u) ≤ γ * u / (1 - u) :=
        div_le_div_of_nonneg_right (by nlinarith [hu.1]) hz0.le
      have hsplit : (β * (1 - u) + γ * (1 - (1 - u))) / (1 - u) = β + γ * u / (1 - u) := by
        rw [sub_sub_cancel]; field_simp [hz0.ne']
      rw [hsplit]; linarith
  have h1 : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hmap : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h1.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz ↦ sub_lt_self 1 hz⟩
  simpa only [Function.comp_def, sub_sub_cancel] using hg.comp hmap

theorem model11_table9_jacobians (w β γ x_c z_c : ℝ) :
    (let M := !![γ, 0; 0, 0]; HasFDerivAt (model11Reg w β γ) (prodMatrixCLM M) model11J₀ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (γ : ℂ) ∨ μ = 0) ∧
    (let M := !![-γ, 0; 0, -(γ / 2)]; HasFDerivAt (model11Reg w β γ)
      (prodMatrixCLM M) model11J₁ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(-γ) ∨ μ = ↑(-(γ / 2))) ∧
    (let M := !![3 * w + β, 0; 0, -((3 / 2) * (1 + w))]; HasFDerivAt (model11Reg w β γ)
      (prodMatrixCLM M) model11J₂ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(3 * w + β) ∨ μ = ↑(-((3 / 2) * (1 + w)))) ∧
    (let M := !![-(3 * w + β), 0; 0, -((3 - β) / 2)]; HasFDerivAt (model11Reg w β γ)
      (prodMatrixCLM M) model11J₃ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ↑(-(3 * w + β)) ∨ μ = ↑(-((3 - β) / 2))) ∧
    (γ + 3 - β ≠ 0 → let z₄ := model11Z₄ β γ; let m₁₁ := -3 * (1 + w) * z₄
      let m₂₂ := (1 / 2) * z₄ * (1 - z₄) * (γ + 3 - β)
      let M := !![m₁₁, 0; -(3 / 2) * (1 + w) * z₄ ^ 2 * (1 - z₄), m₂₂]
      HasFDerivAt (model11Reg w β γ) (prodMatrixCLM M) (model11J₄ β γ) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = (m₂₂ : ℂ)) ∧
    (γ + 3 - β ≠ 0 → let z₄ := model11Z₄ β γ; let m₁₂ := -(x_c * (1 - x_c) * (γ + 3 - β))
      let m₂₂ := (1 / 2) * x_c * z₄ * (1 - z₄) * (γ + 3 - β)
      let M := !![0, m₁₂; 0, m₂₂]
      HasFDerivAt (model11Reg (-1) β γ) (prodMatrixCLM M) (model11J₅ β γ x_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = (m₂₂ : ℂ)) ∧
    (let m₁₁ := γ - (γ + 3 - β) * z_c
      let M := !![m₁₁, 0; -(1 / 2) * z_c * (1 - z_c) * m₁₁, 0]
      HasFDerivAt (model11Reg (-1) β γ) (prodMatrixCLM M) (model11J₆ z_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (m₁₁ : ℂ) ∨ μ = 0) ∧
    (β + 3 * w = 0 → let M := !![0, -(γ * x_c * (1 - x_c)); 0, -((3 - β) / 2)]
      HasFDerivAt (model11Reg w β γ) (prodMatrixCLM M) (model11J₇ x_c) ∧ ∀ μ : ℂ,
      (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = ↑(-((3 - β) / 2))) := by
  have hd (w' x z : ℝ) := (model11Reg_eq w' β γ).symm ▸ hasFDerivAt_creationReg
    (a := fun z ↦ z) (c := fun z ↦ β * z + γ * (1 - z)) (w := w') (x := x) (z := z)
    (hasDerivAt_id' z) (((hasDerivAt_id' z).const_mul β).add
      (((hasDerivAt_id' z).const_sub 1).const_mul γ))
  refine ⟨jac_tri_a10 (Or.inl rfl) model11J₀_def (hd w 0 0),
    jac_tri_a10 (Or.inl rfl) model11J₁_def (hd w 1 0),
    jac_tri_a10 (Or.inl rfl) model11J₂_def (hd w 0 1),
    jac_tri_a10 (Or.inl rfl) model11J₃_def (hd w 1 1),
    fun hden ↦ ?_, fun hden ↦ ?_,
    jac_tri_a10 (Or.inr rfl) (model11J₆_apply z_c) (hd (-1) 0 z_c),
    fun h3w ↦ ?_⟩
  · have hrel := model11Z₄_rel hden; set z₄ := model11Z₄ β γ
    exact jac_tri_a10 (Or.inr rfl) (model11J₄_apply β γ) (hd w 1 z₄)
      (by linear_combination hrel) (by ring)
      (by linear_combination (1 / 2) * z₄ * (1 - z₄) * hrel)
      (by linear_combination ((1 - 2 * z₄) / 2) * hrel)
  · have hrel := model11Z₄_rel hden; set z₄ := model11Z₄ β γ
    exact jac_tri_a10 (Or.inl rfl) (model11J₅_apply β γ x_c) (hd (-1) x_c z₄)
      (by linear_combination -(1 - 2 * x_c) * hrel) (by ring)
      (by linear_combination (1 / 2) * z₄ * (1 - z₄) * hrel)
      (by linear_combination ((1 - 2 * z₄) * x_c / 2) * hrel)
  · have hβ : β = -3 * w := by linarith
    exact jac_tri_a10 (Or.inl rfl) (model11J₇_apply x_c) (hd w x_c 1)
      (by rw [hβ]; ring) (by rw [hβ]; ring) (by rw [hβ]; ring) (by rw [hβ]; ring)

theorem model11_J₂_isLyapunovStableIn_of_eq {w β γ : ℝ} (h3w : 3 * w + β = 0)
    (hw : -1 < w) (hγ : 0 < γ) :
    IsLyapunovStableIn (model11Reg w β γ) unitSquare model11J₂ := by
  have hβ : β = -3 * w := by linarith
  subst hβ
  rw [isLyapunovStableIn_iff]
  refine ⟨by ext <;> simp [model11J₂_def, model11Reg_apply], by simp [model11J₂_def], fun ε hε ↦ ?_⟩
  let μ : ℝ := (3 / 16) * (1 + w)
  have hμ : 0 < μ := by dsimp [μ]; linarith
  have hw1 : 0 < 1 + w := by linarith
  let r₁ : ℝ := min (1 / 2) (3 * (1 + w) / (4 * γ))
  have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
  let δ : ℝ := min (min (ε / 2) r₁) (ε / (2 * (γ / μ + 1)))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hε) hr₁) (by positivity)
  have hδ_half : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_r₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_den : δ ≤ ε / (2 * (γ / μ + 1)) := min_le_right _ _
  refine ⟨δ, hδ, fun T hT γs hγs h0S h0 t ht ↦ ?_⟩
  have hsq : ∀ s ∈ Icc 0 T, γs s ∈ unitSquare := by
    have hγs' := hγs
    rw [model11Reg_eq] at hγs'
    exact (creationReg_wellPosed (by fun_prop) (by fun_prop) w).2.2 hγs' h0S
  simp only [model11J₂_def, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt,
    Prod.fst_sub, Prod.snd_sub] at h0
  have h1z_bar : ∀ s ∈ Icc 0 T, 1 - (γs s).2 ≤ 1 - (γs 0).2 :=
    noninc_Icc_of_le_barrier_a10
      (continuousOn_const.sub (continuous_snd.comp_continuousOn hγs.continuousOn))
      (fun s hs ↦ (d_snd_a10 (hγs.hasDerivWithinAt_Ici hs)).const_sub 1)
      (B := r₁) (by linarith [h0.2.1, hδ_r₁]) fun s hs hle ↦ by
        obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hsq s (Ico_subset_Icc_self hs))
        have hzs : 1 / 2 ≤ (γs s).2 := by linarith [hle.trans (min_le_left _ _)]
        have h1zs : 1 - (γs s).2 ≤ 3 * (1 + w) / (4 * γ) := hle.trans (min_le_right _ _)
        have hprod : (γ / 3) * (γs s).1 * (1 - (γs s).2) ≤ (1 + w) / 4 := by
          calc (γ / 3) * (γs s).1 * (1 - (γs s).2)
              ≤ (γ / 3) * 1 * (3 * (1 + w) / (4 * γ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hx1 (by positivity)) h1zs
                  (sub_nonneg.mpr hz1) (by positivity)
            _ = (1 + w) / 4 := by field_simp [hγ.ne']
        have hlin : (1 + w) / 4 ≤ (1 + w) * (γs s).2 - (γ / 3) * (γs s).1 * (1 - (γs s).2) := by
          nlinarith [show 0 < 1 + w by linarith]
        have hderiv : μ * (1 - (γs s).2) ≤ (model11Reg w (-3 * w) γ (γs s)).2 := by
          rw [model11Reg_apply]
          have heq : (3 / 2) * (γs s).2 * (1 - (γs s).2) * ((1 + w * (1 - (γs s).1)) * (γs s).2 -
              (γs s).1 / 3 * (-3 * w * (γs s).2 + γ * (1 - (γs s).2))) =
              ((3 / 2) * (γs s).2 * ((1 + w) * (γs s).2 - (γ / 3) * (γs s).1 * (1 - (γs s).2))) *
                (1 - (γs s).2) := by ring
          rw [heq]; dsimp [μ]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hz1)
        linarith [mul_nonneg hμ.le (sub_nonneg.mpr hz1)]
  have hV := noninc_Icc_a10
    ((continuous_fst.comp_continuousOn hγs.continuousOn).add
      (continuousOn_const.mul (continuousOn_const.sub (continuous_snd.comp_continuousOn
        hγs.continuousOn))))
    (fun s hs ↦ (d_fst_a10 (hγs.hasDerivWithinAt_Ici hs)).add
      (((d_snd_a10 (hγs.hasDerivWithinAt_Ici hs)).const_sub 1).const_mul (γ / μ)))
    (fun s hs ↦ by
      obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_unitSquare_iff.mp (hsq s (Ico_subset_Icc_self hs))
      have h1zs : 1 - (γs s).2 ≤ r₁ :=
        (h1z_bar s (Ico_subset_Icc_self hs)).trans (by linarith [h0.2.1, hδ_r₁])
      have hzs : 1 / 2 ≤ (γs s).2 := by linarith [h1zs.trans (min_le_left _ _)]
      have h1zs' : 1 - (γs s).2 ≤ 3 * (1 + w) / (4 * γ) := h1zs.trans (min_le_right _ _)
      have hprod : (γ / 3) * (γs s).1 * (1 - (γs s).2) ≤ (1 + w) / 4 := by
        calc (γ / 3) * (γs s).1 * (1 - (γs s).2)
            ≤ (γ / 3) * 1 * (3 * (1 + w) / (4 * γ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx1 (by positivity)) h1zs'
                (sub_nonneg.mpr hz1) (by positivity)
          _ = (1 + w) / 4 := by field_simp [hγ.ne']
      have hlin : (1 + w) / 4 ≤ (1 + w) * (γs s).2 - (γ / 3) * (γs s).1 * (1 - (γs s).2) := by
        nlinarith [show 0 < 1 + w by linarith]
      have hz_low : μ * (1 - (γs s).2) ≤ (model11Reg w (-3 * w) γ (γs s)).2 := by
        rw [model11Reg_apply]
        have heq : (3 / 2) * (γs s).2 * (1 - (γs s).2) * ((1 + w * (1 - (γs s).1)) * (γs s).2 -
            (γs s).1 / 3 * (-3 * w * (γs s).2 + γ * (1 - (γs s).2))) =
            ((3 / 2) * (γs s).2 * ((1 + w) * (γs s).2 - (γ / 3) * (γs s).1 * (1 - (γs s).2))) *
              (1 - (γs s).2) := by ring
        rw [heq]; dsimp [μ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hz1)
      have hx_up : (model11Reg w (-3 * w) γ (γs s)).1 ≤ γ * (1 - (γs s).2) := by
        rw [model11Reg_apply]; dsimp only
        have heq : (γs s).1 * (1 - (γs s).1) * (3 * w * (γs s).2 + (-3 * w) * (γs s).2 +
            γ * (1 - (γs s).2)) = (γs s).1 * (1 - (γs s).1) * (γ * (1 - (γs s).2)) := by ring
        have hxx : (γs s).1 * (1 - (γs s).1) ≤ 1 := by
          nlinarith [sq_nonneg (γs s).1]
        rw [heq]; nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hz1)]
      have hcancel : (γ / μ) * (μ * (1 - (γs s).2)) = γ * (1 - (γs s).2) := by
        field_simp [hμ.ne']
      have hmul := mul_le_mul_of_nonneg_left hz_low (div_nonneg hγ.le hμ.le)
      linarith) t ht
  obtain ⟨hxt0, _, _, hzt1⟩ := mem_unitSquare_iff.mp (hsq t ht)
  change (γs t).1 + (γ / μ) * (1 - (γs t).2) ≤ (γs 0).1 + (γ / μ) * (1 - (γs 0).2) at hV
  have h1zt_lt : 1 - (γs t).2 < ε := by
    linarith [h1z_bar t ht, h0.2.1, hδ_half, half_lt_self hε]
  have hxt_lt : (γs t).1 < ε := by
    have h0x : (γs 0).1 < ε / (2 * (γ / μ + 1)) := by linarith [h0.1.2, hδ_den]
    have h0z : 1 - (γs 0).2 < ε / (2 * (γ / μ + 1)) := by linarith [h0.2.1, hδ_den]
    have hnn : 0 ≤ (γ / μ) * (1 - (γs t).2) :=
      mul_nonneg (div_nonneg hγ.le hμ.le) (sub_nonneg.mpr hzt1)
    have hcomb : (γs 0).1 + (γ / μ) * (1 - (γs 0).2) ≤ (γ / μ + 1) * (ε / (2 * (γ / μ + 1))) := by
      nlinarith [div_nonneg hγ.le hμ.le]
    have hsimp : (γ / μ + 1) * (ε / (2 * (γ / μ + 1))) = ε / 2 := by
      have : γ / μ + 1 ≠ 0 := by positivity
      field_simp [this]
    linarith [half_lt_self hε]
  rw [model11J₂_def, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
  exact ⟨by rw [Prod.fst_sub, sub_zero, abs_of_nonneg hxt0]; exact hxt_lt,
    by simp only [Prod.snd_sub, Real.norm_eq_abs]; rw [abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hzt1)]; exact h1zt_lt⟩

theorem model11_table9_stability (w β γ x_c z_c : ℝ) :
    (0 < γ → ¬ IsLyapunovStableIn (model11Reg w β γ) unitSquare model11J₀) ∧
    (0 < γ → IsLocallyAsymptoticallyStable (model11Reg w β γ) model11J₁) ∧
    (3 * w + β < 0 → -1 < w → IsLocallyAsymptoticallyStable (model11Reg w β γ) model11J₂) ∧
    (3 * w + β ≤ 0 → -1 < w → 0 < γ →
      IsLyapunovStableIn (model11Reg w β γ) unitSquare model11J₂) ∧
    (0 < 3 * w + β ∨ w < -1 → ¬ IsLyapunovStableIn (model11Reg w β γ) unitSquare model11J₂) ∧
    (0 < 3 * w + β → β < 3 → IsLocallyAsymptoticallyStable (model11Reg w β γ) model11J₃) ∧
    ((3 * w + β < 0 ∨ (0 < γ ∧ 3 ≤ β)) →
      ¬ IsLyapunovStableIn (model11Reg w β γ) unitSquare model11J₃) ∧
    (β < 3 → 0 < γ →
      ¬ IsLyapunovStableIn (model11Reg w β γ) unitSquare (model11J₄ β γ) ∧
        ¬ IsLyapunovStable (model11Reg w β γ) (model11J₄ β γ)) ∧
    (β < 3 → 0 < γ → 0 < x_c → x_c ≤ 1 →
      ¬ IsLyapunovStableIn (model11Reg (-1) β γ) unitSquare (model11J₅ β γ x_c) ∧
        ¬ IsLyapunovStable (model11Reg (-1) β γ) (model11J₅ β γ x_c)) ∧
    (γ - (γ + 3 - β) * z_c < 0 → IsLyapunovStable (model11Reg (-1) β γ) (model11J₆ z_c)) ∧
    (0 < γ - (γ + 3 - β) * z_c → z_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model11Reg (-1) β γ) unitSquare (model11J₆ z_c)) ∧
    (β + 3 * w = 0 → β < 3 → IsLyapunovStable (model11Reg w β γ) (model11J₇ x_c)) ∧
    (β + 3 * w = 0 → 3 < β → x_c ∈ Icc 0 1 →
      ¬ IsLyapunovStableIn (model11Reg w β γ) unitSquare (model11J₇ x_c)) := by
  have hj := model11_table9_jacobians w β γ x_c z_c
  have hca : ContDiff ℝ 1 (fun z : ℝ ↦ z) := by fun_prop
  have hcc : ContDiff ℝ 1 (fun z : ℝ ↦ β * z + γ * (1 - z)) := by fun_prop
  refine ⟨fun hγ ↦ (model11Reg_eq w β γ).symm ▸ model11J₀_def.symm ▸
      (cr_chetaev_x hca hcc false ⟨le_rfl, zero_le_one⟩ (by simpa using hγ)).1,
    fun hγ ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model11J₁_def]) hj.2.1.1
      (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith),
    fun h1 h2 ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model11J₂_def]) hj.2.2.1.1
      (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith),
    fun h1 hw hγ ↦ ?_,
    fun h ↦ (model11Reg_eq w β γ).symm ▸ model11J₂_def.symm ▸ h.elim
      (fun _ ↦ (cr_chetaev_x hca hcc false ⟨zero_le_one, le_rfl⟩
        (by simp only [Bool.false_eq_true, ↓reduceIte, mul_one, sub_self, mul_zero,
          add_zero, one_mul]; linarith)).1)
      (fun _ ↦ (cr_chetaev_z hca hcc true ⟨le_rfl, zero_le_one⟩
        (by simp only [↓reduceIte, sub_self, mul_zero, add_zero, zero_div,
          sub_zero]; linarith)).1),
    fun h1 h2 ↦ isLocallyAsymptoticallyStable_of_diag_neg (by simp [model11J₃_def]) hj.2.2.2.1.1
      (Or.inl rfl) (by dsimp; linarith) (by dsimp; linarith),
    fun h ↦ ?_, fun hβ hγ ↦ ?_, fun hβ hγ hx0 hx1 ↦ ?_,
    fun hneg ↦ (model11Reg_eq (-1) β γ).symm ▸ (model11J₆_apply z_c).symm ▸
      cr_center_0z hca.continuous hcc.continuous (by linarith),
    fun hpos hz ↦ (model11Reg_eq (-1) β γ).symm ▸ (model11J₆_apply z_c).symm ▸
      (cr_chetaev_x hca hcc false hz
        (by simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; linarith)).1,
    fun h3w hβ ↦ ?_,
    fun h3w hβ hx ↦ (model11Reg_eq w β γ).symm ▸ (model11J₇_apply x_c).symm ▸
      (cr_chetaev_z hca hcc true hx (by
        rw [show β = -3 * w by linarith]
        simp only [↓reduceIte, sub_self, mul_zero, add_zero]; linarith)).1⟩
  · rcases h1.lt_or_eq with hlt | heq
    · exact ((isLyapunovStableIn_univ_iff.mpr (isLocallyAsymptoticallyStable_of_diag_neg
        (by simp [model11J₂_def]) hj.2.2.1.1 (Or.inl rfl) (by dsimp; linarith)
        (by dsimp; linarith)).isLyapunovStable).mono_set (subset_univ _)
        (by rw [model11J₂_def, mem_unitSquare_iff]; norm_num))
    · exact model11_J₂_isLyapunovStableIn_of_eq heq hw hγ
  · rcases h with h1 | ⟨hγ, hβ⟩
    · exact (model11Reg_eq w β γ).symm ▸ model11J₃_def.symm ▸
        (cr_chetaev_x hca hcc true ⟨zero_le_one, le_rfl⟩
          (by simp only [↓reduceIte, mul_one, sub_self, mul_zero, add_zero]; linarith)).1
    · let g : ℝ → ℝ := fun z ↦ (1 / 2) * z * (1 - z) * (3 * z - (β * z + γ * (1 - z)))
      have hg : LocallyLipschitzOn univ g :=
        locallyLipschitzOn_univ_of_contDiff (by dsimp [g]; fun_prop)
      rw [model11J₃_def]
      refine not_isLyapunovStableIn_edge_z_sub (r₀ := 1 / 2) (by norm_num) hg
        (fun z ↦ by ext <;> simp only [model11Reg_apply, g] <;> ring)
        (fun z hz_cb hz_lt ↦ ?_) (fun δ hδ ↦ ?_)
      · rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_sub_comm,
          abs_of_pos (sub_pos.mpr hz_lt)] at hz_cb
        have hz_pos : 0 < z := by linarith
        have h1z : 0 < 1 - z := sub_pos.mpr hz_lt
        have hneg : 3 * z - (β * z + γ * (1 - z)) < 0 := by
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 3 - β ≤ 0) hz_pos.le]
        dsimp only [g]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hz_pos) h1z) hneg
      · let d := min (δ / 2) (1 / 2)
        have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
        refine ⟨1 - d, ?_, ?_, by linarith⟩
        · rw [mem_ball_iff_norm, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        · rw [mem_unitSquare_iff]
          exact ⟨zero_le_one, le_rfl, by linarith [min_le_right (δ / 2) (1 / 2)], by linarith⟩
  · have hden : 0 < γ + 3 - β := by linarith
    have hm := model11Z₄_mem_Ioo hβ hγ
    rw [model11Reg_eq, model11J₄_apply]
    refine cr_instab_edge_z_add hm zero_lt_one hca hcc fun z hz ↦ ?_
    have hrel := model11Z₄_rel hden.ne'
    have hfac : 3 * z - (β * z + γ * (1 - z)) = (γ + 3 - β) * (z - model11Z₄ β γ) := by
      linear_combination hrel
    rw [hfac]; exact mul_pos hden (sub_pos.mpr hz.1)
  · have hden : 0 < γ + 3 - β := by linarith
    have hm := model11Z₄_mem_Ioo hβ hγ
    let r₀ := min (x_c / 2) (min (model11Z₄ β γ / 2) ((1 - model11Z₄ β γ) / 2))
    have hr₀ : 0 < r₀ :=
      lt_min (half_pos hx0) (lt_min (half_pos hm.1) (half_pos (sub_pos.mpr hm.2)))
    have hinst : ¬ IsLyapunovStableIn (model11Reg (-1) β γ) unitSquare
        (model11J₅ β γ x_c) := by
      rw [model11J₅_apply]
      refine not_isLyapunovStableIn_chetaev_z_add isOpen_univ hr₀ (subset_univ _)
        (model11Reg_wellPosed (-1) β γ).2.1 (fun p hp_cb hp_gt ↦ ?_) (fun δ hδ ↦ ?_)
      · rw [mem_closedBall_iff_norm] at hp_cb
        have hp1 : |p.1 - x_c| ≤ r₀ := (le_max_left _ _).trans hp_cb
        have hp2 : |p.2 - model11Z₄ β γ| ≤ r₀ := (le_max_right _ _).trans hp_cb
        have hxp : 0 < p.1 := by linarith [(abs_le.mp (hp1.trans (min_le_left _ _))).1]
        have hzp : 0 < p.2 := by
          linarith [(abs_le.mp (hp2.trans ((min_le_right _ _).trans (min_le_left _ _)))).1, hm.1]
        have hzl : p.2 < 1 := by
          linarith [(abs_le.mp (hp2.trans ((min_le_right _ _).trans (min_le_right _ _)))).2]
        have hrel := model11Z₄_rel hden.ne'
        rw [model11Reg_apply]
        have heq : (3 / 2) * p.2 * (1 - p.2) * ((1 + -1 * (1 - p.1)) * p.2 -
            p.1 / 3 * (β * p.2 + γ * (1 - p.2))) =
            (1 / 2) * p.1 * p.2 * (1 - p.2) * ((γ + 3 - β) * (p.2 - model11Z₄ β γ)) := by
          linear_combination (1 / 2) * p.1 * p.2 * (1 - p.2) * hrel
        rw [heq]; positivity [sub_pos.mpr hzl, sub_pos.mpr hp_gt]
      · let d := min (δ / 2) (r₀ / 2)
        have hd : 0 < d := lt_min (half_pos hδ) (half_pos hr₀)
        have hr₀_le : r₀ ≤ (1 - model11Z₄ β γ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hd_le : d ≤ (1 - model11Z₄ β γ) / 4 := by
          linarith [min_le_right (δ / 2) (r₀ / 2), hr₀_le]
        refine ⟨(x_c, model11Z₄ β γ + d), ⟨?_, ?_⟩, by dsimp; linarith⟩
        · rw [mem_ball_iff_norm]; change max |x_c - x_c| |model11Z₄ β γ + d - _| < δ
          rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hd]
          exact max_lt hδ ((min_le_left _ _).trans_lt (half_lt_self hδ))
        · rw [mem_unitSquare_iff]
          exact ⟨hx0.le, hx1, (hm.1.trans (by linarith)).le, by linarith [hm.2]⟩
    exact ⟨hinst, not_isLyapunovStable_of_not_isLyapunovStableIn
      (mem_unitSquare_iff.mpr ⟨hx0.le, hx1, hm.1.le, hm.2.le⟩) hinst⟩
  · have hβ_eq : β = -3 * w := by linarith
    subst hβ_eq; rw [model11J₇_apply]
    exact center_z_stable_a10 (q₁ := fun p ↦ -(γ * p.1 * (1 - p.1)))
      (gz := fun p ↦ (3 / 2) * p.2 * ((1 + w) * p.2 - (γ / 3) * p.1 * (1 - p.2)))
      (by ext <;> simp [model11Reg_apply]) (by dsimp; linarith)
      (fun p ↦ by simp only [model11Reg_apply]; ring)
      (fun p ↦ by simp only [model11Reg_apply]; ring)

end Papers.arxiv_2502_03256
