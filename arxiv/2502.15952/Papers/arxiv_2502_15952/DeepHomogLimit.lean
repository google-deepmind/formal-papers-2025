module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.DeepHomogPerturb
public import Papers.arxiv_2502_15952.TwoHomogLimit

/-!
# Existence and Global ODE Structure of the Deep Escaped Limiting Flow (`L > 2`)

Formalization of Lemma `\label{lim_exists_Lhm}` and the global two-sided gradient-flow properties
of `escapeLimitDeepHomog` from Section 3.2 and Appendix C of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `escapeLimitDeepHomog`: limiting escaped trajectory
  $\mathbf{p}(t) = \lim_{\delta \to 0^+} \bm{\psi}(t + \delta^{-(L-2)} / (L(L-2)\mathcal{N}(w_*)),
  \delta w_*)$.
* `lim_exists_deepHomog_on`, `lim_exists_deepHomog`: Cauchy rate $C\delta_2$, uniform convergence
  to `escapeLimitDeepHomog`, and strict loss drop $\mathcal{L}(\mathbf{p}(0)) \le \mathcal{L}(0) -
  \eta$.
* `escapeLimitDeepHomog_isGlobalODESol`, `escapeLimitDeepHomog_eq_gfSol`,
  `escapeLimitDeepHomog_ne_zero_and_loss_le`: global two-sided gradient flow property and
  non-origin invariance of $\mathbf{p}(t)$.

## Source correspondence

* `sample.tex`:
  - Eq. (`p(t)` def. for `L > 2`): `escapeLimitDeepHomog`.
  - Lem. `\label{lim_exists_Lhm}`: `lim_exists_deepHomog_on`, `lim_exists_deepHomog`.
  - Key properties (`main_thm_Lhm`): `escapeLimitDeepHomog_isGlobalODESol`,
    `escapeLimitDeepHomog_eq_gfSol`, `escapeLimitDeepHomog_ne_zero_and_loss_le`.

## Formalization Notes

* Lemma `\label{lim_exists_Lhm}` (line 1956) references `main_thm_2hm` instead of `main_thm_Lhm`,
  and lines 2029/2035/2039 contain minor exponent and constant slips (`B₁`/`B₂`, `δ`/`ε`).
* Global gradient-flow existence and boundedness for `L > 2` assume each training loss term
  `p ↦ ℓ p (y i)` is bounded below (`hbdd`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogLimit

variable {d k n : ℕ}

/-- Limiting escaped gradient-flow trajectory for $L > 2$:
`p(t) := lim_{δ → 0⁺} gfSol H x y ℓ (δ • w_*) (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * N(w_*)))`.
-/
noncomputable def escapeLimitDeepHomog
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) (L : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) (t : ℝ) : EuclideanSpace ℝ (Fin k) :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
    gfSol H x y ℓ (δ • wstar)
      (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))

theorem escapeLimitDeepHomog_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) (L : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    escapeLimitDeepHomog H L x y ℓ wstar t =
      limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar)
          (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))) := rfl

/-- Uniform version of **Lemma `lim_exists_Lhm`** on `[-Ttilde, Ttilde]`: gives the Cauchy bound
`C * δ₂`, uniform convergence to `escapeLimitDeepHomog`, uniform approximation error `C * δ`, and
a uniform loss drop `η > 0` at `t = 0`. -/
theorem lim_exists_deepHomog_on
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) (Ttilde : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ η > (0 : ℝ),
      (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ → ∀ t ∈ Icc (-Ttilde) Ttilde,
        ‖gfSol H x y ℓ (δ₁ • wstar)
            (t + (1 / δ₁ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) -
            gfSol H x y ℓ (δ₂ • wstar)
              (t + (1 / δ₂ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))‖ ≤
          C * δ₂) ∧
      (∀ t : ℝ, Tendsto (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar)
          (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)))
        (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitDeepHomog H L x y ℓ wstar t))) ∧
      (∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
        ‖escapeLimitDeepHomog H L x y ℓ wstar t -
            gfSol H x y ℓ (δ • wstar)
              (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))‖ ≤
          C * δ) ∧
      trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) ≤
        trainingLoss H x y ℓ 0 - η := by
  let N := neuralCorrelation H x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  let rstar : ℝ := L * (L - 2) * N wstar
  have hrstar_pos : 0 < rstar := by positivity
  obtain ⟨γ₁, hγ₁, hcone1⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  obtain ⟨γ₂, hγ₂, hcone2⟩ := ncf_cone_one_sided_lipschitz_gt_two hH hL x y ℓ hkkt hNpos
  let γ : ℝ := min γ₁ (min γ₂ 1)
  have hγ : 0 < γ := lt_min hγ₁ (lt_min hγ₂ one_pos)
  have hγ1_le : γ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨β, hβ, hβ_bd⟩ := norm_lossResidual_le hH hℓ x
  let B₂ : ℝ := β / (2 * L * N wstar)
  have hB₂_pos : 0 < B₂ := by positivity
  let C₁ : ℝ := B₂ + 1
  have hC₁ : 0 < C₁ := by positivity
  have hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      N u ≤ N wstar := fun u hu hc ↦ by
    have h1 := (hcone1 u hu (hc.trans' (sub_le_sub_left (min_le_left _ _) 1))).2.2
    have hsq : 0 ≤ (Δ / 4) * ‖u - wstar‖ ^ 2 := mul_nonneg (by linarith [hkkt.2.1]) (sq_nonneg _)
    linarith
  have hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        ⟪∇ N (t₁ • u) - ∇ N (t₂ • wstar), t₁ • u - t₂ • wstar⟫_ℝ ≤
          L * (L - 1) * N wstar * t₂ ^ (L - 2) * ‖t₁ • u - t₂ • wstar‖ ^ 2 :=
    fun u hu hc t₁ t₂ ht₁ ht₁₂ ↦
      hcone2 u hu (hc.trans' (sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) 1))
        t₁ t₂ ht₁ ht₁₂
  have hcone_match : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → B₂ * δ₂ ^ L < γ →
      let T_cap : ℝ := (1 - (δ₁ / δ₂) ^ (L - 2)) / rstar
      let t_cap : ℝ := T_cap / δ₁ ^ (L - 2)
      0 ≤ t_cap ∧
        ‖gfSol H x y ℓ (δ₁ • wstar) t_cap‖ ≤ δ₂ ∧
        ‖gfSol H x y ℓ (δ₁ • wstar) t_cap - δ₂ • wstar‖ ≤ B₂ * δ₂ ^ (L + 1) := by
    intro δ₁ δ₂ hδ₁ hδ₁₂ hsmall_2 T_cap t_cap
    have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ₁₂
    have hT_cap_nn : 0 ≤ T_cap := by
      have hratio : (δ₁ / δ₂) ^ (L - 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hδ₁.le hδ₂.le) ((div_le_one hδ₂).mpr hδ₁₂) hLm2_pos.le
      exact div_nonneg (sub_nonneg.mpr hratio) hrstar_pos.le
    have hδLm2_pos : 0 < δ₁ ^ (L - 2) := Real.rpow_pos_of_pos hδ₁ _
    have ht_cap_nn : 0 ≤ t_cap := div_nonneg hT_cap_nn hδLm2_pos.le
    have hdw_ne : δ₁ • wstar ≠ 0 := smul_ne_zero hδ₁.ne' (norm_ne_zero_iff.mp (by linarith))
    have hdw_norm : ‖δ₁ • wstar‖ = δ₁ := by
      rw [norm_smul, Real.norm_of_nonneg hδ₁.le, hwstar, mul_one]
    have hdw_norm_le : ‖δ₁ • wstar‖ ≤ δ₁ * (1 : ℝ) ^ (1 / (L - 2)) := by
      rw [hdw_norm, Real.one_rpow, mul_one]
    have hdw_cone : 1 - γ < ⟪wstar, ‖δ₁ • wstar‖⁻¹ • (δ₁ • wstar)⟫_ℝ := by
      have h1 : ‖δ₁ • wstar‖⁻¹ • (δ₁ • wstar) = wstar := by
        rw [hdw_norm, smul_smul, inv_mul_cancel₀ hδ₁.ne', one_smul]
      rw [h1, real_inner_self_eq_norm_sq, hwstar, one_pow]
      linarith only [hγ]
    have hden_eq : 1 - T_cap * (1 * L * (L - 2) * N wstar) = (δ₁ / δ₂) ^ (L - 2) := by
      have hid : T_cap * (1 * L * (L - 2) * N wstar) = 1 - (δ₁ / δ₂) ^ (L - 2) := by
        dsimp [T_cap, rstar]
        have hNne : N wstar ≠ 0 := hNpos.ne'
        field_simp [hL_pos.ne', hLm2_pos.ne', hNne]
      rw [hid]; ring
    have hT_lt : T_cap * (1 * L * (L - 2) * N wstar) < 1 := by
      have hpos : 0 < (δ₁ / δ₂) ^ (L - 2) := Real.rpow_pos_of_pos (div_pos hδ₁ hδ₂) _
      linarith
    have hmax1 : gfMaxTime H x y ℓ (δ₁ • wstar) = ⊤ :=
      gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ₁ • wstar)
    have hpow_den : (1 - T_cap * (1 * L * (L - 2) * N wstar)) ^ (L / (L - 2)) =
        (δ₁ / δ₂) ^ L := by
      rw [hden_eq, ← Real.rpow_mul (div_nonneg hδ₁.le hδ₂.le)]
      congr 1; field_simp [hLm2_pos.ne']
    have hsmall :
        (‖δ₁⁻¹ • (δ₁ • wstar) - (1 : ℝ) ^ (1 / (L - 2)) • wstar‖ +
            β * (1 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ₁ ^ L) <
          γ * (1 : ℝ) ^ (1 / (L - 2)) *
            (1 - T_cap * (1 * L * (L - 2) * N wstar)) ^ (L / (L - 2)) := by
      rw [inv_smul_smul₀ hδ₁.ne', Real.one_rpow, one_smul, sub_self, norm_zero, zero_add,
        Real.one_rpow, mul_one, mul_one, hpow_den, Real.div_rpow hδ₁.le hδ₂.le]
      change B₂ * δ₁ ^ L < γ * (δ₁ ^ L / δ₂ ^ L)
      have hpos_ratio : 0 < δ₁ ^ L / δ₂ ^ L :=
        div_pos (Real.rpow_pos_of_pos hδ₁ L) (Real.rpow_pos_of_pos hδ₂ L)
      have hmul := mul_lt_mul_of_pos_right hsmall_2 hpos_ratio
      have h1 : B₂ * δ₂ ^ L * (δ₁ ^ L / δ₂ ^ L) = B₂ * δ₁ ^ L := by
        field_simp [(Real.rpow_pos_of_pos hδ₂ L).ne']
      rwa [h1] at hmul
    have hcomp := deepHomog_cone_comparison hH hL hℓ x hkkt hNpos hγ hγ1_le hN_cone hinn_cone
      hβ hβ_bd hdw_ne hδ₁ le_rfl hT_cap_nn hT_lt (hmax1 ▸ WithTop.coe_lt_top _) hdw_cone
      hdw_norm_le hsmall T_cap ⟨hT_cap_nn, le_rfl⟩
    have hrad_eq : (1 / (1 - T_cap * (1 * L * (L - 2) * N wstar))) ^ (1 / (L - 2)) = δ₂ / δ₁ := by
      rw [hden_eq, one_div, ← Real.inv_rpow (div_nonneg hδ₁.le hδ₂.le), inv_div,
        ← Real.rpow_mul (div_nonneg hδ₂.le hδ₁.le), mul_one_div_cancel hLm2_pos.ne', Real.rpow_one]
    have hnorm_le : ‖gfSol H x y ℓ (δ₁ • wstar) t_cap‖ ≤ δ₂ := by
      have h1 := hcomp.2.1
      dsimp only at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ₁.le), hrad_eq] at h1
      calc ‖gfSol H x y ℓ (δ₁ • wstar) t_cap‖
          = δ₁ * (δ₁⁻¹ * ‖gfSol H x y ℓ (δ₁ • wstar) t_cap‖) := by field_simp [hδ₁.ne']
        _ ≤ δ₁ * (δ₂ / δ₁) := mul_le_mul_of_nonneg_left h1 hδ₁.le
        _ = δ₂ := by field_simp [hδ₁.ne']
    have hdiff_le : ‖gfSol H x y ℓ (δ₁ • wstar) t_cap - δ₂ • wstar‖ ≤ B₂ * δ₂ ^ (L + 1) := by
      have h2 := hcomp.2.2
      dsimp only at h2
      rw [inv_smul_smul₀ hδ₁.ne', Real.one_rpow, one_smul, sub_self, norm_zero, zero_add,
        Real.one_rpow, hrad_eq, hden_eq, ← Real.rpow_mul (div_nonneg hδ₁.le hδ₂.le),
        show (L - 2) * ((L + 1) / (L - 2)) = L + 1 by field_simp [hLm2_pos.ne'],
        Real.div_rpow hδ₁.le hδ₂.le, mul_one] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 hδ₁.le
      have hlhs : δ₁ * ‖δ₁⁻¹ • gfSol H x y ℓ (δ₁ • wstar) t_cap - (δ₂ / δ₁) • wstar‖ =
          ‖gfSol H x y ℓ (δ₁ • wstar) t_cap - δ₂ • wstar‖ := by
        calc δ₁ * ‖δ₁⁻¹ • gfSol H x y ℓ (δ₁ • wstar) t_cap - (δ₂ / δ₁) • wstar‖
            = ‖δ₁ • (δ₁⁻¹ • gfSol H x y ℓ (δ₁ • wstar) t_cap - (δ₂ / δ₁) • wstar)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hδ₁.le]
          _ = ‖gfSol H x y ℓ (δ₁ • wstar) t_cap - δ₂ • wstar‖ := by
                rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hδ₁.ne',
                  mul_div_cancel₀ _ hδ₁.ne', one_smul]
      have hpow_d1 : δ₁ * δ₁ ^ L = δ₁ ^ (L + 1) := by
        rw [Real.rpow_add hδ₁, Real.rpow_one, mul_comm]
      have hrhs : δ₁ * (B₂ * δ₁ ^ L / (δ₁ ^ (L + 1) / δ₂ ^ (L + 1))) = B₂ * δ₂ ^ (L + 1) := by
        rw [div_div_eq_mul_div]
        calc δ₁ * (B₂ * δ₁ ^ L * δ₂ ^ (L + 1) / δ₁ ^ (L + 1))
            = B₂ * (δ₁ * δ₁ ^ L) * δ₂ ^ (L + 1) / δ₁ ^ (L + 1) := by ring
          _ = B₂ * δ₁ ^ (L + 1) * δ₂ ^ (L + 1) / δ₁ ^ (L + 1) := by rw [hpow_d1]
          _ = B₂ * δ₂ ^ (L + 1) := by field_simp [(Real.rpow_pos_of_pos hδ₁ (L + 1)).ne']
      rwa [hlhs, hrhs] at hmul
    exact ⟨ht_cap_nn, hnorm_le, hdiff_le⟩
  have hcauchy_T : ∀ Tbar : ℝ, 0 ≤ Tbar →
      ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ → ∀ t ∈ Icc (-Tbar) Tbar,
          ‖gfSol H x y ℓ (δ₁ • wstar) (t + (1 / δ₁ ^ (L - 2)) / rstar) -
              gfSol H x y ℓ (δ₂ • wstar) (t + (1 / δ₂ ^ (L - 2)) / rstar)‖ ≤ C * δ₂) :=
    fun Tbar _ ↦ by
      obtain ⟨C, hC, δ_u, hδ_u, hunif⟩ :=
        init_dl3_deepHomog_uniform hH hL hℓ hbdd x hkkt hNpos hC₁ Tbar
      let δ_cone : ℝ := (γ / B₂) ^ L⁻¹
      let δ_time : ℝ := (1 / (max Tbar 0 * rstar + 1)) ^ (1 / (L - 2))
      let δ₀ : ℝ := min δ_u (min δ_cone δ_time)
      have hδ₀ : 0 < δ₀ := by positivity
      refine ⟨C, hC, δ₀, hδ₀, fun δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ t ht ↦ ?_⟩
      have hsmall2 : B₂ * δ₂ ^ L < γ := by
        have hlt : δ₂ < δ_cone := hδ₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hpow := Real.rpow_lt_rpow (hδ₁.trans_le hδ₁₂).le hlt hL_pos
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at hpow
        calc B₂ * δ₂ ^ L < B₂ * (γ / B₂) := mul_lt_mul_of_pos_left hpow hB₂_pos
          _ = γ := mul_div_cancel₀ _ hB₂_pos.ne'
      obtain ⟨ht_cap_nn, _, ha_diff_raw⟩ := hcone_match δ₁ δ₂ hδ₁ hδ₁₂ hsmall2
      have ha_diff :
          ‖gfSol H x y ℓ (δ₁ • wstar)
                (((1 - (δ₁ / δ₂) ^ (L - 2)) / rstar) / δ₁ ^ (L - 2)) - δ₂ • wstar‖ ≤
              C₁ * δ₂ ^ (L + 1) := by
        have hC₁_ge : B₂ ≤ C₁ := by dsimp [C₁]; linarith
        exact ha_diff_raw.trans
          (mul_le_mul_of_nonneg_right hC₁_ge (Real.rpow_nonneg (hδ₁.trans_le hδ₁₂).le _))
      have ht_shift_nn : 0 ≤ t + (1 / δ₂ ^ (L - 2)) / rstar := by
        have hlt : δ₂ < δ_time := hδ₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hpow := Real.rpow_lt_rpow (hδ₁.trans_le hδ₁₂).le hlt hLm2_pos
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at hpow
        have hinv : max Tbar 0 * rstar + 1 < 1 / δ₂ ^ (L - 2) := by
          rw [lt_div_iff₀ (Real.rpow_pos_of_pos (hδ₁.trans_le hδ₁₂) _)]
          rw [lt_div_iff₀ (by positivity)] at hpow
          linarith
        have h1 : max Tbar 0 < (1 / δ₂ ^ (L - 2)) / rstar := by
          rw [lt_div_iff₀ hrstar_pos]; linarith
        linarith [ht.1, le_max_left Tbar (0 : ℝ)]
      have hsum_eq :
          ((1 - (δ₁ / δ₂) ^ (L - 2)) / rstar) / δ₁ ^ (L - 2) +
              (t + (1 / δ₂ ^ (L - 2)) / rstar) =
            t + (1 / δ₁ ^ (L - 2)) / rstar := by
        rw [Real.div_rpow hδ₁.le (hδ₁.trans_le hδ₁₂).le]
        field_simp [hrstar_pos.ne', (Real.rpow_pos_of_pos hδ₁ (L - 2)).ne',
          (Real.rpow_pos_of_pos (hδ₁.trans_le hδ₁₂) (L - 2)).ne']
        ring
      have hmax1 : gfMaxTime H x y ℓ (δ₁ • wstar) = ⊤ :=
        gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ₁ • wstar)
      have hsh := (gfSol_shift hH hℓ x (δ₁ • wstar) ht_cap_nn ht_shift_nn
        (hmax1 ▸ WithTop.coe_lt_top _)).2
      rw [hsum_eq] at hsh
      rw [hsh]
      exact hunif δ₂ ⟨hδ₁.trans_le hδ₁₂, hδ₂.trans_le (min_le_left _ _)⟩ _ ha_diff t ht
  have htend : ∀ t : ℝ, Tendsto (fun δ : ℝ ↦
      gfSol H x y ℓ (δ • wstar) (t + (1 / δ ^ (L - 2)) / rstar))
      (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitDeepHomog H L x y ℓ wstar t)) := fun t ↦ by
    obtain ⟨Ct, hCt, δt, hδt, hcau⟩ := hcauchy_T |t| (abs_nonneg t)
    have hmem_t : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    have hcau_fil : Cauchy (Filter.map (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar) (t + (1 / δ ^ (L - 2)) / rstar)) (𝓝[>] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      let δ_eps : ℝ := min δt (ε / (Ct + 1))
      have hδ_eps : 0 < δ_eps := lt_min hδt (div_pos hε (by positivity))
      refine ⟨_, Filter.image_mem_map (Ioo_mem_nhdsGT hδ_eps), fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      rcases hx₁ with ⟨δ₁, hδ₁_mem, rfl⟩
      rcases hx₂ with ⟨δ₂, hδ₂_mem, rfl⟩
      rw [dist_eq_norm]
      rcases le_total δ₁ δ₂ with hle | hle
      · have h1 := hcau δ₁ δ₂ hδ₁_mem.1 hle (hδ₂_mem.2.trans_le (min_le_left _ _)) t hmem_t
        have h2 : Ct * δ₂ < Ct * (ε / (Ct + 1)) :=
          mul_lt_mul_of_pos_left (hδ₂_mem.2.trans_le (min_le_right _ _)) hCt
        have h3 : Ct * (ε / (Ct + 1)) < ε := by
          calc Ct * (ε / (Ct + 1)) = (Ct / (Ct + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity : (0 : ℝ) < Ct + 1)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact h1.trans_lt (h2.trans h3)
      · rw [norm_sub_rev]
        have h1 := hcau δ₂ δ₁ hδ₂_mem.1 hle (hδ₁_mem.2.trans_le (min_le_left _ _)) t hmem_t
        have h2 : Ct * δ₁ < Ct * (ε / (Ct + 1)) :=
          mul_lt_mul_of_pos_left (hδ₁_mem.2.trans_le (min_le_right _ _)) hCt
        have h3 : Ct * (ε / (Ct + 1)) < ε := by
          calc Ct * (ε / (Ct + 1)) = (Ct / (Ct + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity : (0 : ℝ) < Ct + 1)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact h1.trans_lt (h2.trans h3)
    obtain ⟨p_t, hp_t⟩ := CompleteSpace.complete hcau_fil
    exact tendsto_nhds_limUnder ⟨p_t, hp_t⟩
  obtain ⟨C, hC, δ₀, hδ₀, hcau_unif⟩ := hcauchy_T (max Ttilde 0) (le_max_right _ _)
  have hcau_sub : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ → ∀ t ∈ Icc (-Ttilde) Ttilde,
      ‖gfSol H x y ℓ (δ₁ • wstar) (t + (1 / δ₁ ^ (L - 2)) / rstar) -
          gfSol H x y ℓ (δ₂ • wstar) (t + (1 / δ₂ ^ (L - 2)) / rstar)‖ ≤ C * δ₂ :=
    fun δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ t ht ↦
      hcau_unif δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ t ⟨by linarith [ht.1, le_max_left Ttilde (0 : ℝ)],
        ht.2.trans (le_max_left _ _)⟩
  have hlim_err : ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
      ‖escapeLimitDeepHomog H L x y ℓ wstar t -
          gfSol H x y ℓ (δ • wstar) (t + (1 / δ ^ (L - 2)) / rstar)‖ ≤ C * δ :=
    fun δ hδ t ht ↦ by
      have htend_norm : Tendsto (fun δ₁ : ℝ ↦
          ‖gfSol H x y ℓ (δ₁ • wstar) (t + (1 / δ₁ ^ (L - 2)) / rstar) -
            gfSol H x y ℓ (δ • wstar) (t + (1 / δ ^ (L - 2)) / rstar)‖)
          (𝓝[>] (0 : ℝ))
          (𝓝 ‖escapeLimitDeepHomog H L x y ℓ wstar t -
            gfSol H x y ℓ (δ • wstar) (t + (1 / δ ^ (L - 2)) / rstar)‖) :=
        ((htend t).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend_norm ?_
      filter_upwards [Ioo_mem_nhdsGT hδ.1] with δ₁ hδ₁
      exact hcau_sub δ₁ δ hδ₁.1 hδ₁.2.le hδ.2 t ht
  obtain ⟨C_loss, hC_loss, hloss_ub⟩ := trainingLoss_le_zero_add_sub_ncf hH hℓ x
  obtain ⟨r_N, hr_N, hN_nhds⟩ := Metric.continuousAt_iff.mp
    ((neuralCorrelation_differentiable hH x y ℓ).continuous.continuousAt (x := wstar))
    (N wstar / 2) (half_pos hNpos)
  let b_ep : ℝ := B₂ + C_loss + 1
  have hb_ep : 0 < b_ep := by positivity
  let thresh_ep : ℝ := min (min γ r_N) (N wstar / 4) / b_ep
  let ε : ℝ := min (1 / 2 : ℝ) (thresh_ep ^ L⁻¹)
  have hthresh_pos : 0 < thresh_ep := div_pos (lt_min (lt_min hγ hr_N) (by positivity)) hb_ep
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hthresh_pos _)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_L : ε ^ L ≤ thresh_ep := by
    have hle : ε ≤ thresh_ep ^ L⁻¹ := min_le_right _ _
    have hpow := Real.rpow_le_rpow hε_pos.le hle hL_pos.le
    rwa [← Real.rpow_mul hthresh_pos.le, inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at hpow
  have hε_cone : B₂ * ε ^ L < min γ r_N := by
    have h1 : B₂ < b_ep := by dsimp [b_ep]; linarith
    calc B₂ * ε ^ L < b_ep * ε ^ L := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hε_pos L)
      _ ≤ b_ep * thresh_ep := mul_le_mul_of_nonneg_left hε_L hb_ep.le
      _ = min (min γ r_N) (N wstar / 4) := by dsimp [thresh_ep]; exact mul_div_cancel₀ _ hb_ep.ne'
      _ ≤ min γ r_N := min_le_left _ _
  have hε_Closs : C_loss * ε ^ L ≤ N wstar / 4 := by
    have h1 : C_loss ≤ b_ep := by dsimp [b_ep]; linarith [hB₂_pos]
    calc C_loss * ε ^ L ≤ b_ep * ε ^ L :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hε_pos.le _)
      _ ≤ b_ep * thresh_ep := mul_le_mul_of_nonneg_left hε_L hb_ep.le
      _ = min (min γ r_N) (N wstar / 4) := by dsimp [thresh_ep]; exact mul_div_cancel₀ _ hb_ep.ne'
      _ ≤ N wstar / 4 := min_le_right _ _
  let η : ℝ := ε ^ L * (N wstar / 4)
  have hη : 0 < η := by positivity
  have hdrop_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      trainingLoss H x y ℓ (gfSol H x y ℓ (δ • wstar) ((1 / δ ^ (L - 2)) / rstar)) ≤
        trainingLoss H x y ℓ 0 - η := by
    filter_upwards [Ioo_mem_nhdsGT hε_pos] with δ hδ
    let T_cap : ℝ := (1 - (δ / ε) ^ (L - 2)) / rstar
    let t_cap : ℝ := T_cap / δ ^ (L - 2)
    have hsmall_ε : B₂ * ε ^ L < γ := hε_cone.trans_le (min_le_left _ _)
    obtain ⟨ht_cap_nn, hw_norm_le, hw_diff⟩ :=
      hcone_match δ ε hδ.1 hδ.2.le hsmall_ε
    let w := gfSol H x y ℓ (δ • wstar) t_cap
    have hw_dir : dist (ε⁻¹ • w) wstar < r_N := by
      rw [dist_eq_norm]
      have h1 : ‖ε⁻¹ • w - wstar‖ ≤ B₂ * ε ^ L := by
        have heq : ε⁻¹ • w - wstar = ε⁻¹ • (w - ε • wstar) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        calc ε⁻¹ * ‖w - ε • wstar‖ ≤ ε⁻¹ * (B₂ * ε ^ (L + 1)) :=
              mul_le_mul_of_nonneg_left hw_diff (inv_nonneg.mpr hε_pos.le)
          _ = B₂ * ε ^ L := by
              rw [Real.rpow_add hε_pos, Real.rpow_one]; field_simp [hε_pos.ne']
      exact h1.trans_lt (hε_cone.trans_le (min_le_right _ _))
    have hNw_ge : ε ^ L * (N wstar / 2) ≤ N w := by
      have hNdiff := hN_nhds hw_dir
      rw [Real.dist_eq, abs_lt] at hNdiff
      have hN_u : N wstar / 2 ≤ N (ε⁻¹ • w) := by linarith
      have hhom := neuralCorrelation_isPosHomog hH x y ℓ hε_pos (ε⁻¹ • w)
      have hid : ε • (ε⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
      rw [hid] at hhom
      change ε ^ L * (N wstar / 2) ≤ neuralCorrelation H x y ℓ w
      rw [hhom]
      exact mul_le_mul_of_nonneg_left hN_u (Real.rpow_nonneg hε_pos.le _)
    have hloss_T₂ : trainingLoss H x y ℓ w ≤ trainingLoss H x y ℓ 0 - η := by
      have h2L : ‖w‖ ^ (2 * L) ≤ ε ^ (2 * L) :=
        Real.rpow_le_rpow (norm_nonneg _) hw_norm_le (by positivity)
      have h1 : trainingLoss H x y ℓ w ≤
          trainingLoss H x y ℓ 0 + C_loss * ‖w‖ ^ (2 * L) - N w := hloss_ub w
      have he2L : ε ^ (2 * L) = ε ^ L * ε ^ L := by
        rw [← Real.rpow_add hε_pos]; congr 1; ring
      have h2 : C_loss * ε ^ (2 * L) ≤ η := by
        rw [he2L]
        calc C_loss * (ε ^ L * ε ^ L) = ε ^ L * (C_loss * ε ^ L) := by ring
          _ ≤ ε ^ L * (N wstar / 4) :=
              mul_le_mul_of_nonneg_left hε_Closs (Real.rpow_nonneg hε_pos.le _)
          _ = η := rfl
      have h3 : C_loss * ‖w‖ ^ (2 * L) ≤ C_loss * ε ^ (2 * L) :=
        mul_le_mul_of_nonneg_left h2L hC_loss
      calc trainingLoss H x y ℓ w
          ≤ trainingLoss H x y ℓ 0 + C_loss * ‖w‖ ^ (2 * L) - N w := h1
        _ ≤ trainingLoss H x y ℓ 0 + C_loss * ε ^ (2 * L) - ε ^ L * (N wstar / 2) :=
            sub_le_sub (add_le_add le_rfl h3) hNw_ge
        _ ≤ trainingLoss H x y ℓ 0 + η - ε ^ L * (N wstar / 2) := by linarith only [h2]
        _ = trainingLoss H x y ℓ 0 - η := by dsimp [η]; ring
    have ht_cap_le : t_cap ≤ (1 / δ ^ (L - 2)) / rstar := by
      dsimp [t_cap, T_cap]
      rw [Real.div_rpow hδ.1.le hε_pos.le, div_div]
      have hle : (1 - δ ^ (L - 2) / ε ^ (L - 2)) / (rstar * δ ^ (L - 2)) =
          (1 / δ ^ (L - 2) - 1 / ε ^ (L - 2)) / rstar := by
        field_simp [hrstar_pos.ne', (Real.rpow_pos_of_pos hδ.1 (L - 2)).ne',
          (Real.rpow_pos_of_pos hε_pos (L - 2)).ne']
      rw [hle]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (one_div_nonneg.mpr (Real.rpow_nonneg hε_pos.le _))) hrstar_pos.le
    have hanti := trainingLoss_gfSol_antitoneOn hH hℓ x (δ • wstar) ht_cap_nn ht_cap_le
      (gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ • wstar) ▸ WithTop.coe_lt_top _)
    exact hanti.trans hloss_T₂
  have hloss_tend : Tendsto (fun δ : ℝ ↦
      trainingLoss H x y ℓ (gfSol H x y ℓ (δ • wstar) ((1 / δ ^ (L - 2)) / rstar)))
      (𝓝[>] (0 : ℝ)) (𝓝 (trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0))) := by
    have hcont := (trainingLoss_differentiable hH hℓ x).continuous.continuousAt.tendsto
      (x := escapeLimitDeepHomog H L x y ℓ wstar 0)
    have h0 := htend 0
    simp only [zero_add] at h0
    exact hcont.comp h0
  have hloss_p0 : trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) ≤
      trainingLoss H x y ℓ 0 - η := le_of_tendsto hloss_tend (by simpa using hdrop_ev)
  exact ⟨C, hC, δ₀, hδ₀, η, hη, hcau_sub, htend, hlim_err, hloss_p0⟩

/-- **Lemma `lim_exists_Lhm`** (`sample.tex` `\label{lim_exists_Lhm}`): pointwise Cauchy estimate,
existence of `escapeLimitDeepHomog`, approximation error `C * δ`, and strict loss drop at `t = 0`.
-/
theorem lim_exists_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) (t : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ η > (0 : ℝ),
      (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ →
        ‖gfSol H x y ℓ (δ₁ • wstar)
            (t + (1 / δ₁ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) -
            gfSol H x y ℓ (δ₂ • wstar)
              (t + (1 / δ₂ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))‖ ≤
          C * δ₂) ∧
      Tendsto (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar)
          (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)))
        (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitDeepHomog H L x y ℓ wstar t)) ∧
      (∀ δ ∈ Ioo (0 : ℝ) δ₀,
        ‖escapeLimitDeepHomog H L x y ℓ wstar t -
            gfSol H x y ℓ (δ • wstar)
              (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))‖ ≤
          C * δ) ∧
      trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) ≤
        trainingLoss H x y ℓ 0 - η := by
  obtain ⟨C, hC, δ₀, hδ₀, η, hη, hcau, htend, herr, hdrop⟩ :=
    lim_exists_deepHomog_on hH hL hℓ hbdd x hkkt hNpos |t|
  have ht_mem : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  exact ⟨C, hC, δ₀, hδ₀, η, hη,
    fun δ₁ δ₂ h1 h12 h2 ↦ hcau δ₁ δ₂ h1 h12 h2 t ht_mem, htend t,
    fun δ hδ ↦ herr δ hδ t ht_mem, hdrop⟩

/-- Global two-sided ODE solution property of `escapeLimitDeepHomog`. -/
theorem escapeLimitDeepHomog_isGlobalODESol
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ODE.IsGlobalODESol (fun w ↦ -trainingLossGrad H x y ℓ w) univ
      (escapeLimitDeepHomog H L x y ℓ wstar 0) (escapeLimitDeepHomog H L x y ℓ wstar) := by
  refine ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
  let N := neuralCorrelation H x y ℓ
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  let rstar : ℝ := L * (L - 2) * N wstar
  have hrstar_pos : 0 < rstar := by positivity
  let T : ℝ := |t| + 1
  have hT : 0 < T := by positivity
  obtain ⟨C, _, δ₀, hδ₀, _, _, _, _, herr, _⟩ :=
    lim_exists_deepHomog_on hH hL hℓ hbdd x hkkt hNpos T
  let δ_time : ℝ := (1 / (T * rstar + 1)) ^ (1 / (L - 2))
  let δ₀' : ℝ := min δ₀ δ_time
  have hδ₀' : 0 < δ₀' := lt_min hδ₀ (by positivity)
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin k) := fun δ s ↦
    gfSol H x y ℓ (δ • wstar) (s + (1 / δ ^ (L - 2)) / rstar)
  have hu_sol : ∀ δ ∈ Ioo (0 : ℝ) δ₀', ContinuousOn (u δ) (Icc (-T) T) ∧
      ∀ s ∈ Icc (-T) T, HasDerivAt (u δ) (-trainingLossGrad H x y ℓ (u δ s)) s := fun δ hδ ↦ by
    have hδ_lt : δ < δ_time := hδ.2.trans_le (min_le_right _ _)
    have hpow := Real.rpow_lt_rpow hδ.1.le hδ_lt hLm2_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at hpow
    have hTbase_gt : T < (1 / δ ^ (L - 2)) / rstar := by
      have h1 : T * rstar + 1 < 1 / δ ^ (L - 2) := by
        rw [lt_div_iff₀ (Real.rpow_pos_of_pos hδ.1 _)]
        rw [lt_div_iff₀ (by positivity)] at hpow
        linarith
      rw [lt_div_iff₀ hrstar_pos]; linarith
    have hmax : gfMaxTime H x y ℓ (δ • wstar) = ⊤ :=
      gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ • wstar)
    have hlt_max : ((T + (1 / δ ^ (L - 2)) / rstar : ℝ) : WithTop ℝ) <
        gfMaxTime H x y ℓ (δ • wstar) := hmax ▸ WithTop.coe_lt_top _
    have hloc := gfSol_isLocalForwardODESol hH hℓ x (δ • wstar)
      (by linarith : 0 ≤ T + (1 / δ ^ (L - 2)) / rstar) hlt_max
    have hmaps : MapsTo (fun s : ℝ ↦ s + (1 / δ ^ (L - 2)) / rstar) (Icc (-T) T)
        (Icc 0 (T + (1 / δ ^ (L - 2)) / rstar)) := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨hloc.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps,
      fun s hs ↦ ?_⟩
    have hs_pos : 0 < s + (1 / δ ^ (L - 2)) / rstar := by linarith [hs.1]
    have hs_max : ((s + (1 / δ ^ (L - 2)) / rstar : ℝ) : WithTop ℝ) <
        maximalForwardTime (fun w ↦ -trainingLossGrad H x y ℓ w) (δ • wstar) := by
      change ((s + (1 / δ ^ (L - 2)) / rstar : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ (δ • wstar)
      rw [hmax]; exact WithTop.coe_lt_top _
    have hd : HasDerivAt (gfSol H x y ℓ (δ • wstar))
        (-trainingLossGrad H x y ℓ (gfSol H x y ℓ (δ • wstar)
          (s + (1 / δ ^ (L - 2)) / rstar)))
        (s + (1 / δ ^ (L - 2)) / rstar) :=
      maximalForwardSol_hasDerivAt (trainingLossGrad_locallyLipschitz hH hℓ x).neg
        (δ • wstar) hs_pos hs_max
    have hadd : HasDerivAt (fun τ : ℝ ↦ τ + (1 / δ ^ (L - 2)) / rstar) 1 s :=
      (hasDerivAt_id' s).add_const _
    simpa only [Function.comp_def, one_smul] using hd.scomp s hadd
  have hu_close : ∀ δ ∈ Ioo (0 : ℝ) δ₀', ∀ s ∈ Icc (-T) T,
      ‖escapeLimitDeepHomog H L x y ℓ wstar s - u δ s‖ ≤ C * δ := fun δ hδ s hs ↦
    herr δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ s hs
  exact hasDerivAt_of_tendsto_gfSol_Icc hH hℓ x hT hδ₀' hu_sol hu_close t
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Forward agreement `escapeLimitDeepHomog t = gfSol (p 0) t` for all `t ≥ 0`. -/
theorem escapeLimitDeepHomog_eq_gfSol
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) {t : ℝ} (ht : 0 ≤ t) :
    escapeLimitDeepHomog H L x y ℓ wstar t =
      gfSol H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) t := by
  have hglob := escapeLimitDeepHomog_isGlobalODESol hH hL hℓ hbdd x hkkt hNpos
  have hmax : gfMaxTime H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) = ⊤ :=
    gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x _
  have hloc := (gfSol_isLocalForwardODESol hH hℓ x (escapeLimitDeepHomog H L x y ℓ wstar 0) ht
    (hmax ▸ WithTop.coe_lt_top _)).to_isLocalODESolIcc
  have hp_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ 0 t
      (escapeLimitDeepHomog H L x y ℓ wstar) :=
    ⟨ht, fun _ _ ↦ mem_univ _, fun s _ ↦ (hglob.hasDerivAt s).hasDerivWithinAt⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn_left
    (trainingLossGrad_locallyLipschitz hH hℓ x).neg.locallyLipschitzOn
    hp_sol hloc (by rw [gfSol_zero]) ⟨ht, le_rfl⟩

/-- `escapeLimitDeepHomog t ≠ 0` and `trainingLoss (p t) ≤ trainingLoss 0 - η` for all `t ≥ 0`,
with `p t ≠ 0` globally for all `t : ℝ`. -/
theorem escapeLimitDeepHomog_ne_zero_and_loss_le
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ η > (0 : ℝ),
      (∀ t : ℝ, escapeLimitDeepHomog H L x y ℓ wstar t ≠ 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar t) ≤
          trainingLoss H x y ℓ 0 - η) := by
  obtain ⟨_, _, _, _, η, hη, _, _, _, hdrop0⟩ :=
    lim_exists_deepHomog hH hL hℓ hbdd x hkkt hNpos 0
  have hglob := escapeLimitDeepHomog_isGlobalODESol hH hL hℓ hbdd x hkkt hNpos
  have hloss_ge : ∀ t : ℝ, 0 ≤ t →
      trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar t) ≤
        trainingLoss H x y ℓ 0 - η := fun t ht ↦ by
    rw [escapeLimitDeepHomog_eq_gfSol hH hL hℓ hbdd x hkkt hNpos ht]
    have hanti := trainingLoss_gfSol_antitoneOn hH hℓ x
      (escapeLimitDeepHomog H L x y ℓ wstar 0) le_rfl ht
      (gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x _ ▸ WithTop.coe_lt_top _)
    rw [gfSol_zero] at hanti
    exact hanti.trans hdrop0
  refine ⟨η, hη, fun t ht0 ↦ ?_, hloss_ge⟩
  rcases le_or_gt 0 t with ht | ht
  · have h1 := hloss_ge t ht; rw [ht0] at h1; linarith
  · have hp_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ t 0
        (escapeLimitDeepHomog H L x y ℓ wstar) :=
      ⟨ht.le, fun _ _ ↦ mem_univ _, fun s _ ↦ (hglob.hasDerivAt s).hasDerivWithinAt⟩
    have h0_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ t 0
        (fun _ ↦ 0) :=
      ⟨ht.le, fun _ _ ↦ mem_univ _, fun s _ ↦ by
        have hv0 : -trainingLossGrad H x y ℓ 0 = 0 := by
          rw [gradient_trainingLoss_zero_eq_zero hH ℓ x y, neg_zero]
        simpa only [hv0] using (hasDerivWithinAt_const s (Icc t 0) (0 : EuclideanSpace ℝ (Fin k)))⟩
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn_left
      (trainingLossGrad_locallyLipschitz hH hℓ x).neg.locallyLipschitzOn
      hp_sol h0_sol ht0
    have hp0 := heq ⟨ht.le, le_rfl⟩
    dsimp only at hp0
    rw [hp0] at hdrop0
    linarith

end DeepHomogLimit

end Papers.arxiv_2502_15952
