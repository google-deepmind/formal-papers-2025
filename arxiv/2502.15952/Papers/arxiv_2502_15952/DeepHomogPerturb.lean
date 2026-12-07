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

public import Papers.arxiv_2502_15952.DeepHomogBounds

/-!
# Perturbed Escape Stability for Deep Homogeneous Flows (`L > 2`)

Formalization of Lemma `\label{init_dl3_Lhm}` from Section 3.2 and Appendix C of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `init_dl3_deepHomog_uniform`, `init_dl3_deepHomog`: $O(\delta^{L+1})$-perturbed initializations
  near $\delta w_*$ stay within $O(\delta)$ of
  $\bm{\psi}(t + \delta^{-(L-2)}/(L(L-2)\mathcal{N}(w_*)), \delta w_*)$ uniformly on
  $[-\widetilde{T}, \widetilde{T}]$.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{init_dl3_Lhm}`: `init_dl3_deepHomog_uniform`, `init_dl3_deepHomog`.

## Formalization Notes

* For `L > 2`, global forward existence and boundedness of `gfSol` on arbitrary horizons require
  each loss term `p ↦ ℓ p (y i)` to be bounded below (unlike `L = 2`), made explicit via `hbdd`.
* Eq. `\label{diff_s_z}` writes `\delta_2^L` for `\delta^L`, and line 1826 references
  `inn_pd_2hm` instead of `inn_pd_ineq`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogPerturb

variable {d k n : ℕ}

/-- **Lemma `init_dl3_Lhm` (uniform over `a`)**: there exist `C > 0` and `δ₀ > 0` independent of
`a` such that whenever `0 < δ < δ₀` and `‖a - δ • w_*‖ ≤ C₁ * δ ^ (L + 1)`, the trajectories from
`a` and `δ • w_*` remain within `C * δ` on `[-\widetilde{T}, \widetilde{T}]` after shifting by
`(1 / δ ^ (L - 2)) / (L * (L - 2) * N(w_*))`. -/
theorem init_dl3_deepHomog_uniform
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (Ttilde : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ∀ a : EuclideanSpace ℝ (Fin k), ‖a - δ • wstar‖ ≤ C₁ * δ ^ (L + 1) →
        ∀ t ∈ Icc (-Ttilde) Ttilde,
          ‖gfSol H x y ℓ a
              (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) -
              gfSol H x y ℓ (δ • wstar)
                (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))‖ ≤
            C * δ := by
  let N := neuralCorrelation H x y ℓ
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  let T_pos : ℝ := max Ttilde 0
  let rstar : ℝ := L * (L - 2) * N wstar
  have hrstar_pos : 0 < rstar := by positivity
  obtain ⟨γ₁, hγ₁, hcone1⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  obtain ⟨γ₂, hγ₂, hcone2⟩ := ncf_cone_one_sided_lipschitz_gt_two hH hL x y ℓ hkkt hNpos
  obtain ⟨γ₃, hγ₃, hhess0⟩ := ncf_hessian_cone_quad_le hH x y ℓ hkkt hNpos.le
    (by positivity : 0 < (L / 2) * N wstar)
  let γ : ℝ := min γ₁ (min γ₂ (min γ₃ 1))
  have hγ : 0 < γ := lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ one_pos))
  have hγ1_le : γ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hhess : ∀ u v : EuclideanSpace ℝ (Fin k), u ≠ 0 → v ≠ 0 →
      (1 - γ) * ‖u‖ ≤ ⟪u, wstar⟫_ℝ → (1 - γ) * ‖v‖ ≤ ⟪v, wstar⟫_ℝ →
        ⟪∇ N u - ∇ N v, u - v⟫_ℝ ≤
          (L * (L - 1) * N wstar + (L / 2) * N wstar) * (max ‖u‖ ‖v‖) ^ (L - 2) * ‖u - v‖ ^ 2 :=
    fun u v hu hv hcu hcv ↦ by
      have hle : γ ≤ γ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact hhess0 u v hu hv ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hcu)
        ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hcv)
  obtain ⟨β, hβ, hβ_bd⟩ := norm_lossResidual_le hH hℓ x
  obtain ⟨ζ, hζ, hζ_bd⟩ := norm_lossResidual_sub_le hH hℓ x
  let p_exp : ℝ := L / (L - 2)
  have hp_pos : 0 < p_exp := by positivity
  let K_cone : ℝ := 2 * C₁ + β * (2 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) + 1
  have hK_cone_pos : 0 < K_cone := by positivity
  let C₅_ζ : ℝ := 4 * (ζ / ((L / 2) * N wstar)) ^ p_exp⁻¹
  let C₅_cone : ℝ := 2 * (K_cone / γ) ^ p_exp⁻¹
  let C₅ : ℝ := max (T_pos * rstar + 1) (max C₅_ζ (max C₅_cone 1))
  have hC₅_pos : 0 < C₅ := by positivity
  have hC₅_ζ : ζ * (4 / C₅) ^ p_exp ≤ (L / 2) * N wstar := by
    have hC₅_ge : C₅_ζ ≤ C₅ := (le_max_left _ _).trans (le_max_right _ _)
    have h4_le : 4 / C₅ ≤ (ζ / ((L / 2) * N wstar))⁻¹ ^ p_exp⁻¹ := by
      have h1 : 4 / C₅ ≤ 4 / C₅_ζ :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hC₅_ge
      have h2 : 4 / C₅_ζ = ((ζ / ((L / 2) * N wstar)) ^ p_exp⁻¹)⁻¹ := by
        dsimp [C₅_ζ]; ring
      calc 4 / C₅ ≤ 4 / C₅_ζ := h1
        _ = ((ζ / ((L / 2) * N wstar)) ^ p_exp⁻¹)⁻¹ := h2
        _ = (ζ / ((L / 2) * N wstar))⁻¹ ^ p_exp⁻¹ := (Real.inv_rpow (by positivity) _).symm
    have hpow := Real.rpow_le_rpow (by positivity) h4_le hp_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
      inv_div] at hpow
    calc ζ * (4 / C₅) ^ p_exp ≤ ζ * ((L / 2) * N wstar / ζ) :=
          mul_le_mul_of_nonneg_left hpow hζ.le
      _ = (L / 2) * N wstar := mul_div_cancel₀ _ hζ.ne'
  have hC₅_cone : 2 * C₁ + β * (2 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) <
      γ * (C₅ / 2) ^ p_exp := by
    have hC₅_ge : C₅_cone ≤ C₅ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : (K_cone / γ) ^ p_exp⁻¹ ≤ C₅ / 2 := by dsimp [C₅_cone] at hC₅_ge; linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hpow
    have h2 : K_cone ≤ γ * (C₅ / 2) ^ p_exp := by
      calc K_cone = γ * (K_cone / γ) := (mul_div_cancel₀ _ hγ.ne').symm
        _ ≤ γ * (C₅ / 2) ^ p_exp := mul_le_mul_of_nonneg_left hpow hγ.le
    dsimp [K_cone] at h2
    linarith
  let t₀ : ℝ := -C₅ / rstar
  have ht₀_le : t₀ ≤ -T_pos := by
    have h1 : T_pos * rstar + 1 ≤ C₅ := le_max_left _ _
    rw [div_le_iff₀ hrstar_pos]
    linarith
  have ht₀_le_T : t₀ ≤ T_pos := ht₀_le.trans (by linarith [le_max_right Ttilde (0 : ℝ)])
  let M_end : ℝ := (4 / C₅) ^ (1 / (L - 2))
  obtain ⟨R, hR_nn, hR_bd⟩ := gfSol_uniform_norm_le_of_bddBelow hH hℓ hbdd x M_end
    (T_pos - t₀)
  obtain ⟨C_lip, hC_lip, hshift_lip⟩ :=
    gfSol_lipschitz_on_shift hH hℓ x (a := t₀) (t₀ := t₀) (b := T_pos) (R := R) le_rfl ht₀_le_T
  let C : ℝ := C_lip * (C₁ / (C₅ / 2) ^ p_exp) + 1
  let M_p : ℝ := max (L - 2) ((L - 2) * (2 : ℝ) ^ (L - 3))
  have hM_p_pos : 0 < M_p := lt_of_lt_of_le hLm2_pos (le_max_left _ _)
  have h2_sub_pos : 0 < (2 : ℝ) ^ (1 / (L - 2)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (one_div_pos.mpr hLm2_pos))
  let thresh_C₅ : ℝ := (1 / (2 * C₅)) ^ (1 / (L - 2))
  let thresh_C₁ : ℝ := (1 / (2 * C₁)) ^ (1 / L)
  let thresh_γ : ℝ := (Real.sqrt (γ / 4) / C₁) ^ (1 / L)
  let thresh_η : ℝ := (1 / C₁) ^ (1 / L)
  let thresh_eta2 : ℝ := ((2 : ℝ) ^ (1 / (L - 2)) - 1) ^ (1 / L) / C₁ ^ (1 / L)
  let thresh_sub : ℝ := (C₅ / (2 * M_p * C₁)) ^ (1 / (2 : ℝ))
  let δ₀ : ℝ := min 1 (min thresh_C₅ (min thresh_C₁ (min thresh_γ
    (min thresh_η (min thresh_eta2 thresh_sub)))))
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨C, by positivity, δ₀, hδ₀_pos, fun δ hδ a ha t ht ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt1 : δ < 1 := hδ.2.trans_le (min_le_left _ _)
  have hC₅_δ : C₅ * δ ^ (L - 2) ≤ 1 / 2 := by
    have hlt : δ < thresh_C₅ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpow := Real.rpow_le_rpow hδ_pos.le hlt.le hLm2_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at hpow
    calc C₅ * δ ^ (L - 2) ≤ C₅ * (1 / (2 * C₅)) := mul_le_mul_of_nonneg_left hpow hC₅_pos.le
      _ = 1 / 2 := by field_simp [hC₅_pos.ne']
  have hC₁_δ : C₁ * δ ^ L ≤ 1 / 2 := by
    have hlt : δ < thresh_C₁ :=
      hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpow := Real.rpow_le_rpow hδ_pos.le hlt.le hL_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hL_pos.ne', Real.rpow_one] at hpow
    calc C₁ * δ ^ L ≤ C₁ * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left hpow hC₁.le
      _ = 1 / 2 := by field_simp [hC₁.ne']
  have hC₁_γ : 2 * (C₁ * δ ^ L) ^ 2 < γ := by
    have hlt : δ < thresh_γ := hδ.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have hpow := Real.rpow_lt_rpow hδ_pos.le hlt hL_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hL_pos.ne', Real.rpow_one] at hpow
    have h1 : C₁ * δ ^ L < Real.sqrt (γ / 4) := by
      calc C₁ * δ ^ L < C₁ * (Real.sqrt (γ / 4) / C₁) := mul_lt_mul_of_pos_left hpow hC₁
        _ = Real.sqrt (γ / 4) := mul_div_cancel₀ _ hC₁.ne'
    have hsq : (C₁ * δ ^ L) ^ 2 < γ / 4 := by
      calc (C₁ * δ ^ L) ^ 2 < (Real.sqrt (γ / 4)) ^ 2 :=
            pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        _ = γ / 4 := Real.sq_sqrt (by positivity)
    linarith
  have hη_bd : (1 + C₁ * δ ^ L) ^ (L - 2) ≤ 2 := by
    have hlt : δ < thresh_eta2 := hδ.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have h1 : δ < (((2 : ℝ) ^ (1 / (L - 2)) - 1) / C₁) ^ (1 / L) := by
      rwa [Real.div_rpow h2_sub_pos.le hC₁.le]
    have hpow := Real.rpow_le_rpow hδ_pos.le h1.le hL_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hL_pos.ne', Real.rpow_one] at hpow
    have h2 : 1 + C₁ * δ ^ L ≤ (2 : ℝ) ^ (1 / (L - 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hpow hC₁.le
      rw [mul_div_cancel₀ _ hC₁.ne'] at hmul
      linarith
    have hpow2 := Real.rpow_le_rpow (by positivity) h2 hLm2_pos.le
    rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at hpow2
  have hη_sub : (1 + C₁ * δ ^ L) ^ (L - 2) - 1 ≤ (C₅ / 2) * δ ^ (L - 2) := by
    have hlt : δ < thresh_sub := hδ.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    have hpow2 : δ ^ 2 ≤ C₅ / (2 * M_p * C₁) := by
      have h1 := Real.rpow_le_rpow hδ_pos.le hlt.le (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num), Real.rpow_one,
        Real.rpow_two] at h1
      exact h1
    have h2 : M_p * (C₁ * δ ^ 2) ≤ C₅ / 2 := by
      calc M_p * (C₁ * δ ^ 2) = (M_p * C₁) * δ ^ 2 := by ring
        _ ≤ (M_p * C₁) * (C₅ / (2 * M_p * C₁)) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = C₅ / 2 := by field_simp [hM_p_pos.ne', hC₁.ne']
    have hC₁δL_nn : 0 ≤ C₁ * δ ^ L := mul_nonneg hC₁.le (Real.rpow_nonneg hδ_pos.le _)
    have hm := rpow_one_add_sub_one_le (p := L - 2) (x := C₁ * δ ^ L)
      hLm2_pos hC₁δL_nn (by linarith only [hC₁_δ])
    rw [show (L - 2 : ℝ) - 1 = L - 3 by ring] at hm
    have hδL_split : δ ^ L = δ ^ 2 * δ ^ (L - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hδ_pos]; congr 1; ring
    calc (1 + C₁ * δ ^ L) ^ (L - 2) - 1 ≤ M_p * (C₁ * δ ^ L) := hm
      _ = (M_p * (C₁ * δ ^ 2)) * δ ^ (L - 2) := by rw [hδL_split]; ring
      _ ≤ (C₅ / 2) * δ ^ (L - 2) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hδ_pos.le _)
  obtain ⟨htbar_nn, hq_bar, hu_bar, hdiff_bar⟩ := deepHomog_perturb_cone_diff hH hL hℓ hbdd x hkkt
    hNpos hγ hγ1_le hβ hζ hC₅_pos hC₁ hN_cone hinn_cone hhess hβ_bd hζ_bd hC₅_ζ hC₅_cone hδ_pos
    hC₅_δ hC₁_δ hC₁_γ hη_bd hη_sub ha
  let Tbase : ℝ := (1 / δ ^ (L - 2)) / rstar
  let t_bar : ℝ := ((1 - C₅ * δ ^ (L - 2)) / rstar) / δ ^ (L - 2)
  have hTbase_eq : Tbase + t₀ = t_bar := by
    dsimp [Tbase, t₀, t_bar]
    field_simp [hrstar_pos.ne', (Real.rpow_pos_of_pos hδ.1 (L - 2)).ne']
    ring
  have hmax_a : gfMaxTime H x y ℓ a = ⊤ := gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x a
  have hmax_dw : gfMaxTime H x y ℓ (δ • wstar) = ⊤ :=
    gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ • wstar)
  have hbdd_shift : ∀ s ∈ Icc t₀ T_pos,
      ‖gfSol H x y ℓ a (Tbase + s)‖ ≤ R ∧ ‖gfSol H x y ℓ (δ • wstar) (Tbase + s)‖ ≤ R :=
    fun s hs ↦ by
      have hτ : s - t₀ ∈ Icc 0 (T_pos - t₀) := ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t₀⟩
      have heq_t : Tbase + s = t_bar + (s - t₀) := by linarith only [hTbase_eq]
      have ha_sh := (gfSol_shift hH hℓ x a htbar_nn hτ.1 (hmax_a ▸ WithTop.coe_lt_top _)).2
      have hu_sh :=
        (gfSol_shift hH hℓ x (δ • wstar) htbar_nn hτ.1 (hmax_dw ▸ WithTop.coe_lt_top _)).2
      refine ⟨?_, ?_⟩
      · rw [heq_t, ha_sh]; exact hR_bd _ hq_bar (s - t₀) hτ
      · rw [heq_t, hu_sh]; exact hR_bd _ hu_bar (s - t₀) hτ
  have ht_in : t ∈ Icc t₀ T_pos :=
    ⟨ht₀_le.trans (by linarith only [ht.1, le_max_left Ttilde (0 : ℝ)]),
      ht.2.trans (le_max_left _ _)⟩
  have hlip := hshift_lip a (δ • wstar) Tbase (hTbase_eq ▸ htbar_nn)
    (hmax_a ▸ WithTop.coe_lt_top _) (hmax_dw ▸ WithTop.coe_lt_top _) hbdd_shift t ht_in
  rw [hTbase_eq] at hlip
  rw [add_comm t Tbase]
  calc ‖gfSol H x y ℓ a (Tbase + t) - gfSol H x y ℓ (δ • wstar) (Tbase + t)‖
      ≤ C_lip * ‖gfSol H x y ℓ a t_bar - gfSol H x y ℓ (δ • wstar) t_bar‖ := hlip
    _ ≤ C_lip * ((C₁ / (C₅ / 2) ^ p_exp) * δ) :=
        mul_le_mul_of_nonneg_left hdiff_bar (by linarith only [hC_lip])
    _ ≤ C * δ := by dsimp [C]; nlinarith [hδ.1]

/-- **Lemma `init_dl3_Lhm`** (`sample.tex` `\label{init_dl3_Lhm}`): if
`‖a_δ - δ • w_*‖ ≤ C₁ * δ^(L+1)` for all `δ > 0`, then for any `Ttilde : ℝ`, `gfSol (a δ)` and
`gfSol (δ • w_*)` shifted by `(1 / δ ^ (L - 2)) / (L * (L - 2) * N(w_*))` remain within `C * δ`
uniformly on `[-Ttilde, Ttilde]` for all sufficiently small `δ > 0`. -/
theorem init_dl3_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {C₁ : ℝ} (hC₁ : 0 < C₁) {a : ℝ → EuclideanSpace ℝ (Fin k)}
    (ha : ∀ δ > (0 : ℝ), ‖a δ - δ • wstar‖ ≤ C₁ * δ ^ (L + 1)) (Ttilde : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
      ‖gfSol H x y ℓ (a δ)
          (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) -
          gfSol H x y ℓ (δ • wstar)
            (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))‖ ≤
        C * δ := by
  obtain ⟨C, hC, δ₀, hδ₀, hunif⟩ :=
    init_dl3_deepHomog_uniform hH hL hℓ hbdd x hkkt hNpos hC₁ Ttilde
  exact ⟨C, hC, δ₀, hδ₀, fun δ hδ t ht ↦ hunif δ hδ (a δ) (ha δ hδ.1) t ht⟩

end DeepHomogPerturb

end Papers.arxiv_2502_15952
