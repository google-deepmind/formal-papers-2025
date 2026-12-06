module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.MultiOperatorBasis

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Orthonormal-Basis and Stable-Grid Multi-Operator Rates (Remark 3.18)

Formalizes `Remark 3.18` (`L1379–1381`) from Weihs–Sun–Zhang–Schaeffer (`arXiv:2510.25379v1`)
under standard Lean axioms: double-iterated logarithmic scaling (`Remark 3.17`) improves to
single-iterated logarithmic scaling when `W` has a finite reconstruction basis
(`exists_mno_single_log_rate_finite_basis_W`) and to algebraic `(B / log B)^{-1/q}` scaling when
both `W` and `U` have finite bases (`exists_improved_orthonormal_basis_rate_note`).
-/

public section

namespace Papers.arxiv_2510_25379

open Asymptotics Filter MeasureTheory NeuralNetwork Set
open scoped Asymptotics Topology

/-! ### Section 1: Private Lambert-W, Logarithmic, and Asymptotic Helpers -/

private lemma rpow_neg_add_one_rate {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma half_eps_log_le_rate {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    Real.log ((ε / 2)⁻¹) ≤ 2 * Real.log (ε⁻¹) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
  linarith [Real.log_le_log (by norm_num) hinv2]

private lemma log_le_mul_log_inv_rate {x C ε : ℝ} {k : ℕ} (hx : 0 < x) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hle : x ≤ C * (ε⁻¹) ^ k) :
    Real.log x ≤ (Real.log C / Real.log 2 + k) * Real.log (ε⁻¹) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε2])
  have h1 : 1 ≤ Real.log (ε⁻¹) / Real.log 2 :=
    (one_le_div (Real.log_pos one_lt_two)).mpr (Real.log_le_log (by norm_num) hinv2)
  have hlogC : Real.log C ≤ Real.log C / Real.log 2 * Real.log (ε⁻¹) :=
    ((mul_le_mul_of_nonneg_left h1 (Real.log_nonneg hC)).trans_eq' (mul_one _)).trans_eq (by ring)
  have hle' := Real.log_le_log hx hle
  rw [Real.log_mul (by linarith) (pow_pos (inv_pos.mpr hε) _).ne', Real.log_pow] at hle'
  linarith only [hle', hlogC]

private lemma exp_lambertW_eq_rate {γ θ B : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hB : 1 < B) :
    let ε := Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    let t := Real.log (ε⁻¹)
    0 < ε ∧ 0 < t ∧ Real.exp (θ * t * Real.exp (γ * t)) = B := by
  intro ε t
  have hx : 0 < (γ / θ) * Real.log B := mul_pos (div_pos hγ hθ) (Real.log_pos hB)
  have hW : 0 < Real.lambertW ((γ / θ) * Real.log B) := Real.lambertW_pos hx
  set W := Real.lambertW ((γ / θ) * Real.log B)
  have ht : t = (1 / γ) * W := by dsimp only [t, ε, W]; rw [← Real.exp_neg, Real.log_exp]; ring
  have hexp : Real.exp (γ * t) = ((γ / θ) * Real.log B) / W := by
    rw [show γ * t = W by rw [ht]; field_simp [hγ.ne'],
      ← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]
  have hprod : θ * t * Real.exp (γ * t) = Real.log B := by
    rw [hexp, ht]; field_simp [hγ.ne', hθ.ne', hW.ne']
  exact ⟨Real.exp_pos _, by rw [ht]; positivity, by rw [hprod, Real.exp_log (zero_lt_one.trans hB)]⟩

private lemma tendsto_lambertW_rate {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop ∧
      (εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / γ)) := by
  intro εFn
  have hc : 0 < θ / γ := div_pos hθ hγ
  have hlog_top : Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop := by
    refine ((Real.tendsto_lambertW_atTop.comp
      (Real.tendsto_log_atTop.const_mul_atTop (div_pos hγ hθ))).const_mul_atTop
      (one_div_pos.mpr hγ)).congr' (Eventually.of_forall fun B ↦ ?_)
    simp only [εFn, Function.comp_def]; rw [← Real.exp_neg, Real.log_exp]; ring
  let g : ℝ → ℝ := fun B ↦ Real.log B / Real.lambertW (Real.log B / (θ / γ))
  let h : ℝ → ℝ := fun B ↦ Real.log B / Real.log (Real.log B)
  have hpow_div : Tendsto (fun B ↦ g B ^ (-1 / γ) / h B ^ (-1 / γ)) atTop (𝓝 1) := by
    have hpow_lim : Tendsto (fun B ↦ (g B / h B) ^ (-1 / γ)) atTop (𝓝 1) := by
      simpa [g, h, Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp
          (Real.tendsto_log_div_lambertW_div_log_div_log_log hc)
    refine hpow_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with B hB
    have hlogB : 1 < Real.log B := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hB
    exact Real.div_rpow (div_nonneg (zero_le_one.trans hlogB.le)
      (Real.lambertW_pos (div_pos (zero_lt_one.trans hlogB) hc)).le)
      (div_nonneg (zero_le_one.trans hlogB.le) (Real.log_pos hlogB).le) (-1 / γ)
  have heq_g := (Asymptotics.isEquivalent_of_tendsto_one hpow_div).isTheta
  have heq_eps : εFn =ᶠ[atTop] (fun B ↦ ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hlogB : 0 < Real.log B := Real.log_pos hB
    have hx : 0 < Real.log B / (θ / γ) := div_pos hlogB hc
    have hexp_eq : Real.exp (Real.lambertW (Real.log B / (θ / γ))) = (θ / γ)⁻¹ * g B := by
      rw [← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]; dsimp only [g]; ring
    calc εFn B = (Real.exp (Real.lambertW (Real.log B / (θ / γ)))) ^ (-1 / γ) := by
          dsimp only [εFn]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
            show (γ / θ) * Real.log B = Real.log B / (θ / γ) by field_simp [hγ.ne', hθ.ne']]
          congr 1; ring
      _ = ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ) := by
          rw [hexp_eq]; exact Real.mul_rpow (inv_pos.mpr hc).le
            (div_nonneg hlogB.le (Real.lambertW_pos hx).le)
  have hmul := heq_g.const_mul_left (Real.rpow_pos_of_pos (inv_pos.mpr hc) (-1 / γ)).ne'
  exact ⟨hlog_top, ⟨hmul.1.congr' heq_eps.symm EventuallyEq.rfl,
    hmul.2.congr' EventuallyEq.rfl heq_eps.symm⟩⟩

private lemma eventually_lambertW_threshold_rate {γ θ₁ : ℝ} (C_const : ℝ)
    (hγ : 0 < γ) (hθ₁ : 0 < θ₁) :
    let θ := θ₁ + 1
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∀ {B : ℝ}, B₀ ≤ B →
      0 < εFn B ∧ εFn B ≤ 1 / 2 ∧ 1 ≤ Real.log ((εFn B)⁻¹) ∧
      θ₁ * Real.log ((εFn B)⁻¹) * Real.exp (γ * Real.log ((εFn B)⁻¹)) + C_const ≤ Real.log B := by
  intro θ εFn
  have hθ : 0 < θ := by dsimp [θ]; linarith
  set K_lin : ℝ := |C_const| + 1; set t₀ : ℝ := max 1 (max (Real.log 2) (Real.log K_lin / γ))
  have hev := (eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_lambertW_rate hγ hθ).1.eventually_ge_atTop t₀)
  obtain ⟨B₁, hB₁⟩ := Eventually.exists_forall_of_atTop hev
  refine ⟨max (Real.exp 1 + 1) B₁, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun {B} hB ↦ ?_⟩
  obtain ⟨hB_gt1, ht_ge⟩ := hB₁ B (le_trans (le_max_right _ _) hB)
  obtain ⟨hε_pos, ht_pos, hexp_eq⟩ := exp_lambertW_eq_rate hγ hθ hB_gt1
  set t : ℝ := Real.log ((εFn B)⁻¹); have h1_le_t : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have hε_half : εFn B ≤ 1 / 2 := by
    have hinv2 : (2 : ℝ) ≤ (εFn B)⁻¹ := (Real.log_le_log_iff (by norm_num)
      (inv_pos.mpr hε_pos)).mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge)
    linarith [inv_anti₀ (by norm_num) hinv2, inv_inv (εFn B)]
  have hC_le : C_const ≤ t * Real.exp (γ * t) := by
    have hK_lin : 0 < K_lin := by dsimp only [K_lin]; positivity
    have h1 : C_const ≤ K_lin * t := by
      have habs := (le_abs_self C_const).trans (le_mul_of_one_le_right (abs_nonneg _) h1_le_t)
      dsimp only [K_lin]; linarith only [habs, ht_pos]
    have hK_le : Real.log K_lin ≤ γ * t := ((div_le_iff₀ hγ).mp
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_ge)).trans_eq (mul_comm _ _)
    have h2 : K_lin ≤ Real.exp (γ * t) := by
      rw [← Real.exp_log hK_lin]; exact Real.exp_le_exp.mpr hK_le
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 ht_pos.le)
  refine ⟨hε_pos, hε_half, h1_le_t, ?_⟩
  rw [show Real.log B = θ * t * Real.exp (γ * t) by rw [← hexp_eq, Real.log_exp]]
  dsimp only [θ]; linarith only [hC_le]

private lemma isLittleO_div_log_rpow_atTop {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (fun x : ℝ ↦ (x / Real.log x) ^ (-a)) =o[atTop]
      fun x : ℝ ↦ (Real.log x / Real.log (Real.log x)) ^ (-d) := by
  have ho := isLittleO_log_rpow_rpow_atTop (a + d) ha
  have hdom : ∀ᶠ x in atTop, Real.exp (Real.exp 1) < x := eventually_gt_atTop _
  have hlogs : ∀ x : ℝ, Real.exp (Real.exp 1) < x →
      0 < x ∧ 1 < Real.log x ∧ 1 < Real.log (Real.log x) := fun x hx ↦ by
    have h1 : Real.exp 1 < Real.log x :=
      (Real.log_exp (Real.exp 1)).symm.le.trans_lt (Real.log_lt_log (Real.exp_pos _) hx)
    exact ⟨lt_trans (Real.exp_pos _) hx, lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h1,
      by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1⟩
  refine Asymptotics.isLittleO_of_tendsto' (by
    filter_upwards [hdom] with x hx h0; obtain ⟨_, hlog1, hll1⟩ := hlogs x hx
    exact absurd h0 (Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans hlog1)
      (zero_lt_one.trans hll1)) _).ne') ?_
  refine squeeze_zero' ?_ ?_ ho.tendsto_div_nhds_zero
  · filter_upwards [hdom] with x hx; obtain ⟨hx0, hlog1, hll1⟩ := hlogs x hx
    exact div_nonneg (Real.rpow_nonneg (div_nonneg hx0.le (zero_le_one.trans hlog1.le)) _)
      (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hlog1.le) (zero_le_one.trans hll1.le)) _)
  · filter_upwards [hdom] with x hx; obtain ⟨hx0, hlog1, hll1⟩ := hlogs x hx
    have hlog0 : 0 < Real.log x := zero_lt_one.trans hlog1
    have hll_pow : 1 ≤ Real.log (Real.log x) ^ d := Real.one_le_rpow hll1.le hd.le
    calc (x / Real.log x) ^ (-a) / (Real.log x / Real.log (Real.log x)) ^ (-d)
        = (Real.log x ^ a * x ^ (-a)) / (Real.log (Real.log x) ^ d * Real.log x ^ (-d)) := by
          rw [Real.rpow_neg (div_nonneg hx0.le hlog0.le),
            Real.rpow_neg (div_nonneg hlog0.le (zero_le_one.trans hll1.le)),
            Real.div_rpow hx0.le hlog0.le, Real.div_rpow hlog0.le (zero_le_one.trans hll1.le),
            Real.rpow_neg hx0.le, Real.rpow_neg hlog0.le]; field_simp
      _ ≤ (Real.log x ^ a * x ^ (-a)) / (1 * Real.log x ^ (-d)) := by gcongr
      _ = Real.log x ^ (a + d) / x ^ a := by
          rw [one_mul, Real.rpow_neg hlog0.le, Real.rpow_neg hx0.le, Real.rpow_add hlog0]
          field_simp

private lemma tendsto_div_log_atTop_rate : Tendsto (fun B : ℝ ↦ B / Real.log B) atTop atTop := by
  have ho : Tendsto (fun B : ℝ ↦ Real.log B / B ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.congr'
      (Eventually.of_forall fun x ↦ by rw [Real.rpow_one])
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ), ho.eventually (eventually_le_nhds one_pos)] with
    B hB1 hle
  have hlog_pos : 0 < Real.log B := Real.log_pos hB1
  have hsq_pos : 0 < B ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hB1) _
  have hlog_le : Real.log B ≤ B ^ (1 / 2 : ℝ) := (div_le_one hsq_pos).mp hle
  calc B ^ (1 / 2 : ℝ) = B ^ ((1 : ℝ) - 1 / 2) := by norm_num
    _ = B / B ^ (1 / 2 : ℝ) := by rw [Real.rpow_sub (zero_lt_one.trans hB1), Real.rpow_one]
    _ ≤ B / Real.log B := div_le_div_of_nonneg_left (zero_le_one.trans hB1.le) hlog_pos hlog_le

/-! ### Section 2: Private Hybrid and Polynomial Multi-Operator Budget Bounds -/

private lemma mul_exp_le_exp_rate {A Y : ℝ} : A * Real.exp Y ≤ Real.exp (Y + A) := by
  rw [add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A]) (Real.exp_pos Y).le

private lemma exp_pow_prod_le_rate {x M_0 t c : ℝ} {n : ℕ} (hx : 0 ≤ x) (hM0 : 0 ≤ M_0)
    (htc : 1 ≤ t) (hle : x ≤ M_0 * Real.exp (c * t)) :
    x ^ n ≤ Real.exp ((M_0 ^ n + (n : ℝ) * c) * t) := by
  have hpow : x ^ n ≤ M_0 ^ n * Real.exp (((n : ℝ) * c) * t) :=
    (pow_le_pow_left₀ hx hle n).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
  exact (hpow.trans mul_exp_le_exp_rate).trans
    (Real.exp_le_exp.mpr (by nlinarith only [htc, pow_nonneg hM0 n]))

private lemma hybrid_mno_budget_bound {d_U d_V n_cW : ℕ}
    (hd_U : 1 ≤ d_U) (hd_V : 1 ≤ d_V) (hn_cW : 1 ≤ n_cW)
    {γ_U C_V C_δ C' C_gridW C_K1 C_K2 C_K3 : ℝ}
    (hγ_U : 0 < γ_U) (hCV : 0 < C_V) (hCδ : 0 < C_δ) (hC' : 0 < C')
    (hCgW : 0 < C_gridW) (hCK1 : 0 < C_K1) (hCK2 : 0 < C_K2) (hCK3 : 0 < C_K3) :
    ∃ θ₁ C_const : ℝ, 0 < θ₁ ∧ 0 ≤ C_const ∧
      ∀ {P N n_cU H K_1 K_2 K_3 : ℕ} {M_P M_N δ ε : ℝ},
        0 < ε → ε ≤ 1 / 2 → 1 ≤ Real.log (ε⁻¹) → 1 ≤ P → 1 ≤ n_cU →
        M_P = 2 * C_gridW * Real.sqrt n_cW + 1 → M_N = 2 * C_V * Real.sqrt d_V + 1 →
        δ = C_δ * (ε / (2 * (P : ℝ) ^ n_cW)) ^ (d_V + 1) →
        (P : ℝ) ≤ M_P * ε⁻¹ → (N : ℝ) ≤ M_N * (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ →
        (n_cU : ℝ) ≤ (2 * γ_U * Real.sqrt d_U / δ + 1) ^ d_U →
        (H : ℝ) ≤ (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_cU *
          (ε / (2 * (P : ℝ) ^ n_cW)) ^ (-(d_V : ℝ) - 1) →
        (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
          (d_V : ℝ) ^ 2 * Real.log ((ε / (2 * (P : ℝ) ^ n_cW))⁻¹)) →
        (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
          (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log ((ε / (2 * (P : ℝ) ^ n_cW))⁻¹) +
          (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) →
        (K_3 : ℝ) ≤ 2 * C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
          (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) →
        (P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤
          Real.exp (θ₁ * Real.log (ε⁻¹) *
            Real.exp (((d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) * Real.log (ε⁻¹)) +
            C_const) := by
  let M_P0 := 2 * C_gridW * Real.sqrt n_cW + 1; let M_N0 := 2 * C_V * Real.sqrt d_V + 1
  let C_ε1 := 2 * M_P0 ^ n_cW; let γ : ℝ := (d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)
  let A_K3 := 2 * C_K3 * ((n_cW : ℝ) ^ 2 * n_cW + (n_cW : ℝ) ^ 2)
  let θ_PK3 := M_P0 ^ n_cW + n_cW + A_K3
  let A_K1 := C_K1 * ((d_V : ℝ) ^ 2 * d_V + (d_V : ℝ) ^ 2 * (C_ε1 + n_cW + 1))
  let θ_NK1 := (M_N0 * C_ε1) ^ d_V + (d_V : ℝ) * ((n_cW : ℝ) + 1) + A_K1
  let C_U1 := 2 * γ_U * Real.sqrt d_U * C_δ⁻¹ * C_ε1 ^ (d_V + 1) + 1; let C_U0 := C_U1 ^ d_U
  let C_H0 := (2 * C' * M_N0 ^ d_V + 1) * C_U0 * C_ε1 ^ (d_V + 1)
  let A_in := (C_U0 + γ) + ((d_V : ℝ) + 1) * (C_ε1 + n_cW + 1) + 2 * M_N0 ^ d_V
  let A_K2 := C_K2 * C_U0 ^ 2 * A_in; let θ_HK2 := C_U0 * (C_H0 + 2 * γ) + A_K2 + 2 * γ
  let θ₁ := max θ_PK3 (max θ_NK1 θ_HK2)
  refine ⟨θ₁, Real.log 3, ?_, Real.log_nonneg (by norm_num), ?_⟩
  · have : 0 < θ_HK2 := by dsimp [θ_HK2, A_K2, A_in, γ, C_U0, C_U1, C_ε1, M_P0]; positivity
    exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _))
  intro P N n_cU H K_1 K_2 K_3 M_P M_N δ ε hε hε_half ht1 hP1 hncU1 hMP_eq hMN_eq hδ_eq
    hP hN hncU hH hK1 hK2 hK3
  set t := Real.log (ε⁻¹); set E := t * Real.exp (γ * t)
  have ht0 : 0 ≤ t := zero_le_one.trans ht1; have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hε_inv : ε⁻¹ = Real.exp t := (Real.exp_log (inv_pos.mpr hε)).symm
  have ht_E : t ≤ E := le_mul_of_one_le_right ht0 (Real.one_le_exp (mul_nonneg hγ0 ht0))
  have hE0 : 0 ≤ E := mul_nonneg ht0 (Real.exp_pos _).le
  have hMP1 : 1 ≤ M_P0 := le_add_of_nonneg_left (by positivity)
  have hMN1 : 1 ≤ M_N0 := le_add_of_nonneg_left (by positivity)
  have hCε1_pos : 0 < C_ε1 := by dsimp [C_ε1]; linarith [one_le_pow₀ (n := n_cW) hMP1]
  set ε₁ := ε / (2 * (P : ℝ) ^ n_cW); have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW :=
    one_le_pow₀ (by exact_mod_cast hP1)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁_inv_le : ε₁⁻¹ ≤ C_ε1 * Real.exp (((n_cW : ℝ) + 1) * t) := by
    have hPpow : (P : ℝ) ^ n_cW ≤ M_P0 ^ n_cW * Real.exp ((n_cW : ℝ) * t) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa [hMP_eq, hε_inv] using hP) n_cW).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul])
    calc ε₁⁻¹ = 2 * (P : ℝ) ^ n_cW * Real.exp t := by dsimp [ε₁]; rw [← hε_inv]; field_simp [hε.ne']
      _ ≤ 2 * (M_P0 ^ n_cW * Real.exp ((n_cW : ℝ) * t)) * Real.exp t := by gcongr
      _ = (2 * M_P0 ^ n_cW) * (Real.exp ((n_cW : ℝ) * t) * Real.exp t) := by ring
      _ = C_ε1 * Real.exp (((n_cW : ℝ) + 1) * t) := by dsimp [C_ε1]; rw [← Real.exp_add]; ring_nf
  have hlog_ε₁ : Real.log (ε₁⁻¹) ≤ (C_ε1 + n_cW + 1) * t := by
    have hlogC : Real.log C_ε1 ≤ C_ε1 := by linarith [Real.log_le_sub_one_of_pos hCε1_pos]
    have h1 := Real.log_le_log (inv_pos.mpr hε₁_pos) hε₁_inv_le
    rw [Real.log_mul hCε1_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    nlinarith only [h1, hlogC, ht1, hCε1_pos]
  have hncU_le : (n_cU : ℝ) ≤ C_U0 * Real.exp (γ * t) := by
    have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
    have hδ_inv_le : δ⁻¹ ≤
        C_δ⁻¹ * C_ε1 ^ (d_V + 1) * Real.exp (((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * t) := by
      have hpow := pow_le_pow_left₀ (inv_pos.mpr hε₁_pos).le hε₁_inv_le (d_V + 1)
      rw [mul_pow, ← Real.exp_nat_mul] at hpow
      calc δ⁻¹ = C_δ⁻¹ * (ε₁⁻¹) ^ (d_V + 1) := by rw [hδ_eq, mul_inv, inv_pow]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by push_cast; ring_nf)
    have hexp_1 : 1 ≤ Real.exp (((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * t) :=
      Real.one_le_exp (mul_nonneg (by positivity) ht0)
    have hbase : 2 * γ_U * Real.sqrt d_U / δ + 1 ≤
        C_U1 * Real.exp (((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * t) := by
      rw [div_eq_mul_inv]; dsimp [C_U1]
      nlinarith only [hδ_inv_le, hexp_1, (show 0 ≤ 2 * γ_U * Real.sqrt d_U by positivity)]
    exact (hncU.trans (pow_le_pow_left₀ (by positivity) hbase d_U)).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; dsimp [C_U0, γ]; ring_nf)
  have hPK3 : (P : ℝ) ^ n_cW * (K_3 : ℝ) ≤ Real.exp (θ₁ * E) := by
    have hP' : (P : ℝ) ≤ M_P0 * Real.exp (1 * t) := by simpa [hMP_eq, hε_inv] using hP
    have hPpow : (P : ℝ) ^ n_cW ≤ Real.exp ((M_P0 ^ n_cW + n_cW) * t) :=
      (exp_pow_prod_le_rate (Nat.cast_nonneg _) (by linarith only [hMP1]) ht1 hP').trans_eq
        (by ring_nf)
    have hlog_n : Real.log n_cW ≤ n_cW * t :=
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n_cW)] :
        Real.log n_cW ≤ n_cW).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ht1)
    have h_in3 := add_le_add_left
      (mul_le_mul_of_nonneg_left hlog_n (sq_nonneg (n_cW : ℝ))) ((n_cW : ℝ) ^ 2 * t)
    have hK3_le : (K_3 : ℝ) ≤ Real.exp (A_K3 * t) :=
      ((hK3.trans (mul_le_mul_of_nonneg_left h_in3 (by positivity))).trans_eq
        (by dsimp [A_K3]; ring) : (K_3 : ℝ) ≤ A_K3 * t).trans
          (by linarith [Real.add_one_le_exp (A_K3 * t)])
    have hθ_PK3 : 0 ≤ θ_PK3 := by dsimp [θ_PK3, M_P0, A_K3]; positivity
    exact ((mul_le_mul hPpow hK3_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; dsimp [θ_PK3]; ring_nf)).trans
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht_E hθ_PK3).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)))
  have hNK1 : (N : ℝ) ^ d_V * (K_1 : ℝ) ≤ Real.exp (θ₁ * E) := by
    have hN' : (N : ℝ) ≤ M_N0 * C_ε1 * Real.exp (((n_cW : ℝ) + 1) * t) := by
      rw [hMN_eq] at hN; exact (hN.trans (mul_le_mul_of_nonneg_left hε₁_inv_le
        (by linarith only [hMN1]))).trans_eq (by ring)
    have hNpow : (N : ℝ) ^ d_V ≤
        Real.exp (((M_N0 * C_ε1) ^ d_V + (d_V : ℝ) * ((n_cW : ℝ) + 1)) * t) :=
      exp_pow_prod_le_rate (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hMN1]) hCε1_pos.le)
        ht1 hN'
    have hlog_d : Real.log d_V ≤ d_V :=
      by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d_V)]
    have hK1_le : (K_1 : ℝ) ≤ Real.exp (A_K1 * t) := by
      have hd1 := (mul_le_mul_of_nonneg_left hlog_d (sq_nonneg (d_V : ℝ))).trans
        (le_mul_of_one_le_right (by positivity) ht1)
      have hmul := mul_le_mul_of_nonneg_left hlog_ε₁ (sq_nonneg (d_V : ℝ))
      have hK1_in : (K_1 : ℝ) ≤ A_K1 * t :=
        (hK1.trans (mul_le_mul_of_nonneg_left (add_le_add hd1 hmul) hCK1.le)).trans_eq
          (by dsimp [A_K1]; ring)
      exact hK1_in.trans (by linarith [Real.add_one_le_exp (A_K1 * t)])
    have hθ_NK1 : 0 ≤ θ_NK1 := by dsimp [θ_NK1, M_N0, C_ε1, M_P0, A_K1]; positivity
    exact ((mul_le_mul hNpow hK1_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; dsimp [θ_NK1]; ring_nf)).trans
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht_E hθ_NK1).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hE0)))
  have hHK2 : (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ Real.exp (θ₁ * E) := by
    have hCU0 : 0 < C_U0 := by dsimp [C_U0, C_U1]; positivity
    have hCH0 : 0 < C_H0 := by dsimp [C_H0]; positivity
    have hdv_le_γ : ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) ≤ γ := by
      have hd1 : (1 : ℝ) ≤ d_U := by exact_mod_cast hd_U
      dsimp [γ]; nlinarith only [hd1, (show 0 ≤ ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) by positivity)]
    have hH_le : (H : ℝ) ≤ Real.exp ((C_H0 + 2 * γ) * t) := by
      have hncU0 : (1 : ℝ) ≤ n_cU := by exact_mod_cast hncU1
      have hsq : Real.sqrt n_cU ≤ n_cU :=
        Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith only [hncU0]⟩
      have hpow_ε₁ : ε₁ ^ (-(d_V : ℝ) - 1) ≤ C_ε1 ^ (d_V + 1) * Real.exp (γ * t) := by
        rw [rpow_neg_add_one_rate hε₁_pos,
          show (d_V : ℝ) + 1 = ((d_V + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        have h1 := (pow_le_pow_left₀ (inv_pos.mpr hε₁_pos).le hε₁_inv_le (d_V + 1)).trans_eq
          (by rw [mul_pow, ← Real.exp_nat_mul])
        have hexp_le :
            Real.exp (((d_V + 1 : ℕ) : ℝ) * (((n_cW : ℝ) + 1) * t)) ≤ Real.exp (γ * t) :=
          Real.exp_le_exp.mpr (by
            push_cast; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdv_le_γ ht0)
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have hH_prod : (H : ℝ) ≤ C_H0 * Real.exp (2 * γ * t) := by
        rw [hMN_eq] at hH
        exact (hH.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hsq.trans hncU_le) (by positivity))
          hpow_ε₁ (by positivity) (by positivity))).trans_eq (by
            rw [show (2 : ℝ) * γ * t = γ * t + γ * t by ring, Real.exp_add]; dsimp [C_H0]; ring)
      exact (hH_prod.trans mul_exp_le_exp_rate).trans
        (Real.exp_le_exp.mpr (by nlinarith only [ht1, hCH0]))
    have hHpow : (H : ℝ) ^ n_cU ≤ Real.exp (C_U0 * (C_H0 + 2 * γ) * E) :=
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le n_cU).trans_eq
        (by rw [← Real.exp_nat_mul])).trans (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right hncU_le (by positivity)).trans_eq (by dsimp [E]; ring)))
    have hK2_le : (K_2 : ℝ) ≤ Real.exp ((A_K2 + 2 * γ) * E) := by
      have hncU_pos : (0 : ℝ) < n_cU := by exact_mod_cast hncU1
      have hlog_U : Real.log n_cU ≤ (C_U0 + γ) * t := by
        have h1 := Real.log_le_log hncU_pos hncU_le
        have hlogC : Real.log C_U0 ≤ C_U0 := by linarith [Real.log_le_sub_one_of_pos hCU0]
        rw [Real.log_mul hCU0.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        nlinarith only [h1, hlogC, ht1, hCU0]
      have hlog_MN : Real.log (2 * M_N ^ d_V) ≤ 2 * M_N0 ^ d_V * t := by
        have h0 : Real.log (2 * M_N0 ^ d_V) ≤ 2 * M_N0 ^ d_V := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * M_N0 ^ d_V)]
        rw [hMN_eq]; exact h0.trans (le_mul_of_one_le_right (by positivity) ht1)
      have hsum_in : Real.log n_cU + ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) + Real.log (2 * M_N ^ d_V) ≤
          A_in * t := by
        have h2 := mul_le_mul_of_nonneg_left hlog_ε₁ (by positivity : 0 ≤ (d_V : ℝ) + 1)
        dsimp [A_in]; linarith only [hlog_U, h2, hlog_MN]
      have hU2 : (n_cU : ℝ) ^ 2 ≤ C_U0 ^ 2 * Real.exp (2 * γ * t) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hncU_le 2).trans_eq
          (by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf)
      have hlog0 : 0 ≤ Real.log n_cU + ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
          Real.log (2 * M_N ^ d_V) := by
        have l1 : 0 ≤ Real.log n_cU := Real.log_nonneg (by exact_mod_cast hncU1)
        have l2 : 0 ≤ Real.log (ε₁⁻¹) := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans
          ((le_inv_comm₀ (by norm_num) hε₁_pos).mpr ((div_le_iff₀ (by positivity)).mpr
            (by change ε ≤ _; nlinarith only [hε_half, hP_pow1]))))
        have l3 : 0 ≤ Real.log (2 * M_N ^ d_V) :=
          Real.log_nonneg (by rw [hMN_eq]; linarith [one_le_pow₀ (n := d_V) hMN1])
        positivity
      have hK2_in : (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * (Real.log n_cU +
          ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) + Real.log (2 * M_N ^ d_V))) :=
        hK2.trans_eq (by ring)
      have hK2_prod : (K_2 : ℝ) ≤ (A_K2 * t) * Real.exp (2 * γ * t) :=
        (hK2_in.trans (mul_le_mul_of_nonneg_left (mul_le_mul hU2 hsum_in hlog0 (by positivity))
          hCK2.le)).trans_eq (by dsimp [A_K2]; ring)
      exact (hK2_prod.trans mul_exp_le_exp_rate).trans (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left ht_E (by dsimp [A_K2, A_in]; positivity)).trans_eq'
          (by ring)))
    exact ((mul_le_mul hHpow hK2_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; dsimp [θ_HK2]; ring_nf)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) hE0))
  have hsum : (P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) +
      (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ 3 * Real.exp (θ₁ * E) := by linarith only [hPK3, hNK1, hHK2]
  exact hsum.trans_eq (by
    dsimp only [E, γ]
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm (3 : ℝ), mul_assoc θ₁])

private lemma log_nat_sq_le_rate {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * (Real.log n / Real.log 2) * Real.log (ε⁻¹) := by
  have h := log_le_mul_log_inv_rate (x := (n : ℝ)) (C := (n : ℝ)) (k := 0)
    (by positivity) (by exact_mod_cast hn) hε hε2 (by simp)
  simp only [Nat.cast_zero, add_zero] at h
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))).trans_eq (by ring)

private lemma poly_mno_budget_bound {d_V n_cW n_cU : ℕ} (hd_V : 1 ≤ d_V) (hn_cW : 1 ≤ n_cW)
    (hn_cU : 1 ≤ n_cU) {C_V C_gridW C_gridU C_K1 C_K2 C_K3 : ℝ}
    (hCV : 0 < C_V) (hCgW : 0 < C_gridW) (hCgU : 0 < C_gridU)
    (hCK1 : 0 < C_K1) (hCK2 : 0 < C_K2) (hCK3 : 0 < C_K3) :
    ∃ C_budget : ℝ, 0 < C_budget ∧
      ∀ {P N H K_1 K_2 K_3 : ℕ} {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → 1 ≤ P → 1 ≤ N →
        (P : ℝ) ≤ (2 * C_gridW * Real.sqrt n_cW + 1) * ε⁻¹ →
        (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ →
        (H : ℝ) ≤ (C_gridU * Real.sqrt n_cU + 1) *
          (ε / (2 * (P : ℝ) ^ n_cW) / (2 * (N : ℝ) ^ d_V))⁻¹ →
        (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
          (d_V : ℝ) ^ 2 * Real.log ((ε / (2 * (P : ℝ) ^ n_cW) / 2)⁻¹)) →
        (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
          (n_cU : ℝ) ^ 2 * Real.log ((ε / (2 * (P : ℝ) ^ n_cW) / (2 * (N : ℝ) ^ d_V))⁻¹)) →
        (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
          (n_cW : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)) →
        (P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤
          C_budget * (ε⁻¹) ^ (n_cU * (d_V + 1) * (n_cW + 1)) * Real.log (ε⁻¹) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M_P := 2 * C_gridW * Real.sqrt n_cW + 1; let M_N := 2 * C_V * Real.sqrt d_V + 1
  let M_H := C_gridU * Real.sqrt n_cU + 1; let C_ε1 := 2 * M_P ^ n_cW
  let C_ε2 := 2 * (M_N * C_ε1) ^ d_V * C_ε1
  let B_K3 := C_K3 * ((n_cW : ℝ) ^ 2 * (Real.log n_cW / Real.log 2) + 2 * (n_cW : ℝ) ^ 2)
  let B_K1 := C_K1 * ((d_V : ℝ) ^ 2 * (Real.log d_V / Real.log 2) +
    (d_V : ℝ) ^ 2 * (Real.log (2 * C_ε1) / Real.log 2 + (n_cW + 1)))
  let B_K2 := C_K2 * ((n_cU : ℝ) ^ 2 * (Real.log n_cU / Real.log 2) +
    (n_cU : ℝ) ^ 2 * (Real.log C_ε2 / Real.log 2 + (d_V + 1) * (n_cW + 1)))
  let C_budget := M_P ^ n_cW * B_K3 + (M_N * C_ε1) ^ d_V * B_K1 + (M_H * C_ε2) ^ n_cU * B_K2
  have hMP1 : 1 ≤ M_P := le_add_of_nonneg_left (by positivity)
  have hMN1 : 1 ≤ M_N := le_add_of_nonneg_left (by positivity)
  have hMH1 : 1 ≤ M_H := le_add_of_nonneg_left (by positivity)
  have hCε1 : 2 ≤ C_ε1 := by dsimp [C_ε1]; linarith [one_le_pow₀ (n := n_cW) hMP1]
  have hCε2 : 4 ≤ C_ε2 := by
    have h2 : (2 : ℝ) ≤ M_N * C_ε1 := by nlinarith only [hMN1, hCε1]
    have : 2 ≤ (M_N * C_ε1) ^ d_V :=
      h2.trans (le_self_pow₀ (by linarith only [h2]) (by omega : d_V ≠ 0))
    dsimp [C_ε2]; nlinarith only [this, hCε1]
  have hBK3 : 0 < B_K3 := by
    have := Real.log_nonneg (by exact_mod_cast hn_cW : (1 : ℝ) ≤ n_cW); dsimp [B_K3]; positivity
  have hBK1 : 0 < B_K1 := by
    have := Real.log_nonneg (by exact_mod_cast hd_V : (1 : ℝ) ≤ d_V)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * C_ε1); dsimp [B_K1]; positivity
  have hBK2 : 0 < B_K2 := by
    have := Real.log_nonneg (by exact_mod_cast hn_cU : (1 : ℝ) ≤ n_cU)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ C_ε2); dsimp [B_K2]; positivity
  refine ⟨C_budget, by dsimp [C_budget]; positivity, ?_⟩
  intro P N H K_1 K_2 K_3 ε hε hε_half hP1 hN1 hP hN hH hK1 hK2 hK3
  set q := n_cU * (d_V + 1) * (n_cW + 1)
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.mpr hP1; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hinv1 : (1 : ℝ) ≤ ε⁻¹ := by linarith only [hinv2]
  have hlog_pos : 0 < Real.log (ε⁻¹) := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hinv2)
  have hPpow : (P : ℝ) ^ n_cW ≤ M_P ^ n_cW * (ε⁻¹) ^ n_cW :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hP n_cW).trans_eq (mul_pow _ _ _)
  have hε₁_inv : (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ ≤ C_ε1 * (ε⁻¹) ^ (n_cW + 1) := by
    calc (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ = 2 * (P : ℝ) ^ n_cW * ε⁻¹ := by field_simp [hε.ne']
      _ ≤ 2 * (M_P ^ n_cW * (ε⁻¹) ^ n_cW) * ε⁻¹ := by gcongr
      _ = C_ε1 * (ε⁻¹) ^ (n_cW + 1) := by dsimp [C_ε1]; rw [pow_succ]; ring
  have hN'' : (N : ℝ) ≤ M_N * C_ε1 * (ε⁻¹) ^ (n_cW + 1) :=
    (hN.trans (mul_le_mul_of_nonneg_left hε₁_inv (by linarith only [hMN1]))).trans_eq (by ring)
  have hNpow : (N : ℝ) ^ d_V ≤ (M_N * C_ε1) ^ d_V * (ε⁻¹) ^ (d_V * (n_cW + 1)) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hN'' d_V).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm (n_cW + 1) d_V])
  have hε₂_inv : (ε / (2 * (P : ℝ) ^ n_cW) / (2 * (N : ℝ) ^ d_V))⁻¹ ≤
      C_ε2 * (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := by
    rw [show (ε / (2 * (P : ℝ) ^ n_cW) / (2 * (N : ℝ) ^ d_V))⁻¹ =
      2 * (N : ℝ) ^ d_V * (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ by field_simp [hε.ne']]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hNpow (by norm_num)) hε₁_inv
      (by positivity) (by positivity)).trans_eq (by
        dsimp [C_ε2]
        rw [show (d_V + 1) * (n_cW + 1) = d_V * (n_cW + 1) + (n_cW + 1) by ring, pow_add]; ring)
  have hH'' : (H : ℝ) ≤ M_H * C_ε2 * (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) :=
    (hH.trans (mul_le_mul_of_nonneg_left hε₂_inv (by linarith only [hMH1]))).trans_eq (by ring)
  have hHpow : (H : ℝ) ^ n_cU ≤ (M_H * C_ε2) ^ n_cU * (ε⁻¹) ^ q :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hH'' n_cU).trans_eq
      (by rw [mul_pow, ← pow_mul, show ((d_V + 1) * (n_cW + 1)) * n_cU = q by dsimp [q]; ring])
  have hK3_le : (K_3 : ℝ) ≤ B_K3 * Real.log (ε⁻¹) := by
    have h1 := log_nat_sq_le_rate hε hε_half hn_cW
    have h2 := mul_le_mul_of_nonneg_left (half_eps_log_le_rate hε hε_half) (sq_nonneg (n_cW : ℝ))
    exact (hK3.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCK3.le)).trans_eq
      (by dsimp [B_K3]; ring)
  have hK1_le : (K_1 : ℝ) ≤ B_K1 * Real.log (ε⁻¹) := by
    have h1 := log_nat_sq_le_rate hε hε_half hd_V
    have hl2 := log_le_mul_log_inv_rate (x := (ε / (2 * (P : ℝ) ^ n_cW) / 2)⁻¹)
      (C := 2 * C_ε1) (k := n_cW + 1) (by positivity) (by linarith) hε hε_half
      (((mul_le_mul_of_nonneg_left hε₁_inv (by norm_num : (0 : ℝ) ≤ 2)).trans_eq'
        (by ring)).trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left hl2 (sq_nonneg (d_V : ℝ))
    exact (hK1.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCK1.le)).trans_eq
      (by dsimp [B_K1]; push_cast; ring)
  have hK2_le : (K_2 : ℝ) ≤ B_K2 * Real.log (ε⁻¹) := by
    have h1 := log_nat_sq_le_rate hε hε_half hn_cU
    have hl2 := log_le_mul_log_inv_rate (x := (ε / (2 * (P : ℝ) ^ n_cW) / (2 * (N : ℝ) ^ d_V))⁻¹)
      (C := C_ε2) (k := (d_V + 1) * (n_cW + 1)) (by positivity) (by linarith) hε hε_half hε₂_inv
    have h2 := mul_le_mul_of_nonneg_left hl2 (sq_nonneg (n_cU : ℝ))
    exact (hK2.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCK2.le)).trans_eq
      (by dsimp [B_K2]; push_cast; ring)
  have h12 : 1 ≤ n_cU * (d_V + 1) := Nat.mul_pos hn_cU (Nat.succ_pos _)
  have hq1 : n_cW ≤ q := (Nat.le_succ n_cW).trans (Nat.le_mul_of_pos_left _ h12)
  have hq2 : d_V * (n_cW + 1) ≤ q :=
    Nat.mul_le_mul_right _ ((Nat.le_succ d_V).trans (Nat.le_mul_of_pos_left _ hn_cU))
  have hPq : (P : ℝ) ^ n_cW ≤ M_P ^ n_cW * (ε⁻¹) ^ q :=
    hPpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv1 hq1) (by positivity))
  have hNq : (N : ℝ) ^ d_V ≤ (M_N * C_ε1) ^ d_V * (ε⁻¹) ^ q :=
    hNpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv1 hq2) (by positivity))
  have t1 : (P : ℝ) ^ n_cW * (K_3 : ℝ) ≤ M_P ^ n_cW * B_K3 * (ε⁻¹) ^ q * Real.log (ε⁻¹) :=
    (mul_le_mul hPq hK3_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have t2 : (N : ℝ) ^ d_V * (K_1 : ℝ) ≤ (M_N * C_ε1) ^ d_V * B_K1 * (ε⁻¹) ^ q * Real.log (ε⁻¹) :=
    (mul_le_mul hNq hK1_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have t3 : (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ (M_H * C_ε2) ^ n_cU * B_K2 * (ε⁻¹) ^ q * Real.log (ε⁻¹) :=
    (mul_le_mul hHpow hK2_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  dsimp [C_budget]; linarith only [t1, t2, t3]

/-! ### Section 3: Improved Multi-Operator Budget Rates (Remark 3.18) -/

/-- Single-iterated logarithmic multi-operator parameter-budget scaling (`Remark 3.18`) when `W`
admits a fixed-dimension `n_cW` stable linear reconstruction grid `(y, ψ_W)`. -/
theorem exists_mno_single_log_rate_finite_basis_W {d_W d_U d_V n_cW : ℕ}
    (hd_W : 1 ≤ d_W) (hd_U : 1 ≤ d_U) (hd_V : 1 ≤ d_V) (hn_cW : 1 ≤ n_cW)
    {γ_W γ_U γ_V β_W β_U β_V L_U L_V Λ_W L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hΛ_W : 0 < Λ_W)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)}
    {ψ_W : Fin n_cW → (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hy_mem : ∀ m, y m ∈ hypercube d_W γ_W)
    (hψW_cont : ∀ m, ContinuousOn (ψ_W m) (hypercube d_W γ_W))
    (hψW_stab : ∀ α_x ∈ hypercube d_W γ_W, (∑ m : Fin n_cW, |ψ_W m α_x|) ≤ Λ_W)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hW_bdd : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W, |α α_x| ≤ β_W)
    (hW_rec : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W,
      α α_x = basisReconstruct ψ_W (sampleAtCenters y α) α_x)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ α₂ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦
        (Real.log B / Real.log (Real.log B)) ^
          (-1 / ((d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)))) ∧
      (εFn =o[atTop] fun B ↦
        (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (d_W : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → 0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
        ∃ (n_cU P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
          (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U))
          (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
          (b : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
          (u_k : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
          (l : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
          (α_p : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_W) → ℝ)),
          InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
          InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
          InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
          (∀ m, c m ∈ hypercube d_U γ_U) ∧
          (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
          (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W))) ∧
          ((P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) +
            (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ B) ∧
          (∀ α ∈ W, ∀ u ∈ U,
            supCubeDist d_V γ_V (G α u)
              (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ εFn B ∧
            ∀ x ∈ hypercube d_V γ_V,
              |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ εFn B) ∧
          sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦
            |G q.1.1 q.2.1.1 q.2.2.1 -
              ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                  τ ℓ q.2.2.1|) ≤ εFn B := by
  obtain ⟨C_V, C_δ, C', C_gridW, C_K1, C_K2, C_K3,
      hCV, hCδ, hC', hCgW, hCK1, hCK2, hCK3, hW_basis⟩ :=
    exists_mno_scaling_approx_finite_basis_W hd_V hn_cW
      hγ_W hγ_U hγ_V hβ_W hβ_U hL_U hL_V hΛ_W hL_G hL_calG hr_G hr_calG
      hy_mem hψW_cont hψW_stab hW_bdd hW_rec hU hV hG_range hG_lip
  obtain ⟨θ₁, C_const, hθ₁, _, hbudget⟩ :=
    hybrid_mno_budget_bound hd_U hd_V hn_cW hγ_U hCV hCδ hC' hCgW hCK1 hCK2 hCK3
  set γ : ℝ := (d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨B₀, hB₀, hthresh⟩ := eventually_lambertW_threshold_rate C_const hγ_pos hθ₁
  let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / (θ₁ + 1)) * Real.log B))
  have hθ_rate := (tendsto_lambertW_rate hγ_pos (by linarith : 0 < θ₁ + 1)).2
  have hdW_pos : (0 : ℝ) < (d_W : ℝ) := by exact_mod_cast hd_W
  have ho_rate : εFn =o[atTop] fun B ↦
      (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (d_W : ℝ)) :=
    hθ_rate.isBigO.trans_isLittleO (by
      simpa only [neg_div, Function.comp_def] using
        (isLittleO_div_log_rpow_atTop (one_div_pos.mpr hγ_pos)
          (one_div_pos.mpr hdW_pos)).comp_tendsto Real.tendsto_log_atTop)
  refine ⟨B₀, hB₀, εFn, hθ_rate, ho_rate, fun {B} hB ↦ ?_⟩
  obtain ⟨hε_pos, hε_half, ht1, hB_log⟩ := hthresh hB
  set ε := εFn B
  let P := max 2 ⌈C_gridW * Real.sqrt n_cW / (ε / 2)⌉₊
  set ε₁ : ℝ := ε / (2 * (P : ℝ) ^ n_cW); let N := max 2 ⌈C_V * Real.sqrt d_V / (ε₁ / 2)⌉₊
  set δ : ℝ := C_δ * ε₁ ^ (d_V + 1)
  have hcovU := exists_ball_cover_hypercube hd_U hγ_U (by positivity : 0 < δ)
  let M_U := Nat.floor (2 * γ_U * Real.sqrt d_U / δ) + 1; let n_cU := M_U ^ d_U
  have hncU1 : 1 ≤ n_cU := Nat.one_le_pow d_U _ (Nat.succ_pos _)
  let c : Fin n_cU → EuclideanSpace ℝ (Fin d_U) := fun m ↦ uniformGridPoint d_U γ_U M_U m
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p,
      hP_le, hN_le, hH_le, hK1, hK2, hK3, hτ_class, hb_class, hl_class, huk, hαp,
      herr1, herr2⟩ :=
    hW_basis hε_pos hε_half c hcovU.1 hcovU.2.1
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hB_exp : Real.exp (θ₁ * Real.log (ε⁻¹) * Real.exp (γ * Real.log (ε⁻¹)) + C_const) ≤ B :=
    (Real.exp_le_exp.mpr hB_log).trans_eq
      (Real.exp_log (lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hB₀ hB)))
  exact ⟨hε_pos, hε_half, n_cU, P, N, _, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3,
    c, τ, b, u_k, l, α_p, hτ_class, hb_class, hl_class, hcovU.1, huk, hαp,
    (hbudget hε_pos hε_half ht1 hP1 hncU1 rfl rfl rfl hP_le hN_le hcovU.2.2 hH_le hK1 hK2
      hK3).trans hB_exp, herr1, herr2⟩

/-- Algebraic `(B / log B) ^ (-1 / q)` multi-operator parameter-budget scaling (`Remark 3.18`) when
both `W` and `U` admit fixed-dimension stable linear reconstruction grids `(y, ψ_W)` and
`(c, ψ_U)`. -/
theorem exists_improved_orthonormal_basis_rate_note {d_W d_U d_V n_cW n_cU : ℕ}
    (hd_W : 1 ≤ d_W) (hd_U : 1 ≤ d_U) (hd_V : 1 ≤ d_V) (hn_cW : 1 ≤ n_cW) (hn_cU : 1 ≤ n_cU)
    {γ_W γ_U γ_V β_W β_U β_V L_V Λ_W Λ_U L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_V : 0 < L_V) (hΛ_W : 0 < Λ_W) (hΛ_U : 0 < Λ_U)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)}
    {ψ_W : Fin n_cW → (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hy_mem : ∀ m, y m ∈ hypercube d_W γ_W)
    (hψW_cont : ∀ m, ContinuousOn (ψ_W m) (hypercube d_W γ_W))
    (hψW_stab : ∀ α_x ∈ hypercube d_W γ_W, (∑ m : Fin n_cW, |ψ_W m α_x|) ≤ Λ_W)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hW_bdd : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W, |α α_x| ≤ β_W)
    (hW_rec : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W,
      α α_x = basisReconstruct ψ_W (sampleAtCenters y α) α_x)
    {c : Fin n_cU → EuclideanSpace ℝ (Fin d_U)}
    {ψ_U : Fin n_cU → (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hc_mem : ∀ m, c m ∈ hypercube d_U γ_U)
    (hψU_cont : ∀ m, ContinuousOn (ψ_U m) (hypercube d_U γ_U))
    (hψU_stab : ∀ u_x ∈ hypercube d_U γ_U, (∑ m : Fin n_cU, |ψ_U m u_x|) ≤ Λ_U)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU_bdd : ∀ u ∈ U, ∀ u_x ∈ hypercube d_U γ_U, |u u_x| ≤ β_U)
    (hU_rec : ∀ u ∈ U, ∀ u_x ∈ hypercube d_U γ_U,
      u u_x = basisReconstruct ψ_U (sampleAtCenters c u) u_x)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      (∀ u ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)), G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)),
        ∀ u₂ ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)),
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ α₂ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ u ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)),
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦
        (B / Real.log B) ^ (-1 / ((n_cU * (d_V + 1) * (n_cW + 1) : ℕ) : ℝ))) ∧
      (εFn =o[atTop] fun B ↦
        (Real.log B / Real.log (Real.log B)) ^
          (-1 / ((d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)))) ∧
      (εFn =o[atTop] fun B ↦
        (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (d_W : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → 0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
        ∃ (P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
          (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
          (b : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
          (u_k : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
          (l : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
          (α_p : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_W) → ℝ)),
          InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
          InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
          InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
          (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U))) ∧
          (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W))) ∧
          ((P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) +
            (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ B) ∧
          (∀ α ∈ W, ∀ u ∈ U,
            supCubeDist d_V γ_V (G α u)
              (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ εFn B ∧
            ∀ x ∈ hypercube d_V γ_V,
              |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ εFn B) ∧
          sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦
            |G q.1.1 q.2.1.1 q.2.2.1 -
              ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                  τ ℓ q.2.2.1|) ≤ εFn B := by
  obtain ⟨C_V, C_gridW, C_gridU, C_K1, C_K2, C_K3,
      hCV, hCgW, hCgU, hCK1, hCK2, hCK3, hWU_basis⟩ :=
    exists_mno_scaling_approx_finite_basis_WU hd_V hn_cW hn_cU
      hγ_W hγ_U hγ_V hβ_W hβ_U hL_V hΛ_W hΛ_U hL_G hL_calG hr_G hr_calG
      hy_mem hψW_cont hψW_stab hW_bdd hW_rec hc_mem hψU_cont hψU_stab hU_bdd hU_rec
      hV hG_range hG_lip
  obtain ⟨C_budget, hCb, hbudget⟩ :=
    poly_mno_budget_bound hd_V hn_cW hn_cU hCV hCgW hCgU hCK1 hCK2 hCK3
  set q : ℕ := n_cU * (d_V + 1) * (n_cW + 1)
  have hq_nat : 0 < q := Nat.mul_pos (Nat.mul_pos hn_cU (Nat.succ_pos _)) (Nat.succ_pos _)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_nat
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq_nat
  let εFn : ℝ → ℝ := fun B ↦ (C_budget * Real.log B / B) ^ (1 / (q : ℝ))
  have hθ_rate : εFn =Θ[atTop] fun B ↦ (B / Real.log B) ^ (-1 / (q : ℝ)) := by
    have heq :
        εFn =ᶠ[atTop] fun B ↦ C_budget ^ (1 / (q : ℝ)) * (B / Real.log B) ^ (-1 / (q : ℝ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB1
      have hlog : 0 < Real.log B := Real.log_pos hB1; dsimp only [εFn]
      rw [show C_budget * Real.log B / B = C_budget * (B / Real.log B)⁻¹ by field_simp,
        Real.mul_rpow hCb.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_div]
    have hconst := (Asymptotics.isTheta_refl (fun B ↦ (B / Real.log B) ^ (-1 / (q : ℝ)))
      atTop).const_mul_left (Real.rpow_pos_of_pos hCb (1 / (q : ℝ))).ne'
    exact ⟨hconst.1.congr' heq.symm EventuallyEq.rfl, hconst.2.congr' EventuallyEq.rfl heq.symm⟩
  have hγ_pos : (0 : ℝ) < (d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) := by
    have : 0 < d_U := hd_U; positivity
  have hdW_pos : (0 : ℝ) < (d_W : ℝ) := by exact_mod_cast hd_W
  have ho1 : εFn =o[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^
      (-1 / ((d_U : ℝ) * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1))) :=
    hθ_rate.isBigO.trans_isLittleO (by
      simpa only [neg_div] using
        isLittleO_div_log_rpow_atTop (one_div_pos.mpr hq_pos) (one_div_pos.mpr hγ_pos))
  have ho2 : εFn =o[atTop] fun B ↦
      (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (d_W : ℝ)) :=
    ho1.trans (by
      simpa only [neg_div, Function.comp_def] using
        (isLittleO_div_log_rpow_atTop (one_div_pos.mpr hγ_pos)
          (one_div_pos.mpr hdW_pos)).comp_tendsto Real.tendsto_log_atTop)
  have hev := (eventually_gt_atTop (Real.exp 1)).and
    (((Real.tendsto_log_atTop.const_mul_atTop hCb).eventually_ge_atTop (1 : ℝ)).and
      (tendsto_div_log_atTop_rate.eventually_ge_atTop ((2 : ℝ) ^ q * C_budget)))
  obtain ⟨B₁, hB₁⟩ := Eventually.exists_forall_of_atTop hev
  refine ⟨max (Real.exp 1 + 1) B₁, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    εFn, hθ_rate, ho1, ho2, fun {B} hB ↦ ?_⟩
  obtain ⟨hBe, hClog, hdiv_ge⟩ := hB₁ B (le_trans (le_max_right _ _) hB)
  have hB_pos : 0 < B := lt_trans (Real.exp_pos 1) hBe
  have hlogB_pos : 0 < Real.log B :=
    lt_trans zero_lt_one (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hBe)
  set ε := εFn B; have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hε_half : ε ≤ 1 / 2 := by
    have h1 : C_budget * Real.log B / B ≤ (1 / 2 : ℝ) ^ q := by
      rw [div_le_iff₀ hB_pos, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hlogB_pos] at hdiv_ge; linarith only [hdiv_ge]
    exact (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hq_pos.ne',
        Real.rpow_one])
  let P := max 2 ⌈C_gridW * Real.sqrt n_cW / (ε / 2)⌉₊
  set ε₁ : ℝ := ε / (2 * (P : ℝ) ^ n_cW); let N := max 2 ⌈C_V * Real.sqrt d_V / (ε₁ / 2)⌉₊
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p,
      hP_le, hN_le, hH_le, hK1, hK2, hK3, hτ_class, hb_class, hl_class, huk, hαp,
      herr1, herr2⟩ :=
    hWU_basis hε_pos hε_half
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  have hB_bud : C_budget * (ε⁻¹) ^ q * Real.log (ε⁻¹) ≤ B := by
    have hinv_eq : ε⁻¹ = (B / (C_budget * Real.log B)) ^ (1 / (q : ℝ)) := by
      dsimp [ε, εFn]; rw [← Real.inv_rpow (by positivity), inv_div]
    have hpow_q : (ε⁻¹) ^ q = B / (C_budget * Real.log B) := by
      rw [hinv_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hlog_inv : Real.log (ε⁻¹) ≤ (1 / (q : ℝ)) * Real.log B := by
      rw [hinv_eq, Real.log_rpow (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (div_le_self hB_pos.le hClog)) (by positivity)
    rw [hpow_q]
    exact ((mul_le_mul_of_nonneg_left hlog_inv (by positivity)).trans_eq
      (by field_simp [hCb.ne', hlogB_pos.ne', hq_pos.ne'])).trans (div_le_self hB_pos.le hq_ge1)
  exact ⟨hε_pos, hε_half, P, N, _, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3,
    τ, b, u_k, l, α_p, hτ_class, hb_class, hl_class, huk, hαp,
    (hbudget hε_pos hε_half hP1 hN1 hP_le hN_le hH_le hK1 hK2 hK3).trans hB_bud, herr1, herr2⟩

end Papers.arxiv_2510_25379
