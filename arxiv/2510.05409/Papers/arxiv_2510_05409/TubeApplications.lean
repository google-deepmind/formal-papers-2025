module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05409.TubeSolvability

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Tube-Type Vector Fields on $\mathbb{T}^1 \times G$ and $\mathbb{T}^2$: Main Theorems

This module completes Section 5 of Dattori da Silva and Pedroso Kowacs
(`arXiv:2510.05409v1`), proving the variable-coefficient main theorems and corollaries on full
untruncated Sobolev spaces `H^1(\mathbb{T}^1 \times G)` (`FourierSeq (tubeProductModel models)`):

* `theo_poincare_tube_counterexample_u2`: Source note 2 counterexample (`main.tex:1118–1121`)
  on `G = U(2) \times U(2)` with `\alpha = \mathrm{liouvilleNumber}\, 3`.
* `tubeFourierPsiInv_grad_counterexample_unscaled_var`: Source note 3 counterexample
  (`main.tex:1143, 1146, 1192`) on `\mathbb{T}^2` with `a(t) = \frac{1}{2}\cos t`, showing that
  `\|\nabla(\Psi^{-1} f)\|_{L^2}` can strictly exceed
  `\sqrt{\mathrm{var}(a) + 1}\,\|\nabla f\|_{L^2}`.
* `coro_tube_1_fixed_delta_mp`, `coro_tube_1_fixed_delta_mpr`, `coro_tube_1_fixed_delta_iff`,
  `coro_tube_1_fixed_delta_unit_mp`, `coro_tube_1_fixed_delta_unit_mpr`: fixed-`\delta`
  quantitative equivalence in Corollary 5.2 with explicit variance
  constants `c / (2(C_X \mathrm{var}(a) + 1))^{(\delta - 1)/2}`.
* `theo_poincare_tube_iff`: Theorem 5.1 on full
  `(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp`.
* `coro_tube_1`: Corollary 5.2, four-way equivalence between directional
  Poincaré for `Y`, directional Poincaré for `Y_0`, global solvability of `Y`
  (`IsTubeGloballySolvable`), and global solvability of `Y_0` (`IsGloballySolvable`).
* `coro_tube_t2_iff`, `coro_tube_t2_of_gt_irrationalityExponent`, `coro_tube_t2_of_quadratic`:
  Corollary 5.3 on full mean-zero `H^1(\mathbb{T}^2)`.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal ContDiff Manifold
namespace Papers.arxiv_2510_05409
/-! ### 1. Counterexample on $U(2) \times U(2)$ (`main.tex:1118–1121`) -/
section TubeDiscrepancyCounterexample

/-- **Counterexample on `G = U(2) \times U(2)` (`main.tex:1118–1121`)**:
For `\alpha = \mathrm{liouvilleNumber}\, 3` (`Liouville \alpha`) and
`X = \mathrm{diag}(0, i\alpha) \oplus \mathrm{diag}(0, -i)` on `G = U(2) \times U(2)`
with `a(t) \equiv 1` (`a_0 = 1`), on the irreducible representations `\xi_{q, p}` of highest weight
`(q, 0) \otimes (p, 0)` (Casimir `\nu_{q, p} = q(q+2) + p(p+2)` and eigenvalues
`i(\alpha r_1 - r_2)` for `0 \le r_1 \le q`, `0 \le r_2 \le p`):
1. At `k = 0`, the `(r_1, r_2) = (0, 0)` mode gives `|0 + 1 \cdot (\alpha \cdot 0 - 0)| = 0`,
   so `\min_{r_1, r_2} |0 + 1 \cdot \mu_{(r_1, r_2)}(\xi_{q, p})| = 0` for every `(q, p)`.
2. Yet for every `\delta \ge 1` and every `C > 0`, there exist `q, p \ge 1` whose `(q, p)`-mode
   has nonzero eigenvalue `0 < |\alpha q - p| < C (1 + \nu_{q, p})^{-(\delta - 1)/2}`,
   violating the directional Poincaré inequality for `Y = \partial_t + X`. -/
theorem theo_poincare_tube_counterexample_u2 :
    let α : ℝ := liouvilleNumber 3
    let μU2 : ℕ → ℕ → ℕ → ℕ → ℝ := fun _ _ r₁ r₂ => α * (r₁ : ℝ) - (r₂ : ℝ)
    let νU2 : ℕ → ℕ → ℝ := fun q p => (q : ℝ) * ((q : ℝ) + 2) + (p : ℝ) * ((p : ℝ) + 2)
    (∀ q p : ℕ, μU2 q p 0 0 = 0) ∧
    ∀ {δ : ℝ} (_ : 1 ≤ δ) {C : ℝ} (_ : 0 < C),
      ∃ (q p : ℕ), 1 ≤ q ∧ 1 ≤ p ∧
        0 < |(0 : ℝ) + 1 * μU2 q p q p| ∧
        |(0 : ℝ) + 1 * μU2 q p q p| < C * (laplacianWeight (νU2 q p)) ^ (-(δ - 1)) := by
  intro α μU2 νU2
  refine ⟨fun q p => by simp [μU2], fun {δ} hδ {C} hC => ?_⟩
  have hliouv : Liouville α := liouville_liouvilleNumber (by norm_num : 2 ≤ (3 : ℕ))
  have hirr : Irrational α := hliouv.irrational
  have hgeom : Summable fun m : ℕ => (1 / 3 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsumm : Summable fun m : ℕ => 1 / (3 : ℝ) ^ m.factorial := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 3) m)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.self_le_factorial m))
  have h3 : (1 / 3 : ℝ) < α := by
    dsimp [α, liouvilleNumber]
    have h01 := hsumm.sum_le_tsum ({0, 1} : Finset ℕ) (fun _ _ => by positivity)
    simp only [one_div] at h01 ⊢
    norm_num at h01
    linarith
  have hα_lt2 : α < 2 := by
    dsimp [α, liouvilleNumber]
    have hle_geom := hsumm.tsum_le_tsum (fun m => by
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 3) m)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.self_le_factorial m))) hgeom
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle_geom
    simp only [one_div] at hle_geom ⊢
    linarith
  let m : ℕ := Nat.ceil (C⁻¹ * (6 : ℝ) ^ (δ - 1)) + 1
  let n : ℕ := Nat.ceil (2 * δ + 1) + m + 2
  obtain ⟨pZ, qZ, hq1, hne, hlt⟩ := hliouv n
  have hpZ_pos : 1 ≤ pZ := by
    by_contra hp0
    have hp_nonpos : (pZ : ℝ) ≤ 0 := by exact_mod_cast (show pZ ≤ 0 by omega)
    have hq_ge2 : (2 : ℝ) ≤ (qZ : ℝ) := by exact_mod_cast (show 2 ≤ qZ by omega)
    have hq_pos : (0 : ℝ) < (qZ : ℝ) := by linarith
    have hdiv_nonpos : (pZ : ℝ) / (qZ : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hp_nonpos hq_pos.le
    have hn2 : 2 ≤ n := by dsimp [n]; omega
    have h4n : (4 : ℝ) ≤ (qZ : ℝ) ^ n := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (qZ : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hq_ge2 2
        _ ≤ (qZ : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn2
    have hinv_lt : 1 / (qZ : ℝ) ^ n < α :=
      (one_div_le_one_div_of_le (by norm_num) (by linarith : (3 : ℝ) ≤ (qZ : ℝ) ^ n)).trans_lt h3
    have habs_ge : α ≤ |α - (pZ : ℝ) / (qZ : ℝ)| :=
      (by linarith : α ≤ α - (pZ : ℝ) / (qZ : ℝ)).trans (le_abs_self _)
    linarith
  let q : ℕ := qZ.toNat
  let p : ℕ := pZ.toNat
  have hq_cast : (q : ℝ) = (qZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hp_cast : (p : ℝ) = (pZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [← hq_cast, ← hp_cast] at hne hlt
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hne_zero : |(0 : ℝ) + 1 * μU2 q p q p| ≠ 0 := by
    simp only [zero_add, one_mul, μU2, abs_ne_zero]
    intro h0
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : (Rat.cast ((p : ℚ) / (q : ℚ)) : ℝ) = α := by
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_iff hq_ne]
      linarith
    exact hirr ⟨(p : ℚ) / (q : ℚ), hrat⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp_le_3q : (p : ℝ) ≤ 3 * (q : ℝ) := by
    have hqn_le1 : 1 / (q : ℝ) ^ n ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
    have hlt_one : (p : ℝ) / (q : ℝ) - α < 1 := by
      rw [abs_sub_comm] at hlt
      exact (le_abs_self _).trans_lt (hlt.trans_le hqn_le1)
    exact ((div_lt_iff₀ hq_pos).mp (by linarith : (p : ℝ) / (q : ℝ) < 3)).le
  have hw_le : laplacianWeight (νU2 q p) ≤ 6 * (q : ℝ) := by
    rw [laplacianWeight_def, ← Real.sqrt_sq (show 0 ≤ 6 * (q : ℝ) by positivity)]
    exact Real.sqrt_le_sqrt (by dsimp only [νU2]; nlinarith)
  refine ⟨q, p, by omega, by omega, abs_pos.mpr (abs_ne_zero.mp hne_zero), ?_⟩
  simp only [zero_add, one_mul, μU2]
  have hexp_nonneg : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
  have hw_rpow : (6 * (q : ℝ)) ^ (-(δ - 1)) ≤ (laplacianWeight (νU2 q p)) ^ (-(δ - 1)) :=
    Real.rpow_le_rpow_of_nonpos
      (laplacianWeight_pos (by dsimp [νU2]; positivity)) hw_le (neg_nonpos.mpr hexp_nonneg)
  have hm : (1 : ℝ) ≤ C * (6 : ℝ) ^ (-(δ - 1)) * (q : ℝ) ^ m := by
    have hqm : (m : ℝ) ≤ (q : ℝ) ^ m :=
      (show (m : ℝ) ≤ (2 : ℝ) ^ m by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le).trans
        (pow_le_pow_left₀ (by norm_num) hq_ge2 m)
    have hm_ge : C⁻¹ * (6 : ℝ) ^ (δ - 1) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [m]; push_cast; linarith)
    have h6inv : ((6 : ℝ) ^ (-(δ - 1)))⁻¹ = (6 : ℝ) ^ (δ - 1) := by
      rw [Real.rpow_neg (by norm_num), inv_inv]
    have hpos_pref : 0 < C * (6 : ℝ) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
    calc (1 : ℝ) = (C * (6 : ℝ) ^ (-(δ - 1))) * (C⁻¹ * (6 : ℝ) ^ (δ - 1)) := by
          rw [← h6inv, ← mul_inv, mul_inv_cancel₀ hpos_pref.ne']
      _ ≤ (C * (6 : ℝ) ^ (-(δ - 1))) * (q : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (hm_ge.trans hqm) hpos_pref.le
  have hliouv_step : |α * (q : ℝ) - (p : ℝ)| < ((q : ℝ) ^ (n - 1 : ℕ))⁻¹ := by
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hmul_q : |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) = |α * (q : ℝ) - (p : ℝ)| := by
      calc |α - (p : ℝ) / (q : ℝ)| * (q : ℝ)
          = |α - (p : ℝ) / (q : ℝ)| * |(q : ℝ)| := by rw [abs_of_pos hq_pos]
        _ = |(α - (p : ℝ) / (q : ℝ)) * (q : ℝ)| := (abs_mul _ _).symm
        _ = |α * (q : ℝ) - (p : ℝ)| := by congr 1; field_simp [hq_ne]
    rw [← hmul_q]
    have hn_sub : n = (n - 1) + 1 := by dsimp [n]
    calc |α - (p : ℝ) / (q : ℝ)| * (q : ℝ)
        < (1 / (q : ℝ) ^ n) * (q : ℝ) := mul_lt_mul_of_pos_right hlt hq_pos
      _ = ((q : ℝ) ^ (n - 1))⁻¹ := by
          have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
            conv_lhs => rw [hn_sub, pow_succ]
          rw [one_div, hpow, mul_inv, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
  have hinv_le : ((q : ℝ) ^ (n - 1 : ℕ))⁻¹ ≤ ((q : ℝ) ^ (δ - 1 + (m : ℝ)))⁻¹ := by
    have hn1_ge : δ - 1 + (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have hceil : 2 * δ + 1 ≤ (Nat.ceil (2 * δ + 1) : ℝ) := Nat.le_ceil _
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (Nat.ceil (2 * δ + 1) : ℝ) + (m : ℝ) + 1 := by
        have hsub : n - 1 = Nat.ceil (2 * δ + 1) + m + 1 := by dsimp [n]
        rw [hsub]; push_cast; rfl
      linarith
    exact inv_anti₀ (Real.rpow_pos_of_pos hq_pos _)
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hn1_ge)
  have hC_bound : ((q : ℝ) ^ (δ - 1 + (m : ℝ)))⁻¹ ≤ C * (6 * (q : ℝ)) ^ (-(δ - 1)) := by
    rw [Real.rpow_add hq_pos, mul_inv, Real.mul_rpow (by norm_num) hq_pos.le,
      Real.rpow_neg hq_pos.le, ← mul_assoc]
    calc ((q : ℝ) ^ (δ - 1))⁻¹ * ((q : ℝ) ^ (m : ℝ))⁻¹
        = (1 * ((q : ℝ) ^ (m : ℝ))⁻¹) * ((q : ℝ) ^ (δ - 1))⁻¹ := by ring
      _ ≤ ((C * (6 : ℝ) ^ (-(δ - 1)) * (q : ℝ) ^ m) * ((q : ℝ) ^ (m : ℝ))⁻¹) *
            ((q : ℝ) ^ (δ - 1))⁻¹ := by gcongr
      _ = C * (6 : ℝ) ^ (-(δ - 1)) * ((q : ℝ) ^ (δ - 1))⁻¹ := by
          rw [Real.rpow_natCast]
          have hqm_ne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq_pos.ne'
          field_simp [hqm_ne]
  calc |α * (q : ℝ) - (p : ℝ)|
      < ((q : ℝ) ^ (n - 1 : ℕ))⁻¹ := hliouv_step
    _ ≤ ((q : ℝ) ^ (δ - 1 + (m : ℝ)))⁻¹ := hinv_le
    _ ≤ C * (6 * (q : ℝ)) ^ (-(δ - 1)) := hC_bound
    _ ≤ C * (laplacianWeight (νU2 q p)) ^ (-(δ - 1)) :=
        mul_le_mul_of_nonneg_left hw_rpow hC.le

end TubeDiscrepancyCounterexample

/-! ### 2. Gradient-bound counterexample on $\mathbb{T}^2$ (`main.tex:1143, 1146, 1192`) -/

section TubeGradientCounterexample

/-- Spatial eigenvalues `\mu_0(\xi) = \xi_0` of `\partial_x` on `\mathbb{T}^1_x`. -/
def torus1DerivEig (ξ : Fin 1 → ℤ) : Fin (torusIrrepModel 1 ξ).dim → ℝ :=
  fun _ => (ξ 0 : ℝ)

theorem torus1DerivEig_sq_le (ξ : Fin 1 → ℤ) (r : Fin (torusIrrepModel 1 ξ).dim) :
    (torus1DerivEig ξ r) ^ 2 ≤ 1 * torusLaplacianEig ξ := by
  simp [torus1DerivEig, torusLaplacianEig_def]

/-- **Counterexample on `\mathbb{T}^2` (`main.tex:1143, 1146, 1192`)**:
In `main.tex:1143`, expanding `|\partial_t(\widehat{\Psi^{-1} f})(t, \xi)|^2` drops the cross term
`2\mathrm{Re}\langle \partial_t\widehat{f}, i\mu_r(\xi)(a(t) - a_0)\widehat{f}\rangle` and claims
`\|\nabla(\Psi^{-1} f)\|_{L^2} \le (\mathrm{var}(a) + 1)^{1/2} \|\nabla f\|_{L^2}`.
For `a(t) = \frac{1}{2}\cos t` (`a_0 = 0`, `\mathrm{var}(a) = \frac{1}{4}`, `C_X = 1` for
`X = \partial_x`) and `f = \Psi^{-1}_{a, \partial_x}(e^{i x}) \in C^\infty(\mathbb{T}^2)`,
`\|\nabla f\|_{L^2}^2 = \frac{9}{8}` while `\|\nabla(\Psi^{-1} f)\|_{L^2}^2 = \frac{3}{2} =
\frac{48}{32} > \frac{45}{32} = (\mathrm{var}(a) + 1)\|\nabla f\|_{L^2}^2`, refuting the unscaled
constant and showing why the Cauchy--Schwarz factor `2` in `2(C_X \mathrm{var}(a) + 1)` is needed.
-/
theorem tubeFourierPsiInv_grad_counterexample_unscaled_var :
    let a : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.cos t
    ∃ f : FourierSeq (tubeProductModel (torusIrrepModel 1)),
      ContDiff ℝ ∞ a ∧
      Function.Periodic a (2 * Real.pi) ∧
      MemSmooth (tubeLaplacianEig torusLaplacianEig) f ∧
      Real.sqrt (tubeCircleVar a + 1) *
          gradientNorm (tubeLaplacianEig torusLaplacianEig) f <
        gradientNorm (tubeLaplacianEig torusLaplacianEig)
          (tubeFourierPsiInv a torus1DerivEig f) := by
  intro a
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul Real.contDiff_cos
  have ha_per : Function.Periodic a (2 * Real.pi) := fun t => by
    dsimp only [a]; rw [Real.cos_add_two_pi]
  have ha_mean : tubeCircleMean a = 0 := by
    rw [tubeCircleMean_def]
    dsimp only [a]
    rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero]
    ring
  have ha_var : tubeCircleVar a ≤ 1 / 4 := by
    rw [tubeCircleVar_def]
    refine csSup_le ⟨(a 0 - tubeCircleMean a) ^ 2, ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, _, rfl⟩
    dsimp only [a]
    rw [ha_mean, sub_zero]
    nlinarith [Real.cos_sq_le_one s]
  let ξ₁ : Fin 1 → ℤ := fun _ => 1
  let e₀ : EuclideanSpace ℂ (Fin (tubeProductModel (torusIrrepModel 1) (0, ξ₁)).dim) :=
    WithLp.toLp 2 fun _ => (1 : ℂ)
  let g₀ : FourierSeq (tubeProductModel (torusIrrepModel 1)) :=
    singleModeCol (0, ξ₁) e₀ ⟨0, by simp [tubeProductModel_dim]⟩
  let f : FourierSeq (tubeProductModel (torusIrrepModel 1)) :=
    tubeFourierPsiInv a torus1DerivEig g₀
  have hg₀_smooth : MemSmooth (tubeLaplacianEig torusLaplacianEig) g₀ :=
    fun s => memSobolev_singleModeCol (tubeLaplacianEig torusLaplacianEig) s (0, ξ₁) e₀ _
  have hμ_bound : ∃ B > 0, ∀ (ξ : Fin 1 → ℤ) (r : Fin (torusIrrepModel 1 ξ).dim),
      |torus1DerivEig ξ r| ≤ B * laplacianWeight (torusLaplacianEig ξ) := by
    refine ⟨1, zero_lt_one, fun ξ r => ?_⟩
    rw [one_mul, laplacianWeight_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by have := torus1DerivEig_sq_le ξ r; linarith)
  have hf_smooth : MemSmooth (tubeLaplacianEig torusLaplacianEig) f :=
    memSmooth_tubeFourierPsiInv torusLaplacianEig_nonneg ha ha_per torus1DerivEig hμ_bound
      hg₀_smooth
  refine ⟨f, ha, ha_per, hf_smooth, ?_⟩
  -- Compute `∫_0^{2π} cos^2 t dt = π`.
  have hint_cos2 : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2) = Real.pi := by
    let F : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * t) / 4
    have hderiv : ∀ t : ℝ, HasDerivAt F (Real.cos t ^ 2) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have h2 := (((hasDerivAt_id t).const_mul (2 : ℝ)).sin).div_const 4
      refine (h1.add h2).congr_deriv ?_
      dsimp only [id_eq]; rw [Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
    dsimp only [F]
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_two_pi, mul_zero, Real.sin_zero]; ring
  -- Evaluate `gradientNormSq` when `u` is supported on `ξ₁` with phase-factor modes.
  have hgrad_phase : ∀ (w : ℝ) (u : FourierSeq (tubeProductModel (torusIrrepModel 1))),
      (∀ (k : ℤ) (ξ : Fin 1 → ℤ), ξ ≠ ξ₁ → u (k, ξ) = 0) →
      (∀ k : ℤ, u (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩
        ⟨0, by simp [tubeProductModel_dim]⟩ = circleFourierCoeff (tubePhaseExp (-a) w) k) →
      gradientNormSq (tubeLaplacianEig torusLaplacianEig) u = 1 + w ^ 2 / 8 := by
    intro w u hzero_ne hval
    let h : ℝ → ℂ := tubePhaseExp (-a) w
    have hh_cd : ContDiff ℝ ∞ h := contDiff_tubePhaseExp (contDiff_neg_fn ha) w
    have hh_per : Function.Periodic h (2 * Real.pi) :=
      tubePhaseExp_periodic (contDiff_neg_fn ha).continuous (periodic_neg ha_per) w
    obtain ⟨hh_diff, hh'⟩ := contDiff_infty_iff_deriv.mp hh_cd
    have hh'_per : Function.Periodic (deriv h) (2 * Real.pi) := fun t => by
      have hcomp : (fun τ => h (τ + 2 * Real.pi)) = h := funext hh_per
      rw [← deriv_comp_add_const h (2 * Real.pi) t, hcomp]
    obtain ⟨hs0, hsum0_eq⟩ := circleFourierCoeff_sq_tsum hh_cd hh_per
    have hsum0 : (∑' k : ℤ, ‖circleFourierCoeff h k‖ ^ 2) = 1 := by
      rw [hsum0_eq]
      have hn1 : ∀ t : ℝ, ‖h t‖ ^ 2 = 1 := fun t => by
        dsimp only [h]; rw [norm_tubePhaseExp, one_pow]
      simp_rw [hn1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    have hterm_d : ∀ k : ℤ,
        (k : ℝ) ^ 2 * ‖circleFourierCoeff h k‖ ^ 2 = ‖circleFourierCoeff (deriv h) k‖ ^ 2 :=
      fun k => by
        rw [circleFourierCoeff_deriv hh_diff hh'.continuous hh_per k, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    obtain ⟨hsd_raw, hsum_d_raw⟩ := circleFourierCoeff_sq_tsum hh' hh'_per
    have hsd : Summable fun k : ℤ => (k : ℝ) ^ 2 * ‖circleFourierCoeff h k‖ ^ 2 :=
      hsd_raw.congr fun k => (hterm_d k).symm
    have hsum_d : (∑' k : ℤ, (k : ℝ) ^ 2 * ‖circleFourierCoeff h k‖ ^ 2) = w ^ 2 / 8 := by
      simp_rw [hterm_d]
      rw [hsum_d_raw]
      have hdh_norm : ∀ t : ℝ, ‖deriv h t‖ ^ 2 = (w ^ 2 / 4) * Real.cos t ^ 2 := fun t => by
        dsimp only [h]
        rw [(hasDerivAt_tubePhaseExp (contDiff_neg_fn ha).continuous w t).deriv,
          tubeCircleMean_neg, ha_mean]
        change ‖-Complex.I * (w : ℂ) * ((-a t - -0 : ℝ) : ℂ) * tubePhaseExp (-a) w t‖ ^ 2 = _
        rw [norm_mul, norm_tubePhaseExp, mul_one, norm_mul, norm_mul, norm_neg, Complex.norm_I,
          one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, sq_abs, sq_abs]
        dsimp only [a]; ring
      simp_rw [hdh_norm]
      rw [intervalIntegral.integral_const_mul, hint_cos2]
      have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]; ring
    have hhs_ξ1 : ∀ k : ℤ,
        u (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩ ⟨0, by simp [tubeProductModel_dim]⟩ =
          circleFourierCoeff h k := hval
    have heig1 : torusLaplacianEig ξ₁ = 1 := by simp [torusLaplacianEig_def, ξ₁]
    have hsum_term : Summable fun k : ℤ =>
        tubeLaplacianEig torusLaplacianEig (k, ξ₁) *
          ‖u (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩
            ⟨0, by simp [tubeProductModel_dim]⟩‖ ^ 2 := by
      refine (hsd.add hs0).congr fun k => ?_
      rw [tubeLaplacianEig_def, heig1, hhs_ξ1 k]; ring
    rw [gradientNormSq_singleFreq_oneDim torusLaplacianEig_nonneg ξ₁
      (torusIrrepModel_dim 1 ξ₁) u hzero_ne hsum_term]
    have hfn_eq : (fun k : ℤ =>
        tubeLaplacianEig torusLaplacianEig (k, ξ₁) *
          ‖u (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩
            ⟨0, by simp [tubeProductModel_dim]⟩‖ ^ 2) =
        fun k : ℤ => (k : ℝ) ^ 2 * ‖circleFourierCoeff h k‖ ^ 2 +
          ‖circleFourierCoeff h k‖ ^ 2 := funext fun k => by
      rw [tubeLaplacianEig_def, heig1, hhs_ξ1 k]; ring
    rw [hfn_eq, hsd.tsum_add hs0, hsum_d, hsum0]; ring
  -- Verify mode formulas for `f` (`w = 1`) and `tubeFourierPsiInv a torus1DerivEig f` (`w = 2`).
  let r0_ξ1 : Fin (torusIrrepModel 1 ξ₁).dim := ⟨0, (torusIrrepModel 1 ξ₁).dim_pos⟩
  have hr0 : r0_ξ1 = ⟨0, by simp⟩ := Fin.ext rfl
  have hg₀_ξ1 : ∀ m : ℤ,
      g₀ (m, ξ₁) r0_ξ1 r0_ξ1 = if m = 0 then (1 : ℂ) else 0 := fun m => by
    by_cases hm : m = 0
    · subst hm; rw [hr0]; dsimp only [g₀]; rw [singleModeCol_apply_self]; rfl
    · dsimp only [g₀]; rw [singleModeCol_apply_ne (fun h => hm (Prod.mk.inj h).1)]
      simp [hm]; rfl
  have hf_ne : ∀ (k : ℤ) (ξ : Fin 1 → ℤ), ξ ≠ ξ₁ → f (k, ξ) = 0 := fun k ξ hξ => by
    simpa [f, tubeFourierPsiInv_eq_neg, g₀] using
      tubeFourierPsi_singleModeCol_oneDim_ne (-a) torus1DerivEig 0 ξ₁ e₀ _ hξ
  have hf_val : ∀ k : ℤ,
      f (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩ ⟨0, by simp [tubeProductModel_dim]⟩ =
        circleFourierCoeff (tubePhaseExp (-a) 1) k := fun k => by
    have h := tubeFourierPsi_singleModeCol_oneDim_self (-a) torus1DerivEig 0 ξ₁ e₀
      ⟨0, by simp [tubeProductModel_dim]⟩ r0_ξ1 rfl (Fin.ext rfl) k
    rw [show torus1DerivEig ξ₁ r0_ξ1 = 1 by simp [torus1DerivEig, ξ₁], sub_zero] at h
    dsimp only [f, g₀]; rw [tubeFourierPsiInv_eq_neg]
    refine Eq.trans ?_ h
    congr 2
  have hf2_ne : ∀ (k : ℤ) (ξ : Fin 1 → ℤ), ξ ≠ ξ₁ →
      tubeFourierPsiInv a torus1DerivEig f (k, ξ) = 0 := fun k ξ hξ => by
    ext r c
    change Fin (torusIrrepModel 1 ξ).dim at r c
    change tubeFourierPsiInv a torus1DerivEig f (k, ξ) r c = 0
    rw [tubeFourierPsiInv_eq_neg, tubeFourierPsi_apply_mk]
    have h0 : (fun m : ℤ => f (m, ξ) r c) = fun _ => 0 :=
      funext fun m => by rw [hf_ne m ξ hξ]; rfl
    rw [h0, circleConvSeq_zero_right]
  have hf2_val : ∀ k : ℤ,
      tubeFourierPsiInv a torus1DerivEig f (k, ξ₁)
        ⟨0, by simp [tubeProductModel_dim]⟩ ⟨0, by simp [tubeProductModel_dim]⟩ =
        circleFourierCoeff (tubePhaseExp (-a) 2) k := fun k => by
    change tubeFourierPsiInv a torus1DerivEig f (k, ξ₁) r0_ξ1 r0_ξ1 = _
    rw [tubeFourierPsiInv_eq_neg, tubeFourierPsi_apply_mk]
    have heig1 : torus1DerivEig ξ₁ r0_ξ1 = 1 := by simp [torus1DerivEig, ξ₁]
    have hrow : (fun m : ℤ => f (m, ξ₁) r0_ξ1 r0_ξ1) =
        circleConvSeq (tubePhaseExp (-a) 1) (fun m => g₀ (m, ξ₁) r0_ξ1 r0_ξ1) := by
      ext m
      change tubeFourierPsiInv a torus1DerivEig g₀ (m, ξ₁) r0_ξ1 r0_ξ1 = _
      rw [tubeFourierPsiInv_eq_neg, tubeFourierPsi_apply_mk, heig1]
    have hc_g0 : ∀ m : ℤ, ‖g₀ (m, ξ₁) r0_ξ1 r0_ξ1‖ ≤ 1 * (1 + |(m : ℝ)|) ^ 0 := fun m => by
      rw [hg₀_ξ1 m, pow_zero, mul_one]
      split_ifs <;> simp
    rw [heig1, hrow, circleConvSeq_comp_of_poly_growth
      (contDiff_tubePhaseExp (contDiff_neg_fn ha) 1)
      (tubePhaseExp_periodic (contDiff_neg_fn ha).continuous (periodic_neg ha_per) 1)
      (contDiff_tubePhaseExp (contDiff_neg_fn ha) 1)
      (tubePhaseExp_periodic (contDiff_neg_fn ha).continuous (periodic_neg ha_per) 1)
      zero_lt_one hc_g0 k]
    have hmul2 : (fun t => tubePhaseExp (-a) 1 t * tubePhaseExp (-a) 1 t) =
        tubePhaseExp (-a) 2 := by
      ext t; simp only [tubePhaseExp_def, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hmul2, circleConvSeq_def]
    have hfn : (fun m : ℤ =>
        circleFourierCoeff (tubePhaseExp (-a) 2) (k - m) * g₀ (m, ξ₁) r0_ξ1 r0_ξ1) =
        fun m => if m = 0 then circleFourierCoeff (tubePhaseExp (-a) 2) (k - m) else 0 :=
      funext fun m => by rw [hg₀_ξ1 m, mul_ite, mul_one, mul_zero]
    rw [hfn, tsum_eq_single 0 (fun m hm => by simp only [hm, ↓reduceIte])]
    simp only [↓reduceIte, sub_zero]
  have hgsq_f : gradientNormSq (tubeLaplacianEig torusLaplacianEig) f = 9 / 8 := by
    rw [hgrad_phase 1 f hf_ne hf_val]; norm_num
  have hgsq_f2 : gradientNormSq (tubeLaplacianEig torusLaplacianEig)
      (tubeFourierPsiInv a torus1DerivEig f) = 3 / 2 := by
    rw [hgrad_phase 2 _ hf2_ne hf2_val]; norm_num
  have hvar_pos : 0 ≤ tubeCircleVar a + 1 := by linarith [tubeCircleVar_nonneg a]
  rw [gradientNorm_def, gradientNorm_def, hgsq_f, hgsq_f2, ← Real.sqrt_mul hvar_pos]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- **Counterexample for Definition 3.3's `H^1`-orthogonality vs. `orthKerTubeH1`**
(`main.tex:349–351, 1101, 1148–1174`): for `G = \mathbb{T}^1`, `X = \partial_x`, and
`a(t) = \cos t` (`a_0 = 0`), `u = \Psi_{a, \partial_x}(e^{ix}) \in \ker Y|_{H^1}` and
`f = \Psi_{a, \partial_x}(e^{i(t+x)}) \in C^\infty(\mathbb{T}^2)` satisfy
`f \in (\ker Y|_{H^1})^{\perp_{L^2}}` (`f \in orthKerTubeH1`), yet
`\langle f, u \rangle_{H^1} = -1/2 \ne 0`, showing why `orthKerTubeH1` uses the `L^2` inner
product `sobolevInner ... 0` rather than the `H^1` inner product `sobolevInner ... 1`. -/
theorem remark_tube_ran_ker_H1_orth_counterexample :
    let a : ℝ → ℝ := fun t => Real.cos t
    let ξ₁ : Fin 1 → ℤ := fun _ => 1
    let e₀ : EuclideanSpace ℂ (Fin (tubeProductModel (torusIrrepModel 1) (0, ξ₁)).dim) :=
      WithLp.toLp 2 fun _ => (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin (tubeProductModel (torusIrrepModel 1) (1, ξ₁)).dim) :=
      WithLp.toLp 2 fun _ => (1 : ℂ)
    let u₀ : FourierSeq (tubeProductModel (torusIrrepModel 1)) :=
      singleModeCol (0, ξ₁) e₀ ⟨0, by simp [tubeProductModel_dim]⟩
    let f₀ : FourierSeq (tubeProductModel (torusIrrepModel 1)) :=
      singleModeCol (1, ξ₁) e₁ ⟨0, by simp [tubeProductModel_dim]⟩
    let u := tubeFourierPsi a torus1DerivEig u₀
    let f := tubeFourierPsi a torus1DerivEig f₀
    MemSmooth (tubeLaplacianEig torusLaplacianEig) u ∧
    MemSmooth (tubeLaplacianEig torusLaplacianEig) f ∧
    tubeFourierY a torus1DerivEig u = 0 ∧
    f ∈ orthKerTubeH1 torusLaplacianEig a torus1DerivEig ∧
    sobolevInner (tubeLaplacianEig torusLaplacianEig) 1 f u ≠ 0 := by
  intro a ξ₁ e₀ e₁ u₀ f₀ u f
  have ha : ContDiff ℝ ∞ a := Real.contDiff_cos
  have ha_per : Function.Periodic a (2 * Real.pi) := Real.cos_periodic
  have ha_mean : tubeCircleMean a = 0 := by
    rw [tubeCircleMean_def]; simp [a, integral_cos]
  have hμ_bound : ∃ B > 0, ∀ (ξ : Fin 1 → ℤ) (r : Fin (torusIrrepModel 1 ξ).dim),
      |torus1DerivEig ξ r| ≤ B * laplacianWeight (torusLaplacianEig ξ) :=
    ⟨1, zero_lt_one, fun ξ r => by
      rw [one_mul, ← Real.sqrt_sq_eq_abs, laplacianWeight_def]
      exact Real.sqrt_le_sqrt (by nlinarith [torus1DerivEig_sq_le ξ r])⟩
  have hu₀_sm : MemSmooth (tubeLaplacianEig torusLaplacianEig) u₀ :=
    fun s => memSobolev_singleModeCol (tubeLaplacianEig torusLaplacianEig) s (0, ξ₁) e₀ _
  have hf₀_sm : MemSmooth (tubeLaplacianEig torusLaplacianEig) f₀ :=
    fun s => memSobolev_singleModeCol (tubeLaplacianEig torusLaplacianEig) s (1, ξ₁) e₁ _
  have hu_sm := memSmooth_tubeFourierPsi torusLaplacianEig_nonneg ha ha_per
    torus1DerivEig hμ_bound hu₀_sm
  have hf_sm := memSmooth_tubeFourierPsi torusLaplacianEig_nonneg ha ha_per
    torus1DerivEig hμ_bound hf₀_sm
  have hY0_u0 : multiplierApply (tubeSymbolY0 (tubeCircleMean a) torus1DerivEig) u₀ = 0 := by
    ext p r c
    by_cases hp : p = (0, ξ₁)
    · subst hp
      dsimp only [u₀]
      rw [multiplierApply_apply, tubeSymbolY0_def]
      simp only [ha_mean, Int.cast_zero, zero_mul, add_zero, Complex.ofReal_zero, mul_zero]
      rw [Matrix.diagonal_zero, Matrix.zero_mul]; rfl
    · rw [multiplierApply_singleModeCol, singleModeCol_apply_ne hp]; rfl
  have hYu : tubeFourierY a torus1DerivEig u = 0 := by
    dsimp only [u]
    rw [tubeFourierY_psi torusLaplacianEig_nonneg ha ha_per torus1DerivEig hu₀_sm.memDistribution,
      hY0_u0, tubeFourierPsi_zero]
  have hf_orth : f ∈ orthKerTubeH1 torusLaplacianEig a torus1DerivEig := by
    rw [mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev torusLaplacianEig_nonneg ha ha_per
      torus1DerivEig zero_lt_one torus1DerivEig_sq_le hf_sm.memDistribution]
    rw [tubeFourierPsiInv_psi torusLaplacianEig_nonneg ha ha_per torus1DerivEig
      hf₀_sm.memDistribution, mem_orthKerSobolev_iff]
    refine ⟨by simpa using hf₀_sm 1, fun v hv hYv => ?_⟩
    have hv1 : v (1, ξ₁) = 0 := by
      ext r c
      have h0 := congrArg (fun seq : FourierSeq (tubeProductModel (torusIrrepModel 1)) =>
        seq (1, ξ₁) r c) hYv
      rw [multiplierApply_apply, tubeSymbolY0_def] at h0
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ha_mean, Int.cast_one, zero_mul,
        add_zero, Complex.ofReal_zero, mul_one, Pi.zero_apply, Matrix.zero_apply] at h0
      rw [Fintype.sum_eq_single r fun j hj => absurd (Fin.ext (by
        have := j.isLt; have := r.isLt
        simp only [tubeProductModel_dim, torusIrrepModel_dim] at *; omega)) hj] at h0
      simp only [↓reduceIte, mul_eq_zero, Complex.I_ne_zero, false_or] at h0; exact h0
    rw [sobolevInner_def]
    have hterm0 : ∀ p : ℤ × (Fin 1 → ℤ),
        ((tubeProductModel (torusIrrepModel 1) p).dim : ℂ) *
          (laplacianWeight (tubeLaplacianEig torusLaplacianEig p) ^
            ((2 : ℝ) * (1 + (1 - 1))) : ℝ) * hsInner (f₀ p) (v p) = 0 := fun p => by
      by_cases hp : p = (1, ξ₁)
      · subst hp; rw [hv1, hsInner_def]
        simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
      · have hf0p : f₀ p = 0 := by ext r c; dsimp only [f₀]; rw [singleModeCol_apply_ne hp]
        rw [hf0p, hsInner_def]
        simp only [Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    exact (tsum_congr hterm0).trans tsum_zero
  refine ⟨hu_sm, hf_sm, hYu, hf_orth, ?_⟩
  let h₀ : ℝ → ℂ := tubePhaseExp a 1
  let h₁ : ℝ → ℂ := fun t => h₀ t * (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ)
  have hh₀_cd : ContDiff ℝ ∞ h₀ := contDiff_tubePhaseExp ha 1
  have hh₀_per : Function.Periodic h₀ (2 * Real.pi) :=
    tubePhaseExp_periodic ha.continuous ha_per 1
  have hh₁_cd : ContDiff ℝ ∞ h₁ := hh₀_cd.mul (contDiff_fourier_coe 1)
  have hh₁_per : Function.Periodic h₁ (2 * Real.pi) := fun t => by
    dsimp only [h₁]; rw [hh₀_per t]; congr 1; exact periodic_fourier_coe 1 t
  have hh₁_coeff : ∀ k : ℤ, circleFourierCoeff h₀ (k - 1) = circleFourierCoeff h₁ k := fun k => by
    rw [circleFourierCoeff_eq_intervalIntegral, circleFourierCoeff_eq_intervalIntegral]
    congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    have hf1 : (fourier (-(k - 1)) (t : AddCircle (2 * Real.pi)) : ℂ) =
        (fourier (-k) (t : AddCircle (2 * Real.pi)) : ℂ) *
          (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) := by
      rw [show -(k - 1) = -k + 1 by ring, fourier_add]
    rw [hf1]; dsimp only [h₁]; ring
  let r0 : Fin (torusIrrepModel 1 ξ₁).dim := ⟨0, by simp [torusIrrepModel_dim]⟩
  have hr0 : r0 = ⟨0, by simp⟩ := Fin.ext rfl
  have hu_ne : ∀ (k : ℤ) (ξ : Fin 1 → ℤ), ξ ≠ ξ₁ → u (k, ξ) = 0 := fun k ξ hξ =>
    tubeFourierPsi_singleModeCol_oneDim_ne a torus1DerivEig 0 ξ₁ e₀ _ hξ
  have hu_val : ∀ k : ℤ,
      u (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩ ⟨0, by simp [tubeProductModel_dim]⟩ =
        circleFourierCoeff h₀ k := fun k => by
    have h := tubeFourierPsi_singleModeCol_oneDim_self a torus1DerivEig 0 ξ₁ e₀
      ⟨0, by simp [tubeProductModel_dim]⟩ r0 rfl (Fin.ext rfl) k
    rw [show torus1DerivEig ξ₁ r0 = 1 by simp [torus1DerivEig, ξ₁], sub_zero] at h
    dsimp only [u, u₀]; refine Eq.trans ?_ h; congr 2
  have hf_val : ∀ k : ℤ,
      f (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩ ⟨0, by simp [tubeProductModel_dim]⟩ =
        circleFourierCoeff h₁ k := fun k => by
    have h := tubeFourierPsi_singleModeCol_oneDim_self a torus1DerivEig 1 ξ₁ e₁
      ⟨0, by simp [tubeProductModel_dim]⟩ r0 rfl (Fin.ext rfl) k
    rw [show torus1DerivEig ξ₁ r0 = 1 by simp [torus1DerivEig, ξ₁], hh₁_coeff k] at h
    dsimp only [f, f₀]; refine Eq.trans ?_ h; congr 2
  obtain ⟨hh₀_diff, hh₀'⟩ := contDiff_infty_iff_deriv.mp hh₀_cd
  obtain ⟨hh₁_diff, hh₁'⟩ := contDiff_infty_iff_deriv.mp hh₁_cd
  have hdh₀_per : Function.Periodic (deriv h₀) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const h₀ (2 * Real.pi) t, show (fun τ => h₀ (τ + 2 * Real.pi)) = h₀
      from funext hh₀_per]
  have hdh₁_per : Function.Periodic (deriv h₁) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const h₁ (2 * Real.pi) t, show (fun τ => h₁ (τ + 2 * Real.pi)) = h₁
      from funext hh₁_per]
  obtain ⟨hs_d, htsum_d⟩ := circleFourierCoeff_inner_tsum hh₁' hdh₁_per hh₀' hdh₀_per
  obtain ⟨hs_0, htsum_0⟩ := circleFourierCoeff_inner_tsum hh₁_cd hh₁_per hh₀_cd hh₀_per
  have hterm_d : ∀ k : ℤ,
      star (circleFourierCoeff (deriv h₁) k) * circleFourierCoeff (deriv h₀) k =
        (k : ℂ) ^ 2 * (star (circleFourierCoeff h₁ k) * circleFourierCoeff h₀ k) := fun k => by
    rw [circleFourierCoeff_deriv hh₁_diff hh₁'.continuous hh₁_per k,
      circleFourierCoeff_deriv hh₀_diff hh₀'.continuous hh₀_per k]
    simp only [star_mul', Complex.star_def, Complex.conj_I, map_intCast]
    linear_combination -(k : ℂ) ^ 2 * (starRingEnd ℂ) (circleFourierCoeff h₁ k) *
      circleFourierCoeff h₀ k * Complex.I_sq
  have hs_k2 : Summable fun k : ℤ =>
      ((k : ℂ) ^ 2 + 2) * (star (circleFourierCoeff h₁ k) * circleFourierCoeff h₀ k) :=
    ((hs_d.congr hterm_d).add (hs_0.mul_left 2)).congr fun k => by ring
  have heig : ∀ k : ℤ,
      laplacianWeight (tubeLaplacianEig torusLaplacianEig (k, ξ₁)) ^ (2 * (1 : ℝ)) =
      (k : ℝ) ^ 2 + 2 := fun k => by
    rw [mul_one, Real.rpow_two, laplacianWeight_def,
      Real.sq_sqrt (by linarith [tubeLaplacianEig_nonneg torusLaplacianEig_nonneg (k, ξ₁)]),
      tubeLaplacianEig_def]
    simp [torusLaplacianEig_def, ξ₁]; ring
  have hs_inner : Summable fun k : ℤ =>
      ‖(laplacianWeight (tubeLaplacianEig torusLaplacianEig (k, ξ₁)) ^ (2 * (1 : ℝ)) : ℝ) *
        hsInner (f (k, ξ₁)) (u (k, ξ₁))‖ := by
    refine hs_k2.norm.congr fun k => congrArg norm ?_
    have huniv : (Finset.univ : Finset (Fin (tubeProductModel (torusIrrepModel 1)
        (k, ξ₁)).dim)) = {⟨0, by simp [tubeProductModel_dim]⟩} := by
      ext x; have hx : (x : ℕ) < 1 := by simpa [tubeProductModel_dim] using x.isLt
      exact iff_of_true (Finset.mem_univ _)
        (Finset.mem_singleton.mpr (Fin.ext (Nat.lt_one_iff.mp hx)))
    rw [heig k, hsInner_def, huniv, Finset.sum_singleton, Finset.sum_singleton, hf_val k, hu_val k]
    push_cast; ring
  have hsobolev : sobolevInner (tubeLaplacianEig torusLaplacianEig) 1 f u =
      circleFourierCoeff (fun t => star (deriv h₁ t) * deriv h₀ t) 0 +
        2 * circleFourierCoeff (fun t => star (h₁ t) * h₀ t) 0 := by
    rw [sobolevInner_singleFreq_oneDim torusLaplacianEig 1 ξ₁ (torusIrrepModel_dim 1 ξ₁) f u
      hu_ne hs_inner]
    have hfn : (fun k : ℤ =>
        (laplacianWeight (tubeLaplacianEig torusLaplacianEig (k, ξ₁)) ^ (2 * (1 : ℝ)) : ℝ) *
          (star (f (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩
              ⟨0, by simp [tubeProductModel_dim]⟩) *
            u (k, ξ₁) ⟨0, by simp [tubeProductModel_dim]⟩
              ⟨0, by simp [tubeProductModel_dim]⟩)) = fun k : ℤ =>
        star (circleFourierCoeff (deriv h₁) k) * circleFourierCoeff (deriv h₀) k +
          2 * (star (circleFourierCoeff h₁ k) * circleFourierCoeff h₀ k) := funext fun k => by
      rw [heig k, hf_val k, hu_val k, hterm_d k]; push_cast; ring
    rw [hfn, hs_d.tsum_add (hs_0.mul_left 2), htsum_d, tsum_mul_left, htsum_0]
  have hfs_fn : ∀ t : ℝ, star (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) =
      (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) := fun t => by
    rw [fourier_coe_eq_cexp 1 t, fourier_coe_eq_cexp (-1) t, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I]
  have h0_coeff : circleFourierCoeff (fun t => star (h₁ t) * h₀ t) 0 = 0 := by
    have hfn : (fun t : ℝ => star (h₁ t) * h₀ t) =
        fun t : ℝ => (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) := funext fun t => by
      have hu : star (h₀ t) * h₀ t = 1 := by
        dsimp only [h₀]; rw [star_tubePhaseExp, tubePhaseExp_mul_neg]
      dsimp only [h₁]; rw [star_mul', hfs_fn t]
      linear_combination (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) * hu
    rw [hfn, circleFourierCoeff_eq_intervalIntegral]
    simp only [neg_zero, fourier_zero, one_mul]
    rw [intervalIntegral_fourier_coe_eq_zero (m := -1) (by decide), mul_zero]
  have hdh₀_eq : ∀ t : ℝ, deriv h₀ t = -Complex.I * (Real.cos t : ℂ) * h₀ t := fun t => by
    dsimp only [h₀]; rw [(hasDerivAt_tubePhaseExp ha.continuous 1 t).deriv, ha_mean]; simp [a]
  have hdh₁_eq : ∀ t : ℝ, deriv h₁ t =
      Complex.I * (1 - (Real.cos t : ℂ)) *
        (h₀ t * (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ)) := fun t => by
    have hd_f1 : HasDerivAt (fun τ : ℝ =>
        (fourier (1 : ℤ) (τ : AddCircle (2 * Real.pi)) : ℂ))
        (Complex.I * (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ)) t := by
      simp_rw [fourier_coe_eq_cexp 1]
      convert ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp using 1 <;> simp; ring
    have hd_h1 := ((hasDerivAt_tubePhaseExp ha.continuous 1 t).mul hd_f1).deriv
    change deriv h₁ t = _; dsimp only [h₁, h₀]; erw [hd_h1]
    rw [ha_mean]; simp only [a, Complex.ofReal_one, mul_one, sub_zero]; ring
  have hcos_four : ∀ t : ℝ, (Real.cos t : ℂ) =
      ((fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) +
        (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ)) / 2 := fun t => by
    rw [fourier_coe_eq_cexp 1 t, fourier_coe_eq_cexp (-1) t, Complex.ofReal_cos, Complex.cos]
    simp [mul_comm]
  have hd_coeff :
      circleFourierCoeff (fun t => star (deriv h₁ t) * deriv h₀ t) 0 = -(1 / 2 : ℂ) := by
    have hprod_d : (fun t : ℝ => star (deriv h₁ t) * deriv h₀ t) = fun t : ℝ =>
        (-(1 / 2 : ℂ)) + (-(1 / 2 : ℂ)) * (fourier (-2 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) +
          (1 / 4 : ℂ) * (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) +
          (1 / 2 : ℂ) * (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) +
          (1 / 4 : ℂ) * (fourier (-3 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) := funext fun t => by
      rw [hdh₁_eq t, hdh₀_eq t]
      have hu : star (h₀ t) * h₀ t = 1 := by
        dsimp only [h₀]; rw [star_tubePhaseExp, tubePhaseExp_mul_neg]
      have hcos_star : star (Real.cos t : ℂ) = (Real.cos t : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [star_mul', star_mul', star_mul', Complex.star_def, Complex.conj_I, map_sub, map_one,
        ← Complex.star_def, hcos_star, hfs_fn t]
      have hz1 : (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) *
          (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) = 1 := by
        rw [← fourier_add]; simp
      have hz2 : (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) *
          (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) =
          (fourier (-2 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) := by
        rw [← fourier_add]; rfl
      have hz3 : (fourier (-2 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) *
          (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) =
          (fourier (-3 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ) := by
        rw [← fourier_add]; rfl
      rw [hcos_four t, ← hz3, ← hz2]
      set z : ℂ := (fourier (1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ)
      set zi : ℂ := (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) : ℂ)
      linear_combination (1 - (z + zi) / 2) * ((z + zi) / 2) * star (h₀ t) * zi * h₀ t *
        Complex.I_sq - (1 - (z + zi) / 2) * ((z + zi) / 2) * zi * hu +
        (z / 4 + zi / 2 - 1 / 2) * hz1
    rw [hprod_d, circleFourierCoeff_eq_intervalIntegral]
    simp only [neg_zero, fourier_zero, one_mul]
    have hc : ∀ (c : ℂ) (m : ℤ), IntervalIntegrable
        (fun t : ℝ => c * (fourier m (t : AddCircle (2 * Real.pi)) : ℂ))
        volume 0 (2 * Real.pi) := fun c m =>
      (Continuous.const_mul (contDiff_fourier_coe m).continuous c).intervalIntegrable _ _
    have hi0 : ∀ (c : ℂ) (m : ℤ), m ≠ 0 →
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          c * (fourier m (t : AddCircle (2 * Real.pi)) : ℂ)) = 0 := fun c m hm => by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_fourier_coe_eq_zero hm, mul_zero]
    rw [intervalIntegral.integral_add ((((intervalIntegrable_const).add
      (hc _ (-2))).add (hc _ 1)).add (hc _ (-1))) (hc _ (-3)),
      intervalIntegral.integral_add (((intervalIntegrable_const).add
        (hc _ (-2))).add (hc _ 1)) (hc _ (-1)),
      intervalIntegral.integral_add ((intervalIntegrable_const).add (hc _ (-2))) (hc _ 1),
      intervalIntegral.integral_add intervalIntegrable_const (hc _ (-2)),
      intervalIntegral.integral_const, hi0 _ (-2) (by decide), hi0 _ 1 (by decide),
      hi0 _ (-1) (by decide), hi0 _ (-3) (by decide)]
    simp only [sub_zero, add_zero, Complex.real_smul]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    field_simp [hpi]
  rw [hsobolev, hd_coeff, h0_coeff, mul_zero, add_zero]
  norm_num

end TubeGradientCounterexample

/-! ### 3. Repaired Theorem 5.1 and Corollary 5.2
(`main.tex:1107–1202`) -/

section TubeMainTheorems

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

private lemma eig_bound_of_sq {ν : ι → ℝ} (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i) :
    ∃ B > 0, ∀ (i : ι) (r : Fin (models i).dim), |μ i r| ≤ B * laplacianWeight (ν i) := by
  refine ⟨Real.sqrt CX, Real.sqrt_pos.mpr hCX, fun i r => ?_⟩
  rw [laplacianWeight_def, ← Real.sqrt_mul hCX.le, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [hμ_sq i r])

private lemma rpow_sqrt_mul_le {x y K δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 < K)
    (hδ : 1 ≤ δ) (hle : x ≤ Real.sqrt K * y) :
    x ^ (δ - 1) ≤ K ^ ((δ - 1) / 2) * y ^ (δ - 1) := by
  calc x ^ (δ - 1)
      ≤ (Real.sqrt K * y) ^ (δ - 1) := Real.rpow_le_rpow hx hle (sub_nonneg.mpr hδ)
    _ = (Real.sqrt K) ^ (δ - 1) * y ^ (δ - 1) := Real.mul_rpow (Real.sqrt_nonneg _) hy
    _ = K ^ ((δ - 1) / 2) * y ^ (δ - 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hK.le]; ring_nf

/-- **Corollary 5.2, fixed-`\delta` quantitative implication
(`Y \implies Y_0`)**:
If `Y = \partial_t + a(t) X` satisfies the directional Poincaré inequality on
`(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` with exponent `\delta \ge 1` and constant `c > 0`,
then `Y_0 = \partial_t + a_0 X` satisfies the directional Poincaré inequality on
`(\ker Y_0|_{H^1(\mathbb{T}^1 \times G)})^\perp` with explicit constant
`c_0 = c / (2 (C_X \mathrm{var}(a) + 1))^{(\delta - 1)/2} > 0`. -/
theorem coro_tube_1_fixed_delta_mp {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {δ c : ℝ} (hδ : 1 ≤ δ) (_hc : 0 < c)
    (hY : ∀ f ∈ orthKerTubeH1 ν a μ,
      c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) :
    ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 (tubeCircleMean a) μ),
      (c / (2 * (CX * tubeCircleVar a + 1)) ^ ((δ - 1) / 2)) *
        (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
      (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
        sobolevNorm (tubeLaplacianEig ν) 0
          (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) := by
  have hμ_bound := eig_bound_of_sq μ hCX hμ_sq
  let K : ℝ := 2 * (CX * tubeCircleVar a + 1)
  have hK_pos : 0 < K := by dsimp [K]; have := tubeCircleVar_nonneg a; positivity
  have hden_pos : 0 < K ^ ((δ - 1) / 2) := Real.rpow_pos_of_pos hK_pos _
  intro g hg
  have hg1 : MemSobolev (tubeLaplacianEig ν) 1 g := by simpa using hg.1
  have hg0 := memSobolev_zero_of_one hν hg1
  let f := tubeFourierPsi a μ g
  obtain ⟨hf1, hgrad_f⟩ := memSobolev_one_and_gradientNorm_tubeFourierPsi_le hν ha ha_per μ hCX
    hμ_sq hg1
  have hfinv : tubeFourierPsiInv a μ f = g := tubeFourierPsiInv_psi hν ha ha_per μ ⟨1, hg1⟩
  have hf_orth : f ∈ orthKerTubeH1 ν a μ :=
    (mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev hν ha ha_per μ hCX hμ_sq ⟨1, hf1⟩).mpr
      (hfinv.symm ▸ hg)
  have hYf : tubeFourierY a μ f =
      tubeFourierPsi a μ (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) :=
    tubeFourierY_psi hν ha ha_per μ ⟨1, hg1⟩
  have hY0g0 : MemSobolev (tubeLaplacianEig ν) 0
      (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) :=
    (tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound).memSobolev_apply
      (tubeLaplacianEig_nonneg hν) (by convert hg1 using 2; ring)
  have hnorm_f : sobolevNorm (tubeLaplacianEig ν) 0 f = sobolevNorm (tubeLaplacianEig ν) 0 g :=
    (memSobolev_zero_and_norm_tubeFourierPsi hν ha ha_per μ hg0).2
  have hnorm_Yf : sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f) =
      sobolevNorm (tubeLaplacianEig ν) 0
        (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) := by
    rw [hYf]
    exact (memSobolev_zero_and_norm_tubeFourierPsi hν ha ha_per μ hY0g0).2
  have hgrad_pow := rpow_sqrt_mul_le (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _)
    hK_pos hδ hgrad_f
  have hYf_ineq := hY f hf_orth
  rw [hnorm_f, hnorm_Yf] at hYf_ineq
  dsimp only [K] at hden_pos hgrad_pow ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀' hden_pos]
  calc c * (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ
      ≤ (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0
            (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) := hYf_ineq
    _ ≤ (2 * (CX * tubeCircleVar a + 1)) ^ ((δ - 1) / 2) *
          ((gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig ν) 0
              (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g)) := by
        nlinarith [sobolevNorm_nonneg (tubeLaplacianEig ν) 0
          (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g)]

/-- **Corollary 5.2, fixed-`\delta` quantitative implication
(`Y_0 \implies Y`)**:
If `Y_0 = \partial_t + a_0 X` satisfies the directional Poincaré inequality on
`(\ker Y_0|_{H^1(\mathbb{T}^1 \times G)})^\perp` with exponent `\delta \ge 1` and constant
`c_0 > 0`, then `Y = \partial_t + a(t) X` satisfies the directional Poincaré inequality on
`(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` with explicit constant
`c = c_0 / (2 (C_X \mathrm{var}(a) + 1))^{(\delta - 1)/2} > 0`. -/
theorem coro_tube_1_fixed_delta_mpr {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {δ c₀ : ℝ} (hδ : 1 ≤ δ) (_hc₀ : 0 < c₀)
    (hY0 : ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 (tubeCircleMean a) μ),
      c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0
            (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g)) :
    ∀ f ∈ orthKerTubeH1 ν a μ,
      (c₀ / (2 * (CX * tubeCircleVar a + 1)) ^ ((δ - 1) / 2)) *
        (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
      (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
        sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f) := by
  have hμ_bound := eig_bound_of_sq μ hCX hμ_sq
  let K : ℝ := 2 * (CX * tubeCircleVar a + 1)
  have hK_pos : 0 < K := by dsimp [K]; have := tubeCircleVar_nonneg a; positivity
  have hden_pos : 0 < K ^ ((δ - 1) / 2) := Real.rpow_pos_of_pos hK_pos _
  intro f hf
  have hf1 : MemSobolev (tubeLaplacianEig ν) 1 f := hf.1
  have hf0 := memSobolev_zero_of_one hν hf1
  let g := tubeFourierPsiInv a μ f
  obtain ⟨hg1, hgrad_g⟩ := memSobolev_one_and_gradientNorm_tubeFourierPsiInv_le hν ha ha_per μ hCX
    hμ_sq hf1
  have hg_orth : g ∈
      orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 (tubeCircleMean a) μ) :=
    (mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev hν ha ha_per μ hCX hμ_sq ⟨1, hf1⟩).mp hf
  have hY0g0 : MemSobolev (tubeLaplacianEig ν) 0
      (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) :=
    (tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound).memSobolev_apply
      (tubeLaplacianEig_nonneg hν) (by convert hg1 using 2; ring)
  have hnorm_g : sobolevNorm (tubeLaplacianEig ν) 0 g = sobolevNorm (tubeLaplacianEig ν) 0 f :=
    sobolevNorm_zero_tubeFourierPsiInv hν ha ha_per μ hf0
  have hnorm_Yf : sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f) =
      sobolevNorm (tubeLaplacianEig ν) 0
        (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) := by
    rw [tubeFourierY_eq_psi_Y0_psiInv hν ha ha_per μ hμ_bound ⟨1, hf1⟩]
    exact (memSobolev_zero_and_norm_tubeFourierPsi hν ha ha_per μ hY0g0).2
  have hgrad_pow := rpow_sqrt_mul_le (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _)
    hK_pos hδ hgrad_g
  have hY0_ineq := hY0 g hg_orth
  rw [hnorm_g, ← hnorm_Yf] at hY0_ineq
  dsimp only [K] at hden_pos hgrad_pow ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀' hden_pos]
  calc c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ
      ≤ (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f) := hY0_ineq
    _ ≤ (2 * (CX * tubeCircleVar a + 1)) ^ ((δ - 1) / 2) *
          ((gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) := by
        nlinarith [sobolevNorm_nonneg (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)]

/-- **Corollary 5.2, unit-normalized (`C_X = 1`) fixed-`\delta`
implication (`Y \implies Y_0`)** with constant `c / (2(\mathrm{var}(a) + 1))^{(\delta - 1)/2}`. -/
theorem coro_tube_1_fixed_delta_unit_mp {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ ν i)
    {δ c : ℝ} (hδ : 1 ≤ δ) (hc : 0 < c)
    (hY : ∀ f ∈ orthKerTubeH1 ν a μ,
      c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) :
    ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 (tubeCircleMean a) μ),
      (c / (2 * (tubeCircleVar a + 1)) ^ ((δ - 1) / 2)) *
        (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
      (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
        sobolevNorm (tubeLaplacianEig ν) 0
          (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g) := by
  simpa only [one_mul] using coro_tube_1_fixed_delta_mp hν ha ha_per μ zero_lt_one
    (fun i r => by simpa only [one_mul] using hμ_sq i r) hδ hc hY

/-- **Corollary 5.2, unit-normalized (`C_X = 1`) fixed-`\delta`
implication (`Y_0 \implies Y`)** with constant
`c_0 / (2(\mathrm{var}(a) + 1))^{(\delta - 1)/2}`. -/
theorem coro_tube_1_fixed_delta_unit_mpr {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ ν i)
    {δ c₀ : ℝ} (hδ : 1 ≤ δ) (hc₀ : 0 < c₀)
    (hY0 : ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) (tubeSymbolY0 (tubeCircleMean a) μ),
      c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0
            (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g)) :
    ∀ f ∈ orthKerTubeH1 ν a μ,
      (c₀ / (2 * (tubeCircleVar a + 1)) ^ ((δ - 1) / 2)) *
        (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
      (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
        sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f) := by
  simpa only [one_mul] using coro_tube_1_fixed_delta_mpr hν ha ha_per μ zero_lt_one
    (fun i r => by simpa only [one_mul] using hμ_sq i r) hδ hc₀ hY0

/-- **Corollary 5.2, fixed-`\delta` equivalence**:
For fixed `\delta \ge 1`, `Y = \partial_t + a(t) X` satisfies the directional Poincaré inequality
on `(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` if and only if `Y_0 = \partial_t + a_0 X`
satisfies the directional Poincaré inequality on `(\ker Y_0|_{H^1(\mathbb{T}^1 \times G)})^\perp`
with the same exponent `\delta`. -/
theorem coro_tube_1_fixed_delta_iff {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (∃ c > 0, ∀ f ∈ orthKerTubeH1 ν a μ,
      c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) ↔
    (∃ c₀ > 0, ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1)
      (tubeSymbolY0 (tubeCircleMean a) μ),
      c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0
            (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g)) := by
  have hden_pos : 0 < (2 * (CX * tubeCircleVar a + 1)) ^ ((δ - 1) / 2) :=
    Real.rpow_pos_of_pos (by have := tubeCircleVar_nonneg a; positivity) _
  exact ⟨fun ⟨c, hc, hY⟩ => ⟨_, div_pos hc hden_pos,
      coro_tube_1_fixed_delta_mp hν ha ha_per μ hCX hμ_sq hδ hc hY⟩,
    fun ⟨c₀, hc₀, hY0⟩ => ⟨_, div_pos hc₀ hden_pos,
      coro_tube_1_fixed_delta_mpr hν ha ha_per μ hCX hμ_sq hδ hc₀ hY0⟩⟩

/-- **Theorem 5.1 — variable-coefficient characterization on full
`H^1(\mathbb{T}^1 \times G)`**:
Let `a \in C^\infty(\mathbb{T}^1, \mathbb{R})` (`a_0 = \frac{1}{2\pi}\int_0^{2\pi} a(t)\,dt`), let
`X` be a real left-invariant vector field on a compact Lie group `G` with diagonalized symbol
`\sigma_X(\xi) = \mathrm{diag}(i\mu_1(\xi), \dots, i\mu_{d_\xi}(\xi))` satisfying
`|\mu_r(\xi)|^2 \le C_X \nu_\xi` (`C_X > 0`), and fix `\delta \ge 1`.
Then `Y = \partial_t + a(t) X` satisfies the directional Poincaré inequality
`\|\nabla_{\mathbb{T}^1 \times G} f\|_{L^2}^{\delta - 1} \|Y f\|_{L^2} \ge c \|f\|_{L^2}^\delta`
for every `f \in (\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` (`orthKerTubeH1 ν a μ`) if and only
if there exists `C > 0` such that
`|k + a_0 \mu_r(\xi)| \ge C (|k| + \langle \xi \rangle)^{-(\delta - 1)}`
for every `(k, [\xi], r)` with `k + a_0 \mu_r(\xi) \ne 0`. -/
theorem theo_poincare_tube_iff {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} (hν0 : ν i₀ = 0) {νMin : ℝ} (hνMin_pos : 0 < νMin) (hνMin : ∀ i ≠ i₀, νMin ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (∃ c > 0, ∀ f ∈ orthKerTubeH1 ν a μ,
      c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) ↔
    ∃ C > 0, ∀ (k : ℤ) (i : ι) (r : Fin (models i).dim),
      (k : ℝ) + tubeCircleMean a * μ i r ≠ 0 →
      C * (|(k : ℝ)| + laplacianWeight (ν i)) ^ (-(δ - 1)) ≤
        |(k : ℝ) + tubeCircleMean a * μ i r| := by
  have hZeroMode_G : μ i₀ = 0 := by
    ext r; exact sq_eq_zero_iff.mp (le_antisymm (by simpa [hν0] using hμ_sq i₀ r) (sq_nonneg _))
  exact (coro_tube_1_fixed_delta_iff hν ha ha_per μ hCX hμ_sq hδ).trans
    (theo_poincare_tube_Y0_iff hν hνMin_pos hνMin (tubeCircleMean a) μ hZeroMode_G
      (eig_bound_of_sq μ hCX hμ_sq) hδ)

/-- **Theorem 5.1** for a genuine left-invariant vector field `X`
on `G` (`\sigma_X(i) = \mathrm{diag}(i\mu_r(i))`), bridging `tubeFourierY a μ`,
`lieVectorFieldSymbol` of `tubeLieVectorField0 (tubeCircleMean a) X`, and the spectral
Diophantine condition. -/
theorem theo_poincare_tube_lieVectorField_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {i₀ : ι} (hν0 : ν i₀ = 0)
    {νMin : ℝ} (hνMin_pos : 0 < νMin) (hνMin : ∀ i ≠ i₀, νMin ≤ ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (μ : ∀ i : ι, Fin (models i).dim → ℝ)
    (hX : ∀ i : ι, lieVectorFieldSymbol models X i =
      Matrix.diagonal fun r => Complex.I * (μ i r : ℂ))
    {CX : ℝ} (hCX : 0 < CX) (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    let sym0 := lieVectorFieldSymbol (tubeProductModel models)
      (tubeLieVectorField0 (tubeCircleMean a) X)
    ((∃ c > 0, ∀ f ∈ orthKerTubeH1 ν a μ,
      c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) ↔
     (∃ c₀ > 0, ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1) sym0,
      c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (multiplierApply sym0 g))) ∧
    ((∃ c > 0, ∀ f ∈ orthKerTubeH1 ν a μ,
      c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
        (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
          sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)) ↔
     ∃ C > 0, ∀ (k : ℤ) (i : ι) (r : Fin (models i).dim),
       (k : ℝ) + tubeCircleMean a * μ i r ≠ 0 →
       C * (|(k : ℝ)| + laplacianWeight (ν i)) ^ (-(δ - 1)) ≤
         |(k : ℝ) + tubeCircleMean a * μ i r|) := by
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  have hsym : lieVectorFieldSymbol (tubeProductModel models)
      (tubeLieVectorField0 (tubeCircleMean a) X) = tubeSymbolY0 (tubeCircleMean a) μ := by
    ext ⟨k, i⟩ r s
    exact congrFun (congrFun (lieVectorFieldSymbol_tubeLieVectorField0_eq_tubeSymbolY0
      models X (tubeCircleMean a) μ hX k i) r) s
  refine ⟨?_, theo_poincare_tube_iff hν hν0 hνMin_pos hνMin ha ha_per μ hCX hμ_sq hδ⟩
  simpa only [hsym] using coro_tube_1_fixed_delta_iff hν ha ha_per μ hCX hμ_sq hδ

/-- **Corollary 5.2, four-way equivalence (`main.tex:1195–1201`)**:
For `Y = \partial_t + a(t) X` and `Y_0 = \partial_t + a_0 X`
(`a_0 = \frac{1}{2\pi}\int_0^{2\pi} a(t)\,dt`) on `\mathbb{T}^1 \times G`, the following four
statements are pairwise equivalent:
1. `Y` satisfies the directional Poincaré inequality on
   `(\ker Y|_{H^1(\mathbb{T}^1 \times G)})^\perp` for some `\delta \ge 1` and `c > 0`;
2. `Y_0` satisfies the directional Poincaré inequality on
   `(\ker Y_0|_{H^1(\mathbb{T}^1 \times G)})^\perp` for some `\delta \ge 1` and `c_0 > 0`;
3. `Y` is globally solvable (`IsTubeGloballySolvable`);
4. `Y_0` is globally solvable (`IsGloballySolvable`). -/
theorem coro_tube_1 {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hfin_G : ∀ R : ℝ, Set.Finite {i : ι | ν i ≤ R})
    {i₀ : ι} (hν0 : ν i₀ = 0) {νMin : ℝ} (hνMin_pos : 0 < νMin) (hνMin : ∀ i ≠ i₀, νMin ≤ ν i)
    (conjIdx_G : ι ≃ ι) (hdim_G : ∀ i : ι, (models (conjIdx_G i)).dim = (models i).dim)
    (hinv_G : ∀ i : ι, conjIdx_G (conjIdx_G i) = i)
    (hν_conj : ∀ i : ι, ν (conjIdx_G i) = ν i)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_per : Function.Periodic a (2 * Real.pi))
    (μ : ∀ i : ι, Fin (models i).dim → ℝ) {CX : ℝ} (hCX : 0 < CX)
    (hμ_sq : ∀ (i : ι) (r : Fin (models i).dim), (μ i r) ^ 2 ≤ CX * ν i) :
    let P₁ : Prop := ∃ (δ : ℝ) (c : ℝ), 1 ≤ δ ∧ 0 < c ∧
      ∀ f ∈ orthKerTubeH1 ν a μ,
        c * (sobolevNorm (tubeLaplacianEig ν) 0 f) ^ δ ≤
          (gradientNorm (tubeLaplacianEig ν) f) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig ν) 0 (tubeFourierY a μ f)
    let P₂ : Prop := ∃ (δ : ℝ) (c₀ : ℝ), 1 ≤ δ ∧ 0 < c₀ ∧
      ∀ g ∈ orthKerSobolev (tubeLaplacianEig ν) 1 (1 - 1)
        (tubeSymbolY0 (tubeCircleMean a) μ),
        c₀ * (sobolevNorm (tubeLaplacianEig ν) 0 g) ^ δ ≤
          (gradientNorm (tubeLaplacianEig ν) g) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig ν) 0
              (multiplierApply (tubeSymbolY0 (tubeCircleMean a) μ) g)
    let P₃ : Prop := IsTubeGloballySolvable ν conjIdx_G hdim_G a μ
    let P₄ : Prop := IsGloballySolvable (tubeLaplacianEig ν) (tubeConjIdx conjIdx_G)
      (tubeConjDim conjIdx_G hdim_G) (tubeSymbolY0 (tubeCircleMean a) μ)
    (P₁ ↔ P₂) ∧ (P₂ ↔ P₃) ∧ (P₃ ↔ P₄) := by
  intro P₁ P₂ P₃ P₄
  have hZeroMode_G : μ i₀ = 0 := by
    ext r; exact sq_eq_zero_iff.mp (le_antisymm (by simpa [hν0] using hμ_sq i₀ r) (sq_nonneg _))
  have hμ_bound := eig_bound_of_sq μ hCX hμ_sq
  have hinv_tube : ∀ p : ℤ × ι, tubeConjIdx conjIdx_G (tubeConjIdx conjIdx_G p) = p :=
    fun p => by simp [tubeConjIdx_def, hinv_G]
  have hfin_tube : ∀ R : ℝ, Set.Finite {p : ℤ × ι | tubeLaplacianEig ν p ≤ R} := fun R => by
    by_cases hR : R < 0
    · rw [show {p : ℤ × ι | tubeLaplacianEig ν p ≤ R} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        fun p hp => by linarith [tubeLaplacianEig_nonneg hν p, Set.mem_ofPred_eq.mp hp]]
      exact Set.finite_empty
    · push Not at hR
      let K : ℤ := ⌈Real.sqrt R⌉
      refine ((Finset.finite_toSet (Finset.Icc (-K) K)).prod (hfin_G R)).subset fun p hp => ?_
      rw [Set.mem_ofPred_eq, tubeLaplacianEig_def] at hp
      exact ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp <| by
        have hk_sq : (p.1 : ℝ) ^ 2 ≤ R := by linarith [hν p.2]
        exact_mod_cast (show |(p.1 : ℝ)| ≤ Real.sqrt R from by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt hk_sq).trans
            (Int.le_ceil _))), by simp only [Set.mem_ofPred_eq]; linarith [sq_nonneg (p.1 : ℝ)]⟩
  have hgap_tube : ∀ p ≠ ((0, i₀) : ℤ × ι), min 1 νMin ≤ tubeLaplacianEig ν p := fun p hp => by
    by_cases hk : p.1 = 0
    · calc min 1 νMin ≤ νMin := min_le_right 1 νMin
        _ ≤ ν p.2 := hνMin p.2 (fun hi => hp (Prod.ext hk hi))
        _ ≤ (p.1 : ℝ) ^ 2 + ν p.2 := by linarith [sq_nonneg (p.1 : ℝ)]
        _ = tubeLaplacianEig ν p := (tubeLaplacianEig_def ν p).symm
    · have hk1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
        exact_mod_cast (by have := Int.one_le_abs hk; nlinarith [abs_nonneg p.1, sq_abs p.1] :
          (1 : ℤ) ≤ p.1 ^ 2)
      calc min 1 νMin ≤ 1 := min_le_left 1 νMin
        _ ≤ (p.1 : ℝ) ^ 2 := hk1
        _ ≤ (p.1 : ℝ) ^ 2 + ν p.2 := by linarith [hν p.2]
        _ = tubeLaplacianEig ν p := (tubeLaplacianEig_def ν p).symm
  have hZeroMode_tube :
      (tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound).symbol (0, i₀) = 0 := by
    ext r s; simp [tubeMultiplierY0_def, tubeSymbolY0_def, hZeroMode_G]
  have h12 : P₁ ↔ P₂ :=
    ⟨fun ⟨δ, c, hδ, hc, hY⟩ => let ⟨c₀, hc₀, hY0⟩ :=
        (coro_tube_1_fixed_delta_iff hν ha ha_per μ hCX hμ_sq hδ).mp ⟨c, hc, hY⟩
      ⟨δ, c₀, hδ, hc₀, hY0⟩,
     fun ⟨δ, c₀, hδ, hc₀, hY0⟩ => let ⟨c, hc, hY⟩ :=
        (coro_tube_1_fixed_delta_iff hν ha ha_per μ hCX hμ_sq hδ).mpr ⟨c₀, hc₀, hY0⟩
      ⟨δ, c, hδ, hc, hY⟩⟩
  have h42 : P₄ ↔ P₂ := by
    have hgs := coro_globally_solvable_iff_directional_poincare
      (tubeLaplacianEig_nonneg hν) hfin_tube (lt_min zero_lt_one hνMin_pos) hgap_tube
      (tubeConjIdx conjIdx_G) (tubeConjDim conjIdx_G hdim_G) hinv_tube
      (tubeMultiplierY0 hν (tubeCircleMean a) μ hμ_bound) le_rfl (Or.inl hZeroMode_tube)
    simpa only [tubeMultiplierY0_def] using hgs
  have h34 : P₃ ↔ P₄ :=
    isTubeGloballySolvable_iff_Y0 hν conjIdx_G hdim_G hinv_G hν_conj ha ha_per μ hμ_bound
  exact ⟨h12, h42.symm.trans h34.symm, h34⟩

end TubeMainTheorems

/-! ### 4. Application to $\mathbb{T}^2$: $Y = \partial_t + a(t)\partial_x$
(Corollary 5.3) -/

section TubeTorusTwo

/-- When `a_0 = \mathrm{tubeCircleMean}\,a` is irrational, `(\ker Y|_{H^1(\mathbb{T}^2)})^\perp`
coincides with the space of mean-zero functions `{f \in H^1(\mathbb{T}^2) : \widehat{f}(0, 0) = 0}`
(Eq. (5.7), `main.tex:1218–1222`). -/
theorem mem_orthKerTubeH1_t2_iff_zero_at_zero {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : Function.Periodic a (2 * Real.pi)) (hirr : Irrational (tubeCircleMean a))
    (f : FourierSeq (tubeProductModel (torusIrrepModel 1))) :
    f ∈ orthKerTubeH1 torusLaplacianEig a torus1DerivEig ↔
      MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 f ∧ f (0, 0) = 0 := by
  constructor
  · intro hf
    have hf1 : MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 f := hf.1
    have hg_orth := (mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev torusLaplacianEig_nonneg
      ha ha_per torus1DerivEig zero_lt_one torus1DerivEig_sq_le ⟨1, hf1⟩).mp hf
    have hcols := (mem_orthKerSobolev_iff_cols_mem_orthKer
      (tubeLaplacianEig_nonneg torusLaplacianEig_nonneg) 1 0
      (tubeSymbolY0 (tubeCircleMean a) torus1DerivEig) (by simpa using hg_orth.1)).mp
      (by simpa [sub_self] using hg_orth)
    refine ⟨hf1, ?_⟩
    ext r c
    have hd1 : (tubeProductModel (torusIrrepModel 1) (0, 0)).dim = 1 := by
      simp [tubeProductModel_dim]
    have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hc0 : c = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hr0; subst hc0
    have hsym0 : tubeSymbolY0 (tubeCircleMean a) torus1DerivEig (0, 0) = 0 := by
      ext i j; simp [tubeSymbolY0_def, torus1DerivEig]
    let e0 : EuclideanSpace ℂ (Fin (tubeProductModel (torusIrrepModel 1) (0, 0)).dim) :=
      WithLp.toLp 2 fun _ => (1 : ℂ)
    have he0_ker : e0 ∈ LinearMap.ker (Matrix.toEuclideanLin
        (tubeSymbolY0 (tubeCircleMean a) torus1DerivEig (0, 0))) := by
      rw [hsym0, map_zero, LinearMap.ker_zero]; trivial
    have horth0 := (Submodule.mem_orthogonal _ _).mp (hcols (0, 0) ⟨0, by omega⟩) e0 he0_ker
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_eq_single ⟨0, by omega⟩] at horth0
    · have he0_apply : e0 ⟨0, by omega⟩ = 1 := rfl
      change tubeFourierPsiInv a torus1DerivEig f (0, 0) ⟨0, by omega⟩ ⟨0, by omega⟩ *
          star (e0 ⟨0, by omega⟩) = 0 at horth0
      rw [he0_apply, star_one, mul_one] at horth0
      have hpsi0 := tubeFourierPsiInv_apply_of_eig_eq_zero a torus1DerivEig f (0, 0)
        ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp [torus1DerivEig])
      change f (0, 0) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0
      exact hpsi0.symm.trans horth0
    · intro b _ hb; exfalso; exact hb (Fin.ext (by omega))
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rintro ⟨hf1, hf00⟩
    refine (mem_orthKerTubeH1_iff_psiInv_mem_orthKerSobolev torusLaplacianEig_nonneg
      ha ha_per torus1DerivEig zero_lt_one torus1DerivEig_sq_le ⟨1, hf1⟩).mpr ?_
    have hg1 := (memSobolev_one_and_gradientNorm_tubeFourierPsiInv_le torusLaplacianEig_nonneg
      ha ha_per torus1DerivEig zero_lt_one torus1DerivEig_sq_le hf1).1
    rw [sub_self]
    refine (mem_orthKerSobolev_iff_cols_mem_orthKer
      (tubeLaplacianEig_nonneg torusLaplacianEig_nonneg) 1 0
      (tubeSymbolY0 (tubeCircleMean a) torus1DerivEig) (by simpa using hg1)).mpr fun p j => ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hd1 : (tubeProductModel (torusIrrepModel 1) p).dim = 1 := by
      simp [tubeProductModel_dim]
    let r0 : Fin (tubeProductModel (torusIrrepModel 1) p).dim := ⟨0, by omega⟩
    have hj : j = r0 := Fin.ext (by omega)
    subst hj
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single r0]
    · by_cases hp0 : p = (0, 0)
      · subst hp0
        have hpsi0 := tubeFourierPsiInv_apply_of_eig_eq_zero a torus1DerivEig f (0, 0) r0 r0
          (by simp [torus1DerivEig])
        change tubeFourierPsiInv a torus1DerivEig f (0, 0) r0 r0 * star (v r0) = 0
        rw [hpsi0, hf00]
        exact zero_mul _
      · have hres : (p.1 : ℝ) + tubeCircleMean a *
            torus1DerivEig p.2 ⟨0, by simp⟩ ≠ 0 := by
          simp only [torus1DerivEig]
          intro h0
          by_cases hξ0 : p.2 0 = 0
          · have hp2_0 : p.2 = 0 := by ext i; fin_cases i; exact hξ0
            have hp1_0 : p.1 = 0 := by
              rw [hξ0, Int.cast_zero, mul_zero, add_zero] at h0
              exact_mod_cast h0
            exact hp0 (Prod.ext hp1_0 hp2_0)
          · have hξ_ne : (p.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hξ0
            have hrat : (Rat.cast ((-p.1 : ℚ) / (p.2 0 : ℚ)) : ℝ) = tubeCircleMean a := by
              rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
                div_eq_iff hξ_ne]
              linarith
            exact hirr ⟨(-p.1 : ℚ) / (p.2 0 : ℚ), hrat⟩
        have hvr := congrArg (fun z :
            EuclideanSpace ℂ (Fin (tubeProductModel (torusIrrepModel 1) p).dim) => z r0) hv
        simp only [tubeSymbolY0_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal, PiLp.zero_apply] at hvr
        have hdiag_ne : Complex.I * ((p.1 : ℂ) +
            (tubeCircleMean a : ℂ) * (torus1DerivEig p.2 ⟨0, by simp⟩ : ℂ)) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero fun h0 => hres (by exact_mod_cast h0)
        have hv0 : v r0 = 0 := (mul_eq_zero.mp hvr).resolve_left hdiag_ne
        change tubeFourierPsiInv a torus1DerivEig f p r0 r0 * star (v r0) = 0
        rw [hv0, star_zero, mul_zero]
    · intro b _ hb; exfalso; exact hb (Fin.ext (by omega))
    · intro hnot; exact absurd (Finset.mem_univ r0) hnot

private lemma torusFreqNorm_pair_le (k ξ0 : ℤ) :
    torusFreqNorm ![k, ξ0] ≤
      |(k : ℝ)| + laplacianWeight (torusLaplacianEig (fun _ : Fin 1 => ξ0)) := by
  rw [torusFreqNorm_def, torusLaplacianEig_def, Fin.sum_univ_two, laplacianWeight_def,
    torusLaplacianEig_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hrhs : 0 ≤ |(k : ℝ)| + Real.sqrt (1 + (ξ0 : ℝ) ^ 2) :=
    add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  have hsq1 : Real.sqrt (1 + (ξ0 : ℝ) ^ 2) ^ 2 = 1 + (ξ0 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (k : ℝ), Real.sqrt_nonneg (1 + (ξ0 : ℝ) ^ 2)]

private lemma coro_tube_t2_of_diophantineDirectionSet {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : Function.Periodic a (2 * Real.pi))
    (hirr : Irrational (tubeCircleMean a))
    {δ : ℝ} (hδ2 : 2 ≤ δ)
    (hmem_δ : ![1, tubeCircleMean a] ∈ diophantineDirectionSet 2 δ) :
    ∃ ca > 0,
      ∀ f : FourierSeq (tubeProductModel (torusIrrepModel 1)),
        MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 f →
        f (0, 0) = 0 →
        ca * (sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 f) ^ δ ≤
          (gradientNorm (tubeLaplacianEig torusLaplacianEig) f) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0
              (tubeFourierY a torus1DerivEig f) := by
  let a₀ := tubeCircleMean a
  obtain ⟨C, hC, hα⟩ := hmem_δ
  have hbound : ∀ (k : ℤ) (ξ : Fin 1 → ℤ) (r : Fin (torusIrrepModel 1 ξ).dim),
      (k : ℝ) + a₀ * torus1DerivEig ξ r ≠ 0 →
      C * (|(k : ℝ)| + laplacianWeight (torusLaplacianEig ξ)) ^ (-(δ - 1)) ≤
        |(k : ℝ) + a₀ * torus1DerivEig ξ r| := by
    intro k ξ r hres
    let η : Fin 2 → ℤ := ![k, ξ 0]
    have hη_ne : η ≠ 0 := by
      intro h0
      have hk0 : k = 0 := by simpa [η] using congrFun h0 0
      have hξ0 : ξ 0 = 0 := by simpa [η] using congrFun h0 1
      apply hres; simp [torus1DerivEig, hk0, hξ0]
    have hb := hα η hη_ne
    have hsum_eq : ∑ j : Fin 2, (![1, tubeCircleMean a] : Fin 2 → ℝ) j * (η j : ℝ) =
        (k : ℝ) + a₀ * torus1DerivEig ξ r := by
      rw [Fin.sum_univ_two]; simp [η, torus1DerivEig, a₀]
    have hw_le : torusFreqNorm η ≤ |(k : ℝ)| + laplacianWeight (torusLaplacianEig ξ) := by
      have heq : (fun _ : Fin 1 => ξ 0) = ξ := by ext j; fin_cases j; rfl
      simpa [η, heq] using torusFreqNorm_pair_le k (ξ 0)
    have hrpow : (|(k : ℝ)| + laplacianWeight (torusLaplacianEig ξ)) ^ (-(δ - 1)) ≤
        torusFreqNorm η ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos (torusFreqNorm_pos_of_ne_zero hη_ne) hw_le (by linarith)
    exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans (by rw [← hsum_eq]; exact hb)
  obtain ⟨ca, hca, hP⟩ :=
    (theo_poincare_tube_iff torusLaplacianEig_nonneg (i₀ := (0 : Fin 1 → ℤ))
      (by simp [torusLaplacianEig_def]) zero_lt_one
      (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
      ha ha_per torus1DerivEig zero_lt_one torus1DerivEig_sq_le (by linarith)).mpr
      ⟨C, hC, hbound⟩
  exact ⟨ca, hca, fun f hf1 hf00 =>
    hP f ((mem_orthKerTubeH1_t2_iff_zero_at_zero ha ha_per hirr f).mpr ⟨hf1, hf00⟩)⟩

/-- **Corollary 5.3** — full variable-coefficient characterization on
mean-zero `H^1(\mathbb{T}^2)`:
For `Y = \partial_t + a(t)\partial_x` on `\mathbb{T}^2` with
`a \in C^\infty(\mathbb{T}^1, \mathbb{R})`,
there exist `\delta \ge 2` and `c_a > 0` such that
`\|\nabla_{\mathbb{T}^2} f\|_{L^2}^{\delta - 1} \|Y f\|_{L^2} \ge c_a \|f\|_{L^2}^\delta`
for every mean-zero `f \in H^1(\mathbb{T}^2)` (`f (0, 0) = 0`) if and only if
`a_0 = \frac{1}{2\pi}\int_0^{2\pi} a(t)\,dt` is an irrational non-Liouville number. -/
theorem coro_tube_t2_iff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : Function.Periodic a (2 * Real.pi)) :
    (∃ (δ : ℝ) (ca : ℝ), 2 ≤ δ ∧ 0 < ca ∧
      ∀ f : FourierSeq (tubeProductModel (torusIrrepModel 1)),
        MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 f →
        f (0, 0) = 0 →
        ca * (sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 f) ^ δ ≤
          (gradientNorm (tubeLaplacianEig torusLaplacianEig) f) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0
              (tubeFourierY a torus1DerivEig f)) ↔
      Irrational (tubeCircleMean a) ∧ ¬Liouville (tubeCircleMean a) := by
  let a₀ := tubeCircleMean a
  constructor
  · rintro ⟨δ, ca, hδ2, hca, hP⟩
    have hirr : Irrational a₀ := by
      rintro ⟨r, hr⟩
      let q : ℤ := (r.den : ℤ)
      let p : ℤ := -r.num
      have hq_pos : 0 < q := Int.natCast_pos.mpr r.pos
      let ξq : Fin 1 → ℤ := fun _ => q
      have hres : (p : ℝ) + a₀ * (ξq 0 : ℝ) = 0 := by
        simp only [p, q, ξq, Int.cast_neg, Int.cast_natCast, ← hr, Rat.cast_def]
        have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        field_simp [hden]; ring
      let e₀ : EuclideanSpace ℂ (Fin (tubeProductModel (torusIrrepModel 1) (p, ξq)).dim) :=
        WithLp.toLp 2 fun _ => (1 : ℂ)
      let g₀ : FourierSeq (tubeProductModel (torusIrrepModel 1)) :=
        singleModeCol (p, ξq) e₀ ⟨0, by simp [tubeProductModel_dim]⟩
      let f₀ := tubeFourierPsi a torus1DerivEig g₀
      have hg₀_1 : MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 g₀ :=
        memSobolev_singleModeCol (tubeLaplacianEig torusLaplacianEig) 1 (p, ξq) e₀ _
      have hf₀_1 := (memSobolev_one_and_gradientNorm_tubeFourierPsi_le torusLaplacianEig_nonneg
        ha ha_per torus1DerivEig zero_lt_one torus1DerivEig_sq_le hg₀_1).1
      have hξq_ne : (0 : Fin 1 → ℤ) ≠ ξq := by
        intro h0; have hq0 : 0 = q := congrFun h0 0; omega
      have hf₀_00 : f₀ (0, 0) = 0 := by
        ext r' c'
        change Fin (torusIrrepModel 1 0).dim at r' c'
        change tubeFourierPsi a torus1DerivEig g₀ (0, 0) r' c' = 0
        rw [tubeFourierPsi_apply_mk]
        have h0 : (fun m : ℤ => g₀ (m, 0) r' c') = fun _ => 0 := funext fun m => by
          have hne : (m, (0 : Fin 1 → ℤ)) ≠ (p, ξq) := fun h => hξq_ne (Prod.mk.inj h).2
          dsimp only [g₀]; rw [singleModeCol_apply_ne hne]; rfl
        rw [h0, circleConvSeq_zero_right]
      have hsym_pq : tubeSymbolY0 a₀ torus1DerivEig (p, ξq) = 0 := by
        rw [tubeSymbolY0_def, Matrix.diagonal_eq_zero]
        funext r''
        dsimp only [torus1DerivEig]
        have hc : ((p : ℝ) + a₀ * (ξq 0 : ℝ) : ℂ) = 0 := by exact_mod_cast hres
        push_cast at hc
        exact mul_eq_zero_of_right Complex.I hc
      have hY0g₀ : multiplierApply (tubeSymbolY0 a₀ torus1DerivEig) g₀ = 0 := by
        dsimp only [g₀]
        rw [multiplierApply_singleModeCol, hsym_pq, map_zero, LinearMap.zero_apply]
        ext q' r' c'
        by_cases hq' : q' = (p, ξq)
        · subst hq'
          rw [singleModeCol_apply_self]
          change (if c' = _ then (0 : EuclideanSpace ℂ _) r' else 0) = 0
          split_ifs <;> rfl
        · rw [singleModeCol_apply_ne hq']; rfl
      have hYf₀ : tubeFourierY a torus1DerivEig f₀ = 0 := by
        dsimp only [f₀]
        rw [tubeFourierY_psi torusLaplacianEig_nonneg ha ha_per torus1DerivEig ⟨1, hg₀_1⟩,
          hY0g₀, tubeFourierPsi_zero]
      have hnorm_g₀ : sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 g₀ = 1 := by
        have hsq : sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 g₀ ^ 2 = 1 := by
          have hd1 : ((tubeProductModel (torusIrrepModel 1) (p, ξq)).dim : ℝ) = 1 := by
            simp [tubeProductModel_dim]
          have he0_sq : ‖e₀‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq,
              Finset.sum_eq_single ⟨0, by simp [tubeProductModel_dim]⟩]
            · change ‖(1 : ℂ)‖ ^ 2 = 1; norm_num
            · intro b _ hb
              exfalso
              have hd : (tubeProductModel (torusIrrepModel 1) (p, ξq)).dim = 1 := by
                simp [tubeProductModel_dim]
              exact hb (Fin.ext (by omega))
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [sobolevNorm_sq (tubeLaplacianEig_nonneg torusLaplacianEig_nonneg),
            tsum_eq_single (p, ξq)]
          · rw [hd1, one_mul, mul_zero, Real.rpow_zero, one_mul]
            dsimp only [g₀]
            rw [hsNorm_sq_singleModeCol_self, he0_sq]
          · intro q' hq'
            dsimp only [g₀]; rw [singleModeCol_apply_ne hq', hsNorm_zero]; ring
        nlinarith [sobolevNorm_nonneg (tubeLaplacianEig torusLaplacianEig) 0 g₀]
      have hnorm_f₀ : sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 f₀ = 1 :=
        (memSobolev_zero_and_norm_tubeFourierPsi torusLaplacianEig_nonneg ha ha_per
          torus1DerivEig (memSobolev_zero_of_one torusLaplacianEig_nonneg hg₀_1)).2.trans hnorm_g₀
      have hnorm_Yf₀ : sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0
          (tubeFourierY a torus1DerivEig f₀) = 0 := by
        rw [hYf₀, sobolevNorm_def]
        have h0 : (fun q' : ℤ × (Fin 1 → ℤ) =>
            ((tubeProductModel (torusIrrepModel 1) q').dim : ℝ) *
              laplacianWeight (tubeLaplacianEig torusLaplacianEig q') ^ (2 * (0 : ℝ)) *
              hsNorm ((0 : FourierSeq (tubeProductModel (torusIrrepModel 1))) q') ^ 2) =
            fun _ => 0 :=
          funext fun q' => by
            change _ *
              hsNorm (0 : Matrix (Fin (tubeProductModel (torusIrrepModel 1) q').dim)
                (Fin (tubeProductModel (torusIrrepModel 1) q').dim) ℂ) ^ 2 = 0
            rw [hsNorm_zero]; ring
        rw [h0, tsum_zero, Real.sqrt_zero]
      have hPf₀ := hP f₀ hf₀_1 hf₀_00
      rw [hnorm_f₀, hnorm_Yf₀, Real.one_rpow, mul_one, mul_zero] at hPf₀
      linarith
    have hP_orth : ∃ ca > 0, ∀ f ∈ orthKerTubeH1 torusLaplacianEig a torus1DerivEig,
        ca * (sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 f) ^ δ ≤
          (gradientNorm (tubeLaplacianEig torusLaplacianEig) f) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0
              (tubeFourierY a torus1DerivEig f) :=
      ⟨ca, hca, fun f hf => by
        obtain ⟨hf1, hf00⟩ := (mem_orthKerTubeH1_t2_iff_zero_at_zero ha ha_per hirr f).mp hf
        exact hP f hf1 hf00⟩
    obtain ⟨C, hC, hbound⟩ :=
      (theo_poincare_tube_iff torusLaplacianEig_nonneg (i₀ := (0 : Fin 1 → ℤ))
        (by simp [torusLaplacianEig_def]) zero_lt_one
        (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
        ha ha_per torus1DerivEig zero_lt_one torus1DerivEig_sq_le (by linarith)).mp hP_orth
    have hmem : ![1, a₀] ∈ diophantineDirectionSet 2 δ := by
      refine ⟨C * (2 : ℝ) ^ (-(δ - 1)),
        mul_pos hC (Real.rpow_pos_of_pos zero_lt_two _), fun η hη => ?_⟩
      have hres : ((η 0) : ℝ) + a₀ * torus1DerivEig (fun _ : Fin 1 => η 1) ⟨0, by simp⟩ ≠ 0 := by
        simp only [torus1DerivEig]
        intro h0
        by_cases hη1 : η 1 = 0
        · apply hη; ext j; fin_cases j
          · simp only [hη1, Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at h0; exact h0
          · exact hη1
        · have hη1_ne : (η 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hη1
          have hrat : (Rat.cast ((-η 0 : ℚ) / (η 1 : ℚ)) : ℝ) = a₀ := by
            rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hη1_ne]
            linarith
          exact hirr ⟨(-η 0 : ℚ) / (η 1 : ℚ), hrat⟩
      have hb := hbound (η 0) (fun _ : Fin 1 => η 1) ⟨0, by simp⟩ hres
      have hsum_eq : ∑ j : Fin 2, (![1, a₀] : Fin 2 → ℝ) j * (η j : ℝ) =
          (η 0 : ℝ) + tubeCircleMean a * torus1DerivEig (fun _ : Fin 1 => η 1) ⟨0, by simp⟩ := by
        rw [Fin.sum_univ_two]; simp [torus1DerivEig, a₀]
      have hsq_ge1 : (1 : ℝ) ≤ (η 0 : ℝ) ^ 2 + (η 1 : ℝ) ^ 2 := by
        by_cases h0 : η 0 = 0
        · have h1 : η 1 ≠ 0 := fun h1 => hη (by ext j; fin_cases j <;> assumption)
          have habs1 : (1 : ℝ) ≤ |(η 1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
          nlinarith [sq_abs (η 1 : ℝ), sq_nonneg (η 0 : ℝ)]
        · have habs0 : (1 : ℝ) ≤ |(η 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          nlinarith [sq_abs (η 0 : ℝ), sq_nonneg (η 1 : ℝ)]
      have hw_le2 : |(η 0 : ℝ)| + laplacianWeight (torusLaplacianEig (fun _ : Fin 1 => η 1)) ≤
          2 * torusFreqNorm η := by
        simp only [torusFreqNorm_def, torusLaplacianEig_def, laplacianWeight_def,
          Fin.sum_univ_two, Fin.sum_univ_one]
        have hlhs : 0 ≤ |(η 0 : ℝ)| + Real.sqrt (1 + (η 1 : ℝ) ^ 2) :=
          add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        have hrhs : 0 ≤ 2 * Real.sqrt ((η 0 : ℝ) ^ 2 + (η 1 : ℝ) ^ 2) := by positivity
        rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]
        refine Real.sqrt_le_sqrt ?_
        have hsq1 : Real.sqrt (1 + (η 1 : ℝ) ^ 2) ^ 2 = 1 + (η 1 : ℝ) ^ 2 :=
          Real.sq_sqrt (by linarith [sq_nonneg (η 1 : ℝ)])
        have hsq2 : Real.sqrt ((η 0 : ℝ) ^ 2 + (η 1 : ℝ) ^ 2) ^ 2 =
            (η 0 : ℝ) ^ 2 + (η 1 : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
        have habs : |(η 0 : ℝ)| ^ 2 = (η 0 : ℝ) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|(η 0 : ℝ)| - Real.sqrt (1 + (η 1 : ℝ) ^ 2))]
      have hpos1 :
          0 < |(η 0 : ℝ)| + laplacianWeight (torusLaplacianEig (fun _ : Fin 1 => η 1)) := by
        simp only [laplacianWeight_def, torusLaplacianEig_def, Fin.sum_univ_one]
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (η 1 : ℝ) ^ 2) :=
          Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (η 1 : ℝ)]))
        linarith [abs_nonneg (η 0 : ℝ)]
      have hrpow := Real.rpow_le_rpow_of_nonpos (z := -(δ - 1)) hpos1 hw_le2 (by linarith [hδ2])
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (torusFreqNorm_pos_of_ne_zero hη).le] at hrpow
      rw [hsum_eq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans hb
    obtain ⟨c₀, hc₀, hY0⟩ := (coro_irrational_iff ![1, a₀] (by linarith)).mp hmem
    have h2 := (coro_t2_iff ![1, a₀]).mp
      ⟨δ, by linarith, c₀, hc₀, fun u hmem1 hu =>
        hY0 u hmem1 ((orthKerSobolev_t2_iff_zero_at_zero hirr u).mp hu).2⟩
    have ha₀_ne : a₀ ≠ 0 := hirr.ne_zero
    refine ⟨hirr, ?_⟩
    rcases h2 with hzero | ⟨_, hnot_liouv⟩
    · exfalso; simp [ha₀_ne] at hzero
    · simpa [a₀] using hnot_liouv
  · rintro ⟨hirr, hnot_liouv⟩
    have ha₀_ne : a₀ ≠ 0 := hirr.ne_zero
    have h2 :
        ((![1, a₀] : Fin 2 → ℝ) 0 = 0 ∨ (![1, a₀] : Fin 2 → ℝ) 1 = 0) ∨
          ((![1, a₀] : Fin 2 → ℝ) 0 * (![1, a₀] : Fin 2 → ℝ) 1 ≠ 0 ∧
            ¬ Liouville ((![1, a₀] : Fin 2 → ℝ) 1 / (![1, a₀] : Fin 2 → ℝ) 0)) :=
      Or.inr ⟨by simp [ha₀_ne], by simpa [a₀] using hnot_liouv⟩
    obtain ⟨δ, hδ1, c₀, hc₀, hY0⟩ := (coro_t2_iff ![1, a₀]).mpr h2
    have hmem_δ : ![1, a₀] ∈ diophantineDirectionSet 2 δ :=
      (coro_irrational_iff ![1, a₀] hδ1).mpr ⟨c₀, hc₀, fun u hmem1 hu0 =>
        hY0 u hmem1 ((orthKerSobolev_t2_iff_zero_at_zero hirr u).mpr ⟨hmem1, hu0⟩)⟩
    obtain ⟨ca, hca, hP⟩ := coro_tube_t2_of_diophantineDirectionSet ha ha_per hirr
      (le_max_left 2 δ) (coro_irrational_mono (le_max_right 2 δ) hmem_δ)
    exact ⟨max 2 δ, ca, le_max_left 2 δ, hca, hP⟩

/-- **Corollary 5.3, exponent refinement via irrationality measure**:
If `a_0 = \frac{1}{2\pi}\int_0^{2\pi} a(t)\,dt` is irrational and `\delta \ge 2` exceeds
`\mu(a_0)`, then `Y = \partial_t + a(t)\partial_x` satisfies the directional Poincaré inequality
with exponent `\delta` for every mean-zero `f \in H^1(\mathbb{T}^2)` (`f (0, 0) = 0`). -/
theorem coro_tube_t2_of_gt_irrationalityExponent {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : Function.Periodic a (2 * Real.pi))
    (hirr : Irrational (tubeCircleMean a))
    {δ : ℝ} (hδ2 : 2 ≤ δ)
    (hδ_exp : TauCeti.irrationalityExponent (tubeCircleMean a) < ENNReal.ofReal δ) :
    ∃ ca > 0,
      ∀ f : FourierSeq (tubeProductModel (torusIrrepModel 1)),
        MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 f →
        f (0, 0) = 0 →
        ca * (sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 f) ^ δ ≤
          (gradientNorm (tubeLaplacianEig torusLaplacianEig) f) ^ (δ - 1) *
            sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0
              (tubeFourierY a torus1DerivEig f) := by
  obtain ⟨c₀, hc₀, hY0⟩ :=
    coro_t2_of_gt_irrationalityExponent ![1, tubeCircleMean a] (by linarith) (by simpa using hδ_exp)
  have hmem_δ : ![1, tubeCircleMean a] ∈ diophantineDirectionSet 2 δ :=
    (coro_irrational_iff ![1, tubeCircleMean a] (by linarith)).mpr ⟨c₀, hc₀, fun u hmem1 hu0 =>
      hY0 u hmem1 ((orthKerSobolev_t2_iff_zero_at_zero hirr u).mpr ⟨hmem1, hu0⟩)⟩
  exact coro_tube_t2_of_diophantineDirectionSet ha ha_per hirr hδ2 hmem_δ

/-- **Corollary 5.3, quadratic algebraic mean**:
If `a_0 = \frac{1}{2\pi}\int_0^{2\pi} a(t)\,dt` is algebraic of degree `2` over `\mathbb{Q}`, then
`Y = \partial_t + a(t)\partial_x` satisfies the directional Poincaré inequality with optimal
exponent `\delta = 2` for every mean-zero `f \in H^1(\mathbb{T}^2)` (`f (0, 0) = 0`). -/
theorem coro_tube_t2_of_quadratic {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_per : Function.Periodic a (2 * Real.pi))
    (hdeg : (minpoly ℚ (tubeCircleMean a)).natDegree = 2) :
    ∃ ca > 0,
      ∀ f : FourierSeq (tubeProductModel (torusIrrepModel 1)),
        MemSobolev (tubeLaplacianEig torusLaplacianEig) 1 f →
        f (0, 0) = 0 →
        ca * (sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0 f) ^ (2 : ℝ) ≤
          (gradientNorm (tubeLaplacianEig torusLaplacianEig) f) ^ ((2 : ℝ) - 1) *
            sobolevNorm (tubeLaplacianEig torusLaplacianEig) 0
              (tubeFourierY a torus1DerivEig f) := by
  have hirr : Irrational (tubeCircleMean a) := by
    rintro ⟨r, hr⟩
    have hmp : minpoly ℚ (r : ℝ) = Polynomial.X - Polynomial.C r :=
      minpoly.eq_X_sub_C (A := ℚ) (B := ℝ) (a := r)
    rw [← hr, hmp, Polynomial.natDegree_X_sub_C] at hdeg; omega
  obtain ⟨c₀, hc₀, hY0⟩ :=
    coro_t2_of_quadratic ![1, tubeCircleMean a] (by simp [hirr.ne_zero]) (by simpa using hdeg)
  have hmem_2 : ![1, tubeCircleMean a] ∈ diophantineDirectionSet 2 2 :=
    (coro_irrational_iff ![1, tubeCircleMean a] (by norm_num)).mpr ⟨c₀, hc₀, fun u hmem1 hu0 =>
      hY0 u hmem1 ((orthKerSobolev_t2_iff_zero_at_zero hirr u).mpr ⟨hmem1, hu0⟩)⟩
  exact coro_tube_t2_of_diophantineDirectionSet ha ha_per hirr le_rfl hmem_2

/-- In `torusIrrepModel 1`, the genuine left-invariant vector field `torusLieVectorField ![1]`
(`\partial_x`) has diagonal symbol `\sigma_{\partial_x}(\xi) = \mathrm{diag}(i\,\xi_0)`. -/
theorem lieVectorFieldSymbol_torus1Deriv (ξ : Fin 1 → ℤ) :
    let _ := torusChartedSpace 1; let _ := torusIsManifold 1; let _ := torusLieGroup 1
    lieVectorFieldSymbol (E := Fin 1 → ℝ) (torusIrrepModel 1) (torusLieVectorField ![1]) ξ =
      Matrix.diagonal fun r => Complex.I * (torus1DerivEig ξ r : ℂ) := by
  let _ := torusChartedSpace 1; let _ := torusIsManifold 1; let _ := torusLieGroup 1
  dsimp only; rw [lieVectorFieldSymbol_torusLieVectorField]
  ext r s; fin_cases r; fin_cases s; simp [torus1DerivEig]
end TubeTorusTwo
end Papers.arxiv_2510_05409
