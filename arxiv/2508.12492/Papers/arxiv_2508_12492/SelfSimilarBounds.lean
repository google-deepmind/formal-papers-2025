module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_12492.SelfSimilarReduction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Similar Comparison Principles and Monotonicity Bounds

Formalization of the analytical comparison lemmas, barrier arguments, global monotonicity bounds,
and pre-inflection velocity bounds in Section 3.2 of Nedeljkov and Ružičić (`arXiv:2508.12492v1`,
`Gravitational_collapse_HE_v2.tex` lines 782–1091):

1. **Comparison principles and early-layer decay**:
   - `comp_thm`: strict ODE derivative comparison on `[a, b]`.
   - `thm_Rvac_sharp`, `thm_Rvac`, `tendsto_Rvac_upperBound`: upper power-law bound on `R(y)` near
     `y = ε` under collapse initial conditions and vanishing of the bound as `ε → 0⁺`.
   - `lemma_comp`, `thm_H`: comparison principle with right-hand side `f(x, u)` and persistence of
     `W(y) < -1 / 3` when `H(y) < 0`.
2. **Barrier theorem, positivity of `R`, and global monotonicity**:
   - `thm_Hless`: persistence of `H(y) < 0` on `(ε, c)` when `W < -1 / 3` and `0 < -2 W - R`.
   - `R_pos_of_ssODEMassRes`: positivity of `R` along `[ε, y₀]` via an integrating factor when
     `W < 0`.
   - `thm_main_anl_repaired`: repaired global monotonicity under the sharp barrier
     `0 < -2 W(y) - R(y)` on `(ε, ∞)`, yielding `W(y) < -1 / 3` and `R'(y) < 0` for all `y ≥ ε`.
   - `thm_main_anl_of_small_d1_Icc`, `thm_main_anl_of_small_d1`: unconditional small-initial-density
     global monotonicity when `d₁ ≤ (2 / 3) ε` (`R(ε) ≤ 2 / 3`), propagating `0 < -2 W - R`
     automatically without an external barrier hypothesis.
3. **Bounds before the inflection point `y_d` and outflow slope bound**:
   - `prop_W_lt_neg_one_before_yd`, `prop_W_lt_neg_one_before_yd_of_convex`: preservation of
     `W(y) < -1` on `(ε, y_d]`.
   - `ode_at_W_eq_neg_one`: second self-similar ODE identity at `W(b) = -1` with the pressure
     factor `A` restored.
   - `deriv_W_lt_two_div_of_ssH_neg`: pointwise slope bound `W'(y) < -(3 W(y) + 1) / y < 2 / y`
     when `H(y) < 0` and `-1 < W(y)`.

## Main declarations

- `Papers.arxiv_2508_12492.comp_thm`
- `Papers.arxiv_2508_12492.thm_Rvac_sharp`, `Papers.arxiv_2508_12492.thm_Rvac`,
  `Papers.arxiv_2508_12492.tendsto_Rvac_upperBound`
- `Papers.arxiv_2508_12492.lemma_comp`, `Papers.arxiv_2508_12492.thm_H`
- `Papers.arxiv_2508_12492.thm_Hless`, `Papers.arxiv_2508_12492.R_pos_of_ssODEMassRes`,
  `Papers.arxiv_2508_12492.thm_main_anl_repaired`,
  `Papers.arxiv_2508_12492.thm_main_anl_of_small_d1_Icc`,
  `Papers.arxiv_2508_12492.thm_main_anl_of_small_d1`
- `Papers.arxiv_2508_12492.prop_W_lt_neg_one_before_yd`,
  `Papers.arxiv_2508_12492.prop_W_lt_neg_one_before_yd_of_convex`,
  `Papers.arxiv_2508_12492.ode_at_W_eq_neg_one`,
  `Papers.arxiv_2508_12492.deriv_W_lt_two_div_of_ssH_neg`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 3.2:
- `\label{comp_thm}`: `comp_thm`
- `\label{thm:Rvac}`: `thm_Rvac_sharp`, `thm_Rvac`, `tendsto_Rvac_upperBound`
- `\label{lemma:comp}`: `lemma_comp`
- `\label{thm:H}`: `thm_H`
- `\label{thm:Hless}`: `thm_Hless`
- `\label{thm:main_anl}` (repaired and small-`d₁` unconditional forms): `R_pos_of_ssODEMassRes`,
  `thm_main_anl_repaired`, `thm_main_anl_of_small_d1_Icc`, `thm_main_anl_of_small_d1`
- Unlabelled Proposition (`y_d`) and outflow slope inequality (lines 1074–1090):
  `prop_W_lt_neg_one_before_yd`, `prop_W_lt_neg_one_before_yd_of_convex`, `ode_at_W_eq_neg_one`,
  `deriv_W_lt_two_div_of_ssH_neg`

## Formalization Notes

- For general `d₁ > 0`, `\label{thm:main_anl}` (`Gravitational_collapse_HE_v2.tex`, lines 886–893)
  requires the barrier hypothesis `-2 W(y) - R(y) > 0` for `y > ε` (`thm_main_anl_repaired`), or an
  initial-density bound such as `d₁ ≤ (2 / 3) ε` (`thm_main_anl_of_small_d1`); see
  `Papers.arxiv_2508_12492.CollapseCounterexample` for the counterexample when `R(ε)` is large.
- In the proof of the unlabelled Proposition at `W(b) = -1` (`Gravitational_collapse_HE_v2.tex`,
  line 1082), the pressure coefficient `A` is omitted in the last term `-H(b) / 2`, which is
  `-(A / 2) H(b)` for general `A` (`ode_at_W_eq_neg_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_12492

open Filter MeasureTheory Set Topology

private lemma sInf_ge_of_cont {g : ℝ → ℝ} {I : Set ℝ} {S : Set ℝ} {c : ℝ}
    (hS_sub : S ⊆ I) (hS_ne : S.Nonempty) (hS_bdd : BddBelow S)
    (hc_sub : ∀ y ∈ S, c ≤ g y) (hcont : ContinuousWithinAt g I (sInf S)) : c ≤ g (sInf S) := by
  have h_tend : Tendsto g (𝓝[S] (sInf S)) (𝓝 (g (sInf S))) :=
    hcont.tendsto.mono_left (nhdsWithin_mono (sInf S) hS_sub)
  have hne_bot : (𝓝[S] (sInf S)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]; exact csInf_mem_closure hS_ne hS_bdd
  exact ge_of_tendsto h_tend (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hc_sub y hy)

private lemma tendsto_Ioo_right_le {g : ℝ → ℝ} {I : Set ℝ} {a b c : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ I) (hcont : ContinuousWithinAt g I b)
    (hle : ∀ y ∈ Set.Ioo a b, g y ≤ c) : g b ≤ c := by
  have h_tend : Tendsto g (𝓝[Set.Ioo a b] b) (𝓝 (g b)) :=
    hcont.tendsto.mono_left (nhdsWithin_mono b hsub)
  have hne_bot : (𝓝[Set.Ioo a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  exact le_of_tendsto h_tend (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hle y hy)

private lemma deriv_nonneg_of_lt_left {g : ℝ → ℝ} {g' a b : ℝ} (hab : a < b)
    (hderiv : HasDerivAt g g' b) (hlt : ∀ y ∈ Set.Ioo a b, g y < g b) : 0 ≤ g' := by
  have hslope : Tendsto (fun y ↦ (g y - g b) / (y - b)) (𝓝[≠] b) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun y ↦ by simp [slope_def_field]
  have h_ev : ∀ᶠ y in 𝓝[Set.Ioo a b] b, 0 ≤ (g y - g b) / (y - b) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_pos_of_neg_of_neg (sub_lt_zero.mpr (hlt y hy)) (sub_neg.mpr hy.2)).le
  have hne_bot : (𝓝[Set.Ioo a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  exact ge_of_tendsto (hslope.mono_left (nhdsWithin_mono b
    fun (_ : ℝ) (h : _ ∈ Set.Ioo a b) ↦ ne_of_lt h.2)) h_ev

private lemma W_lt_neg_third_of_ssH_neg_Ioo {W W' : ℝ → ℝ} {eps y : ℝ}
    (heps : 0 ≤ eps) (hy : eps < y)
    (hW_cont : ContinuousOn W (Set.Icc eps y))
    (hW_deriv : ∀ x ∈ Set.Ioo eps y, HasDerivAt W (W' x) x)
    (hH : ∀ x ∈ Set.Ioo eps y, ssH W W' x < 0)
    (hWeps : W eps < -1 / 3) :
    W y < -1 / 3 := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 3 * (W x + 1 / 3)
  have hφ_cont : ContinuousOn φ (Set.Icc eps y) :=
    (continuous_pow 3).continuousOn.mul (hW_cont.add continuousOn_const)
  have hφ_deriv : ∀ x ∈ Set.Ioo eps y, HasDerivAt φ (x ^ 2 * ssH W W' x) x := fun x hx ↦ by
    refine (((by simpa using hasDerivAt_pow 3 x : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x).mul
      ((hW_deriv x hx).add_const (1 / 3))).congr_deriv ?_)
    rw [ssH_def]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ x ^ 2 * ssH W W' x)
    hy hφ_cont hφ_deriv
  have hderiv_neg : c ^ 2 * ssH W W' c < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (heps.trans_lt hc.1)) (hH c hc)
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hy), zero_mul] at hderiv_neg
  have hφeps_nonpos : φ eps ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg heps 3) (by linarith)
  have hsum_neg : W y + 1 / 3 < 0 := by
    dsimp [φ] at hderiv_neg hφeps_nonpos
    exact neg_of_mul_neg_right (by linarith) (pow_pos (heps.trans_lt hy) 3).le
  linarith

private lemma R'_neg_of_ssODEMassRes {R R' W W' : ℝ → ℝ} {y : ℝ}
    (hy : 0 < y) (hR_pos : 0 < R y) (hW_neg : W y < 0) (hH_neg : ssH W W' y < 0)
    (hmass : ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0) :
    R' y < 0 := by
  rw [ssODEMassRes_def] at hmass
  rw [ssH_def] at hH_neg
  have hprod_pos : 0 < -R y * (W' y * y + 3 * W y + 1) := by nlinarith
  have hWy_mul_neg : W y * y < 0 := mul_neg_of_neg_of_pos hW_neg hy
  have h_pos : 0 < R' y * (W y * y) := by linarith
  by_contra hR'_nonneg
  exact absurd h_pos
    (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hR'_nonneg) hWy_mul_neg.le))

section EarlyLayerComparison

/-! ### 1. Comparison Principles and Early-Layer Decay -/

/-- Strict differential inequality comparison on `[a, b]`: if `u, v` are continuous and
differentiable on `[a, b]` with `u(a) ≤ v(a)` and `u'(t) < v'(t)` on `[a, b]`, then
`u(t) < v(t)` for every `t ∈ (a, b]`. -/
theorem comp_thm {u v u' v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hv_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t)
    (h0 : u a ≤ v a) (hderiv : ∀ t ∈ Set.Icc a b, u' t < v' t) :
    ∀ t ∈ Set.Ioc a b, u t < v t := by
  rcases hab.eq_or_lt with rfl | _hab
  · intro t ht; exfalso; linarith [ht.1, ht.2]
  · intro t ht
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ v s - u s)
      (fun s ↦ v' s - u' s) ht.1 ((hv_cont.sub hu_cont).mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hv_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).sub
        (hu_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
    have hpos : 0 < v' c - u' c := sub_pos.mpr (hderiv c ⟨hc.1.le, hc.2.le.trans ht.2⟩)
    rw [hslope, lt_div_iff₀ (sub_pos.mpr ht.1), zero_mul] at hpos; linarith

/-- Sharp early-layer upper power-law bound on `R(y)` near `y = ε` under collapse initial data
with `vTilde1 - vTilde < 0` and prefactor `R(ε)`. -/
theorem thm_Rvac_sharp {R R' W W' : ℝ → ℝ} {eps b vTilde vTilde1 d1 : ℝ}
    (heps : 0 < eps) (heb : eps < b)
    (hR_deriv : ∀ y ∈ Set.Ico eps b, HasDerivAt R (R' y) y)
    (hR'_cont : ContinuousOn R' (Set.Ico eps b))
    (hmass : ∀ y ∈ Set.Ico eps b, ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0)
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1)
    (hvdiff : vTilde1 - vTilde < 0) :
    ∃ z ∈ Set.Ioo eps b,
      ∀ y ∈ Set.Ioo eps z, R y < R eps * (y / eps) ^ (-(3 + 1 / W eps)) := by
  rcases hinit with ⟨_hWval, hW'val, hRval, hv, _hv1, hd1⟩
  have hWeps_neg : W eps < 0 := by linarith
  have hW'eps_neg : W' eps < 0 := by rw [hW'val]; exact div_neg_of_neg_of_pos hvdiff heps
  have hReps_pos : 0 < R eps := by rw [hRval]; exact div_pos hd1 heps
  let α : ℝ := 3 + 1 / W eps
  let g : ℝ → ℝ := fun y ↦ R y * y ^ α
  let g' : ℝ → ℝ := fun y ↦ R' y * y ^ α + R y * (α * y ^ (α - 1))
  have hg_deriv : ∀ y ∈ Set.Ico eps b, HasDerivAt g (g' y) y := fun y hy ↦
    (hR_deriv y hy).mul (Real.hasDerivAt_rpow_const (Or.inl (heps.trans_le hy.1).ne'))
  have hR_cont : ContinuousOn R (Set.Ico eps b) :=
    fun y hy ↦ (hR_deriv y hy).continuousAt.continuousWithinAt
  have hrpow_cont : ∀ e : ℝ, ContinuousOn (fun y : ℝ ↦ y ^ e) (Set.Ico eps b) := fun e ↦
    ContinuousOn.rpow continuousOn_id continuousOn_const fun y hy ↦ Or.inl (heps.trans_le hy.1).ne'
  have hg_cont : ContinuousOn g (Set.Ico eps b) := hR_cont.mul (hrpow_cont α)
  have hg'_cont : ContinuousOn g' (Set.Ico eps b) :=
    (hR'_cont.mul (hrpow_cont α)).add (hR_cont.mul (continuousOn_const.mul (hrpow_cont (α - 1))))
  have hg'eps_neg : g' eps < 0 := by
    have hmass_eps := hmass eps ⟨le_rfl, heb⟩; rw [ssODEMassRes_def] at hmass_eps
    have h_alg : R' eps * eps + α * R eps = -R eps * W' eps * eps / W eps := by
      dsimp [α]; field_simp [hWeps_neg.ne]; linear_combination hmass_eps
    have heps_pow : eps ^ α = eps ^ (α - 1) * eps := by
      simpa using (Real.rpow_add heps (α - 1) 1).symm.symm
    have hg'_eq : g' eps = eps ^ (α - 1) * (-R eps * W' eps * eps / W eps) := by
      dsimp [g']; rw [heps_pow]; linear_combination eps ^ (α - 1) * h_alg
    rw [hg'_eq]
    have hnum_pos : 0 < -R eps * W' eps * eps := by
      have hpos := mul_pos (mul_pos hReps_pos (neg_pos.mpr hW'eps_neg)) heps; linarith
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos heps (α - 1))
      (div_neg_of_pos_of_neg hnum_pos hWeps_neg)
  have hmem := (hg'_cont eps ⟨le_rfl, heb⟩).preimage_mem_nhdsWithin (Iio_mem_nhds hg'eps_neg)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨U, hU_nhds, hU_sub⟩ := hmem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let z : ℝ := min ((eps + b) / 2) (eps + δ / 2)
  have hz_gt : eps < z := lt_min (by linarith) (by linarith)
  have hz_lt_b : z < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz_lt_ball : z < eps + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨z, ⟨hz_gt, hz_lt_b⟩, ?_⟩
  have hIcc_sub : Set.Icc eps z ⊆ Set.Ico eps b := fun y hy ↦ ⟨hy.1, hy.2.trans_lt hz_lt_b⟩
  have hg'_neg_on : ∀ y ∈ Set.Icc eps z, g' y < 0 := fun y hy ↦ hU_sub
    ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]),
      hIcc_sub hy⟩
  have hcomp := comp_thm hz_gt.le (hg_cont.mono hIcc_sub) continuousOn_const
    (fun y hy ↦ hg_deriv y (hIcc_sub hy)) (fun y _ ↦ hasDerivAt_const y (g eps))
    le_rfl hg'_neg_on
  intro y hy; have hy_pos : 0 < y := heps.trans hy.1
  have hrpow_id : (y / eps) ^ (-α) = eps ^ α / y ^ α := by
    rw [Real.rpow_neg (div_nonneg hy_pos.le heps.le), Real.div_rpow hy_pos.le heps.le, inv_div]
  rw [show -(3 + 1 / W eps) = -α from rfl, hrpow_id]
  simpa [g, mul_div_assoc] using (lt_div_iff₀ (Real.rpow_pos_of_pos hy_pos α)).mpr
    (hcomp y ⟨hy.1, hy.2.le⟩)

/-- Early-layer upper power-law bound on `R(y)` near `y = ε` under collapse initial data with
`vTilde1 - vTilde < 0`. -/
theorem thm_Rvac {R R' W W' : ℝ → ℝ} {eps b vTilde vTilde1 d1 : ℝ}
    (heps : 0 < eps) (heb : eps < b)
    (hR_deriv : ∀ y ∈ Set.Ico eps b, HasDerivAt R (R' y) y)
    (hR'_cont : ContinuousOn R' (Set.Ico eps b))
    (hmass : ∀ y ∈ Set.Ico eps b, ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0)
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1)
    (hvdiff : vTilde1 - vTilde < 0) :
    ∃ z ∈ Set.Ioo eps b, ∃ RTilde0 : ℝ,
      0 < RTilde0 ∧ R eps ≤ RTilde0 ∧
        ∀ y ∈ Set.Ioo eps z, R y < RTilde0 * (y / eps) ^ (-(3 + 1 / W eps)) := by
  obtain ⟨z, hz, hbound⟩ := thm_Rvac_sharp heps heb hR_deriv hR'_cont hmass hinit hvdiff
  have hReps_pos : 0 < R eps := by
    rcases hinit with ⟨_, _, hRval, _, _, hd1⟩; rw [hRval]; exact div_pos hd1 heps
  exact ⟨z, hz, R eps, hReps_pos, le_rfl, hbound⟩

/-- For fixed `y > 0` and `vTilde < 0`, the upper power-law bound
`(d1 / eps) * (y / eps) ^ (-(3 + 1 / (vTilde - 1)))` tends to `0` as `eps → 0⁺`. -/
theorem tendsto_Rvac_upperBound {y vTilde d1 : ℝ} (hy : 0 < y) (hv : vTilde < 0) :
    Tendsto (fun eps ↦ (d1 / eps) * (y / eps) ^ (-(3 + 1 / (vTilde - 1)))) (𝓝[>] 0) (𝓝 0) := by
  let β : ℝ := -(3 + 1 / (vTilde - 1))
  have hinv_gt : -1 < 1 / (vTilde - 1) := by rw [lt_div_iff_of_neg (by linarith)]; linarith
  have hexp_pos : 0 < 2 + 1 / (vTilde - 1) := by linarith
  have heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (d1 / eps) * (y / eps) ^ β = (d1 * y ^ β) * eps ^ (2 + 1 / (vTilde - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [Real.div_rpow hy.le heps.le, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg heps.le,
      ← Real.rpow_neg_one eps]
    have hmul : eps ^ (-1 : ℝ) * eps ^ (-β) = eps ^ (2 + 1 / (vTilde - 1)) := by
      rw [← Real.rpow_add heps]; congr 1; dsimp [β]; ring
    calc d1 * eps ^ (-1 : ℝ) * (y ^ β * eps ^ (-β))
        = (d1 * y ^ β) * (eps ^ (-1 : ℝ) * eps ^ (-β)) := by ring
      _ = (d1 * y ^ β) * eps ^ (2 + 1 / (vTilde - 1)) := by rw [hmul]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hrpow : Tendsto (fun eps : ℝ ↦ eps ^ (2 + 1 / (vTilde - 1))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun eps : ℝ ↦ eps ^ (2 + 1 / (vTilde - 1))) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ (2 + 1 / (vTilde - 1)))) :=
      (Real.continuousAt_rpow_const 0 (2 + 1 / (vTilde - 1))
        (Or.inr hexp_pos.le)).continuousWithinAt.tendsto
    rwa [Real.zero_rpow hexp_pos.ne'] at h0
  simpa using hrpow.const_mul (d1 * y ^ β)

/-- Nonlinear differential comparison lemma on `[a, b]`: if `u, v` are continuous and
differentiable on `[a, b]` with `u(a) = v(a)` and `u'(x) - f(x, u(x)) < v'(x) - f(x, v(x))` on
`[a, b]`, then `u(x) < v(x)` for all `x ∈ (a, b]`. -/
theorem lemma_comp {u v u' v' : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (h0 : u a = v a)
    (hineq : ∀ x ∈ Set.Icc a b, u' x - f x (u x) < v' x - f x (v x)) :
    ∀ x ∈ Set.Ioc a b, u x < v x := by
  rcases hab.eq_or_lt with rfl | _hab
  · intro x hx; exfalso; linarith [hx.1, hx.2]
  · intro x hx; by_contra hnot
    let S : Set ℝ := {t ∈ Set.Icc a b | v t ≤ u t ∧ a < t}
    have hxS : x ∈ S := ⟨⟨hx.1.le, hx.2⟩, not_lt.mp hnot, hx.1⟩
    have hS_ne : S.Nonempty := ⟨x, hxS⟩
    have hS_bdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
    let d : ℝ := sInf S
    have hd_le_x : d ≤ x := csInf_le hS_bdd hxS
    have hd_mem : d ∈ Set.Icc a b := ⟨le_csInf hS_ne fun t ht ↦ ht.1.1, hd_le_x.trans hx.2⟩
    have hdiff0 : 0 < v' a - u' a := by have hfa := hineq a ⟨le_rfl, hab⟩; rw [h0] at hfa; linarith
    have hslope_a : Tendsto (fun t ↦ ((v t - u t) - (v a - u a)) / (t - a)) (𝓝[≠] a)
        (𝓝 (v' a - u' a)) :=
      (hasDerivAt_iff_tendsto_slope.mp ((hv_deriv a ⟨le_rfl, hab⟩).sub
        (hu_deriv a ⟨le_rfl, hab⟩))).congr fun t ↦ by simp [slope_def_field]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hslope_a (Ioi_mem_nhds hdiff0))
    have ha_lt_d : a < d := by
      let m : ℝ := min x (a + δ / 2)
      have hm_gt : a < m := lt_min hx.1 (by linarith)
      refine lt_of_lt_of_le hm_gt (le_csInf hS_ne fun t ht ↦ ?_)
      by_contra hlt_m
      have htm : t < m := not_le.mp hlt_m
      have hquot_pos := hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.2.2)]
        linarith [htm, min_le_right x (a + δ / 2)], ht.2.2.ne'⟩
      have hnum_pos := (div_pos_iff_of_pos_right (sub_pos.mpr ht.2.2)).mp hquot_pos
      linarith [h0, ht.2.1]
    have h_lt_before : ∀ t ∈ Set.Ioo a d, u t < v t := fun t ht ↦ by
      by_contra hle
      have htS : t ∈ S := ⟨⟨ht.1.le, (ht.2.le.trans hd_le_x).trans hx.2⟩, not_lt.mp hle, ht.1⟩
      exact (not_le_of_gt ht.2) (csInf_le hS_bdd htS)
    have hvu_d : 0 ≤ u d - v d := sInf_ge_of_cont (g := fun t ↦ u t - v t) (I := Set.Icc a b)
      (fun _ ht ↦ ht.1) hS_ne hS_bdd (fun _ ht ↦ sub_nonneg.mpr ht.2.1)
      ((hu_cont.sub hv_cont) d hd_mem)
    have huv_d : u d - v d ≤ 0 := tendsto_Ioo_right_le (g := fun t ↦ u t - v t) (I := Set.Icc a b)
      ha_lt_d (fun _ ht ↦ ⟨ht.1.le, (ht.2.le.trans hd_le_x).trans hx.2⟩)
      ((hu_cont.sub hv_cont) d hd_mem) (fun t ht ↦ sub_nonpos.mpr (h_lt_before t ht).le)
    have hd_eq : u d = v d := by linarith
    have hle_deriv : 0 ≤ u' d - v' d := deriv_nonneg_of_lt_left ha_lt_d
      ((hu_deriv d hd_mem).sub (hv_deriv d hd_mem)) (fun t ht ↦ by
        change u t - v t < u d - v d; rw [hd_eq, sub_self]
        exact sub_lt_zero.mpr (h_lt_before t ht))
    have hfd := hineq d hd_mem; rw [hd_eq] at hfd; linarith

/-- Persistence of `W(y) < -1 / 3` on `(ε, b)` when `0 ≤ ε`, `W` is continuous on `[ε, b)` and
differentiable on `(ε, b)`, `W(ε) < -1 / 3`, and `H(y) = W'(y) y + 3 W(y) + 1 < 0` on `(ε, b)`. -/
theorem thm_H {W W' : ℝ → ℝ} {eps b : ℝ} (heps : 0 ≤ eps)
    (hW_cont : ContinuousOn W (Set.Ico eps b))
    (hW_deriv : ∀ y ∈ Set.Ioo eps b, HasDerivAt W (W' y) y)
    (hH : ∀ y ∈ Set.Ioo eps b, ssH W W' y < 0)
    (hWeps : W eps < -1 / 3) :
    ∀ y ∈ Set.Ioo eps b, W y < -1 / 3 := fun _ hy ↦
  W_lt_neg_third_of_ssH_neg_Ioo heps hy.1
    (hW_cont.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hy.2⟩)
    (fun x hx ↦ hW_deriv x ⟨hx.1, hx.2.trans hy.2⟩)
    (fun x hx ↦ hH x ⟨hx.1, hx.2.trans hy.2⟩) hWeps

end EarlyLayerComparison

/-! ### 2. `H < 0` Barrier, Positivity of `R`, and Global Monotonicity -/

section BarrierGlobalBounds

/-- Persistence of `H(y) < 0` on `(ε, c)` along solutions of the self-similar ODE system on
`[ε, c)` whenever `0 < ε`, `W(ε) < -1`, `W'(ε) < 0`, `W(y) < -1 / 3`, and
`0 < -2 W(y) - R(y)` on `(ε, c)`. -/
theorem thm_Hless {A : ℝ} {R R' W W' W'' : ℝ → ℝ} {eps c : ℝ}
    (heps : 0 < eps)
    (hODE : IsSelfSimilarODEOn A R R' W W' W'' (Set.Ico eps c))
    (hWeps : W eps < -1) (hW'eps : W' eps < 0)
    (hW : ∀ y ∈ Set.Ioo eps c, W y < -1 / 3)
    (hbarrier : ∀ y ∈ Set.Ioo eps c, 0 < -2 * W y - R y) :
    ∀ y ∈ Set.Ioo eps c, ssH W W' y < 0 := by
  by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀_mem, hy₀_nonneg⟩ := hnot
  let S : Set ℝ := {y ∈ Set.Ico eps c | 0 ≤ ssH W W' y}
  have hy₀S : y₀ ∈ S := ⟨⟨hy₀_mem.1.le, hy₀_mem.2⟩, hy₀_nonneg⟩
  have hS_ne : S.Nonempty := ⟨y₀, hy₀S⟩
  have hS_bdd : BddBelow S := ⟨eps, fun y hy ↦ hy.1.1⟩
  let yp : ℝ := sInf S
  have hyp_le : yp ≤ y₀ := csInf_le hS_bdd hy₀S
  have heps_le_yp : eps ≤ yp := le_csInf hS_ne fun y hy ↦ hy.1.1
  have hyp_mem : yp ∈ Set.Ico eps c := ⟨heps_le_yp, hyp_le.trans_lt hy₀_mem.2⟩
  have hW_cont : ContinuousOn W (Set.Ico eps c) :=
    fun y hy ↦ (hODE y hy).2.1.continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Ico eps c) :=
    fun y hy ↦ (hODE y hy).2.2.1.continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn (ssH W W') (Set.Ico eps c) :=
    ((hW'_cont.mul continuousOn_id).add (continuousOn_const.mul hW_cont)).add continuousOn_const
  have hHeps_neg : ssH W W' eps < 0 := by
    rw [ssH_def]; have hmul : W' eps * eps < 0 := mul_neg_of_neg_of_pos hW'eps heps; linarith
  have hyp_nonneg : 0 ≤ ssH W W' yp :=
    sInf_ge_of_cont (I := Set.Ico eps c) (fun _ hy ↦ hy.1) hS_ne hS_bdd (fun _ hy ↦ hy.2)
      (hH_cont yp hyp_mem)
  have heps_lt_yp : eps < yp := by
    rcases heps_le_yp.eq_or_lt with heq | hlt
    · exfalso; rw [← heq] at hyp_nonneg; linarith
    · exact hlt
  have hyp_Ioo : yp ∈ Set.Ioo eps c := ⟨heps_lt_yp, hyp_le.trans_lt hy₀_mem.2⟩
  have hH_neg_before : ∀ y ∈ Set.Ioo eps yp, ssH W W' y < 0 := by
    intro y hy; by_contra hge
    have hyS : y ∈ S := ⟨⟨hy.1.le, hy.2.trans hyp_Ioo.2⟩, not_lt.mp hge⟩
    exact (not_le_of_gt hy.2) (csInf_le hS_bdd hyS)
  have hyp_nonpos : ssH W W' yp ≤ 0 := tendsto_Ioo_right_le (I := Set.Ico eps c) heps_lt_yp
    (fun _ (hy : _ ∈ Set.Ioo eps yp) ↦ ⟨hy.1.le, hy.2.trans hyp_Ioo.2⟩) (hH_cont yp hyp_mem)
    (fun y hy ↦ (hH_neg_before y hy).le)
  have hyp_zero : ssH W W' yp = 0 := le_antisymm hyp_nonpos hyp_nonneg
  obtain ⟨_, hW_yp, hW'_yp, _, hmom_yp⟩ := hODE yp hyp_mem
  have hW_neg_yp : W yp < 0 := (hW yp hyp_Ioo).trans (by norm_num)
  have hyp_pos : 0 < yp := heps.trans heps_lt_yp
  have hH_deriv_yp := ssH_deriv_at_zero hW_yp hW'_yp hmom_yp hW_neg_yp.ne hyp_pos.ne' hyp_zero
  have hderiv_neg : (1 / 2) * W yp * yp * (-2 * W yp - R yp) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (hbarrier yp hyp_Ioo)
  have hderiv_nonneg : 0 ≤ (1 / 2) * W yp * yp * (-2 * W yp - R yp) :=
    deriv_nonneg_of_lt_left heps_lt_yp hH_deriv_yp
      (fun y hy ↦ by rw [hyp_zero]; exact hH_neg_before y hy)
  linarith

/-- Positivity of `R(y₀)` along `[ε, y₀]` via an integrating factor when `0 < ε ≤ y₀`, `W < 0` on
`[ε, y₀]`, `0 < R(ε)`, and `(R, W)` solves the first self-similar ODE on `[ε, y₀]`. -/
theorem R_pos_of_ssODEMassRes {R R' W W' : ℝ → ℝ} {eps y₀ : ℝ}
    (heps : 0 < eps) (hy₀ : eps ≤ y₀)
    (hR_deriv : ∀ y ∈ Set.Icc eps y₀, HasDerivAt R (R' y) y)
    (hW_deriv : ∀ y ∈ Set.Icc eps y₀, HasDerivAt W (W' y) y)
    (hW'_cont : ContinuousOn W' (Set.Icc eps y₀))
    (hmass : ∀ y ∈ Set.Icc eps y₀, ssODEMassRes y (R y) (R' y) (W y) (W' y) = 0)
    (hW_neg : ∀ y ∈ Set.Icc eps y₀, W y < 0)
    (hR_pos : 0 < R eps) :
    0 < R y₀ := by
  rcases hy₀.eq_or_lt with rfl | hy₀_gt
  · exact hR_pos
  let p : ℝ → ℝ := fun y ↦ (W' y * y + 3 * W y + 1) / (W y * y)
  have hW_cont : ContinuousOn W (Set.Icc eps y₀) :=
    fun y hy ↦ (hW_deriv y hy).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Set.Icc eps y₀) :=
    (((hW'_cont.mul continuousOn_id).add (continuousOn_const.mul hW_cont)).add
      continuousOn_const).div (hW_cont.mul continuousOn_id)
      fun y hy ↦ mul_ne_zero (hW_neg y hy).ne (heps.trans_le hy.1).ne'
  let q : ℝ → ℝ := fun y ↦ p (Set.projIcc eps y₀ hy₀ y)
  have hq_cont : Continuous q := hp_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  let P : ℝ → ℝ := fun y ↦ ∫ s in eps..y, q s
  have hP_deriv : ∀ y ∈ Set.Icc eps y₀, HasDerivAt P (p y) y := fun y hy ↦ by
    have h_int : HasDerivAt P (q y) y := intervalIntegral.integral_hasDerivAt_right
      (hq_cont.intervalIntegrable eps y) (hq_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hq_cont.continuousAt
    rwa [show q y = p y by dsimp [q]; rw [Set.projIcc_of_mem hy₀ hy]] at h_int
  let F : ℝ → ℝ := fun y ↦ R y * Real.exp (P y)
  have hF_deriv : ∀ y ∈ Set.Icc eps y₀, HasDerivAt F 0 y := fun y hy ↦ by
    refine ((hR_deriv y hy).mul ((hP_deriv y hy).exp)).congr_deriv ?_
    have hmass_y := hmass y hy; rw [ssODEMassRes_def] at hmass_y
    have hsum : R' y + R y * p y = 0 := by
      dsimp [p]; field_simp [(hW_neg y hy).ne, (heps.trans_le hy.1).ne']; linear_combination hmass_y
    calc R' y * Real.exp (P y) + R y * (Real.exp (P y) * p y)
        = (R' y + R y * p y) * Real.exp (P y) := by ring
      _ = 0 := by rw [hsum, zero_mul]
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hy₀_gt
    (fun y hy ↦ (hF_deriv y hy).continuousAt.continuousWithinAt)
    fun y hy ↦ hF_deriv y (Set.Ioo_subset_Icc_self hy)
  have hF_eq : F y₀ = F eps := by
    have hsub : F y₀ - F eps = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hy₀_gt.ne')
    linarith
  have hF_pos : 0 < F y₀ := by
    rw [hF_eq]; dsimp [F]; rw [show P eps = 0 from intervalIntegral.integral_same, Real.exp_zero,
      mul_one]; exact hR_pos
  exact (mul_pos_iff_of_pos_right (Real.exp_pos (P y₀))).mp hF_pos

/-- Repaired global monotonicity and upper velocity bound on `[ε, ∞)` under collapse initial data
with `vTilde1 - vTilde < 0` and the sharp barrier `0 < -2 W(y) - R(y)` on `(ε, ∞)`. -/
theorem thm_main_anl_repaired {A : ℝ} {R R' W W' W'' : ℝ → ℝ}
    {eps vTilde vTilde1 d1 : ℝ} (heps : 0 < eps)
    (hODE : IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici eps))
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1)
    (hvdiff : vTilde1 - vTilde < 0)
    (hbarrier : ∀ y > eps, 0 < -2 * W y - R y) :
    ∀ y ≥ eps, W y < -1 / 3 ∧ R' y < 0 := by
  have hWeps_lt : W eps < -1 := by rcases hinit with ⟨_, _, _, hv, _, _⟩; linarith
  have hW'eps_neg : W' eps < 0 := by
    rcases hinit with ⟨_, hW'val, _, _, _, _⟩; rw [hW'val]; exact div_neg_of_neg_of_pos hvdiff heps
  have hReps_pos : 0 < R eps := by
    rcases hinit with ⟨_, _, hRval, _, _, hd1⟩; rw [hRval]; exact div_pos hd1 heps
  have hW_lt_third : ∀ y ≥ eps, W y < -1 / 3 := by
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀_ge, hy₀_nonneg⟩ := hnot
    let S : Set ℝ := {y ∈ Set.Ici eps | -1 / 3 ≤ W y}
    have hS_ne : S.Nonempty := ⟨y₀, hy₀_ge, hy₀_nonneg⟩
    have hS_bdd : BddBelow S := ⟨eps, fun y hy ↦ hy.1⟩
    let yk : ℝ := sInf S
    have heps_le_yk : eps ≤ yk := le_csInf hS_ne fun y hy ↦ hy.1
    have hyk_mem : yk ∈ Set.Ici eps := heps_le_yk
    have hW_cont : ContinuousOn W (Set.Ici eps) :=
      fun y hy ↦ (hODE y hy).2.1.continuousAt.continuousWithinAt
    have hW'_cont : ContinuousOn W' (Set.Ici eps) :=
      fun y hy ↦ (hODE y hy).2.2.1.continuousAt.continuousWithinAt
    have hH_cont : ContinuousOn (ssH W W') (Set.Ici eps) :=
      ((hW'_cont.mul continuousOn_id).add (continuousOn_const.mul hW_cont)).add continuousOn_const
    have hyk_ge : -1 / 3 ≤ W yk :=
      sInf_ge_of_cont (fun _ hy ↦ hy.1) hS_ne hS_bdd (fun _ hy ↦ hy.2) (hW_cont yk hyk_mem)
    have heps_lt_yk : eps < yk := by
      rcases heps_le_yk.eq_or_lt with heq | hlt
      · exfalso; rw [← heq] at hyk_ge; linarith
      · exact hlt
    have hW_before : ∀ y ∈ Set.Ioo eps yk, W y < -1 / 3 := fun y hy ↦ by
      by_contra hge
      have hyS : y ∈ S := ⟨hy.1.le, not_lt.mp hge⟩
      exact (not_le_of_gt hy.2) (csInf_le hS_bdd hyS)
    have hW_yk_eq : W yk = -1 / 3 := le_antisymm
      (tendsto_Ioo_right_le heps_lt_yk (fun _ hy ↦ hy.1.le) (hW_cont yk hyk_mem)
        (fun y hy ↦ (hW_before y hy).le)) hyk_ge
    have hH_before : ∀ y ∈ Set.Ioo eps yk, ssH W W' y < 0 :=
      thm_Hless heps (fun y hy ↦ hODE y hy.1) hWeps_lt hW'eps_neg hW_before
        (fun y hy ↦ hbarrier y hy.1)
    have hH_yk_nonpos : ssH W W' yk ≤ 0 := tendsto_Ioo_right_le heps_lt_yk
      (fun _ hy ↦ hy.1.le) (hH_cont yk hyk_mem) (fun y hy ↦ (hH_before y hy).le)
    obtain ⟨_, hW_yk, hW'_yk, _, hmom_yk⟩ := hODE yk hyk_mem
    have hW'_yk_nonneg : 0 ≤ W' yk :=
      deriv_nonneg_of_lt_left heps_lt_yk hW_yk (fun y hy ↦ by rw [hW_yk_eq]; exact hW_before y hy)
    have hyp_pos : 0 < yk := heps.trans heps_lt_yk
    have hH_yk_zero : ssH W W' yk = 0 :=
      le_antisymm hH_yk_nonpos (by rw [ssH_def, hW_yk_eq]; nlinarith)
    have hH_deriv_yk := ssH_deriv_at_zero hW_yk hW'_yk hmom_yk (by rw [hW_yk_eq]; norm_num)
      hyp_pos.ne' hH_yk_zero
    have hWy_neg_yk : W yk < 0 := by rw [hW_yk_eq]; norm_num
    have hderiv_neg : (1 / 2) * W yk * yk * (-2 * W yk - R yk) < 0 :=
      mul_neg_of_neg_of_pos (by nlinarith) (hbarrier yk heps_lt_yk)
    have hderiv_nonneg : 0 ≤ (1 / 2) * W yk * yk * (-2 * W yk - R yk) :=
      deriv_nonneg_of_lt_left heps_lt_yk hH_deriv_yk
        (fun y hy ↦ by rw [hH_yk_zero]; exact hH_before y hy)
    linarith
  have hH_neg_all : ∀ y ≥ eps, ssH W W' y < 0 := by
    intro y hy; rcases hy.eq_or_lt with rfl | hgt
    · rw [ssH_def]; have hmul : W' eps * eps < 0 := mul_neg_of_neg_of_pos hW'eps_neg heps; linarith
    · exact (thm_Hless (c := y + 1) heps (fun t ht ↦ hODE t ht.1) hWeps_lt hW'eps_neg
        (fun t ht ↦ hW_lt_third t ht.1.le) (fun t ht ↦ hbarrier t ht.1)) y ⟨hgt, by linarith⟩
  intro y hy; refine ⟨hW_lt_third y hy, ?_⟩
  have hR_pos : 0 < R y := R_pos_of_ssODEMassRes heps hy
    (fun t ht ↦ (hODE t ht.1).1) (fun t ht ↦ (hODE t ht.1).2.1)
    (fun t ht ↦ (hODE t ht.1).2.2.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hODE t ht.1).2.2.2.1) (fun t ht ↦ (hW_lt_third t ht.1).trans (by norm_num))
    hReps_pos
  exact R'_neg_of_ssODEMassRes (heps.trans_le hy) hR_pos
    ((hW_lt_third y hy).trans (by norm_num)) (hH_neg_all y hy) (hODE y hy).2.2.2.1

/-- Unconditional small-initial-density monotonicity and velocity bound on `[ε, B]`: if `(R, W)`
solves the self-similar ODE system on `[ε, B]` with collapse initial data satisfying
`vTilde1 < vTilde` and `d1 ≤ (2 / 3) * ε`, then `W(y) < -1 / 3`, `R'(y) < 0`, `0 < R(y)`, and
`R(y) ≤ R(ε)` for all `y ∈ [ε, B]`. -/
theorem thm_main_anl_of_small_d1_Icc {A : ℝ} {R R' W W' W'' : ℝ → ℝ}
    {eps B vTilde vTilde1 d1 : ℝ}
    (heps : 0 < eps)
    (hODE : IsSelfSimilarODEOn A R R' W W' W'' (Set.Icc eps B))
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1)
    (hv_diff : vTilde1 < vTilde)
    (hd1_le : d1 ≤ (2 / 3) * eps) :
    ∀ y ∈ Set.Icc eps B, W y < -1 / 3 ∧ R' y < 0 ∧ 0 < R y ∧ R y ≤ R eps := by
  rcases hinit with ⟨_hWval, hW'val, hRval, hv, _hv1, hd1⟩
  have hWeps_lt : W eps < -1 := by linarith
  have hW'eps_neg : W' eps < 0 := by
    rw [hW'val]; exact div_neg_of_neg_of_pos (sub_neg.mpr hv_diff) heps
  have hReps_pos : 0 < R eps := by rw [hRval]; exact div_pos hd1 heps
  have hReps_le : R eps ≤ 2 / 3 := by rw [hRval, div_le_iff₀ heps]; linarith
  have hHeps_neg : ssH W W' eps < 0 := by
    rw [ssH_def]; have hmul : W' eps * eps < 0 := mul_neg_of_neg_of_pos hW'eps_neg heps; linarith
  have hR_cont : ContinuousOn R (Set.Icc eps B) :=
    fun y hy ↦ (hODE y hy).1.continuousAt.continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Icc eps B) :=
    fun y hy ↦ (hODE y hy).2.1.continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Icc eps B) :=
    fun y hy ↦ (hODE y hy).2.2.1.continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn (ssH W W') (Set.Icc eps B) :=
    ((hW'_cont.mul continuousOn_id).add (continuousOn_const.mul hW_cont)).add continuousOn_const
  have hWH_all : ∀ y ∈ Set.Icc eps B, W y < -1 / 3 ∧ ssH W W' y < 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀_mem, hy₀_bad⟩ := hnot
    let S : Set ℝ := {y ∈ Set.Icc eps B | -1 / 3 ≤ W y ∨ 0 ≤ ssH W W' y}
    have hy₀S : y₀ ∈ S := ⟨hy₀_mem, by
      by_cases hW0 : W y₀ < -1 / 3
      · exact Or.inr (hy₀_bad hW0)
      · exact Or.inl (not_lt.mp hW0)⟩
    have hS_ne : S.Nonempty := ⟨y₀, hy₀S⟩
    have hS_bdd : BddBelow S := ⟨eps, fun y hy ↦ hy.1.1⟩
    let yk : ℝ := sInf S
    have heps_le_yk : eps ≤ yk := le_csInf hS_ne fun y hy ↦ hy.1.1
    have hyk_le_B : yk ≤ B := (csInf_le hS_bdd hy₀S).trans hy₀_mem.2
    have hyk_mem : yk ∈ Set.Icc eps B := ⟨heps_le_yk, hyk_le_B⟩
    let g : ℝ → ℝ := fun y ↦ max (W y + 1 / 3) (ssH W W' y)
    have hg_cont : ContinuousOn g (Set.Icc eps B) :=
      (hW_cont.add continuousOn_const).sup hH_cont
    have hg_yk : 0 ≤ g yk := sInf_ge_of_cont (I := Set.Icc eps B) (fun _ hy ↦ hy.1) hS_ne hS_bdd
      (fun y hy ↦ by
        rcases hy.2 with hW_ge | hH_ge
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right hH_ge)
      (hg_cont yk hyk_mem)
    have hyk_or : -1 / 3 ≤ W yk ∨ 0 ≤ ssH W W' yk := by
      rcases le_max_iff.mp hg_yk with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr h2
    have heps_lt_yk : eps < yk := by
      rcases heps_le_yk.eq_or_lt with heq | hlt
      · exfalso; rw [← heq] at hyk_or
        rcases hyk_or with h1 | h2 <;> linarith
      · exact hlt
    have hbefore : ∀ y ∈ Set.Ico eps yk, W y < -1 / 3 ∧ ssH W W' y < 0 := fun y hy ↦ by
      by_contra hbad; push Not at hbad
      have hyS : y ∈ S := ⟨⟨hy.1, hy.2.le.trans hyk_le_B⟩, by
        by_cases hWy : W y < -1 / 3
        · exact Or.inr (hbad hWy)
        · exact Or.inl (not_lt.mp hWy)⟩
      exact (not_le_of_gt hy.2) (csInf_le hS_bdd hyS)
    have hW_yk_lt : W yk < -1 / 3 :=
      W_lt_neg_third_of_ssH_neg_Ioo heps.le heps_lt_yk
        (hW_cont.mono (Set.Icc_subset_Icc_right hyk_le_B))
        (fun x hx ↦ (hODE x ⟨hx.1.le, hx.2.le.trans hyk_le_B⟩).2.1)
        (fun x hx ↦ (hbefore x ⟨hx.1.le, hx.2⟩).2)
        (by linarith)
    have hW_neg_Icc : ∀ y ∈ Set.Icc eps yk, W y < 0 := fun y hy ↦ by
      rcases hy.2.eq_or_lt with rfl | hlt
      · linarith
      · linarith [(hbefore y ⟨hy.1, hlt⟩).1]
    have hR_pos_before : ∀ y ∈ Set.Ioo eps yk, 0 < R y := fun y hy ↦
      R_pos_of_ssODEMassRes heps hy.1.le
        (fun t ht ↦ (hODE t ⟨ht.1, ht.2.trans (hy.2.le.trans hyk_le_B)⟩).1)
        (fun t ht ↦ (hODE t ⟨ht.1, ht.2.trans (hy.2.le.trans hyk_le_B)⟩).2.1)
        (hW'_cont.mono fun t ht ↦ ⟨ht.1, ht.2.trans (hy.2.le.trans hyk_le_B)⟩)
        (fun t ht ↦ (hODE t ⟨ht.1, ht.2.trans (hy.2.le.trans hyk_le_B)⟩).2.2.2.1)
        (fun t ht ↦ hW_neg_Icc t ⟨ht.1, ht.2.trans hy.2.le⟩)
        hReps_pos
    have hR'_neg_before : ∀ y ∈ Set.Ioo eps yk, R' y < 0 := fun y hy ↦
      R'_neg_of_ssODEMassRes (heps.trans hy.1) (hR_pos_before y hy)
        ((hbefore y ⟨hy.1.le, hy.2⟩).1.trans (by norm_num))
        (hbefore y ⟨hy.1.le, hy.2⟩).2
        (hODE y ⟨hy.1.le, hy.2.le.trans hyk_le_B⟩).2.2.2.1
    obtain ⟨c, hc, hslopeR⟩ := exists_hasDerivAt_eq_slope R R' heps_lt_yk
      (hR_cont.mono (Set.Icc_subset_Icc_right hyk_le_B))
      (fun t ht ↦ (hODE t ⟨ht.1.le, ht.2.le.trans hyk_le_B⟩).1)
    have hR'_c : R' c < 0 := hR'_neg_before c hc
    rw [hslopeR, div_lt_iff₀ (sub_pos.mpr heps_lt_yk), zero_mul] at hR'_c
    have hR_yk_lt : R yk < 2 / 3 := by linarith
    have hH_yk_nonneg : 0 ≤ ssH W W' yk := hyk_or.resolve_left (not_le.mpr hW_yk_lt)
    have hH_yk_nonpos : ssH W W' yk ≤ 0 := tendsto_Ioo_right_le (I := Set.Icc eps B) heps_lt_yk
      (fun _ hy ↦ ⟨hy.1.le, hy.2.le.trans hyk_le_B⟩) (hH_cont yk hyk_mem)
      (fun y hy ↦ (hbefore y ⟨hy.1.le, hy.2⟩).2.le)
    have hH_yk_zero : ssH W W' yk = 0 := le_antisymm hH_yk_nonpos hH_yk_nonneg
    obtain ⟨_, hW_yk, hW'_yk, _, hmom_yk⟩ := hODE yk hyk_mem
    have hWy_neg_yk : W yk < 0 := hW_yk_lt.trans (by norm_num)
    have hyp_pos : 0 < yk := heps.trans heps_lt_yk
    have hH_deriv_yk := ssH_deriv_at_zero hW_yk hW'_yk hmom_yk hWy_neg_yk.ne hyp_pos.ne' hH_yk_zero
    have hderiv_neg : (1 / 2) * W yk * yk * (-2 * W yk - R yk) < 0 :=
      mul_neg_of_neg_of_pos (by nlinarith) (by linarith)
    have hderiv_nonneg : 0 ≤ (1 / 2) * W yk * yk * (-2 * W yk - R yk) :=
      deriv_nonneg_of_lt_left heps_lt_yk hH_deriv_yk
        (fun y hy ↦ by rw [hH_yk_zero]; exact (hbefore y ⟨hy.1.le, hy.2⟩).2)
    linarith
  have hR_pos_all : ∀ y ∈ Set.Icc eps B, 0 < R y := fun y hy ↦
    R_pos_of_ssODEMassRes heps hy.1
      (fun t ht ↦ (hODE t ⟨ht.1, ht.2.trans hy.2⟩).1)
      (fun t ht ↦ (hODE t ⟨ht.1, ht.2.trans hy.2⟩).2.1)
      (hW'_cont.mono (Set.Icc_subset_Icc_right hy.2))
      (fun t ht ↦ (hODE t ⟨ht.1, ht.2.trans hy.2⟩).2.2.2.1)
      (fun t ht ↦ (hWH_all t ⟨ht.1, ht.2.trans hy.2⟩).1.trans (by norm_num))
      hReps_pos
  have hR'_neg_all : ∀ y ∈ Set.Icc eps B, R' y < 0 := fun y hy ↦
    R'_neg_of_ssODEMassRes (heps.trans_le hy.1) (hR_pos_all y hy)
      ((hWH_all y hy).1.trans (by norm_num)) (hWH_all y hy).2 (hODE y hy).2.2.2.1
  intro y hy
  refine ⟨(hWH_all y hy).1, hR'_neg_all y hy, hR_pos_all y hy, ?_⟩
  rcases hy.1.eq_or_lt with rfl | hgt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope R R' hgt
      (hR_cont.mono (Set.Icc_subset_Icc_right hy.2))
      (fun t ht ↦ (hODE t ⟨ht.1.le, ht.2.le.trans hy.2⟩).1)
    have hR'_c : R' c ≤ 0 := (hR'_neg_all c ⟨hc.1.le, hc.2.le.trans hy.2⟩).le
    rw [hslope, div_le_iff₀ (sub_pos.mpr hgt), zero_mul] at hR'_c
    linarith

/-- Unconditional small-initial-density global monotonicity and velocity bound on `[ε, ∞)`: if
`(R, W)` solves the self-similar ODE system on `[ε, ∞)` with collapse initial data satisfying
`vTilde1 < vTilde` and `d1 ≤ (2 / 3) * ε`, then `W(y) < -1 / 3`, `R'(y) < 0`, `0 < R(y)`, and
`R(y) ≤ R(ε)` for all `y ≥ ε`. -/
theorem thm_main_anl_of_small_d1 {A : ℝ} {R R' W W' W'' : ℝ → ℝ}
    {eps vTilde vTilde1 d1 : ℝ}
    (heps : 0 < eps)
    (hODE : IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici eps))
    (hinit : HasCollapseInitCond R W W' eps vTilde vTilde1 d1)
    (hv_diff : vTilde1 < vTilde)
    (hd1_le : d1 ≤ (2 / 3) * eps) :
    ∀ y ≥ eps, W y < -1 / 3 ∧ R' y < 0 ∧ 0 < R y ∧ R y ≤ R eps :=
  fun y hy ↦ thm_main_anl_of_small_d1_Icc heps (fun t ht ↦ hODE t ht.1) hinit hv_diff hd1_le y
    ⟨hy, le_rfl⟩

end BarrierGlobalBounds

/-! ### 3. Bounds Before `y_d` and Outflow Slope Inequality -/

section InflectionBounds

private lemma prop_W_lt_neg_one_le_z {W W' : ℝ → ℝ} {eps z yd : ℝ} (hzd : z < yd)
    (hW_cont : ContinuousOn W (Set.Icc eps yd))
    (hW_deriv : ∀ y ∈ Set.Ioo eps yd, HasDerivAt W (W' y) y)
    (hWeps : W eps < -1) (hW'_nonpos : ∀ y ∈ Set.Ioo eps z, W' y ≤ 0) :
    ∀ y ∈ Set.Ioc eps z, W y < -1 := by
  intro y hy; obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W W' hy.1
    (hW_cont.mono (Set.Icc_subset_Icc_right (hy.2.trans hzd.le)))
    (fun t ht ↦ hW_deriv t ⟨ht.1, ht.2.trans_le (hy.2.trans hzd.le)⟩)
  have hc_le : W' c ≤ 0 := hW'_nonpos c ⟨hc.1, hc.2.trans_le hy.2⟩
  rw [hslope, div_le_iff₀ (sub_pos.mpr hy.1), zero_mul] at hc_le; linarith

/-- If `ε < z < y_d`, `W` is continuous on `[ε, y_d]` and differentiable on `(ε, y_d)` with
`W(ε) < -1` and `W(y_d) < -1`, `W' ≤ 0` on `(ε, z)`, and `0 ≤ W'` on `(z, y_d)`, then
`W(y) < -1` for every `y ∈ (ε, y_d]`. -/
theorem prop_W_lt_neg_one_before_yd {W W' : ℝ → ℝ} {eps z yd : ℝ}
    (hez : eps < z) (hzd : z < yd) (hW_cont : ContinuousOn W (Set.Icc eps yd))
    (hW_deriv : ∀ y ∈ Set.Ioo eps yd, HasDerivAt W (W' y) y)
    (hWeps : W eps < -1) (hWyd : W yd < -1)
    (hW'_nonpos : ∀ y ∈ Set.Ioo eps z, W' y ≤ 0) (hW'_nonneg : ∀ y ∈ Set.Ioo z yd, 0 ≤ W' y) :
    ∀ y ∈ Set.Ioc eps yd, W y < -1 := by
  have hWz := prop_W_lt_neg_one_le_z hzd hW_cont hW_deriv hWeps hW'_nonpos z ⟨hez, le_rfl⟩
  intro y hy; rcases le_or_gt y z with hyz | hzy
  · rcases hyz.eq_or_lt with rfl | _hyz
    · exact hWz
    · exact prop_W_lt_neg_one_le_z hzd hW_cont hW_deriv hWeps hW'_nonpos y ⟨hy.1, hyz⟩
  · rcases hy.2.eq_or_lt with rfl | hyd
    · exact hWyd
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W W' hyd
        (hW_cont.mono (Set.Icc_subset_Icc_left hy.1.le))
        fun t ht ↦ hW_deriv t ⟨hy.1.trans ht.1, ht.2⟩
      have hc_ge : 0 ≤ W' c := hW'_nonneg c ⟨hzy.trans hc.1, hc.2⟩
      rw [hslope, le_div_iff₀ (sub_pos.mpr hyd), zero_mul] at hc_ge; linarith

/-- Convexity variant of `prop_W_lt_neg_one_before_yd`: if `ε < z < y_d`, `W` is continuous on
`[ε, y_d]` and differentiable on `(ε, y_d)` with `W(ε) < -1` and `W(y_d) < -1`, `W' ≤ 0` on
`(ε, z)`, and `W'` is differentiable with `0 ≤ W''` on `(z, y_d)`, then `W(y) < -1` for every
`y ∈ (ε, y_d]`. -/
theorem prop_W_lt_neg_one_before_yd_of_convex {W W' W'' : ℝ → ℝ} {eps z yd : ℝ}
    (hez : eps < z) (hzd : z < yd) (hW_cont : ContinuousOn W (Set.Icc eps yd))
    (hW_deriv : ∀ y ∈ Set.Ioo eps yd, HasDerivAt W (W' y) y)
    (hW'_deriv : ∀ y ∈ Set.Ioo z yd, HasDerivAt W' (W'' y) y)
    (hWeps : W eps < -1) (hWyd : W yd < -1)
    (hW'_nonpos : ∀ y ∈ Set.Ioo eps z, W' y ≤ 0) (hW''_nonneg : ∀ y ∈ Set.Ioo z yd, 0 ≤ W'' y) :
    ∀ y ∈ Set.Ioc eps yd, W y < -1 := by
  intro y hy; rcases le_or_gt y z with hyz | hzy
  · exact prop_W_lt_neg_one_le_z hzd hW_cont hW_deriv hWeps hW'_nonpos y ⟨hy.1, hyz⟩
  · rcases hy.2.eq_or_lt with rfl | hyd
    · exact hWyd
    · by_contra hge; have hWy : -1 ≤ W y := not_lt.mp hge
      have hWz := prop_W_lt_neg_one_le_z hzd hW_cont hW_deriv hWeps hW'_nonpos z ⟨hez, le_rfl⟩
      obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope W W' hzy
        (hW_cont.mono (Set.Icc_subset_Icc hez.le hy.2))
        fun t ht ↦ hW_deriv t ⟨hez.trans ht.1, ht.2.trans hyd⟩
      obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope W W' hyd
        (hW_cont.mono (Set.Icc_subset_Icc hy.1.le le_rfl))
        fun t ht ↦ hW_deriv t ⟨hy.1.trans ht.1, ht.2⟩
      have hc₁_pos : 0 < W' c₁ := by rw [hslope1]; exact div_pos (by linarith) (sub_pos.mpr hzy)
      have hc₂_neg : W' c₂ < 0 := by
        rw [hslope2]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hyd)
      have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
      obtain ⟨c₃, hc₃, hslope3⟩ := exists_hasDerivAt_eq_slope W' W'' hc₁₂ (fun t ht ↦
          (hW'_deriv t ⟨hc₁.1.trans_le ht.1, ht.2.trans_lt hc₂.2⟩).continuousAt.continuousWithinAt)
        fun t ht ↦ hW'_deriv t ⟨hc₁.1.trans ht.1, ht.2.trans hc₂.2⟩
      have hc₃_nonneg : 0 ≤ W'' c₃ := hW''_nonneg c₃ ⟨hc₁.1.trans hc₃.1, hc₃.2.trans hc₂.2⟩
      rw [hslope3, le_div_iff₀ (sub_pos.mpr hc₁₂), zero_mul] at hc₃_nonneg; linarith

/-- Second self-similar ODE identity at any point `b` where `W(b) = -1`, restoring the pressure
coefficient `A` in `-(A / 2) * ssH W W' b`. -/
theorem ode_at_W_eq_neg_one {A b : ℝ} {R W W' W'' : ℝ → ℝ}
    (hWb : W b = -1) (hmom : ssODEMomRes A b (R b) (W b) (W' b) (W'' b) = 0) :
    -b ^ 2 * W'' b = (1 / 2) * b ^ 2 * (W' b * b - R b) +
        ((W' b * b + 1) ^ 2 - 1) - (A / 2) * ssH W W' b := by
  rw [ssODEMomRes_def, hWb] at hmom; rw [ssH_def, hWb]; linear_combination hmom

/-- Pointwise slope bound when `0 < y`, `H(y) = W'(y) y + 3 W(y) + 1 < 0`, and `-1 < W(y)`:
`W'(y) < -(3 W(y) + 1) / y < 2 / y`. -/
theorem deriv_W_lt_two_div_of_ssH_neg {W W' : ℝ → ℝ} {y : ℝ}
    (hy : 0 < y) (hH : ssH W W' y < 0) (hW : -1 < W y) :
    W' y < -(3 * W y + 1) / y ∧ -(3 * W y + 1) / y < 2 / y := by
  rw [ssH_def] at hH
  exact ⟨(lt_div_iff₀ hy).mpr (by linarith), div_lt_div_of_pos_right (by linarith) hy⟩

end InflectionBounds

end Papers.arxiv_2508_12492

end

end
