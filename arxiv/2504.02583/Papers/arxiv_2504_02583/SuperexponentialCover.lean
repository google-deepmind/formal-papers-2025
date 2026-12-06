module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Li, Bo Wang, "Ramírez's problems and
   fibers on well approximable set of systems of affine forms", arXiv:2504.02583 (v1),
   https://arxiv.org/abs/2504.02583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.UniformRotation

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Two-Sided Superexponential Nested-Ball Covering Upper Bound

This module establishes, strictly under standard Lean axioms, a sharp nested-ball covering
Hausdorff dimension upper bound for the two-sided uniform inhomogeneous irrational rotation set
$\mathcal{U}_1^{\pm}[\alpha]$ whenever the convergent denominators of $\alpha$ satisfy
$\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} > 1$:
\[
  \dim_{\mathrm{H}}\bigl(\mathcal{U}_1^{\pm}[\alpha]\bigr) \le \frac{1}{w(\alpha) + 1}.
\]
Because the $1$-dimensional shell-series set $\Gamma_\alpha(1, 1)$ is defined over two-sided
integer multipliers $q \in \mathbb{Z} \setminus \{0\}$, this bound supplies the exact upper half of
Theorem 1.9(ii) in `arXiv:2504.02583v1`.

## Main declarations

- `Papers.arxiv_2504_02583.dimH_twoSidedUniformInhomApproxSet_one_le_inv_add_one`: nested-ball
  covering upper bound $\dim_{\mathrm{H}}(\mathcal{U}_1^{\pm}[\alpha]) \le \frac{1}{w(\alpha) + 1}$
  under $\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} > 1$, proved under standard Lean
  axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 4.2, proof of Theorem 1.9(ii) (`main.tex` lines 1037–1065):
  `dimH_twoSidedUniformInhomApproxSet_one_le_inv_add_one`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology DiophantineApproximation

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Continued-Fraction and Separation Helpers -/

private lemma distInt_intCast_mul_eq_natAbs (α : ℝ) (q : ℤ) :
    Real.distInt ((q : ℝ) * α) = Real.distInt ((q.natAbs : ℝ) * α) := by
  rcases le_or_gt 0 q with hnn | hneg
  · have hq : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast, hq]
  · have hq : (q.natAbs : ℤ) = -q := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [← Int.cast_natCast, hq, Int.cast_neg, neg_mul, Real.distInt_neg]

private lemma one_div_two_mul_lt_abs_convergent_err_cov {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 / (2 * ((α.convergent (k + 1)).den : ℝ)) <
      |((α.convergent k).den : ℝ) * α - (α.convergent k).num| := by
  set q : ℕ := (α.convergent k).den
  set q' : ℕ := (α.convergent (k + 1)).den
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent k).pos
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (α.convergent (k + 1)).pos
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast Real.monotone_den_convergent α k.le_succ
  have hconv : |(q : ℝ) * α - ((α.convergent k).num : ℝ)| = (q : ℝ) * |α - α.convergent k| := by
    calc |(q : ℝ) * α - ((α.convergent k).num : ℝ)|
        = |(q : ℝ) * (α - (α.convergent k : ℝ))| := by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      _ = (q : ℝ) * |α - (α.convergent k : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  rw [hconv]
  have hcf := mul_lt_mul_of_pos_left (Real.one_div_lt_abs_sub_convergent hα k) hq_pos
  have hlow : 1 / ((q : ℝ) + q') < (q : ℝ) * |α - α.convergent k| := by
    field_simp [hq_pos.ne'] at hcf ⊢; linarith
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hlow

private lemma distInt_convergent_den_le_inv_cov (α : ℝ) (j : ℕ) :
    Real.distInt (((α.convergent j).den : ℝ) * α) ≤ 1 / ((α.convergent (j + 1)).den : ℝ) := by
  set q : ℕ := (α.convergent j).den
  set q' : ℕ := (α.convergent (j + 1)).den
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent j).pos
  calc Real.distInt ((q : ℝ) * α)
      ≤ |(q : ℝ) * α - ((α.convergent j).num : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = (q : ℝ) * |α - (α.convergent j : ℝ)| := by
          rw [show (q : ℝ) * α - ((α.convergent j).num : ℝ) = (q : ℝ) * (α - α.convergent j) by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne'], abs_mul, abs_of_pos hq_pos]
    _ ≤ (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le α j) hq_pos.le
    _ = 1 / (q' : ℝ) := by field_simp [hq_pos.ne']

private lemma simultaneousExponent_eq_limsup_log_den_cov {α : ℝ} (hα : Irrational α) :
    TauCeti.simultaneousExponent ![α] =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop := by
  have h1 : TauCeti.simultaneousExponent ![α] + 1 =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den))
        Filter.atTop + 1 := by
    rw [hα.simultaneousExponent_add_one, TauCeti.irrationalityExponent_eq_one_add_limsup hα,
      add_comm]
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1

private lemma tendsto_nat_div_of_mul_le {x : ℕ → ℝ} {r : ℝ} (hr : 1 < r) {K₀ : ℕ}
    (hx₀ : 0 < x K₀) (hstep : ∀ j, K₀ ≤ j → r * x j ≤ x (j + 1)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / x k) atTop (𝓝 0) := by
  have hgeom : ∀ m : ℕ, r ^ m * x K₀ ≤ x (K₀ + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        calc r ^ (m + 1) * x K₀ = r * (r ^ m * x K₀) := by rw [pow_succ']; ring
          _ ≤ r * x (K₀ + m) := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hr.le)
          _ ≤ x (K₀ + (m + 1)) := by
              simpa [Nat.add_assoc] using hstep (K₀ + m) (Nat.le_add_right ..)
  have hpow1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / r ^ m) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hpow0 : Tendsto (fun m : ℕ ↦ (K₀ : ℝ) / r ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hrhs_m : Tendsto (fun m : ℕ ↦ ((K₀ + m : ℕ) : ℝ) / (r ^ m * x K₀)) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ ↦ ((K₀ : ℝ) / r ^ m + (m : ℝ) / r ^ m) / x K₀) atTop (𝓝 0) := by
      simpa using (hpow0.add hpow1).div_const (x K₀)
    refine h.congr fun m ↦ ?_
    have hr_pos : 0 < r ^ m := pow_pos (zero_lt_one.trans hr) m
    push_cast; field_simp [hr_pos.ne', hx₀.ne']
  have hshift : Tendsto (fun k : ℕ ↦ k - K₀) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N + K₀, fun k hk ↦ by omega⟩
  refine squeeze_zero' ?_ ?_ (hrhs_m.comp hshift)
  · filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
    have hxk : 0 < x k := lt_of_lt_of_le (mul_pos (pow_pos (zero_lt_one.trans hr) _) hx₀)
      (by simpa [Nat.add_sub_of_le hk] using hgeom (k - K₀))
    exact div_nonneg (Nat.cast_nonneg k) hxk.le
  · filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
    have hkm : K₀ + (k - K₀) = k := Nat.add_sub_of_le hk
    have hle : r ^ (k - K₀) * x K₀ ≤ x k := by simpa [hkm] using hgeom (k - K₀)
    dsimp [Function.comp]
    rw [hkm]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg k)
      (mul_pos (pow_pos (zero_lt_one.trans hr) _) hx₀) hle

private lemma card_filter_distInt_le_of_sep {F : Finset ℤ} {α c ρ Δ : ℝ} (hρ : 0 ≤ ρ) (hΔ : 0 < Δ)
    (hdist : ∀ a ∈ F, Real.distInt ((a : ℝ) * α - c) ≤ ρ)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Δ < Real.distInt (((a - b : ℤ) : ℝ) * α)) :
    (F.card : ℝ) ≤ 2 * ρ / Δ + 1 := by
  let y : ℤ → ℝ := fun a ↦ ((a : ℝ) * α - c) - (round ((a : ℝ) * α - c) : ℝ)
  let bucket : ℤ → ℕ := fun a ↦ ⌊(y a + ρ) / Δ⌋₊
  let N : ℕ := ⌊2 * ρ / Δ⌋₊ + 1
  have hy_abs : ∀ a ∈ F, |y a| ≤ ρ := fun a ha ↦ by
    simpa [y, Real.distInt_def] using hdist a ha
  have hmaps : Set.MapsTo bucket (F : Set ℤ) (Finset.range N : Set ℕ) := fun a ha ↦ by
    rw [Finset.mem_coe] at ha ⊢
    rw [Finset.mem_range]
    have hya := abs_le.mp (hy_abs a ha)
    have hle : (y a + ρ) / Δ ≤ 2 * ρ / Δ :=
      div_le_div_of_nonneg_right (by linarith) hΔ.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  have hinj : Set.InjOn bucket (F : Set ℤ) := fun a ha b hb heq ↦ by
    rw [Finset.mem_coe] at ha hb
    by_contra hne
    have hya := abs_le.mp (hy_abs a ha)
    have hyb := abs_le.mp (hy_abs b hb)
    have ha_lo : (bucket a : ℝ) ≤ (y a + ρ) / Δ :=
      Nat.floor_le (div_nonneg (by linarith) hΔ.le)
    have ha_hi : (y a + ρ) / Δ < (bucket a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb_lo : (bucket a : ℝ) ≤ (y b + ρ) / Δ :=
      heq ▸ Nat.floor_le (div_nonneg (by linarith) hΔ.le)
    have hb_hi : (y b + ρ) / Δ < (bucket a : ℝ) + 1 := heq ▸ Nat.lt_floor_add_one _
    have hdiff_lt : |(y a - y b) / Δ| < 1 := by
      have hsub : (y a - y b) / Δ = (y a + ρ) / Δ - (y b + ρ) / Δ := by ring
      rw [hsub, abs_lt]; constructor <;> linarith
    rw [abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hdiff_lt
    have hsub_int : y a - y b =
        ((a - b : ℤ) : ℝ) * α -
          ((round ((a : ℝ) * α - c) - round ((b : ℝ) * α - c) : ℤ) : ℝ) := by
      dsimp [y]; push_cast; ring
    have hge : Real.distInt (((a - b : ℤ) : ℝ) * α) ≤ |y a - y b| := by
      rw [hsub_int]; exact Real.distInt_le_abs_sub_int _ _
    linarith [hsep a ha b hb hne]
  have hcard_nat : F.card ≤ N := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn bucket hmaps hinj
  have hcard_R : (F.card : ℝ) ≤ (⌊2 * ρ / Δ⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_nat
  linarith [Nat.floor_le (div_nonneg (by linarith) hΔ.le : 0 ≤ 2 * ρ / Δ)]

private lemma twoSided_stage_residue {α γ : ℝ} {M j : ℕ}
    (hγ_M : ∀ Q : ℕ, M ≤ Q → ∃ q : ℤ,
      1 ≤ q.natAbs ∧ q.natAbs ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-(1 : ℝ)))
    (hq_ge : max M 4 ≤ (α.convergent j).den) :
    ∃ r ∈ Finset.Icc (-((α.convergent j).den : ℤ)) ((α.convergent j).den : ℤ),
      Real.distInt ((r : ℝ) * α - γ) ≤
        4 / Real.sqrt (((α.convergent j).den : ℝ) * ((α.convergent (j + 1)).den : ℝ)) := by
  set qj : ℕ := (α.convergent j).den
  set qj1 : ℕ := (α.convergent (j + 1)).den
  have hqj_le_qj1 : qj ≤ qj1 := Real.monotone_den_convergent α j.le_succ
  have hqj_pos : (0 : ℝ) < qj := by exact_mod_cast (by omega : 0 < qj)
  have hqj1_pos : (0 : ℝ) < qj1 := by exact_mod_cast (by omega : 0 < qj1)
  let R : ℝ := Real.sqrt ((qj : ℝ) * (qj1 : ℝ))
  have hR_ge_qj : (qj : ℝ) ≤ R := by
    have hsq : (qj : ℝ) ^ 2 ≤ (qj : ℝ) * (qj1 : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqj_le_qj1) hqj_pos.le
    calc (qj : ℝ) = Real.sqrt ((qj : ℝ) ^ 2) := (Real.sqrt_sq hqj_pos.le).symm
      _ ≤ R := Real.sqrt_le_sqrt hsq
  have hR_pos : 0 < R := hqj_pos.trans_le hR_ge_qj
  let Q : ℕ := ⌊R⌋₊
  have hQ_ge_M : M ≤ Q := Nat.le_floor <|
    (show (M : ℝ) ≤ (qj : ℝ) by exact_mod_cast (le_max_left M 4).trans hq_ge).trans hR_ge_qj
  have hR_ge4 : (4 : ℝ) ≤ R :=
    (show (4 : ℝ) ≤ (qj : ℝ) by exact_mod_cast (le_max_right M 4).trans hq_ge).trans hR_ge_qj
  have hQ_le_R : (Q : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_half_le_Q : R / 2 ≤ (Q : ℝ) := by linarith [Nat.sub_one_lt_floor R]
  obtain ⟨q, _, hq_Q, hq_dist⟩ := hγ_M Q hQ_ge_M
  let b_nat : ℕ := q.natAbs / qj
  let r_nat : ℕ := q.natAbs % qj
  let sgn : ℤ := if 0 ≤ q then 1 else -1
  let b : ℤ := sgn * (b_nat : ℤ)
  let r : ℤ := sgn * (r_nat : ℤ)
  have hq_decomp : q = b * (qj : ℤ) + r := by
    have hdiv := (Nat.div_add_mod q.natAbs qj).symm
    have hsgn : q = sgn * (q.natAbs : ℤ) := by
      dsimp [sgn]; split_ifs with hnn
      · simpa using Int.eq_natAbs_of_nonneg hnn
      · push Not at hnn; have := Int.ofNat_natAbs_of_nonpos hnn.le; omega
    calc q = sgn * (((qj * b_nat + r_nat : ℕ) : ℤ)) := by rw [← hdiv]; exact hsgn
      _ = b * (qj : ℤ) + r := by dsimp [b, r]; ring
  have hr_mem : r ∈ Finset.Icc (-(qj : ℤ)) (qj : ℤ) := by
    have hr_lt : r_nat < qj := Nat.mod_lt _ (by omega)
    rw [Finset.mem_Icc]; dsimp [r, sgn]; split_ifs <;> omega
  have hb_le : (b.natAbs : ℝ) ≤ R / (qj : ℝ) := by
    have hbn : b.natAbs = b_nat := by dsimp [b, sgn]; split_ifs <;> simp
    rw [hbn, le_div_iff₀ hqj_pos]
    exact (show (b_nat : ℝ) * (qj : ℝ) ≤ (Q : ℝ) by
      exact_mod_cast (Nat.div_mul_le_self q.natAbs qj).trans hq_Q).trans hQ_le_R
  have hbz : Real.distInt ((b : ℝ) * ((qj : ℝ) * α)) ≤ (b.natAbs : ℝ) * (1 / (qj1 : ℝ)) := by
    have h1 := distIntVec_zsmul_le b (fun _ : Fin 1 ↦ (qj : ℝ) * α)
    have h2 : Real.distInt ((b : ℝ) * ((qj : ℝ) * α)) ≤
        (b.natAbs : ℝ) * Real.distInt ((qj : ℝ) * α) := by
      simpa [distIntVec_def, Real.coe_toNNReal _ (Real.distInt_nonneg _), zsmul_eq_mul] using h1
    exact h2.trans (mul_le_mul_of_nonneg_left (distInt_convergent_den_le_inv_cov α j)
      (Nat.cast_nonneg _))
  have hQ_inv : (Q : ℝ) ^ (-(1 : ℝ)) ≤ 2 / R := by
    rw [Real.rpow_neg_one, ← one_div]
    calc 1 / (Q : ℝ) ≤ 1 / (R / 2) := one_div_le_one_div_of_le (by positivity) hR_half_le_Q
      _ = 2 / R := by field_simp [hR_pos.ne']
  have hb_term : (R / (qj : ℝ)) * (1 / (qj1 : ℝ)) = 1 / R := by
    have hRsq : R * R = (qj : ℝ) * (qj1 : ℝ) := Real.mul_self_sqrt (by positivity)
    field_simp [hqj_pos.ne', hqj1_pos.ne', hR_pos.ne']
    linarith
  refine ⟨r, hr_mem, ?_⟩
  have hsub_eq : (r : ℝ) * α - γ = ((q : ℝ) * α - γ) - (b : ℝ) * ((qj : ℝ) * α) := by
    rw [hq_decomp]; push_cast; ring
  calc Real.distInt ((r : ℝ) * α - γ)
      = Real.distInt (((q : ℝ) * α - γ) - (b : ℝ) * ((qj : ℝ) * α)) := by rw [hsub_eq]
    _ ≤ Real.distInt ((q : ℝ) * α - γ) + Real.distInt ((b : ℝ) * ((qj : ℝ) * α)) := by
        simpa [sub_eq_add_neg] using
          Real.distInt_add_le ((q : ℝ) * α - γ) (-((b : ℝ) * ((qj : ℝ) * α)))
    _ ≤ 2 / R + 1 / R := add_le_add (hq_dist.le.trans hQ_inv)
        (hbz.trans ((mul_le_mul_of_nonneg_right hb_le (by positivity)).trans_eq hb_term))
    _ ≤ 4 / R := by
        have hinv_pos : 0 ≤ 1 / R := by positivity
        linarith [show 2 / R = 2 * (1 / R) by ring, show 4 / R = 4 * (1 / R) by ring]

private lemma exists_exponent_for_twoSided_superexp {α : ℝ} (hα : Irrational α) {s : ℝ≥0}
    (hs : 1 / (TauCeti.simultaneousExponent ![α] + 1) < (s : ℝ≥0∞)) :
    ∃ u : ℝ, 0 < u ∧ 1 < (s : ℝ) * (1 + u) ∧
      ∃ᶠ k : ℕ in atTop,
        u < Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den := by
  set w : ℝ≥0∞ := TauCeti.simultaneousExponent ![α]
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (zero_le.trans_lt hs)
  have hfreq_of : ∀ u : ℝ, ENNReal.ofReal u < w → ∃ᶠ k : ℕ in atTop,
      u < Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den := fun u hu ↦ by
    have hu' : ENNReal.ofReal u < TauCeti.simultaneousExponent ![α] := hu
    rw [simultaneousExponent_eq_limsup_log_den_cov hα] at hu'
    exact (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hu').mono fun _ hk ↦
      (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1
  rcases eq_or_ne w ⊤ with hw_top | hw_fin
  · let u : ℝ := 1 / (s : ℝ) + 1
    refine ⟨u, by dsimp [u]; positivity, ?_,
      hfreq_of u (by rw [hw_top]; exact ENNReal.ofReal_lt_top)⟩
    have hlt : 1 / (s : ℝ) < 1 + u := by dsimp [u]; linarith
    have := (div_lt_iff₀ hs_pos).mp hlt; linarith
  · have hw_ge1 : (1 : ℝ≥0∞) ≤ w := by simpa using TauCeti.inv_card_le_simultaneousExponent ![α]
    have hwR_ge1 : 1 ≤ w.toReal := by simpa using ENNReal.toReal_mono hw_fin hw_ge1
    have hs_real : 1 / (w.toReal + 1) < (s : ℝ) := by
      have hrew : ENNReal.ofReal (1 / (w.toReal + 1)) = 1 / (w + 1) := by
        rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one,
          ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_toReal hw_fin,
          ENNReal.ofReal_one]
      rw [← hrew] at hs
      exact (ENNReal.ofReal_lt_coe_iff (by positivity)).mp hs
    let L : ℝ := 1 / (s : ℝ) - 1
    have hL_lt : L < w.toReal := by
      have h1 := (div_lt_iff₀ (by linarith : 0 < w.toReal + 1)).mp hs_real
      have h2 := (div_lt_iff₀ hs_pos).mpr (by linarith : 1 < (w.toReal + 1) * (s : ℝ))
      dsimp [L]; linarith
    let u : ℝ := (max 0 L + w.toReal) / 2
    have hu_pos : 0 < u := by dsimp [u]; linarith [le_max_left 0 L]
    have hu_lt_w : u < w.toReal := by
      dsimp [u]; linarith [max_lt (by linarith : 0 < w.toReal) hL_lt]
    have hsu : 1 < (s : ℝ) * (1 + u) := by
      have hLu : L < u := by
        dsimp [u]; linarith [le_max_right 0 L, max_lt (by linarith : 0 < w.toReal) hL_lt]
      have hlt : 1 / (s : ℝ) < 1 + u := by dsimp [L] at hLu; linarith
      have := (div_lt_iff₀ hs_pos).mp hlt; linarith
    refine ⟨u, hu_pos, hsu, hfreq_of u ?_⟩
    rw [← ENNReal.ofReal_toReal hw_fin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hu_lt_w

/-! ### Nested-Ball Covering Upper Bound -/

/-- For every irrational $\alpha \in \mathbb{R}$ satisfying
$\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} > 1$, the two-sided uniform inhomogeneous
rotation set $\mathcal{U}_1^{\pm}[\alpha]$ satisfies
$\dim_{\mathrm{H}}(\mathcal{U}_1^{\pm}[\alpha]) \le \frac{1}{w(\alpha) + 1}$.
Proved under standard Lean axioms. -/
theorem dimH_twoSidedUniformInhomApproxSet_one_le_inv_add_one {α : ℝ} (hα : Irrational α)
    (hliminf : 1 < Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop) :
    dimH (twoSidedUniformInhomApproxSet α 1) ≤ 1 / (TauCeti.simultaneousExponent ![α] + 1) := by
  classical
  set w' : ℝ≥0∞ := Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
    (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop
  obtain ⟨r, hr1, hr_enn⟩ : ∃ r : ℝ, 1 < r ∧ ENNReal.ofReal r < w' := by
    rcases eq_or_ne w' ⊤ with htop | hfin
    · exact ⟨2, one_lt_two, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hw'R : 1 < w'.toReal := by simpa using ENNReal.toReal_strict_mono hfin hliminf
      let r0 : ℝ := (1 + w'.toReal) / 2
      have hr0_1 : 1 < r0 := by dsimp [r0]; linarith
      have hr0_lt : r0 < w'.toReal := by dsimp [r0]; linarith
      refine ⟨r0, hr0_1, ?_⟩
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw'R)).mpr hr0_lt
  let q : ℕ → ℕ := fun k ↦ (α.convergent k).den
  let x : ℕ → ℝ := fun k ↦ Real.log (q k : ℝ)
  let rRad : ℕ → ℝ := fun k ↦ 4 / Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ))
  have hev_step : ∀ᶠ k : ℕ in atTop, 4 ≤ q k ∧ r * x k < x (k + 1) := by
    have h1 := Filter.eventually_lt_of_lt_liminf hr_enn (by isBoundedDefault)
    have h2 := (Real.tendsto_den_convergent hα).eventually_ge_atTop 4
    filter_upwards [h1, h2] with k hk1 hk2
    have hqk4 : 4 ≤ q k := hk2
    have hlog_pos : 0 < x k := Real.log_pos (by exact_mod_cast (by omega : 1 < q k))
    have hdiv : r < x (k + 1) / x k := (ENNReal.ofReal_lt_ofReal_iff'.mp hk1).1
    exact ⟨hqk4, (lt_div_iff₀ hlog_pos).mp hdiv⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_step
  have hk_div_x : Tendsto (fun k : ℕ ↦ (k : ℝ) / x k) atTop (𝓝 0) :=
    tendsto_nat_div_of_mul_le hr1
      (Real.log_pos (by exact_mod_cast (show 1 < q K₀ by have := (hK₀ K₀ le_rfl).1; omega)))
      fun j hj ↦ (hK₀ j hj).2.le
  have hx_top : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα))
  refine dimH_le fun s hs_top ↦ ?_
  by_contra hs_gt; push Not at hs_gt
  obtain ⟨u, hu0, hsu, hfreq_u⟩ := exists_exponent_for_twoSided_superexp hα hs_gt
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (zero_le.trans_lt hs_gt)
  let E_at : ℕ → Set ℝ := fun M ↦
    {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ Q : ℕ, M ≤ Q → ∃ q : ℤ,
      1 ≤ q.natAbs ∧ q.natAbs ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-(1 : ℝ))}
  have hcovE : twoSidedUniformInhomApproxSet α 1 ⊆ ⋃ M : ℕ, E_at M := fun γ ⟨hγ, hev⟩ ↦ by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev; exact mem_iUnion.mpr ⟨M, hγ, hM⟩
  have hnull_M : ∀ M : ℕ, μH[(s : ℝ)] (E_at M) = 0 := fun M ↦ by
    rw [← nonpos_iff_eq_zero]
    obtain ⟨j₀', hj₀'⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_den_convergent hα).eventually_ge_atTop (max M 4))
    let j₀ : ℕ := max j₀' K₀
    have hj₀_ge : ∀ j, j₀ ≤ j → max M 4 ≤ q j := fun j hj ↦
      hj₀' j ((le_max_left _ _).trans hj)
    let S : ℕ → Finset ℤ := Nat.rec
      (Finset.Icc (-(q j₀ : ℤ)) (q j₀ : ℤ))
      (fun m prev ↦ (Finset.Icc (-(q (j₀ + m + 1) : ℤ)) (q (j₀ + m + 1) : ℤ)).filter
        fun r' ↦ ∃ r0 ∈ prev,
          Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ rRad (j₀ + m) + rRad (j₀ + m + 1))
    have hS_cov : ∀ m : ℕ, ∀ γ ∈ E_at M, ∃ r0 ∈ S m,
        Real.distInt ((r0 : ℝ) * α - γ) ≤ rRad (j₀ + m) := fun m ↦ by
      induction m with
      | zero =>
          intro γ hγ
          simpa [S, rRad, q] using twoSided_stage_residue hγ.2 (hj₀_ge j₀ le_rfl)
      | succ m ih =>
          intro γ hγ
          obtain ⟨r0, hr0_mem, hr0_dist⟩ := ih γ hγ
          obtain ⟨r', hr'_Icc, hr'_dist⟩ :=
            twoSided_stage_residue hγ.2 (hj₀_ge (j₀ + m + 1) (by omega))
          refine ⟨r', Finset.mem_filter.mpr ⟨hr'_Icc, r0, hr0_mem, ?_⟩, hr'_dist⟩
          have hdiff : ((r' - r0 : ℤ) : ℝ) * α =
              ((r' : ℝ) * α - γ) - ((r0 : ℝ) * α - γ) := by push_cast; ring
          rw [hdiff]
          have htri := Real.distInt_add_le ((r' : ℝ) * α - γ) (-((r0 : ℝ) * α - γ))
          rw [← sub_eq_add_neg, Real.distInt_neg] at htri
          linarith
    have hS_step_card : ∀ m : ℕ,
        ((S (m + 1)).card : ℝ) ≤ ((S m).card : ℝ) * 70 *
          Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q (j₀ + m) : ℝ)) := fun m ↦ by
      set k : ℕ := j₀ + m
      have hqk_pos : (0 : ℝ) < q k := by exact_mod_cast (α.convergent k).pos
      have hqk1_pos : (0 : ℝ) < q (k + 1) := by exact_mod_cast (α.convergent (k + 1)).pos
      have hqk_le : (q k : ℝ) ≤ q (k + 1) := by
        exact_mod_cast Real.monotone_den_convergent α k.le_succ
      have hrRad_anti : rRad (k + 1) ≤ rRad k := by
        dsimp [rRad]
        refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt ?_)
        have h1 : (q k : ℝ) ≤ q (k + 1) := hqk_le
        have h2 : (q (k + 1) : ℝ) ≤ q (k + 2) := by
          exact_mod_cast Real.monotone_den_convergent α (k + 1).le_succ
        exact mul_le_mul h1 h2 hqk1_pos.le hqk1_pos.le
      let ρ : ℝ := rRad k + rRad (k + 1)
      let Δ : ℝ := 1 / (2 * (q (k + 1) : ℝ))
      have hρ_le : ρ ≤ 8 / Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ)) := by
        dsimp [ρ]; linarith [show 2 * rRad k = 8 / Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ)) by
          dsimp [rRad]; ring]
      have hρ_nn : 0 ≤ ρ := by dsimp [ρ, rRad]; positivity
      have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
      let T : ℤ → Finset ℤ := fun r0 ↦
        (Finset.Icc (-(q (k + 1) : ℤ)) (q (k + 1) : ℤ)).filter fun r' ↦
          Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ
      have hsub_bi : S (m + 1) ⊆ (S m).biUnion T := fun r' hr' ↦ by
        rw [Finset.mem_filter] at hr'
        obtain ⟨hr'_Icc, r0, hr0_mem, hr'_d⟩ := hr'
        exact Finset.mem_biUnion.mpr ⟨r0, hr0_mem, Finset.mem_filter.mpr ⟨hr'_Icc, hr'_d⟩⟩
      have hsep_piece : ∀ {P : Finset ℤ} {r0 : ℤ},
          (∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a - b).natAbs < q (k + 1)) →
          ((P.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ).card : ℝ) ≤
            2 * ρ / Δ + 1 := by
        intro P r0 hP
        refine card_filter_distInt_le_of_sep (α := α) (c := (r0 : ℝ) * α) hρ_nn hΔ_pos ?_ ?_
        · intro a ha
          have hd := (Finset.mem_filter.mp ha).2
          simpa [Int.cast_sub, sub_mul] using hd
        · intro a ha b hb hne
          have h1 : 1 ≤ (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
          have hlt := hP a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
          rw [distInt_intCast_mul_eq_natAbs]
          exact (one_div_two_mul_lt_abs_convergent_err_cov hα k).trans_le
            (Real.abs_den_convergent_mul_sub_num_le_distInt (hα.not_of_terminatedAt k) h1 hlt)
      have hT_card : ∀ r0 : ℤ,
          ((T r0).card : ℝ) ≤ 70 * Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) := fun r0 ↦ by
        let P₁ : Finset ℤ := Finset.Icc (-(q (k + 1) : ℤ)) (-1)
        let P₂ : Finset ℤ := Finset.Icc (0 : ℤ) ((q (k + 1) : ℤ) - 1)
        let P₃ : Finset ℤ := {(q (k + 1) : ℤ)}
        have hIcc_sub : Finset.Icc (-(q (k + 1) : ℤ)) (q (k + 1) : ℤ) ⊆ P₁ ∪ P₂ ∪ P₃ := by
          intro x hx; rw [Finset.mem_Icc] at hx
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton, P₁, P₂, P₃]; omega
        have hT_sub : T r0 ⊆
            (P₁.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ) ∪
            (P₂.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ) ∪ P₃ := by
          intro x hx; rw [Finset.mem_filter] at hx
          have hmem := hIcc_sub hx.1
          simp only [Finset.mem_union, Finset.mem_filter] at hmem ⊢
          rcases hmem with (h1 | h2) | h3
          · exact Or.inl (Or.inl ⟨h1, hx.2⟩)
          · exact Or.inl (Or.inr ⟨h2, hx.2⟩)
          · exact Or.inr h3
        have hc1 := hsep_piece (P := P₁) (r0 := r0) fun a ha b hb _ ↦ by
          rw [Finset.mem_Icc] at ha hb; omega
        have hc2 := hsep_piece (P := P₂) (r0 := r0) fun a ha b hb _ ↦ by
          rw [Finset.mem_Icc] at ha hb; omega
        have hcard_le : (T r0).card ≤
            (P₁.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ).card +
            (P₂.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ).card + 1 := by
          calc (T r0).card
              ≤ ((P₁.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ) ∪
                  (P₂.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ) ∪ P₃).card :=
                Finset.card_le_card hT_sub
            _ ≤ ((P₁.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ) ∪
                  (P₂.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ)).card +
                  P₃.card := Finset.card_union_le _ _
            _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) (by simp [P₃])
        have hratio_ge1 : (1 : ℝ) ≤ Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
          exact (one_le_div hqk_pos).mpr hqk_le
        have h2ρΔ : 2 * ρ / Δ ≤ 32 * Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) := by
          have hsq : Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) =
              (q (k + 1) : ℝ) / Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ)) := by
            rw [Real.sqrt_div hqk1_pos.le, Real.sqrt_mul hqk_pos.le]
            have hs1 : 0 < Real.sqrt (q (k + 1) : ℝ) := Real.sqrt_pos.mpr hqk1_pos
            have hs0 : 0 < Real.sqrt (q k : ℝ) := Real.sqrt_pos.mpr hqk_pos
            field_simp [hs1.ne', hs0.ne']
            exact Real.sq_sqrt hqk1_pos.le
          calc 2 * ρ / Δ = 4 * (q (k + 1) : ℝ) * ρ := by
                dsimp [Δ]; field_simp [hqk1_pos.ne']; ring
            _ ≤ 4 * (q (k + 1) : ℝ) * (8 / Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ))) :=
                mul_le_mul_of_nonneg_left hρ_le (by positivity)
            _ = 32 * ((q (k + 1) : ℝ) / Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ))) := by ring
            _ = 32 * Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) := by rw [hsq]
        have hR : ((T r0).card : ℝ) ≤ 2 * (2 * ρ / Δ + 1) + 1 := by
          have hcR : ((T r0).card : ℝ) ≤
              ((P₁.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ).card : ℝ) +
              ((P₂.filter fun r' ↦ Real.distInt (((r' - r0 : ℤ) : ℝ) * α) ≤ ρ).card : ℝ) + 1 :=
            by exact_mod_cast hcard_le
          linarith
        linarith
      have hbi_nat : (S (m + 1)).card ≤ ∑ r0 ∈ S m, (T r0).card :=
        (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
      calc ((S (m + 1)).card : ℝ)
          ≤ ∑ r0 ∈ S m, ((T r0).card : ℝ) := by exact_mod_cast hbi_nat
        _ ≤ ∑ _r0 ∈ S m, 70 * Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) :=
            Finset.sum_le_sum fun r0 _ ↦ hT_card r0
        _ = ((S m).card : ℝ) * 70 * Real.sqrt ((q (k + 1) : ℝ) / (q k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hS_card : ∀ m : ℕ,
        ((S m).card : ℝ) ≤
          (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ m * Real.sqrt (q (j₀ + m) : ℝ) := fun m ↦ by
      have htel : ∀ m : ℕ, ((S m).card : ℝ) ≤ (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ m *
          Real.sqrt ((q (j₀ + m) : ℝ) / (q j₀ : ℝ)) := fun m ↦ by
        induction m with
        | zero =>
            have hc0 : (S 0).card = 2 * q j₀ + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
            have hq0_pos : (0 : ℝ) < q j₀ := by exact_mod_cast (α.convergent j₀).pos
            simp only [hc0, Nat.add_zero, pow_zero, mul_one, div_self hq0_pos.ne', Real.sqrt_one]
            push_cast; rfl
        | succ m ih =>
            have hq0_pos : (0 : ℝ) < q j₀ := by exact_mod_cast (α.convergent j₀).pos
            have hqm_pos : (0 : ℝ) < q (j₀ + m) := by exact_mod_cast (α.convergent (j₀ + m)).pos
            have hqm1_pos : (0 : ℝ) < q (j₀ + m + 1) := by
              exact_mod_cast (α.convergent (j₀ + m + 1)).pos
            have hprod_sq : Real.sqrt ((q (j₀ + m) : ℝ) / (q j₀ : ℝ)) *
                Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q (j₀ + m) : ℝ)) =
                Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q j₀ : ℝ)) := by
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; field_simp [hq0_pos.ne', hqm_pos.ne']
            calc ((S (m + 1)).card : ℝ)
                ≤ ((S m).card : ℝ) * 70 *
                    Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q (j₀ + m) : ℝ)) := hS_step_card m
              _ ≤ ((2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ m *
                    Real.sqrt ((q (j₀ + m) : ℝ) / (q j₀ : ℝ))) * 70 *
                    Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q (j₀ + m) : ℝ)) := by
                  gcongr
              _ = (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ (m + 1) *
                    (Real.sqrt ((q (j₀ + m) : ℝ) / (q j₀ : ℝ)) *
                      Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q (j₀ + m) : ℝ))) := by
                  rw [pow_succ]; ring
              _ = (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ (m + 1) *
                    Real.sqrt ((q (j₀ + m + 1) : ℝ) / (q j₀ : ℝ)) := by rw [hprod_sq]
      refine (htel m).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (α.convergent j₀).pos)
    refine TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_
    let η : ℝ := ((s : ℝ) * (1 + u) - 1) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let C_sum : ℝ := 3 * (2 * (q j₀ : ℝ) + 1) * (8 : ℝ) ^ (s : ℝ)
    have htend_rad : Tendsto rRad atTop (𝓝 0) := by
      have h4q : Tendsto (fun k : ℕ ↦ 4 / (q k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα))
      refine squeeze_zero (fun k ↦ by dsimp [rRad]; positivity) (fun k ↦ ?_) h4q
      have hqk_pos : (0 : ℝ) < q k := by exact_mod_cast (α.convergent k).pos
      have hqk_le : (q k : ℝ) ≤ q (k + 1) := by
        exact_mod_cast Real.monotone_den_convergent α k.le_succ
      have hsq : (q k : ℝ) ≤ Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ)) := by
        calc (q k : ℝ) = Real.sqrt ((q k : ℝ) ^ 2) := (Real.sqrt_sq hqk_pos.le).symm
          _ ≤ Real.sqrt ((q k : ℝ) * (q (k + 1) : ℝ)) :=
              Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left hqk_le hqk_pos.le)
      exact div_le_div_of_nonneg_left (by norm_num) hqk_pos hsq
    have htend_exp : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (C_sum * Real.exp ((k : ℝ) * Real.log 70 - η * x k))) atTop (𝓝 0) := by
      have hexp_neg : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 70 - η * x k) atTop atBot := by
        have hcoef : Tendsto (fun k : ℕ ↦ (k : ℝ) / x k * Real.log 70 - η) atTop (𝓝 (-η)) := by
          simpa using (hk_div_x.mul_const (Real.log 70)).sub tendsto_const_nhds
        refine Filter.tendsto_atBot.mpr fun B ↦ ?_
        have hpos_half : 0 < η / 2 := half_pos hη_pos
        filter_upwards [hcoef.eventually (gt_mem_nhds (by linarith : -η < -(η / 2))),
          hx_top.eventually_gt_atTop 0,
          (hx_top.const_mul_atTop hpos_half).eventually_ge_atTop (-B)] with k hk_c hxk_pos hB
        have hmul : (k : ℝ) * Real.log 70 - η * x k =
            ((k : ℝ) / x k * Real.log 70 - η) * x k := by field_simp [hxk_pos.ne']
        rw [hmul]; nlinarith
      simpa using ENNReal.tendsto_ofReal
        ((Real.tendsto_exp_atBot.comp hexp_neg).const_mul C_sum)
    have hev_all : ∀ᶠ k : ℕ in atTop, j₀ ≤ k ∧ rRad k ≤ δ ∧
        ENNReal.ofReal (C_sum * Real.exp ((k : ℝ) * Real.log 70 - η * x k)) ≤ ε :=
      (Filter.eventually_ge_atTop j₀).and <|
        (htend_rad.eventually (ge_mem_nhds hδ)).and (htend_exp.eventually (ge_mem_nhds hε))
    obtain ⟨k, hku, hkj₀, hrad_δ, hsum_ε⟩ := (hfreq_u.and_eventually hev_all).exists
    let m : ℕ := k - j₀
    have hkm : j₀ + m = k := Nat.add_sub_of_le hkj₀
    let idxFinset : Finset (ℤ × ℤ) := S m ×ˢ Finset.Icc (-1 : ℤ) 1
    refine ⟨↥idxFinset, inferInstance,
      fun p ↦ Int.fract ((p.1.1 : ℝ) * α) - (p.1.2 : ℝ), fun _ ↦ rRad k,
      fun _ ↦ hrad_δ, ?_, ?_⟩
    · intro γ hγ
      obtain ⟨r0, hr0_mem, hr0_dist⟩ := hS_cov m γ hγ
      rw [hkm] at hr0_dist
      let xr : ℝ := Int.fract ((r0 : ℝ) * α)
      have hxr_dist : Real.distInt (xr - γ) = Real.distInt ((r0 : ℝ) * α - γ) := by
        have heq : (r0 : ℝ) * α - γ = (xr - γ) + (⌊(r0 : ℝ) * α⌋ : ℝ) := by
          dsimp [xr]; rw [Int.fract]; ring
        rw [heq, Real.distInt_add_intCast]
      let mi : ℤ := round (xr - γ)
      have hmi_mem : mi ∈ Finset.Icc (-1 : ℤ) 1 := by
        have h0 : 0 ≤ xr := Int.fract_nonneg _
        have h1 : xr < 1 := Int.fract_lt_one _
        have hhalf := abs_le.mp (abs_sub_round (xr - γ))
        have hmi_abs : |(mi : ℝ)| < 3 / 2 :=
          abs_lt.mpr ⟨by linarith [h0, hγ.1.2], by linarith [h1, hγ.1.1]⟩
        rw [Finset.mem_Icc]; constructor
        · by_contra hlt; push Not at hlt
          have : (mi : ℝ) ≤ -2 := by exact_mod_cast (by omega : mi ≤ -2)
          linarith [(abs_lt.mp hmi_abs).1]
        · by_contra hgt; push Not at hgt
          have : (2 : ℝ) ≤ mi := by exact_mod_cast hgt
          linarith [(abs_lt.mp hmi_abs).2]
      refine mem_iUnion.mpr ⟨⟨(r0, mi), Finset.mem_product.mpr ⟨hr0_mem, hmi_mem⟩⟩, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq,
        show |γ - (xr - (mi : ℝ))| = Real.distInt (xr - γ) by
          rw [Real.distInt_def, show γ - (xr - (mi : ℝ)) = -((xr - γ) - (mi : ℝ)) by ring,
            abs_neg], hxr_dist]
      exact hr0_dist
    · have hqk_pos : (0 : ℝ) < q k := by exact_mod_cast (α.convergent k).pos
      have hqk1_pos : (0 : ℝ) < q (k + 1) := by exact_mod_cast (α.convergent (k + 1)).pos
      have hxk_pos : 0 < x k :=
        Real.log_pos (by exact_mod_cast (show 1 < q k by have := (hj₀_ge k hkj₀); omega))
      have hq_u : (q k : ℝ) ^ u < (q (k + 1) : ℝ) := by
        rw [← Real.exp_log hqk1_pos, Real.rpow_def_of_pos hqk_pos, mul_comm]
        exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hxk_pos).mp hku)
      have hcard_idx : (idxFinset.card : ℝ) ≤
          3 * (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ k * (q k : ℝ) ^ ((1 : ℝ) / 2) := by
        have hc3 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
        have hcp : (idxFinset.card : ℝ) = 3 * ((S m).card : ℝ) := by
          dsimp [idxFinset]; rw [Finset.card_product, hc3]; push_cast; ring
        have h70_le : (70 : ℝ) ^ m ≤ (70 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (by omega : m ≤ k)
        have hsq_eq : Real.sqrt (q k : ℝ) = (q k : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        rw [hcp]
        calc 3 * ((S m).card : ℝ)
            ≤ 3 * ((2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ m * Real.sqrt (q k : ℝ)) := by
              rw [← hkm]; exact mul_le_mul_of_nonneg_left (hS_card m) (by norm_num)
          _ = 3 * (2 * (q j₀ : ℝ) + 1) * Real.sqrt (q k : ℝ) * (70 : ℝ) ^ m := by ring
          _ ≤ 3 * (2 * (q j₀ : ℝ) + 1) * Real.sqrt (q k : ℝ) * (70 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left h70_le (by positivity)
          _ = 3 * (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ k * (q k : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [hsq_eq]; ring
      have h2rad_pow : (2 * rRad k) ^ (s : ℝ) ≤
          (8 : ℝ) ^ (s : ℝ) * (q k : ℝ) ^ (-((s : ℝ) * (1 + u) / 2)) := by
        have h2r_eq : 2 * rRad k =
            8 * ((q k : ℝ) * (q (k + 1) : ℝ)) ^ (-(1 : ℝ) / 2) := by
          dsimp [rRad]
          rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by positivity)]; ring
        rw [h2r_eq, Real.mul_rpow (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_mul (by positivity)]
        have hbase : (q k : ℝ) ^ (1 + u) ≤ (q k : ℝ) * (q (k + 1) : ℝ) := by
          rw [Real.rpow_add hqk_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left hq_u.le hqk_pos.le
        calc ((q k : ℝ) * (q (k + 1) : ℝ)) ^ (-(1 : ℝ) / 2 * (s : ℝ))
            ≤ ((q k : ℝ) ^ (1 + u)) ^ (-(1 : ℝ) / 2 * (s : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by nlinarith)
          _ = (q k : ℝ) ^ (-((s : ℝ) * (1 + u) / 2)) := by
              rw [← Real.rpow_mul hqk_pos.le]; congr 1; ring
      have h70_exp : (70 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 70) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 70), mul_comm]
      have hq_exp : (q k : ℝ) ^ ((1 : ℝ) / 2) * (q k : ℝ) ^ (-((s : ℝ) * (1 + u) / 2)) =
          Real.exp (-η * x k) := by
        rw [← Real.rpow_add hqk_pos, Real.rpow_def_of_pos hqk_pos]
        congr 1; dsimp [η, x]; ring
      calc (∑' _i : ↥idxFinset, ENNReal.ofReal (2 * rRad k) ^ (s : ℝ))
          = (idxFinset.card : ℝ≥0∞) * (ENNReal.ofReal (2 * rRad k) ^ (s : ℝ)) := by simp
        _ ≤ ENNReal.ofReal (C_sum * Real.exp ((k : ℝ) * Real.log 70 - η * x k)) := by
            rw [← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_pos (by dsimp [rRad]; positivity),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (idxFinset.card : ℝ) * (2 * rRad k) ^ (s : ℝ)
                ≤ (3 * (2 * (q j₀ : ℝ) + 1) * (70 : ℝ) ^ k * (q k : ℝ) ^ ((1 : ℝ) / 2)) *
                    ((8 : ℝ) ^ (s : ℝ) * (q k : ℝ) ^ (-((s : ℝ) * (1 + u) / 2))) :=
                  mul_le_mul hcard_idx h2rad_pow (by positivity) (by positivity)
              _ = C_sum * ((70 : ℝ) ^ k *
                    ((q k : ℝ) ^ ((1 : ℝ) / 2) * (q k : ℝ) ^ (-((s : ℝ) * (1 + u) / 2)))) := by
                  dsimp [C_sum]; ring
              _ = C_sum * Real.exp ((k : ℝ) * Real.log 70 - η * x k) := by
                  rw [h70_exp, hq_exp, ← Real.exp_add]; congr 2; ring
        _ ≤ ε := hsum_ε
        _ = 0 + ε := (zero_add ε).symm
  have hnull_E : μH[(s : ℝ)] (twoSidedUniformInhomApproxSet α 1) = 0 :=
    measure_mono_null hcovE (measure_iUnion_null hnull_M)
  rw [hnull_E] at hs_top; exact ENNReal.zero_ne_top hs_top

end Papers.arxiv_2504_02583
