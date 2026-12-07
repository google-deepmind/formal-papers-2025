module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11394.Defs
public import Papers.arxiv_2511_11394.BandGeometry
public import Papers.arxiv_2511_11394.MassiveDiracLLG
import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2511_11394.MassiveDiracHomotopy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Chern Number and Non-Vacuity of the Massive Dirac Lower Band

Computes the exact Chern number $\mathcal{C} = 1$ of the lower band of the two-band massive
Dirac model at $M \in (-2, 0)$ (in particular $M = -1/2$) and constructs concrete non-vacuity
witnesses for Bruno Mera and Tomoki Ozawa, *Relaxation toward an Ideal Chern Band through
Coupling to a Markovian Bath* (`arXiv:2511.11394v2`, Paragraph 7, `arxiv_v2.tex:219-242`), using
only standard Lean axioms:

1. **Exact jump across $M = -2$**: elementary Cartesian arctan double integral
   $\int_{-L}^L \int_{-L}^L (u^2 + v^2 + 1)^{-3/2}\,dv\,du = 4 \arctan(L^2 / \sqrt{2 L^2 + 1})$
   and sharp local-versus-outer estimates giving $\mathcal{C}(-1/2) = 1$ and $\mathcal{C}(M) = 1$
   for all $M \in (-2, 0)$.
2. **Non-vacuity witnesses at $M = -1/2$**: $C^2$ smoothness, $2\pi$-periodicity, the
   topological bound $\pi \le E_{\mathrm{D}}(P_{\mathrm{init}})$, non-ideality
   $\neg \mathrm{IsBZIdealChernBand}\, 1\, P_{\mathrm{init}}$, and strict inequality
   $\pi < E_{\mathrm{D}}(P_{\mathrm{init}})$.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory Filter

/-! ### 1. Nonvanishing Gap and Exact Massive Dirac Berry Curvature -/

private lemma dotProduct_self_fin3 (v : Fin 3 → ℝ) :
    v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma dotProduct_self_nonneg_fin3 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_fin3]; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1),
    mul_self_nonneg (v 2)]

/-! ### 3. Exact Jump Across $M = -2$ and Chern Number $\mathcal{C} = 1$ on $(-2, 0)$ -/

private lemma nonneg_of_hasDerivAt_nonneg' {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hpos : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        rw [(hd t ht0).deriv]; exact hpos t ht0)
  simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) hx hx

private lemma sin_cos_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h1 : ∀ s, 0 ≤ s → 0 ≤ s - Real.sin s := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg' (by simp)
      (fun x _ ↦ (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
      (fun x _ ↦ sub_nonneg.mpr (Real.cos_le_one x)) hs
  have h2 : ∀ s, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2) := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg' (by simp)
      (fun x _ ↦ ((Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
          (by push_cast; ring))
      h1 hs
  have h3 : ∀ s, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg' (by simp)
      (fun x _ ↦ ((Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
          (by push_cast; ring))
      h2 hs
  have h4 := nonneg_of_hasDerivAt_nonneg' (by simp)
    (fun x _ ↦ ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv
        (by push_cast; ring))
    h3 ht
  have h3t := h3 t ht; dsimp at h4; exact ⟨by linarith, by linarith⟩

private lemma inner_deriv_alg (u v w : ℝ) (hw : w ^ 2 = u ^ 2 + v ^ 2 + 1)
    (hw0 : w ≠ 0) (hc0 : u ^ 2 + 1 ≠ 0) (hq0 : u ^ 2 + v ^ 2 + 1 ≠ 0) :
    (1 * ((u ^ 2 + 1) * w) - v * ((u ^ 2 + 1) * (2 * v / (2 * w)))) /
      ((u ^ 2 + 1) * w) ^ 2 = ((u ^ 2 + v ^ 2 + 1) * w)⁻¹ := by
  field_simp; rw [hw]; ring

private lemma outer_deriv_alg (L u w : ℝ) (hw : w ^ 2 = u ^ 2 + L ^ 2 + 1)
    (hw0 : w ≠ 0) (hu1 : u ^ 2 + 1 ≠ 0) (_hq0 : u ^ 2 + L ^ 2 + 1 ≠ 0) :
    2 * ((1 + (L * u / w) ^ 2)⁻¹ * ((L * w - L * u * (2 * u / (2 * w))) / w ^ 2)) =
      2 * L / ((u ^ 2 + 1) * w) := by
  have hden : w ^ 2 + L ^ 2 * u ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (L * u), sq_nonneg u, sq_nonneg L]
  have hden2 : 1 + (L * u / w) ^ 2 ≠ 0 := by
    rw [div_pow, mul_pow,
      one_add_div (pow_ne_zero 2 hw0)]; exact div_ne_zero hden (pow_ne_zero 2 hw0)
  field_simp; rw [hw]; ring

/-- Inner 1D FTC evaluation:
$\int_{-L}^L (u^2 + v^2 + 1)^{-3/2}\,dv = \frac{2L}{(u^2 + 1)\sqrt{u^2 + L^2 + 1}}$. -/
private lemma integral_inv_sq_add_sq_add_one_pow_three_halves (u L : ℝ) :
    (∫ v in (-L)..L,
      ((u ^ 2 + v ^ 2 + 1) * Real.sqrt (u ^ 2 + v ^ 2 + 1))⁻¹) =
    2 * L / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + L ^ 2 + 1)) := by
  let g : ℝ → ℝ := fun v ↦ v / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + v ^ 2 + 1))
  have hderiv : ∀ v : ℝ,
      HasDerivAt g (((u ^ 2 + v ^ 2 + 1) * Real.sqrt (u ^ 2 + v ^ 2 + 1))⁻¹) v := fun v ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ u ^ 2 + t ^ 2 + 1) (2 * v) v :=
      (((hasDerivAt_const v (u ^ 2)).add (hasDerivAt_pow 2 v)).add
        (hasDerivAt_const v 1)).congr_deriv (by push_cast; ring)
    have hden := (hq.sqrt (by positivity)).const_mul (u ^ 2 + 1)
    refine (((hasDerivAt_id v).div hden (by positivity)).congr_deriv ?_)
    simp only [id_eq]
    exact inner_deriv_alg u v _ (Real.sq_sqrt (by positivity))
      (by positivity) (by positivity) (by positivity)
  have hcont : Continuous
      (fun v : ℝ ↦ ((u ^ 2 + v ^ 2 + 1) * Real.sqrt (u ^ 2 + v ^ 2 + 1))⁻¹) :=
    Continuous.inv₀
      ((((continuous_const.add (continuous_pow 2)).add continuous_const).mul
        (((continuous_const.add (continuous_pow 2)).add continuous_const).sqrt)))
      fun _ ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
    (hcont.intervalIntegrable (-L) L)]
  dsimp only [g]; rw [show (-L) ^ 2 = L ^ 2 by ring]; ring

/-- Outer 1D FTC evaluation:
$\int_{-L}^L \frac{2L}{(u^2 + 1)\sqrt{u^2 + L^2 + 1}}\,du =
4 \arctan\!\left(\frac{L^2}{\sqrt{2L^2 + 1}}\right)$. -/
private lemma integral_two_mul_div_sq_add_one_sqrt (L : ℝ) :
    (∫ u in (-L)..L,
      2 * L / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + L ^ 2 + 1))) =
    4 * Real.arctan (L ^ 2 / Real.sqrt (2 * L ^ 2 + 1)) := by
  let h : ℝ → ℝ := fun u ↦ 2 * Real.arctan (L * u / Real.sqrt (u ^ 2 + L ^ 2 + 1))
  have hderiv : ∀ u : ℝ,
      HasDerivAt h (2 * L / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + L ^ 2 + 1))) u := fun u ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + L ^ 2 + 1) (2 * u) u :=
      (((hasDerivAt_pow 2 u).add (hasDerivAt_const u (L ^ 2))).add
        (hasDerivAt_const u 1)).congr_deriv (by push_cast; ring)
    let w := Real.sqrt (u ^ 2 + L ^ 2 + 1)
    have hr : HasDerivAt (fun x : ℝ ↦ L * x / Real.sqrt (x ^ 2 + L ^ 2 + 1))
        ((L * w - L * u * (2 * u / (2 * w))) / w ^ 2) u :=
      (((hasDerivAt_id u).const_mul L).div (hq.sqrt (by positivity))
        (by positivity)).congr_deriv (by simp only [id_eq]; ring)
    refine (((Real.hasDerivAt_arctan _).comp u hr).const_mul 2).congr_deriv ?_
    dsimp only [w]
    rw [one_div]
    exact outer_deriv_alg L u _ (Real.sq_sqrt (by positivity))
      (by positivity) (by positivity) (by positivity)
  have hcont : Continuous
      (fun u : ℝ ↦ 2 * L / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + L ^ 2 + 1))) :=
    continuous_const.div
      (((continuous_pow 2).add continuous_const).mul
        (((continuous_pow 2).add continuous_const).add continuous_const).sqrt)
      fun _ ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont.intervalIntegrable (-L) L)]
  dsimp only [h]
  have h2 : L ^ 2 + L ^ 2 + 1 = 2 * L ^ 2 + 1 := by ring
  rw [show (-L) ^ 2 = L ^ 2 by ring,
    show L * -L / Real.sqrt (L ^ 2 + L ^ 2 + 1) = -(L ^ 2 / Real.sqrt (2 * L ^ 2 + 1)) by
      rw [h2]; ring,
    show L * L / Real.sqrt (L ^ 2 + L ^ 2 + 1) = L ^ 2 / Real.sqrt (2 * L ^ 2 + 1) by
      rw [h2]; ring,
    Real.arctan_neg]
  ring

private lemma tendsto_four_mul_arctan_sq_div_sqrt :
    Tendsto (fun L : ℝ ↦ 4 * Real.arctan (L ^ 2 / Real.sqrt (2 * L ^ 2 + 1)))
      atTop (nhds (2 * Real.pi)) := by
  have hlim : Tendsto (fun L : ℝ ↦ L ^ 2 / Real.sqrt (2 * L ^ 2 + 1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    dsimp only [id_eq]
    have hsqrt_le : Real.sqrt (2 * L ^ 2 + 1) ≤ 2 * L :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith
  rw [show 2 * Real.pi = 4 * (Real.pi / 2) by ring]
  exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlim).const_mul 4

private lemma bzIntegral_eq_shifted_pi (f : (Fin 2 → ℝ) → ℝ) :
    bzIntegral f =
      ∫ x in (-Real.pi)..Real.pi,
        ∫ y in (-Real.pi)..Real.pi, f ![x + Real.pi, y + Real.pi] := by
  rw [bzIntegral_def]
  have houter :
      (∫ x in (-Real.pi)..Real.pi,
          ∫ y in (-Real.pi)..Real.pi, f ![x + Real.pi, y + Real.pi]) =
        ∫ k₀ in (0 : ℝ)..(2 * Real.pi), ∫ y in (-Real.pi)..Real.pi, f ![k₀, y + Real.pi] := by
    have h := intervalIntegral.integral_comp_add_right
      (fun x ↦ ∫ y in (-Real.pi)..Real.pi, f ![x, y + Real.pi]) Real.pi
      (a := -Real.pi) (b := Real.pi)
    simpa [neg_add_cancel, ← two_mul] using h
  rw [houter]
  refine intervalIntegral.integral_congr fun k₀ _ ↦ ?_
  have h := (intervalIntegral.integral_comp_add_right (fun y ↦ f ![k₀, y]) Real.pi
    (a := -Real.pi) (b := Real.pi)).symm
  simpa [neg_add_cancel, ← two_mul] using h

private noncomputable def shiftedMassiveDiracCurv (M x y : ℝ) : ℝ :=
  (M * Real.cos x * Real.cos y + Real.cos x + Real.cos y) /
    (Real.sqrt (Real.sin x ^ 2 + Real.sin y ^ 2 + (M + Real.cos x + Real.cos y) ^ 2)) ^ 3

private lemma continuous_shiftedMassiveDiracCurv {M : ℝ} (hM : M ≠ -2 ∧ M ≠ 0 ∧ M ≠ 2) :
    Continuous (fun p : ℝ × ℝ ↦ shiftedMassiveDiracCurv M p.1 p.2) := by
  refine (((continuous_const.mul (Real.continuous_cos.comp continuous_fst)).mul
    (Real.continuous_cos.comp continuous_snd)).add
    (Real.continuous_cos.comp continuous_fst)).add
    (Real.continuous_cos.comp continuous_snd) |>.div
    (((((Real.continuous_sin.comp continuous_fst).pow 2).add
      ((Real.continuous_sin.comp continuous_snd).pow 2)).add
      (((continuous_const.add (Real.continuous_cos.comp continuous_fst)).add
        (Real.continuous_cos.comp continuous_snd)).pow 2)).sqrt.pow 3) fun p ↦ ?_
  have hpos := dotProduct_massiveDiracVec_self_pos hM ![p.1 + Real.pi, p.2 + Real.pi]
  have heq : massiveDiracVec M ![p.1 + Real.pi, p.2 + Real.pi] ⬝ᵥ
      massiveDiracVec M ![p.1 + Real.pi, p.2 + Real.pi] =
      Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + (M + Real.cos p.1 + Real.cos p.2) ^ 2 := by
    simp [massiveDiracVec_def, dotProduct, Fin.sum_univ_three, Real.sin_add_pi, Real.cos_add_pi]
    ring
  exact pow_ne_zero 3 (Real.sqrt_pos.mpr (heq ▸ hpos)).ne'

private lemma bzChernNumber_massiveDirac_eq_shifted {M : ℝ} (hM : M ≠ -2 ∧ M ≠ 0 ∧ M ≠ 2) :
    bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec M k)) =
      (4 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        ∫ y in (-Real.pi)..Real.pi, shiftedMassiveDiracCurv M x y := by
  rw [bzChernNumber_def, bzIntegral_eq_shifted_pi]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [bzBerryCurvature_massiveDirac (dotProduct_massiveDiracVec_self_pos hM _)]
  have hdot : massiveDiracVec M ![x + Real.pi, y + Real.pi] ⬝ᵥ
      massiveDiracVec M ![x + Real.pi, y + Real.pi] =
      Real.sin x ^ 2 + Real.sin y ^ 2 + (M + Real.cos x + Real.cos y) ^ 2 := by
    simp [massiveDiracVec_def, dotProduct, Fin.sum_univ_three, Real.sin_add_pi, Real.cos_add_pi]
    ring
  simp [shiftedMassiveDiracCurv, hdot, Real.cos_add_pi]

private lemma inv_cube_sub_inv_cube_abs_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |1 / a ^ 3 - 1 / b ^ 3| ≤ 3 * |a ^ 2 - b ^ 2| / c ^ 5 := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  have hab0 : 0 < a + b := by linarith
  have hid : 1 / a ^ 3 - 1 / b ^ 3 = (b ^ 2 - a ^ 2) *
      (1 / ((a + b) * a * b ^ 3) + 1 / ((a + b) * a ^ 2 * b ^ 2) +
        1 / ((a + b) * a ^ 3 * b)) := by
    have hne : a + b ≠ 0 := hab0.ne'; field_simp; ring
  have hpos_sum : 0 ≤ 1 / ((a + b) * a * b ^ 3) + 1 / ((a + b) * a ^ 2 * b ^ 2) +
      1 / ((a + b) * a ^ 3 * b) :=
    add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity)
  rw [hid, abs_mul, abs_sub_comm, abs_of_nonneg hpos_sum]
  have hab : c ≤ a + b := by linarith
  have hmon : ∀ (x y : ℝ), 0 < x * y → c ^ 5 ≤ x * y → 1 / (x * y) ≤ 1 / c ^ 5 :=
    fun x y hxy h ↦ by
      rw [div_le_div_iff₀ hxy (by positivity), one_mul, one_mul]; exact h
  have h1 : 1 / ((a + b) * a * b ^ 3) ≤ 1 / c ^ 5 := hmon _ _ (by positivity) (by
    calc c ^ 5 = (c * c) * c ^ 3 := by ring
      _ ≤ ((a + b) * a) * b ^ 3 := mul_le_mul (mul_le_mul hab ha hc.le (by positivity))
          (pow_le_pow_left₀ hc.le hb 3) (by positivity) (by positivity))
  have h2 : 1 / ((a + b) * a ^ 2 * b ^ 2) ≤ 1 / c ^ 5 := hmon _ _ (by positivity) (by
    calc c ^ 5 = (c * c ^ 2) * c ^ 2 := by ring
      _ ≤ ((a + b) * a ^ 2) * b ^ 2 := mul_le_mul
          (mul_le_mul hab (pow_le_pow_left₀ hc.le ha 2) (by positivity) (by positivity))
          (pow_le_pow_left₀ hc.le hb 2) (by positivity) (by positivity))
  have h3 : 1 / ((a + b) * a ^ 3 * b) ≤ 1 / c ^ 5 := hmon _ _ (by positivity) (by
    calc c ^ 5 = (c * c ^ 3) * c := by ring
      _ ≤ ((a + b) * a ^ 3) * b := mul_le_mul
          (mul_le_mul hab (pow_le_pow_left₀ hc.le ha 3) (by positivity) (by positivity))
          hb hc.le (by positivity))
  have hsum : 1 / ((a + b) * a * b ^ 3) + 1 / ((a + b) * a ^ 2 * b ^ 2) +
      1 / ((a + b) * a ^ 3 * b) ≤ 3 / c ^ 5 := by
    linarith [show (1 / c ^ 5 + 1 / c ^ 5 + 1 / c ^ 5 : ℝ) = 3 / c ^ 5 by ring]
  calc |a ^ 2 - b ^ 2| * _ ≤ |a ^ 2 - b ^ 2| * (3 / c ^ 5) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 3 * |a ^ 2 - b ^ 2| / c ^ 5 := by ring

private lemma sq_div_nine_le_sin_sq_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) :
    t ^ 2 / 9 ≤ Real.sin t ^ 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 2 → u ^ 2 / 9 ≤ Real.sin u ^ 2 := fun u hu0 hu2 ↦ by
    have h1 : u / 3 ≤ Real.sin u := by
      have hsub := (sin_cos_taylor_bounds hu0).1; nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg u]
  rcases le_total 0 t with ht0 | ht0
  · exact hnn t ht0 (by rwa [abs_of_nonneg ht0] at ht)
  · simpa [Real.sin_neg] using hnn (-t) (by linarith) (by rwa [abs_of_nonpos ht0] at ht)

private lemma cos_le_neg_third_of_two_lt_abs_le_pi {t : ℝ} (ht2 : 2 < |t|) (htpi : |t| ≤ Real.pi) :
    Real.cos t ≤ -1 / 3 := by
  have hcos2 : Real.cos 2 ≤ -1 / 3 := by
    have h := (sin_cos_taylor_bounds (by norm_num : (0 : ℝ) ≤ 2)).2; linarith
  have habs := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) htpi ht2.le
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at habs; linarith
  · rw [abs_of_nonpos ht0, Real.cos_neg] at habs; linarith

private lemma shiftedDen_ge_of_outer {M x y r : ℝ} (hM : M ≤ -1)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hout : r ≤ |x| ∨ r ≤ |y|) :
    r ^ 2 / 9 ≤ Real.sin x ^ 2 + Real.sin y ^ 2 + (M + Real.cos x + Real.cos y) ^ 2 := by
  have hxpi : |x| ≤ Real.pi := abs_le.mpr hx
  have hypi : |y| ≤ Real.pi := abs_le.mpr hy
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  by_cases hx2 : |x| ≤ 2
  · by_cases hy2 : |y| ≤ 2
    · rcases hout with hrx | hry
      · have h1 := sq_div_nine_le_sin_sq_of_abs_le_two hx2
        have h2 : r ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        nlinarith [sq_nonneg (Real.sin y), sq_nonneg (M + Real.cos x + Real.cos y)]
      · have h1 := sq_div_nine_le_sin_sq_of_abs_le_two hy2
        have h2 : r ^ 2 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
        nlinarith [sq_nonneg (Real.sin x), sq_nonneg (M + Real.cos x + Real.cos y)]
    · push Not at hy2
      have hcy := cos_le_neg_third_of_two_lt_abs_le_pi hy2 hypi
      have hcx := Real.cos_le_one x
      nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.sin y)]
  · push Not at hx2
    have hcx := cos_le_neg_third_of_two_lt_abs_le_pi hx2 hxpi
    have hcy := Real.cos_le_one y
    nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.sin y)]

private lemma outer_curv_alg_bound {δ r Sp Sm Dp Dm Np Nm : ℝ}
    (hδ : 0 < δ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hSp : r / 3 ≤ Sp) (hSm : r / 3 ≤ Sm) (hSp2 : Sp ^ 2 = Dp) (hSm2 : Sm ^ 2 = Dm)
    (hNp : |Np - Nm| ≤ 2 * δ) (hNm : |Nm| ≤ 5) (hD : |Dp - Dm| ≤ 16 * δ) :
    |Np / Sp ^ 3 - Nm / Sm ^ 3| ≤ 60000 * δ / r ^ 5 := by
  have hSp0 : 0 < Sp := by linarith
  have hInv : |1 / Sp ^ 3 - 1 / Sm ^ 3| ≤ 11664 * δ / r ^ 5 := by
    have h := inv_cube_sub_inv_cube_abs_le (by positivity : 0 < r / 3) hSp hSm
    rw [hSp2, hSm2] at h
    calc _ ≤ 3 * |Dp - Dm| / (r / 3) ^ 5 := h
      _ ≤ 3 * (16 * δ) / (r / 3) ^ 5 := by gcongr
      _ = 11664 * δ / r ^ 5 := by ring
  have hT1 : |(Np - Nm) / Sp ^ 3| ≤ 54 * δ / r ^ 5 := by
    rw [abs_div, abs_of_pos (pow_pos hSp0 3)]
    have hSp3 : r ^ 3 / 27 ≤ Sp ^ 3 := by
      calc r ^ 3 / 27 = (r / 3) ^ 3 := by ring
        _ ≤ Sp ^ 3 := pow_le_pow_left₀ (by positivity) hSp 3
    have hr53 : r ^ 5 ≤ r ^ 3 := by
      calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
        _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = r ^ 3 := mul_one _
    calc _ ≤ (2 * δ) / (r ^ 3 / 27) := div_le_div₀ (by positivity) hNp (by positivity) hSp3
      _ = 54 * δ / r ^ 3 := by ring
      _ ≤ 54 * δ / r ^ 5 := div_le_div_of_nonneg_left (by positivity) (by positivity) hr53
  have hT2 : |Nm * (1 / Sp ^ 3 - 1 / Sm ^ 3)| ≤ 58320 * δ / r ^ 5 := by
    rw [abs_mul]
    calc _ ≤ 5 * (11664 * δ / r ^ 5) := mul_le_mul hNm hInv (abs_nonneg _) (by norm_num)
      _ = 58320 * δ / r ^ 5 := by ring
  rw [show Np / Sp ^ 3 - Nm / Sm ^ 3 = (Np - Nm) / Sp ^ 3 + Nm * (1 / Sp ^ 3 - 1 / Sm ^ 3) by ring]
  have hnn : 0 ≤ δ / r ^ 5 := by positivity
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 54 * δ / r ^ 5 + 58320 * δ / r ^ 5 := add_le_add hT1 hT2
    _ = (54 + 58320) * (δ / r ^ 5) := by ring
    _ ≤ 60000 * (δ / r ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 60000 * δ / r ^ 5 := by ring

private lemma abs_shiftedCurv_sub_le_outer {δ r x y : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hr : r ≤ 1 / 2) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi)
    (hout : r ≤ |x| ∨ r ≤ |y|) :
    |shiftedMassiveDiracCurv (-2 + δ) x y - shiftedMassiveDiracCurv (-2 - δ) x y| ≤
      60000 * δ / r ^ 5 := by
  have hr0 : 0 < r := lt_of_lt_of_le hδ hδr
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSp : r / 3 ≤ Real.sqrt (Real.sin x ^ 2 + Real.sin y ^ 2 +
      (-2 + δ + Real.cos x + Real.cos y) ^ 2) := by
    have h := Real.sqrt_le_sqrt
      (shiftedDen_ge_of_outer (M := -2 + δ) (by linarith) hx hy hr0 (by linarith) hout)
    rwa [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0.le, h9] at h
  have hSm : r / 3 ≤ Real.sqrt (Real.sin x ^ 2 + Real.sin y ^ 2 +
      (-2 - δ + Real.cos x + Real.cos y) ^ 2) := by
    have h := Real.sqrt_le_sqrt
      (shiftedDen_ge_of_outer (M := -2 - δ) (by linarith) hx hy hr0 (by linarith) hout)
    rwa [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0.le, h9] at h
  have hcx : |Real.cos x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hcy : |Real.cos y| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩
  have hcxy : |Real.cos x| * |Real.cos y| ≤ 1 :=
    (mul_le_mul hcx hcy (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hNp : |((-2 + δ) * Real.cos x * Real.cos y + Real.cos x + Real.cos y) -
      ((-2 - δ) * Real.cos x * Real.cos y + Real.cos x + Real.cos y)| ≤ 2 * δ := by
    rw [show ((-2 + δ) * Real.cos x * Real.cos y + Real.cos x + Real.cos y) -
        ((-2 - δ) * Real.cos x * Real.cos y + Real.cos x + Real.cos y) =
        2 * δ * (Real.cos x * Real.cos y) by ring,
      abs_mul, abs_mul, abs_mul (Real.cos x) (Real.cos y),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ]
    nlinarith
  have hNm : |(-2 - δ) * Real.cos x * Real.cos y + Real.cos x + Real.cos y| ≤ 5 := by
    have hprod : |(-2 - δ) * Real.cos x * Real.cos y| ≤ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonpos (by linarith)]
      have h0 : 0 ≤ -(-2 - δ) := by linarith
      have h3 : -(-2 - δ) ≤ 3 := by linarith
      nlinarith [abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]
    linarith [abs_add_le ((-2 - δ) * Real.cos x * Real.cos y + Real.cos x) (Real.cos y),
      abs_add_le ((-2 - δ) * Real.cos x * Real.cos y) (Real.cos x)]
  have hD : |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2) -
      (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2)| ≤ 16 * δ := by
    rw [show (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2) -
        (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2) =
        4 * δ * (Real.cos x + Real.cos y - 2) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hδ]
    have hc1 : |Real.cos x + Real.cos y - 2| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x,
        Real.neg_one_le_cos y, Real.cos_le_one y]
    nlinarith
  exact outer_curv_alg_bound hδ hr0 (by linarith) hSp hSm
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity)) hNp hNm hD

private lemma sin_sq_bounds_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t ^ 2 / 2 ≤ Real.sin t ^ 2 ∧ Real.sin t ^ 2 ≤ t ^ 2 ∧
      t ^ 2 - Real.sin t ^ 2 ≤ t ^ 4 / 3 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
      u ^ 2 / 2 ≤ Real.sin u ^ 2 ∧ Real.sin u ^ 2 ≤ u ^ 2 ∧
        u ^ 2 - Real.sin u ^ 2 ≤ u ^ 4 / 3 := fun u hu0 hu1 ↦ by
    have h1 := (sin_cos_taylor_bounds hu0).1
    have h2 := Real.sin_le hu0
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_gt_three])
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hlb : u / 2 ≤ Real.sin u := by nlinarith
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [show u ^ 2 - Real.sin u ^ 2 = (u - Real.sin u) * (u + Real.sin u) by ring]
    calc (u - Real.sin u) * (u + Real.sin u) ≤ (u ^ 3 / 6) * (2 * u) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = u ^ 4 / 3 := by ring
  rcases le_total 0 t with ht0 | ht0
  · exact hnn t ht0 (by rwa [abs_of_nonneg ht0] at ht)
  · obtain ⟨a, b, c⟩ := hnn (-t) (by linarith) (by rwa [abs_of_nonpos ht0] at ht)
    rw [show Real.sin (-t) ^ 2 = Real.sin t ^ 2 by rw [Real.sin_neg]; ring] at a b c
    rw [show (-t) ^ 2 = t ^ 2 by ring] at a b c
    rw [show (-t) ^ 4 = t ^ 4 by ring] at c
    exact ⟨a, b, c⟩

private lemma shiftedDen_inner_bounds {δ x y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    (x ^ 2 + y ^ 2 + δ ^ 2) / 4 ≤
      Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2 ∧
    (x ^ 2 + y ^ 2 + δ ^ 2) / 4 ≤
      Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2 ∧
    |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2) -
      (x ^ 2 + y ^ 2 + δ ^ 2)| ≤ (x ^ 2 + y ^ 2 + δ ^ 2) ^ 2 + δ * (x ^ 2 + y ^ 2 + δ ^ 2) ∧
    |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2) -
      (x ^ 2 + y ^ 2 + δ ^ 2)| ≤ (x ^ 2 + y ^ 2 + δ ^ 2) ^ 2 + δ * (x ^ 2 + y ^ 2 + δ ^ 2) := by
  obtain ⟨hxlb, hxub, hxdiff⟩ := sin_sq_bounds_of_abs_le_half hx
  obtain ⟨hylb, hyub, hydiff⟩ := sin_sq_bounds_of_abs_le_half hy
  let h := (1 - Real.cos x) + (1 - Real.cos y)
  have hh0 : 0 ≤ h := by dsimp [h]; linarith [Real.cos_le_one x, Real.cos_le_one y]
  have hh_ub : h ≤ (x ^ 2 + y ^ 2) / 2 := by
    dsimp [h]; linarith [Real.one_sub_sq_div_two_le_cos (x := x),
      Real.one_sub_sq_div_two_le_cos (x := y)]
  have hlb_gen : ∀ s : ℝ, s ^ 2 = 1 → (x ^ 2 + y ^ 2 + δ ^ 2) / 4 ≤
      Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + s * δ + Real.cos x + Real.cos y) ^ 2 :=
    fun s hs ↦ by
      rw [show (-2 + s * δ + Real.cos x + Real.cos y) ^ 2 = (s * δ - h) ^ 2 by dsimp [h]; ring]
      rcases le_or_gt h (δ / 2) with hhδ | hhδ
      · have hsq : δ ^ 2 / 4 ≤ (s * δ - h) ^ 2 := by
          rcases sq_eq_one_iff.mp hs with rfl | rfl <;> nlinarith
        linarith
      · have hxyδ : δ ≤ x ^ 2 + y ^ 2 := by linarith
        have hxyδ2 : δ ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
        nlinarith [sq_nonneg (s * δ - h)]
  have herr_gen : ∀ s : ℝ, s ^ 2 = 1 →
      |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + s * δ + Real.cos x + Real.cos y) ^ 2) -
        (x ^ 2 + y ^ 2 + δ ^ 2)| ≤
        (x ^ 2 + y ^ 2 + δ ^ 2) ^ 2 + δ * (x ^ 2 + y ^ 2 + δ ^ 2) := fun s hs ↦ by
    rw [show (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + s * δ + Real.cos x + Real.cos y) ^ 2) -
        (x ^ 2 + y ^ 2 + δ ^ 2) =
        -(x ^ 2 - Real.sin x ^ 2) - (y ^ 2 - Real.sin y ^ 2) - 2 * s * δ * h + h ^ 2 by
      dsimp [h]; linear_combination δ ^ 2 * hs]
    have hsh_abs : |2 * s * δ * h| ≤ 2 * δ * h := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · rw [show 2 * 1 * δ * h = 2 * δ * h by ring, abs_of_nonneg (by positivity)]
      · rw [show 2 * -1 * δ * h = -(2 * δ * h) by ring, abs_neg, abs_of_nonneg (by positivity)]
    have hsh_rho : 2 * δ * h ≤ δ * (x ^ 2 + y ^ 2 + δ ^ 2) := by nlinarith [sq_nonneg δ]
    have h1 : 0 ≤ x ^ 2 - Real.sin x ^ 2 := by linarith
    have h2 : 0 ≤ y ^ 2 - Real.sin y ^ 2 := by linarith
    have hx4y4 : x ^ 4 / 3 + y ^ 4 / 3 + h ^ 2 ≤ (x ^ 2 + y ^ 2 + δ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg δ]
    rw [abs_le] at hsh_abs ⊢
    constructor <;> linarith [sq_nonneg h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [one_mul] using hlb_gen 1 (by norm_num)
  · simpa [sub_eq_add_neg] using hlb_gen (-1) (by norm_num)
  · simpa [one_mul] using herr_gen 1 (by norm_num)
  · simpa [sub_eq_add_neg] using herr_gen (-1) (by norm_num)

private lemma cos_inner_bounds {x y ρ2 : ℝ} (hρ1 : ρ2 ≤ 1)
    (hh : (1 - Real.cos x) + (1 - Real.cos y) ≤ ρ2 / 2) :
    |Real.cos x + Real.cos y - 2 * Real.cos x * Real.cos y| ≤ ρ2 ∧
    |Real.cos x * Real.cos y - 1| ≤ ρ2 / 2 := by
  have hx0 : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  have hy0 : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one y)
  refine ⟨?_, ?_⟩
  · rw [show Real.cos x + Real.cos y - 2 * Real.cos x * Real.cos y =
        ((1 - Real.cos x) + (1 - Real.cos y)) - 2 * (1 - Real.cos x) * (1 - Real.cos y) by ring,
      abs_le]
    constructor <;> nlinarith
  · rw [show Real.cos x * Real.cos y - 1 =
        -(1 - Real.cos x) * Real.cos y - (1 - Real.cos y) by ring, abs_le]
    constructor <;> nlinarith [Real.neg_one_le_cos y, Real.cos_le_one y]

private lemma inner_inv_cube_bound {δ ρ D : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hS : ρ / 2 ≤ Real.sqrt D) (hS2 : Real.sqrt D ^ 2 = D)
    (hD : |D - ρ ^ 2| ≤ ρ ^ 4 + δ * ρ ^ 2) :
    δ * |1 / Real.sqrt D ^ 3 - 1 / ρ ^ 3| ≤ 96 + 96 * (δ ^ 2 / ρ ^ 3) := by
  have h1 := inv_cube_sub_inv_cube_abs_le (by positivity : 0 < ρ / 2) hS (by linarith : ρ / 2 ≤ ρ)
  rw [hS2] at h1
  have h2 : δ * |1 / Real.sqrt D ^ 3 - 1 / ρ ^ 3| ≤ 96 * (δ / ρ) + 96 * (δ ^ 2 / ρ ^ 3) := by
    calc δ * |1 / Real.sqrt D ^ 3 - 1 / ρ ^ 3|
        ≤ δ * (3 * |D - ρ ^ 2| / (ρ / 2) ^ 5) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ ≤ δ * (3 * (ρ ^ 4 + δ * ρ ^ 2) / (ρ / 2) ^ 5) := by gcongr
      _ = 96 * (δ / ρ) + 96 * (δ ^ 2 / ρ ^ 3) := by
        have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring
  have hq : δ / ρ ≤ 1 := (div_le_one hρ).mpr hδρ
  linarith

private lemma inner_curv_alg_bound {δ ρ Sp Sm Dp Dm A C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hSp : ρ / 2 ≤ Sp) (hSm : ρ / 2 ≤ Sm) (hSp2 : Sp ^ 2 = Dp) (hSm2 : Sm ^ 2 = Dm)
    (hInv1 : δ * |1 / Sp ^ 3 - 1 / ρ ^ 3| ≤ 96 + 96 * (δ ^ 2 / ρ ^ 3))
    (hInv2 : δ * |1 / Sm ^ 3 - 1 / ρ ^ 3| ≤ 96 + 96 * (δ ^ 2 / ρ ^ 3))
    (hDiff : |Dp - Dm| ≤ 2 * δ * ρ ^ 2) (hA : |A| ≤ ρ ^ 2) (hC : |C| ≤ ρ ^ 2 / 2) :
    |(δ * (1 + C) + A) / Sp ^ 3 - (-δ * (1 + C) + A) / Sm ^ 3 - 2 * δ / ρ ^ 3| ≤
      392 + 96 * (2 * δ ^ 2 / ρ ^ 3) := by
  have hSp0 : 0 < Sp := by linarith
  have hSm0 : 0 < Sm := by linarith
  have hSpSm : |1 / Sp ^ 3 - 1 / Sm ^ 3| ≤ 192 * δ / ρ ^ 3 := by
    have h1 := inv_cube_sub_inv_cube_abs_le (by positivity : 0 < ρ / 2) hSp hSm
    rw [hSp2, hSm2] at h1
    calc _ ≤ 3 * |Dp - Dm| / (ρ / 2) ^ 5 := h1
      _ ≤ 3 * (2 * δ * ρ ^ 2) / (ρ / 2) ^ 5 := by gcongr
      _ = 192 * δ / ρ ^ 3 := by have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring
  have hTermA : |A * (1 / Sp ^ 3 - 1 / Sm ^ 3)| ≤ 192 := by
    rw [abs_mul]
    calc _ ≤ ρ ^ 2 * (192 * δ / ρ ^ 3) := mul_le_mul hA hSpSm (abs_nonneg _) (by positivity)
      _ = 192 * (δ / ρ) := by have hρne : ρ ≠ 0 := hρ.ne'; field_simp
      _ ≤ 192 := by nlinarith [(div_le_one hρ).mpr hδρ]
  have hsum_le : 1 / Sp ^ 3 + 1 / Sm ^ 3 ≤ 16 / ρ ^ 3 := by
    have hp3 : (ρ / 2) ^ 3 ≤ Sp ^ 3 := pow_le_pow_left₀ (by positivity) hSp 3
    have hm3 : (ρ / 2) ^ 3 ≤ Sm ^ 3 := pow_le_pow_left₀ (by positivity) hSm 3
    have h1 : 1 / Sp ^ 3 ≤ 8 / ρ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (ρ / 2) ^ 3 = ρ ^ 3 / 8 by ring]
    have h2 : 1 / Sm ^ 3 ≤ 8 / ρ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (ρ / 2) ^ 3 = ρ ^ 3 / 8 by ring]
    linarith [show (8 / ρ ^ 3 + 8 / ρ ^ 3 : ℝ) = 16 / ρ ^ 3 by ring]
  have hTermC : |δ * C * (1 / Sp ^ 3 + 1 / Sm ^ 3)| ≤ 8 := by
    rw [abs_mul, abs_mul, abs_of_pos hδ,
      abs_of_nonneg (by positivity : 0 ≤ 1 / Sp ^ 3 + 1 / Sm ^ 3)]
    calc _ ≤ δ * (ρ ^ 2 / 2) * (16 / ρ ^ 3) := by gcongr
      _ = 8 * (δ / ρ) := by have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring
      _ ≤ 8 := by nlinarith [(div_le_one hρ).mpr hδρ]
  rw [show (δ * (1 + C) + A) / Sp ^ 3 - (-δ * (1 + C) + A) / Sm ^ 3 - 2 * δ / ρ ^ 3 =
      δ * (1 / Sp ^ 3 - 1 / ρ ^ 3) + δ * (1 / Sm ^ 3 - 1 / ρ ^ 3) +
        A * (1 / Sp ^ 3 - 1 / Sm ^ 3) + δ * C * (1 / Sp ^ 3 + 1 / Sm ^ 3) by ring]
  have ha1 := abs_add_le (δ * (1 / Sp ^ 3 - 1 / ρ ^ 3) + δ * (1 / Sm ^ 3 - 1 / ρ ^ 3) +
    A * (1 / Sp ^ 3 - 1 / Sm ^ 3)) (δ * C * (1 / Sp ^ 3 + 1 / Sm ^ 3))
  have ha2 := abs_add_le (δ * (1 / Sp ^ 3 - 1 / ρ ^ 3) + δ * (1 / Sm ^ 3 - 1 / ρ ^ 3))
    (A * (1 / Sp ^ 3 - 1 / Sm ^ 3))
  have ha3 := abs_add_le (δ * (1 / Sp ^ 3 - 1 / ρ ^ 3)) (δ * (1 / Sm ^ 3 - 1 / ρ ^ 3))
  simp only [abs_mul, abs_of_pos hδ] at ha3
  linarith [show 96 + 96 * (δ ^ 2 / ρ ^ 3) + (96 + 96 * (δ ^ 2 / ρ ^ 3)) + 192 + 8 =
    392 + 96 * (2 * δ ^ 2 / ρ ^ 3) by ring]

private lemma abs_shiftedCurv_sub_sub_main_le_inner {δ r x y : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hr : r ≤ 1 / 2) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |shiftedMassiveDiracCurv (-2 + δ) x y - shiftedMassiveDiracCurv (-2 - δ) x y -
      2 * δ / ((x ^ 2 + y ^ 2 + δ ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2))| ≤
      392 + 96 * (2 * δ ^ 2 /
        ((x ^ 2 + y ^ 2 + δ ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2))) := by
  obtain ⟨hDp_ge, hDm_ge, hDp_err, hDm_err⟩ :=
    shiftedDen_inner_bounds (x := x) (y := y) hδ (by linarith) (by linarith) (by linarith)
  let ρ := Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ4 : ρ ^ 4 = (x ^ 2 + y ^ 2 + δ ^ 2) ^ 2 := by rw [← hρ_sq]; ring
  have hρ_le1 : ρ ^ 2 ≤ 1 := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg y, sq_abs y]
    rw [hρ_sq]; nlinarith
  have hδ_le_ρ : δ ≤ ρ := by
    have h : δ ^ 2 ≤ x ^ 2 + y ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simpa [ρ, Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt h
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSp_ge : ρ / 2 ≤ Real.sqrt (Real.sin x ^ 2 + Real.sin y ^ 2 +
      (-2 + δ + Real.cos x + Real.cos y) ^ 2) := by
    have h := Real.sqrt_le_sqrt hDp_ge; rwa [Real.sqrt_div (by positivity), h4] at h
  have hSm_ge : ρ / 2 ≤ Real.sqrt (Real.sin x ^ 2 + Real.sin y ^ 2 +
      (-2 - δ + Real.cos x + Real.cos y) ^ 2) := by
    have h := Real.sqrt_le_sqrt hDm_ge; rwa [Real.sqrt_div (by positivity), h4] at h
  have hDp_err' : |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2) -
      ρ ^ 2| ≤ ρ ^ 4 + δ * ρ ^ 2 := by rw [hρ_sq, hρ4]; exact hDp_err
  have hDm_err' : |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2) -
      ρ ^ 2| ≤ ρ ^ 4 + δ * ρ ^ 2 := by rw [hρ_sq, hρ4]; exact hDm_err
  have hh_le : (1 - Real.cos x) + (1 - Real.cos y) ≤ ρ ^ 2 / 2 := by
    rw [hρ_sq]; linarith [Real.one_sub_sq_div_two_le_cos (x := x),
      Real.one_sub_sq_div_two_le_cos (x := y), sq_nonneg δ]
  obtain ⟨hA, hC⟩ := cos_inner_bounds hρ_le1 hh_le
  have hDiff : |(Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2) -
      (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2)| ≤
      2 * δ * ρ ^ 2 := by
    rw [show (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 + δ + Real.cos x + Real.cos y) ^ 2) -
        (Real.sin x ^ 2 + Real.sin y ^ 2 + (-2 - δ + Real.cos x + Real.cos y) ^ 2) =
        -4 * δ * ((1 - Real.cos x) + (1 - Real.cos y)) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hδ, abs_of_nonneg (by linarith [Real.cos_le_one x, Real.cos_le_one y])]
    nlinarith
  have hAlg := inner_curv_alg_bound hδ hρ_pos hδ_le_ρ hSp_ge hSm_ge
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
    (inner_inv_cube_bound hδ hρ_pos hδ_le_ρ hSp_ge (Real.sq_sqrt (by positivity)) hDp_err')
    (inner_inv_cube_bound hδ hρ_pos hδ_le_ρ hSm_ge (Real.sq_sqrt (by positivity)) hDm_err')
    hDiff hA hC
  have hρ3 : (x ^ 2 + y ^ 2 + δ ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2) = ρ ^ 3 := by
    change (x ^ 2 + y ^ 2 + δ ^ 2) * ρ = ρ ^ 3
    rw [← hρ_sq]; ring
  rw [hρ3]
  convert hAlg using 2
  dsimp [shiftedMassiveDiracCurv]; ring

private lemma integral_dirac_cone_box {δ r : ℝ} (hδ : 0 < δ) :
    (∫ x in (-r)..r, ∫ y in (-r)..r,
      2 * δ / ((x ^ 2 + y ^ 2 + δ ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2))) =
    2 * (4 * Real.arctan ((r / δ) ^ 2 / Real.sqrt (2 * (r / δ) ^ 2 + 1))) := by
  have hδne : δ ≠ 0 := hδ.ne'
  have hinner : ∀ x : ℝ, (∫ y in (-r)..r,
        2 * δ / ((x ^ 2 + y ^ 2 + δ ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2))) =
      2 * δ⁻¹ * ∫ v in (-(r / δ))..(r / δ),
        (((x / δ) ^ 2 + v ^ 2 + 1) * Real.sqrt ((x / δ) ^ 2 + v ^ 2 + 1))⁻¹ := fun x ↦ by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun v ↦ (((x / δ) ^ 2 + v ^ 2 + 1) *
        Real.sqrt ((x / δ) ^ 2 + v ^ 2 + 1))⁻¹) (c := δ⁻¹) (inv_ne_zero hδne) (a := -r) (b := r)
    rw [show δ⁻¹ * -r = -(r / δ) by ring, show δ⁻¹ * r = r / δ by ring, inv_inv, smul_eq_mul]
      at hsub
    have heq : (fun y : ℝ ↦
        2 * δ / ((x ^ 2 + y ^ 2 + δ ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2))) =
        fun y ↦ (2 * δ⁻¹ ^ 2) *
          ((((x / δ) ^ 2 + (δ⁻¹ * y) ^ 2 + 1) *
            Real.sqrt ((x / δ) ^ 2 + (δ⁻¹ * y) ^ 2 + 1))⁻¹) := by
      funext y
      have hsqrt : Real.sqrt (x ^ 2 + y ^ 2 + δ ^ 2) =
          δ * Real.sqrt ((x / δ) ^ 2 + (δ⁻¹ * y) ^ 2 + 1) := by
        have h1 : x ^ 2 + y ^ 2 + δ ^ 2 = δ ^ 2 * ((x / δ) ^ 2 + (δ⁻¹ * y) ^ 2 + 1) := by
          field_simp
        rw [h1, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
      rw [hsqrt]; field_simp
    rw [heq, intervalIntegral.integral_const_mul, hsub, ← mul_assoc]
    congr 1
    field_simp
  simp_rw [hinner, integral_inv_sq_add_sq_add_one_pow_three_halves]
  have hsub2 := intervalIntegral.integral_comp_mul_left
    (fun u ↦ 2 * (r / δ) / ((u ^ 2 + 1) * Real.sqrt (u ^ 2 + (r / δ) ^ 2 + 1)))
    (c := δ⁻¹) (inv_ne_zero hδne) (a := -r) (b := r)
  rw [show δ⁻¹ * -r = -(r / δ) by ring, show δ⁻¹ * r = r / δ by ring, inv_inv, smul_eq_mul]
    at hsub2
  have heq2 : (fun x : ℝ ↦ 2 * δ⁻¹ *
      (2 * (r / δ) / (((x / δ) ^ 2 + 1) * Real.sqrt ((x / δ) ^ 2 + (r / δ) ^ 2 + 1)))) =
      fun x ↦ (2 * δ⁻¹) *
        (2 * (r / δ) / (((δ⁻¹ * x) ^ 2 + 1) * Real.sqrt ((δ⁻¹ * x) ^ 2 + (r / δ) ^ 2 + 1))) := by
    funext x; simp [div_eq_inv_mul]
  rw [heq2, intervalIntegral.integral_const_mul, hsub2, integral_two_mul_div_sq_add_one_sqrt]
  field_simp

private lemma abs_double_integral_le_of_bound {a b c d B : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hlen1 : b - a ≤ 2 * Real.pi) (hlen2 : d - c ≤ 2 * Real.pi) (hB : 0 ≤ B)
    {D : ℝ → ℝ → ℝ} (hD : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |D x y| ≤ B) :
    |∫ x in a..b, ∫ y in c..d, D x y| ≤ B * (2 * Real.pi) ^ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := B * (2 * Real.pi)) fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx
      have hy := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := B) fun y hy ↦ by
          rw [Set.uIoc_of_le hcd] at hy
          rw [Real.norm_eq_abs]
          exact hD x (Set.Ioc_subset_Icc_self hx) y (Set.Ioc_subset_Icc_self hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hy
      rw [Real.norm_eq_abs]; exact hy.trans (mul_le_mul_of_nonneg_left hlen2 hB)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hpi2 : 0 ≤ B * (2 * Real.pi) := mul_nonneg hB (by positivity)
  exact h.trans (by nlinarith)

private lemma abs_bz_shifted_diff_sub_box_le {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hr : r ≤ 1 / 4) (hcont : Continuous (fun p : ℝ × ℝ ↦
      shiftedMassiveDiracCurv (-2 + δ) p.1 p.2 - shiftedMassiveDiracCurv (-2 - δ) p.1 p.2)) :
    |(∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
        shiftedMassiveDiracCurv (-2 + δ) x y - shiftedMassiveDiracCurv (-2 - δ) x y) -
      (∫ x in (-r)..r, ∫ y in (-r)..r,
        shiftedMassiveDiracCurv (-2 + δ) x y - shiftedMassiveDiracCurv (-2 - δ) x y)| ≤
      4 * ((60000 * δ / r ^ 5) * (2 * Real.pi) ^ 2) := by
  have hr0 : 0 < r := lt_of_lt_of_le hδ hδr
  have hrpi : r ≤ Real.pi := by linarith [Real.pi_gt_three]
  let D : ℝ → ℝ → ℝ := fun x y ↦
    shiftedMassiveDiracCurv (-2 + δ) x y - shiftedMassiveDiracCurv (-2 - δ) x y
  have hIntD : ∀ x a b : ℝ, IntervalIntegrable (D x) volume a b := fun x a b ↦
    (hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hIntOuter : ∀ a b c d : ℝ, IntervalIntegrable (fun x ↦ ∫ y in c..d, D x y) volume a b :=
    fun a b c d ↦ (contDiff_zero.mp ((contDiff_zero.mpr hcont :
      ContDiff ℝ (0 : WithTop ℕ∞) _).parametric_intervalIntegral
        (a := c) (b := d))).intervalIntegrable a b
  have hSplitX : (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, D x y) =
      (∫ x in (-Real.pi)..(-r), ∫ y in (-Real.pi)..Real.pi, D x y) +
      (∫ x in (-r)..r, ∫ y in (-Real.pi)..Real.pi, D x y) +
      (∫ x in r..Real.pi, ∫ y in (-Real.pi)..Real.pi, D x y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hIntOuter (-Real.pi) (-r) (-Real.pi) Real.pi)
      (hIntOuter (-r) Real.pi (-Real.pi) Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hIntOuter (-r) r (-Real.pi) Real.pi) (hIntOuter r Real.pi (-Real.pi) Real.pi)
    linarith
  have hSplitY : (∫ x in (-r)..r, ∫ y in (-Real.pi)..Real.pi, D x y) =
      (∫ x in (-r)..r, ∫ y in (-Real.pi)..(-r), D x y) +
      (∫ x in (-r)..r, ∫ y in (-r)..r, D x y) +
      (∫ x in (-r)..r, ∫ y in r..Real.pi, D x y) := by
    have h1 : (∫ x in (-r)..r, ∫ y in (-Real.pi)..Real.pi, D x y) =
        ∫ x in (-r)..r,
          ((∫ y in (-Real.pi)..(-r), D x y) + (∫ y in (-r)..r, D x y)) +
          (∫ y in r..Real.pi, D x y) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [intervalIntegral.integral_add_adjacent_intervals (hIntD x _ _) (hIntD x _ _),
        intervalIntegral.integral_add_adjacent_intervals (hIntD x _ _) (hIntD x _ _)]
    rw [h1, intervalIntegral.integral_add
      ((hIntOuter _ _ _ _).add (hIntOuter _ _ _ _)) (hIntOuter _ _ _ _),
      intervalIntegral.integral_add (hIntOuter _ _ _ _) (hIntOuter _ _ _ _)]
  let B := 60000 * δ / r ^ 5
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS1 := abs_double_integral_le_of_bound (a := -Real.pi) (b := -r)
    (c := -Real.pi) (d := Real.pi) (D := D) (by linarith) (by linarith) (by linarith) (by linarith)
    hB fun x hx y hy ↦ abs_shiftedCurv_sub_le_outer hδ hδr (by linarith)
      ⟨hx.1, by linarith [hx.2]⟩ hy
      (Or.inl (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]))
  have hS2 := abs_double_integral_le_of_bound (a := r) (b := Real.pi)
    (c := -Real.pi) (d := Real.pi) (D := D) hrpi (by linarith) (by linarith) (by linarith)
    hB fun x hx y hy ↦ abs_shiftedCurv_sub_le_outer hδ hδr (by linarith)
      ⟨by linarith [hx.1], hx.2⟩ hy
      (Or.inl (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]))
  have hS3 := abs_double_integral_le_of_bound (a := -r) (b := r)
    (c := -Real.pi) (d := -r) (D := D) (by linarith) (by linarith) (by linarith) (by linarith)
    hB fun x hx y hy ↦ abs_shiftedCurv_sub_le_outer hδ hδr (by linarith)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩
      (Or.inr (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]))
  have hS4 := abs_double_integral_le_of_bound (a := -r) (b := r)
    (c := r) (d := Real.pi) (D := D) (by linarith) hrpi (by linarith) (by linarith)
    hB fun x hx y hy ↦ abs_shiftedCurv_sub_le_outer hδ hδr (by linarith)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy.2⟩
      (Or.inr (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1]))
  change |(∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, D x y) -
    (∫ x in (-r)..r, ∫ y in (-r)..r, D x y)| ≤ 4 * (B * (2 * Real.pi) ^ 2)
  rw [hSplitX, hSplitY]
  set I1 := ∫ x in (-Real.pi)..(-r), ∫ y in (-Real.pi)..Real.pi, D x y
  set I2 := ∫ x in r..Real.pi, ∫ y in (-Real.pi)..Real.pi, D x y
  set I3 := ∫ x in (-r)..r, ∫ y in (-Real.pi)..(-r), D x y
  set I4 := ∫ x in (-r)..r, ∫ y in r..Real.pi, D x y
  set Ic := ∫ x in (-r)..r, ∫ y in (-r)..r, D x y
  rw [show I1 + (I3 + Ic + I4) + I2 - Ic = (I1 + I2) + (I3 + I4) by ring]
  linarith [abs_add_le (I1 + I2) (I3 + I4), abs_add_le I1 I2, abs_add_le I3 I4]

private lemma tendsto_bzChernNumber_massiveDirac_sub :
    Tendsto (fun k : ℕ ↦
      bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec (-2 + ((k + 4 : ℝ) ^ 6)⁻¹) p)) -
      bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec (-2 - ((k + 4 : ℝ) ^ 6)⁻¹) p)))
      atTop (nhds 1) := by
  let δ : ℕ → ℝ := fun k ↦ ((k + 4 : ℝ) ^ 6)⁻¹
  let r : ℕ → ℝ := fun k ↦ (k + 4 : ℝ)⁻¹
  let L : ℕ → ℝ := fun k ↦ (k + 4 : ℝ) ^ 5
  have hk4 : ∀ k : ℕ, (4 : ℝ) ≤ (k + 4 : ℝ) := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hδpos : ∀ k : ℕ, 0 < δ k := fun k ↦ by have := hk4 k; dsimp [δ]; positivity
  have hrpos : ∀ k : ℕ, 0 < r k := fun k ↦ by have := hk4 k; dsimp [r]; positivity
  have hδr : ∀ k : ℕ, δ k ≤ r k := fun k ↦ by
    have h4 := hk4 k; dsimp [δ, r]
    exact inv_anti₀ (by positivity) (le_self_pow₀ (by linarith) (by norm_num))
  have hr_le : ∀ k : ℕ, r k ≤ 1 / 4 := fun k ↦ by
    have h4 := hk4 k; dsimp [r]
    rw [inv_le_comm₀ (by positivity : (0 : ℝ) < k + 4) (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  have hL_eq : ∀ k : ℕ, r k / δ k = L k := fun k ↦ by
    have hne : (k + 4 : ℝ) ≠ 0 := by linarith [hk4 k]
    dsimp [δ, r, L]; field_simp
  have hDiffBound : ∀ k : ℕ,
      |bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec (-2 + δ k) p)) -
        bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec (-2 - δ k) p)) - 1| ≤
      (4 * Real.pi)⁻¹ * (15360000 * r k + 1568 * r k ^ 2 + 96 * δ k * (4 * Real.pi)) +
        |2 * (4 * Real.pi)⁻¹ * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))) - 1| := by
    intro k
    have hδ0 := hδpos k; have hr0 := hrpos k; have hδrk := hδr k; have hrk := hr_le k
    have hMp : -2 + δ k ≠ -2 ∧ -2 + δ k ≠ 0 ∧ -2 + δ k ≠ 2 :=
      ⟨by linarith, by linarith, by linarith⟩
    have hMm : -2 - δ k ≠ -2 ∧ -2 - δ k ≠ 0 ∧ -2 - δ k ≠ 2 :=
      ⟨by linarith, by linarith, by linarith⟩
    rw [bzChernNumber_massiveDirac_eq_shifted hMp, bzChernNumber_massiveDirac_eq_shifted hMm]
    let D : ℝ → ℝ → ℝ := fun x y ↦
      shiftedMassiveDiracCurv (-2 + δ k) x y - shiftedMassiveDiracCurv (-2 - δ k) x y
    have hcontD : Continuous (fun p : ℝ × ℝ ↦ D p.1 p.2) :=
      (continuous_shiftedMassiveDiracCurv hMp).sub (continuous_shiftedMassiveDiracCurv hMm)
    have hIntD : ∀ x a b : ℝ, IntervalIntegrable (D x) volume a b := fun x a b ↦
      (hcontD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    have hIntOuter : ∀ a b c d : ℝ, IntervalIntegrable (fun x ↦ ∫ y in c..d, D x y) volume a b :=
      fun a b c d ↦ (contDiff_zero.mp ((contDiff_zero.mpr hcontD :
        ContDiff ℝ (0 : WithTop ℕ∞) _).parametric_intervalIntegral
          (a := c) (b := d))).intervalIntegrable a b
    have hIntShiftD : ∀ M : ℝ, M ≠ -2 ∧ M ≠ 0 ∧ M ≠ 2 → ∀ x a b : ℝ,
        IntervalIntegrable (shiftedMassiveDiracCurv M x) volume a b := fun M hM x a b ↦
      ((continuous_shiftedMassiveDiracCurv hM).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    have hIntShiftOuter : ∀ M : ℝ, M ≠ -2 ∧ M ≠ 0 ∧ M ≠ 2 → ∀ a b c d : ℝ,
        IntervalIntegrable (fun x ↦ ∫ y in c..d, shiftedMassiveDiracCurv M x y) volume a b :=
      fun M hM a b c d ↦ (contDiff_zero.mp ((contDiff_zero.mpr
        (continuous_shiftedMassiveDiracCurv hM) :
        ContDiff ℝ (0 : WithTop ℕ∞) _).parametric_intervalIntegral
          (a := c) (b := d))).intervalIntegrable a b
    have hSubInt :
        (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            shiftedMassiveDiracCurv (-2 + δ k) x y) -
          (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            shiftedMassiveDiracCurv (-2 - δ k) x y) =
        ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, D x y := by
      rw [← intervalIntegral.integral_sub (hIntShiftOuter _ hMp _ _ _ _)
        (hIntShiftOuter _ hMm _ _ _ _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← intervalIntegral.integral_sub (hIntShiftD _ hMp x _ _) (hIntShiftD _ hMm x _ _)]
    let M0 : ℝ → ℝ → ℝ := fun x y ↦
      2 * δ k / ((x ^ 2 + y ^ 2 + δ k ^ 2) * Real.sqrt (x ^ 2 + y ^ 2 + δ k ^ 2))
    have hcontM0 : Continuous (fun p : ℝ × ℝ ↦ M0 p.1 p.2) :=
      continuous_const.div
        ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const).mul
          ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const).sqrt))
        fun _ ↦ by positivity
    have hIntM0 : ∀ x : ℝ, IntervalIntegrable (M0 x) volume (-r k) (r k) := fun x ↦
      (hcontM0.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hIntM0_out :
        IntervalIntegrable (fun x ↦ ∫ y in (-r k)..r k, M0 x y) volume (-r k) (r k) :=
      (contDiff_zero.mp ((contDiff_zero.mpr hcontM0 :
        ContDiff ℝ (0 : WithTop ℕ∞) _).parametric_intervalIntegral
          (a := -r k) (b := r k))).intervalIntegrable _ _
    have hMainBox : (∫ x in (-r k)..r k, ∫ y in (-r k)..r k, M0 x y) =
        2 * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))) := by
      simpa [M0, hL_eq k] using integral_dirac_cone_box (r := r k) hδ0
    have hInnerErr : |(∫ x in (-r k)..r k, ∫ y in (-r k)..r k, D x y) -
        (∫ x in (-r k)..r k, ∫ y in (-r k)..r k, M0 x y)| ≤
        1568 * r k ^ 2 + 96 * δ k * (4 * Real.pi) := by
      rw [← intervalIntegral.integral_sub (hIntOuter _ _ _ _) hIntM0_out]
      have hOuterDom : |(∫ x in (-r k)..r k, ((∫ y in (-r k)..r k, D x y) -
          ∫ y in (-r k)..r k, M0 x y))| ≤
          ∫ x in (-r k)..r k, ∫ y in (-r k)..r k, (392 + 96 * δ k * M0 x y) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hIntOuter _ _ _ _).sub hIntM0_out).abs
          (((intervalIntegrable_const (c := 392 * (2 * r k))).add
            (hIntM0_out.const_mul (96 * δ k))).congr
            (g := fun x ↦ ∫ y in (-r k)..r k, (392 + 96 * δ k * M0 x y))
            fun x _ ↦ by
              dsimp only
              rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (392 : ℝ)))
                  ((hIntM0 x).const_mul _),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
              simp [smul_eq_mul]; ring) fun x hx ↦ ?_
        rw [← intervalIntegral.integral_sub (hIntD x _ _) (hIntM0 x)]
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hIntD x _ _).sub (hIntM0 x)).abs
          (intervalIntegrable_const.add ((hIntM0 x).const_mul (96 * δ k))) fun y hy ↦ ?_
        have hpt := abs_shiftedCurv_sub_sub_main_le_inner hδ0 hδrk (by linarith)
          (abs_le.mpr hx) (abs_le.mpr hy)
        convert hpt using 2
        dsimp [M0]; ring
      have hEval : (∫ x in (-r k)..r k, ∫ y in (-r k)..r k, (392 + 96 * δ k * M0 x y)) =
          1568 * r k ^ 2 + (96 * δ k) * (∫ x in (-r k)..r k, ∫ y in (-r k)..r k, M0 x y) := by
        have h1 : ∀ x : ℝ, (∫ y in (-r k)..r k, (392 + 96 * δ k * M0 x y)) =
            392 * (2 * r k) + 96 * δ k * ∫ y in (-r k)..r k, M0 x y := fun x ↦ by
          rw [intervalIntegral.integral_add intervalIntegrable_const ((hIntM0 x).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
          simp [smul_eq_mul]; ring
        simp_rw [h1]
        rw [intervalIntegral.integral_add intervalIntegrable_const (hIntM0_out.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp [smul_eq_mul]; ring
      have hImLe : (∫ x in (-r k)..r k, ∫ y in (-r k)..r k, M0 x y) ≤ 4 * Real.pi := by
        rw [hMainBox]
        have := (Real.arctan_lt_pi_div_two (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))).le
        linarith
      nlinarith [show 0 ≤ 96 * δ k by positivity]
    have hOuterErr := abs_bz_shifted_diff_sub_box_le hδ0 hδrk hrk hcontD
    have hB_pi : 4 * ((60000 * δ k / r k ^ 5) * (2 * Real.pi) ^ 2) ≤ 15360000 * r k := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h2pi : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith [Real.pi_pos]
      have hBr : 60000 * δ k / r k ^ 5 ≤ 60000 * r k := by
        have h4 := hk4 k; have hne : (k + 4 : ℝ) ≠ 0 := by linarith
        dsimp [δ, r]; field_simp; exact le_rfl
      calc 4 * ((60000 * δ k / r k ^ 5) * (2 * Real.pi) ^ 2)
          ≤ 4 * ((60000 * r k) * 64) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hBr h2pi (by positivity) (by positivity)) (by norm_num)
        _ ≤ 15360000 * r k := by linarith
    set Iall := ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, D x y
    set Ibox := ∫ x in (-r k)..r k, ∫ y in (-r k)..r k, D x y
    set Im := ∫ x in (-r k)..r k, ∫ y in (-r k)..r k, M0 x y
    have hTot : |Iall - 2 * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1)))| ≤
        15360000 * r k + 1568 * r k ^ 2 + 96 * δ k * (4 * Real.pi) := by
      rw [← hMainBox, show Iall - Im = (Iall - Ibox) + (Ibox - Im) by ring]
      linarith [abs_add_le (Iall - Ibox) (Ibox - Im)]
    rw [show (4 * Real.pi)⁻¹ *
          (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            shiftedMassiveDiracCurv (-2 + δ k) x y) -
        (4 * Real.pi)⁻¹ *
          (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            shiftedMassiveDiracCurv (-2 - δ k) x y) - 1 =
        (4 * Real.pi)⁻¹ *
          (Iall - 2 * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1)))) +
        (2 * (4 * Real.pi)⁻¹ * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))) - 1) by
      rw [← mul_sub, hSubInt]; ring]
    have htri := abs_add_le
      ((4 * Real.pi)⁻¹ * (Iall - 2 * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1)))))
      (2 * (4 * Real.pi)⁻¹ * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))) - 1)
    rw [abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)] at htri
    nlinarith [show (0 : ℝ) < (4 * Real.pi)⁻¹ by positivity]
  have hr_tendsto : Tendsto r atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
    simpa [δ, r, inv_pow] using hr_tendsto.pow 6
  have hL_tendsto : Tendsto L atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have harctan_tendsto :
      Tendsto (fun k : ℕ ↦ 2 * (4 * Real.pi)⁻¹ *
        (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))) - 1) atTop (nhds 0) := by
    have h1 := (tendsto_four_mul_arctan_sq_div_sqrt.comp hL_tendsto).const_mul (2 * (4 * Real.pi)⁻¹)
    rw [show 2 * (4 * Real.pi)⁻¹ * (2 * Real.pi) = 1 by field_simp [Real.pi_ne_zero]; ring] at h1
    simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hErr_tendsto : Tendsto (fun k : ℕ ↦
      (4 * Real.pi)⁻¹ * (15360000 * r k + 1568 * r k ^ 2 + 96 * δ k * (4 * Real.pi)) +
        |2 * (4 * Real.pi)⁻¹ * (4 * Real.arctan (L k ^ 2 / Real.sqrt (2 * L k ^ 2 + 1))) - 1|)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (4 * Real.pi)⁻¹ *
        (15360000 * r k + 1568 * r k ^ 2 + 96 * δ k * (4 * Real.pi))) atTop (nhds 0) := by
      simpa using (((hr_tendsto.const_mul 15360000).add
        ((hr_tendsto.pow 2).const_mul 1568)).add
        ((hδ_tendsto.const_mul 96).mul_const (4 * Real.pi))).const_mul (4 * Real.pi)⁻¹
    simpa using h1.add harctan_tendsto.abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
    simpa [Real.norm_eq_abs] using hDiffBound k) hErr_tendsto

/-- For all $M \in (-2, 0)$, the massive Dirac lower band has exact Chern number
$\mathcal{C}(M) = 1$ (`arxiv_v2.tex:229-231`). -/
theorem bzChernNumber_massiveDirac_eq_one_of_Ioo {M : ℝ} (hM : M ∈ Set.Ioo (-2 : ℝ) 0) :
    bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec M k)) = 1 := by
  have hconst : (fun k : ℕ ↦
      bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec (-2 + ((k + 4 : ℝ) ^ 6)⁻¹) p)) -
      bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec (-2 - ((k +
        4 : ℝ) ^ 6)⁻¹) p))) =
      fun _ ↦ bzChernNumber (fun p ↦ blochProjector (massiveDiracInitialVec M p)) := by
    funext k
    have hk4 : (4 : ℝ) ≤ (k + 4 : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    have hδpos : 0 < ((k + 4 : ℝ) ^ 6)⁻¹ := by positivity
    have hδlt : ((k + 4 : ℝ) ^ 6)⁻¹ < 2 := by
      have hgt : (1 : ℝ) < (k + 4 : ℝ) ^ 6 := one_lt_pow₀ (by linarith) (by norm_num)
      linarith [inv_lt_one_of_one_lt₀ hgt]
    have h1 := bzChernNumber_massiveDirac_const_Ioo
      (M₁ := -2 + ((k + 4 : ℝ) ^ 6)⁻¹) (M₂ := M) ⟨by linarith, by linarith⟩ hM
    have h2 := bzChernNumber_massiveDirac_eq_zero_of_lt_neg_two
      (M := -2 - ((k + 4 : ℝ) ^ 6)⁻¹) (by linarith)
    rw [h1, h2, sub_zero]
  have hlim := tendsto_bzChernNumber_massiveDirac_sub
  rw [hconst] at hlim
  exact tendsto_const_nhds_iff.mp hlim

/-- At $M = -1/2$, the massive Dirac lower band has exact Chern number
$\mathcal{C}(-1/2) = 1$ (`arxiv_v2.tex:229-231`). -/
theorem bzChernNumber_massiveDirac_neg_half :
    bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)) = 1 :=
  bzChernNumber_massiveDirac_eq_one_of_Ioo ⟨by norm_num, by norm_num⟩

/-! ### 4. Concrete Non-Vacuity Witnesses at $M = -1/2$ -/

/-- **Non-vacuity witness at $M = -1/2$**: the initial massive Dirac lower-band projector
$P_{\mathrm{init}}(\mathbf{k}) = P(\vec{n}(0, \mathbf{k}))$ is $C^2$-smooth, $2\pi$-periodic on
$\mathrm{BZ}^2$, a rank-$1$ Slater projector at every momentum, satisfies $\mathcal{C} = 1$ and
$\pi \le E_{\mathrm{D}}(P_{\mathrm{init}})$, and is **not** an ideal Chern band
($\pi < E_{\mathrm{D}}(P_{\mathrm{init}})$). -/
theorem massiveDiracInitial_nonvacuity_witness :
    (∀ a b, ContDiff ℝ 2 (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k) a b)) ∧
    IsBZPeriodic (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)) ∧
    (∀ k, IsRankSlaterProjector 1 (blochProjector (massiveDiracInitialVec (-1 / 2) k))) ∧
    bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)) = 1 ∧
    Real.pi ≤ bzDirichletEnergy 1 (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)) ∧
    ¬ IsBZIdealChernBand 1 (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)) ∧
    Real.pi < bzDirichletEnergy 1 (fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)) := by
  let P_init : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ blochProjector (massiveDiracInitialVec (-1 / 2) k)
  have hC2_n : ∀ i : Fin 3, ContDiff ℝ 2 (fun k ↦ massiveDiracInitialVec (-1 / 2) k i) := by
    have hd : ContDiff ℝ 2 (massiveDiracVec (-1 / 2)) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      have hk0 : ContDiff ℝ 2 (fun k : Fin 2 → ℝ ↦ k 0) :=
        contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
      have hk1 : ContDiff ℝ 2 (fun k : Fin 2 → ℝ ↦ k 1) :=
        contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
      have hc0 : ContDiff ℝ 2 (fun k : Fin 2 → ℝ ↦ massiveDiracVec (-1 / 2) k 0) := by
        have heq : (fun k : Fin 2 → ℝ ↦ massiveDiracVec (-1 / 2) k 0) = fun k ↦ Real.sin (k 0) :=
          funext fun k ↦ by simp
        exact heq ▸ Real.contDiff_sin.comp hk0
      have hc1 : ContDiff ℝ 2 (fun k : Fin 2 → ℝ ↦ massiveDiracVec (-1 / 2) k 1) := by
        have heq : (fun k : Fin 2 → ℝ ↦ massiveDiracVec (-1 / 2) k 1) = fun k ↦ Real.sin (k 1) :=
          funext fun k ↦ by simp
        exact heq ▸ Real.contDiff_sin.comp hk1
      have hc2 : ContDiff ℝ 2 (fun k : Fin 2 → ℝ ↦ massiveDiracVec (-1 / 2) k 2) := by
        have heq : (fun k : Fin 2 → ℝ ↦ massiveDiracVec (-1 / 2) k 2) =
            fun k ↦ (-1 / 2 : ℝ) - Real.cos (k 0) - Real.cos (k 1) :=
          funext fun k ↦ by simp
        exact heq ▸
          (contDiff_const.sub (Real.contDiff_cos.comp hk0)).sub (Real.contDiff_cos.comp hk1)
      fin_cases i <;> assumption
    have hdot : ContDiff ℝ 2 (fun k ↦ massiveDiracVec (-1 / 2) k ⬝ᵥ massiveDiracVec (-1 / 2) k)
      := by
      rw [show (fun k ↦ massiveDiracVec (-1 / 2) k ⬝ᵥ massiveDiracVec (-1 / 2) k) =
          fun k ↦ massiveDiracVec (-1 / 2) k 0 * massiveDiracVec (-1 / 2) k 0 +
            massiveDiracVec (-1 / 2) k 1 * massiveDiracVec (-1 / 2) k 1 +
            massiveDiracVec (-1 / 2) k 2 * massiveDiracVec (-1 / 2) k 2 from
        funext fun k ↦ dotProduct_self_fin3 _]
      have hc := fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp hd
      exact (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
    have hscalar : ContDiff ℝ 2
        (fun k ↦ -(Real.sqrt (massiveDiracVec (-1 / 2) k ⬝ᵥ massiveDiracVec (-1 / 2) k))⁻¹) :=
      ((hdot.sqrt fun k ↦ (dotProduct_massiveDiracVec_self_pos_of_neg_half k).ne').inv
        fun k ↦ (Real.sqrt_pos.mpr (dotProduct_massiveDiracVec_self_pos_of_neg_half k)).ne').neg
    intro i
    rw [show (fun k ↦ massiveDiracInitialVec (-1 / 2) k i) =
        fun k ↦ (-(Real.sqrt (massiveDiracVec (-1 / 2) k ⬝ᵥ massiveDiracVec (-1 / 2) k))⁻¹) *
          massiveDiracVec (-1 / 2) k i from
      funext fun k ↦ by rw [massiveDiracInitialVec_def]; rfl]
    exact hscalar.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp hd)
  have hC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P_init k a b) := by
    intro a b
    have hofReal : ContDiff ℝ 2 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
    have h0 := hofReal.comp (hC2_n 0)
    have h1 := hofReal.comp (hC2_n 1)
    have h2 := hofReal.comp (hC2_n 2)
    fin_cases a <;> fin_cases b
    · have heq : (fun k ↦ P_init k 0 0) =
          fun k ↦ (2⁻¹ : ℂ) * (1 + (massiveDiracInitialVec (-1 / 2) k 2 : ℂ)) :=
        funext fun k ↦ by simp [P_init, blochProjector_def, TauCeti.pauli_apply]; ring
      exact heq ▸ contDiff_const.mul (contDiff_const.add h2)
    · have heq : (fun k ↦ P_init k 0 1) =
          fun k ↦ (2⁻¹ : ℂ) * ((massiveDiracInitialVec (-1 / 2) k 0 : ℂ) -
            (massiveDiracInitialVec (-1 / 2) k 1 : ℂ) * I) :=
        funext fun k ↦ by simp [P_init, blochProjector_def, TauCeti.pauli_apply]
      exact heq ▸ contDiff_const.mul (h0.sub (h1.mul contDiff_const))
    · have heq : (fun k ↦ P_init k 1 0) =
          fun k ↦ (2⁻¹ : ℂ) * ((massiveDiracInitialVec (-1 / 2) k 0 : ℂ) +
            (massiveDiracInitialVec (-1 / 2) k 1 : ℂ) * I) :=
        funext fun k ↦ by simp [P_init, blochProjector_def, TauCeti.pauli_apply]
      exact heq ▸ contDiff_const.mul (h0.add (h1.mul contDiff_const))
    · have heq : (fun k ↦ P_init k 1 1) =
          fun k ↦ (2⁻¹ : ℂ) * (1 + -(massiveDiracInitialVec (-1 / 2) k 2 : ℂ)) :=
        funext fun k ↦ by simp [P_init, blochProjector_def, TauCeti.pauli_apply]; ring
      exact heq ▸ contDiff_const.mul (contDiff_const.add h2.neg)
  have hPer : IsBZPeriodic P_init := by
    have hperN := (isBZPeriodic_iff _).mp (isBZPeriodic_massiveDiracInitialVec (-1 / 2))
    rw [isBZPeriodic_iff]
    exact ⟨fun k ↦ by dsimp [P_init]; rw [hperN.1 k], fun k ↦ by dsimp [P_init]; rw [hperN.2 k]⟩
  have hSlater : ∀ k, IsRankSlaterProjector 1 (P_init k) := fun k ↦
    (isRankSlaterProjector_one_blochProjector_iff _).mpr
      (dotProduct_massiveDiracInitialVec_self
        (dotProduct_massiveDiracVec_self_pos_of_neg_half k).ne')
  have hChern : bzChernNumber P_init = 1 := bzChernNumber_massiveDirac_neg_half
  have hBound : Real.pi ≤ bzDirichletEnergy 1 P_init := by
    have h := pi_mul_abs_bzChernNumber_le_bzDirichletEnergy isPosDefMetric2_one
      (fun k ↦ ((isRankSlaterProjector_iff _ _).mp (hSlater k)).1)
      fun a b ↦ (hC2 a b).of_le (by norm_num)
    rwa [hChern, abs_one, mul_one] at h
  have hNotIdeal : ¬ IsBZIdealChernBand 1 P_init := by
    intro hIdeal
    obtain ⟨_, hSign⟩ := (isBZIdealChernBand_iff_pointwise isPosDefMetric2_one
      (fun k ↦ ((isRankSlaterProjector_iff _ _).mp (hSlater k)).1)
      fun a b ↦ (hC2 a b).of_le (by norm_num)).mp hIdeal
    rcases hSign with hPos | hNeg
    · have h0 := hPos ![0, 0] ((mem_bzSet_iff _).mpr
        ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩)
      have hcurv : bzBerryCurvature P_init ![0, 0] = -4 / 25 := by
        rw [bzBerryCurvature_massiveDirac (dotProduct_massiveDiracVec_self_pos_of_neg_half ![0, 0])]
        have hdot0 : massiveDiracVec (-1 / 2) ![0, 0] ⬝ᵥ massiveDiracVec (-1 / 2) ![0, 0] =
            25 / 4 := by
          simp [massiveDiracVec_def, dotProduct, Fin.sum_univ_three]; norm_num
        have hsqrt0 : Real.sqrt (massiveDiracVec (-1 / 2) ![0, 0] ⬝ᵥ
            massiveDiracVec (-1 / 2) ![0, 0]) = 5 / 2 := by
          rw [hdot0, show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt0]; simp; norm_num
      linarith
    · have hIntNonpos : bzIntegral (bzBerryCurvature P_init) ≤ 0 := by
        have hnn := bzIntegral_nonneg (f := fun k ↦ -bzBerryCurvature P_init k)
          fun k hk ↦ neg_nonneg.mpr (hNeg k hk)
        have hneg : bzIntegral (fun k ↦ -bzBerryCurvature P_init k) =
            -bzIntegral (bzBerryCurvature P_init) := by
          simpa [neg_one_mul] using bzIntegral_const_mul (-1 : ℝ) (bzBerryCurvature P_init)
        linarith
      have hChernNonpos : bzChernNumber P_init ≤ 0 := by
        rw [bzChernNumber_def]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hIntNonpos
      linarith
  have hStrict : Real.pi < bzDirichletEnergy 1 P_init := by
    refine lt_of_le_of_ne hBound fun heq ↦ hNotIdeal ?_
    rw [isBZIdealChernBand_iff, hChern, abs_one, mul_one, heq]
  exact ⟨hC2, hPer, hSlater, hChern, hBound, hNotIdeal, hStrict⟩

end Papers.arxiv_2511_11394
