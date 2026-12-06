module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Korovkin
public import PaperLib.Analysis.Approximation.Korovkin

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rates via Szász Lipschitz Class and Modulus of Continuity

This module formalizes the first two quantitative convergence rates of Section 3 (`Key Results`,
lines 173-231 of `arXiv:2503.02243v1`) for the Boas-Buck-Durrmeyer operators
$\tilde{\mathcal{B}}_n$: pointwise convergence in the Szász Lipschitz-type class
$Lip_{\mathcal{K}}^*$ (Theorem 3.1) and via the first-order uniform modulus of continuity
$\varpi(f; \delta)$ (Theorem 3.2, repairing the omitted $- f(x)$ in line 201 and providing a
formal counterexample on `canonicalBoasBuckSetup`). All results are proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2503_02243.MemSzaszLipschitz`,
  `Papers.arxiv_2503_02243.MemSzaszLipschitz.memPolyGrowth`,
  `Papers.arxiv_2503_02243.abs_boasBuckDurrmeyerOp_sub_le_of_memSzaszLipschitz`: Szász
  Lipschitz-type class $Lip_{\mathcal{K}}^*$ and pointwise convergence rate (Theorem 3.1).
* `Papers.arxiv_2503_02243.abs_boasBuckDurrmeyerOp_sub_le_modulusOfContinuity`,
  `Papers.arxiv_2503_02243.erratum_theorem3_2_missing_sub_fx`: modulus-of-continuity rate
  (Theorem 3.2) and formal disproof of the omitted $- f(x)$ in line 201.

## Source correspondence

* Section 3, Eq. (1.2) Lipschitz class and Theorem 3.1 (lines 174-196): `MemSzaszLipschitz`,
  `MemSzaszLipschitz.memPolyGrowth`, `abs_boasBuckDurrmeyerOp_sub_le_of_memSzaszLipschitz`.
* Section 3, Theorem 3.2 (lines 198-231):
  `abs_boasBuckDurrmeyerOp_sub_le_modulusOfContinuity` (repaired left-hand side
  $|\tilde{\mathcal{B}}_n(f; x) - f(x)|$).

## Formalization Notes

* Section 3, Theorem 3.2, line 201 (`arXiv:2503.02243v1`): the displayed inequality prints
  $|\tilde{\mathcal{B}}_n(f; x)| \le 2 \varpi(f; \sqrt{\tilde{\mathcal{B}}_n((s - x)^2; x)})$,
  omitting $- f(x)$ on the left-hand side (which appears in line 229 of the proof); disproved for
  $f \equiv 1$ on `canonicalBoasBuckSetup` in `erratum_theorem3_2_missing_sub_fx`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Admissibility and Operator Helpers -/

private lemma durrmeyerAdmissible_rpow {n : ℕ} {g : ℝ → ℝ}
    (hg : DurrmeyerAdmissible n g) (hg_nn : ∀ s : ℝ, 0 < s → 0 ≤ g s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    DurrmeyerAdmissible n (fun s : ℝ ↦ (g s) ^ α) := by
  rcases hg with ⟨hm, σ, hσ0, hσn, M, hM, hb⟩
  refine ⟨(Real.continuous_rpow_const hα0.le).comp_aestronglyMeasurable hm,
    σ, hσ0, hσn, M + 1, by positivity, fun s hs ↦ ?_⟩
  have hgs0 : 0 ≤ g s := hg_nn s hs
  rw [abs_of_nonneg (Real.rpow_nonneg hgs0 α)]
  have h1g : (g s) ^ α ≤ 1 + g s := by
    rcases le_or_gt (g s) 1 with hle | hgt
    · exact (Real.rpow_le_one hgs0 hle hα0.le).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hα1).trans
        (by rw [Real.rpow_one]; linarith)
  have hb_s : g s ≤ M * (1 + s ^ σ) := by simpa [abs_of_nonneg hgs0] using hb s hs
  have h1_le : 1 ≤ 1 + s ^ σ := by linarith [Real.rpow_nonneg hs.le σ]
  nlinarith

/-- Any bounded continuous function on `[0, ∞)` is `DurrmeyerAdmissible n`. -/
lemma durrmeyerAdmissible_of_continuousOn_isBounded (n : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : Bornology.IsBounded (f '' Ici 0)) :
    DurrmeyerAdmissible n f := by
  obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
  let M : ℝ := max R 0 + 1
  refine ⟨(hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
    0, le_rfl, by positivity, M, by positivity, fun s hs ↦ ?_⟩
  have hnorm : |f s| ≤ R := by simpa [Real.norm_eq_abs] using hR ⟨s, hs.le, rfl⟩
  rw [Real.rpow_zero]
  have hM_nn : 0 ≤ M := by positivity
  dsimp only [M] at hM_nn ⊢
  linarith [le_max_left R 0]

/-- The quadratic function `s ↦ (s - x) ^ 2` is `DurrmeyerAdmissible n` for `n ≥ 2`. -/
lemma durrmeyerAdmissible_central_two {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    DurrmeyerAdmissible n (fun s : ℝ ↦ (s - x) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have hfun : (fun s : ℝ ↦ (s - x) ^ 2) =
      fun s : ℝ ↦ s ^ 2 + ((-2 * x) * s + x ^ 2) := by ext s; ring
  rw [hfun]
  exact (durrmeyerAdmissible_sq hn).add
    ((durrmeyerAdmissible_id hn1).const_mul (-2 * x) |>.add
      (durrmeyerAdmissible_const n (x ^ 2)))

/-- `boasBuckDurrmeyerOp` preserves constant functions `s ↦ c` for `n ≥ 1` and `x ≥ 0`. -/
lemma boasBuckDurrmeyerOp_const_val (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ c) x = c := by
  rw [show (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ c * 1 by ext; ring,
    boasBuckDurrmeyerOp_const_mul B c (durrmeyerAdmissible_const n 1) hx,
    boasBuckDurrmeyerOp_one B hn hx, mul_one]

/-! ### Szász Lipschitz-Type Class $Lip_{\mathcal{K}}^*$ and Theorem 3.1 -/

/-- Membership in the Szász Lipschitz-type class $Lip_{\mathcal{K}}^*$ of order $r$:
$f$ is continuous on $[0, \infty)$ and satisfies
$|f(s) - f(x)| \le \mathcal{K} \frac{|s - x|^r}{(s + x)^{r/2}}$ for all $x > 0$ and $s \ge 0$. -/
@[nolint defsWithUnderscore]
def MemSzaszLipschitz (r K : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧
    ∀ x : ℝ, 0 < x → ∀ s : ℝ, 0 ≤ s → |f s - f x| ≤ K * (|s - x| ^ r / (s + x) ^ (r / 2))

lemma memSzaszLipschitz_def (r K : ℝ) (f : ℝ → ℝ) :
    MemSzaszLipschitz r K f =
      (ContinuousOn f (Ici 0) ∧
        ∀ x : ℝ, 0 < x → ∀ s : ℝ, 0 ≤ s →
          |f s - f x| ≤ K * (|s - x| ^ r / (s + x) ^ (r / 2))) := by rfl

@[simp, grind =]
lemma memSzaszLipschitz_iff {r K : ℝ} {f : ℝ → ℝ} :
    MemSzaszLipschitz r K f ↔
      ContinuousOn f (Ici 0) ∧
        ∀ x : ℝ, 0 < x → ∀ s : ℝ, 0 ≤ s →
          |f s - f x| ≤ K * (|s - x| ^ r / (s + x) ^ (r / 2)) := by rfl

/-- Every function in $Lip_{\mathcal{K}}^*$ with $0 < r \le 1$ and $\mathcal{K} \ge 0$ belongs to
the linear-growth space $C_1[0, \infty)$. -/
theorem MemSzaszLipschitz.memPolyGrowth {r K : ℝ} {f : ℝ → ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hK : 0 ≤ K) (hf : MemSzaszLipschitz r K f) :
    MemPolyGrowth 1 f := by
  refine ⟨hf.1, K + |f 1| + 1, by positivity, fun s hs ↦ ?_⟩
  have hlip := hf.2 1 zero_lt_one s hs
  have hs1 : 1 ≤ s + 1 := by linarith
  have hden_ge1 : 1 ≤ (s + 1) ^ (r / 2) := Real.one_le_rpow hs1 (by positivity)
  have hnum_le : |s - 1| ≤ s + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum_rpow : |s - 1| ^ r ≤ (s + 1) ^ (1 : ℝ) :=
    (Real.rpow_le_rpow (abs_nonneg _) hnum_le hr0.le).trans
      (Real.rpow_le_rpow_of_exponent_le hs1 hr1)
  have hfrac : |s - 1| ^ r / (s + 1) ^ (r / 2) ≤ 1 + s := by
    calc |s - 1| ^ r / (s + 1) ^ (r / 2)
        ≤ |s - 1| ^ r := div_le_self (Real.rpow_nonneg (abs_nonneg _) r) hden_ge1
      _ ≤ (s + 1) ^ (1 : ℝ) := hnum_rpow
      _ = 1 + s := by rw [Real.rpow_one, add_comm]
  have habs_s : |f s| ≤ |f s - f 1| + |f 1| := by
    simpa [sub_add_cancel] using abs_add_le (f s - f 1) (f 1)
  have hKmul : K * (|s - 1| ^ r / (s + 1) ^ (r / 2)) ≤ K * (1 + s) :=
    mul_le_mul_of_nonneg_left hfrac hK
  have hf1mul : |f 1| ≤ |f 1| * (1 + s) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have h0_le : 0 ≤ 1 + s := by linarith
  rw [Real.rpow_one]
  linarith [show (K + |f 1| + 1) * (1 + s) = K * (1 + s) + |f 1| * (1 + s) + (1 + s) by ring]

/-- Pointwise convergence rate in the Szász Lipschitz-type class $Lip_{\mathcal{K}}^*$
(Theorem 3.1 of `arXiv:2503.02243v1`): for $n \ge 2$, $0 < r \le 1$, $\mathcal{K} \ge 0$,
$f \in Lip_{\mathcal{K}}^*$, and $x > 0$,
$$|\tilde{\mathcal{B}}_n(f; x) - f(x)| \le \frac{\mathcal{K}}{x^{r/2}}
  \left(\tilde{\mathcal{B}}_n((s - x)^2; x)\right)^{r/2}.$$ -/
theorem abs_boasBuckDurrmeyerOp_sub_le_of_memSzaszLipschitz (B : BoasBuckSetup)
    {n : ℕ} (hn : 2 ≤ n) {r K : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hf : MemSzaszLipschitz r K f) {x : ℝ} (hx : 0 < x) :
    |boasBuckDurrmeyerOp B n f x - f x| ≤
      (K / x ^ (r / 2)) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x) ^ (r / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hx0 : 0 ≤ x := hx.le
  have h1n : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hadm_f : DurrmeyerAdmissible n f :=
    (hf.memPolyGrowth hr0 hr1 hK).durrmeyerAdmissible zero_lt_one h1n
  have hadm_fx : DurrmeyerAdmissible n (fun _ : ℝ ↦ f x) := durrmeyerAdmissible_const n (f x)
  have hadm_q : DurrmeyerAdmissible n (fun s : ℝ ↦ (s - x) ^ 2) :=
    durrmeyerAdmissible_central_two hn x
  have hadm_qα : DurrmeyerAdmissible n (fun s : ℝ ↦ ((s - x) ^ 2) ^ (r / 2)) :=
    durrmeyerAdmissible_rpow hadm_q (fun s _ ↦ sq_nonneg _) (by positivity) (by linarith)
  have hx_rpow_pos : 0 < x ^ (r / 2) := Real.rpow_pos_of_pos hx (r / 2)
  have hpt : ∀ s : ℝ, 0 ≤ s →
      |f s - f x| ≤ (K / x ^ (r / 2)) * ((s - x) ^ 2) ^ (r / 2) := fun s hs ↦ by
    have hden : x ^ (r / 2) ≤ (s + x) ^ (r / 2) :=
      Real.rpow_le_rpow hx0 (by linarith) (by positivity)
    have hnum : |s - x| ^ r = ((s - x) ^ 2) ^ (r / 2) := by
      rw [← sq_abs (s - x), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    calc |f s - f x|
        ≤ K * (|s - x| ^ r / (s + x) ^ (r / 2)) := hf.2 x hx s hs
      _ ≤ K * (|s - x| ^ r / x ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) r) hx_rpow_pos hden) hK
      _ = (K / x ^ (r / 2)) * ((s - x) ^ 2) ^ (r / 2) := by rw [hnum]; ring
  have habs_le := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_f.sub hadm_fx) hx0
  rw [boasBuckDurrmeyerOp_sub B hadm_f hadm_fx hx0,
    boasBuckDurrmeyerOp_const_val B hn1 (f x) hx0] at habs_le
  have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_f.sub hadm_fx).abs
    (hadm_qα.const_mul (K / x ^ (r / 2))) hx0 hpt
  rw [boasBuckDurrmeyerOp_const_mul B (K / x ^ (r / 2)) hadm_qα hx0] at hmono
  have hrpow : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ ((s - x) ^ 2) ^ (r / 2)) x ≤
      (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x) ^ (r / 2) :=
    boasBuckDurrmeyerOp_rpow_le B hn1 hadm_q (fun _ _ ↦ sq_nonneg _)
      (by positivity) (by linarith) hx0
  exact (habs_le.trans hmono).trans
    (mul_le_mul_of_nonneg_left hrpow (div_nonneg hK hx_rpow_pos.le))

/-! ### Modulus of Continuity Theorem 3.2 and Section 3 Erratum -/

/-- Modulus-of-continuity convergence rate (Theorem 3.2 of `arXiv:2503.02243v1`, repairing
the omitted $- f(x)$ in line 201): for every bounded continuous function $f$ on $[0, \infty)$,
$n \ge 2$, and $x \ge 0$,
$$|\tilde{\mathcal{B}}_n(f; x) - f(x)| \le
  2\,\varpi\!\left(f; \sqrt{\tilde{\mathcal{B}}_n((s - x)^2; x)}\right).$$ -/
theorem abs_boasBuckDurrmeyerOp_sub_le_modulusOfContinuity (B : BoasBuckSetup)
    {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : Bornology.IsBounded (f '' Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    |boasBuckDurrmeyerOp B n f x - f x| ≤
      2 * Metric.modulusOfContinuityOn f (Ici 0)
        (Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x)) := by
  have hn1 : 1 ≤ n := by omega
  have hadm_f := durrmeyerAdmissible_of_continuousOn_isBounded n hf_cont hf_bdd
  have hadm_fx : DurrmeyerAdmissible n (fun _ : ℝ ↦ f x) := durrmeyerAdmissible_const n (f x)
  have hadm_q : DurrmeyerAdmissible n (fun s : ℝ ↦ (s - x) ^ 2) :=
    durrmeyerAdmissible_central_two hn x
  set μ₂ : ℝ := boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x
  have hμ₂_nn : 0 ≤ μ₂ := boasBuckDurrmeyerOp_nonneg B hn1 hx fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hμ₂_nn with hμ₂_zero | hμ₂_pos
  · rw [← hμ₂_zero, Real.sqrt_zero, Metric.modulusOfContinuityOn_of_nonpos _ _ le_rfl, mul_zero]
    have hq_rep := (integrableOn_durrmeyerKernel_mul_and_fubini B hn1 hadm_q hx).2
    change μ₂ = _ at hq_rep
    rw [← hμ₂_zero] at hq_rep
    set c₀ : ℝ := B.boasBuckPoly 0 ((n : ℝ) * x) / (B.S 1 * B.ξ (B.quadArg n x))
    have hc₀_nn : 0 ≤ c₀ :=
      div_nonneg (B.boasBuckPoly_nonneg (mul_nonneg (Nat.cast_nonneg n) hx))
        (B.denom_pos hn1 hx).le
    have hpt0_nn : 0 ≤ c₀ * (0 - x) ^ 2 := mul_nonneg hc₀_nn (sq_nonneg _)
    have hint_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * (s - x) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (durrmeyerKernel_nonneg B hn1 hx (mem_Ioi.mp hs).le) (sq_nonneg _)
    have hpt0_eq : c₀ * (0 - x) ^ 2 = 0 := by linarith
    have hint_eq : ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * (s - x) ^ 2 = 0 := by linarith
    have hc₀_f : c₀ * (f 0 - f x) = 0 := by
      rcases mul_eq_zero.mp hpt0_eq with hc0 | hx0_sq
      · rw [hc0, zero_mul]
      · have hx0 : x = 0 := by
          have : 0 - x = 0 := sq_eq_zero_iff.mp hx0_sq
          linarith
        rw [hx0, sub_self, mul_zero]
    have hint_q := (integrableOn_durrmeyerKernel_mul_and_fubini B hn1 hadm_q hx).1
    have hae_nonneg : (0 : ℝ → ℝ) ≤ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
        fun s : ℝ ↦ durrmeyerKernel B n x s * (s - x) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (durrmeyerKernel_nonneg B hn1 hx (mem_Ioi.mp hs).le) (sq_nonneg _)
    have hae_q : ∀ᵐ s ∂Measure.restrict volume (Ioi (0 : ℝ)),
        durrmeyerKernel B n x s * (s - x) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_q).mp hint_eq
    have hae_ne : ∀ᵐ s ∂Measure.restrict volume (Ioi (0 : ℝ)), s ≠ x :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hae_f : ∀ᵐ s ∂Measure.restrict volume (Ioi (0 : ℝ)),
        durrmeyerKernel B n x s * (f s - f x) = 0 := by
      filter_upwards [hae_q, hae_ne] with s hq hsx
      have hsq_ne : (s - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hsx)
      have hk0 : durrmeyerKernel B n x s = 0 := (mul_eq_zero.mp hq).resolve_right hsq_ne
      rw [hk0, zero_mul]
    have hint_f_eq : ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * (f s - f x) = 0 := by
      rw [MeasureTheory.integral_congr_ae hae_f, integral_zero]
    have hf_rep := (integrableOn_durrmeyerKernel_mul_and_fubini B hn1 (hadm_f.sub hadm_fx) hx).2
    rw [boasBuckDurrmeyerOp_sub B hadm_f hadm_fx hx,
      boasBuckDurrmeyerOp_const_val B hn1 (f x) hx] at hf_rep
    change boasBuckDurrmeyerOp B n f x - f x =
      c₀ * (f 0 - f x) + ∫ s in Ioi (0 : ℝ), durrmeyerKernel B n x s * (f s - f x) at hf_rep
    rw [hf_rep, hc₀_f, hint_f_eq, add_zero, abs_zero]
  · set δ : ℝ := Real.sqrt μ₂
    have hδ : 0 < δ := Real.sqrt_pos.mpr hμ₂_pos
    set ω : ℝ := Metric.modulusOfContinuityOn f (Ici 0) δ
    have hω_nn : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg f (Ici 0) δ
    have hadm_abs : DurrmeyerAdmissible n (fun s : ℝ ↦ |s - x|) :=
      ((durrmeyerAdmissible_id hn1).sub (durrmeyerAdmissible_const n x)).abs
    have h1_adm : DurrmeyerAdmissible n (fun _ : ℝ ↦ (1 : ℝ) ^ 2) := by
      simpa using durrmeyerAdmissible_const n 1
    have hcs := boasBuckDurrmeyerOp_mul_sq_le B hn1 hadm_abs.1 aestronglyMeasurable_const
      (by simpa [sq_abs] using hadm_q) h1_adm hx
    simp only [mul_one, sq_abs] at hcs
    rw [show (fun _ : ℝ ↦ (1 : ℝ) ^ 2) = fun _ : ℝ ↦ (1 : ℝ) by ext; norm_num,
      boasBuckDurrmeyerOp_one B hn1 hx, mul_one] at hcs
    have habs_op_le : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x ≤ δ :=
      Real.le_sqrt_of_sq_le hcs
    have hpt : ∀ s : ℝ, 0 ≤ s → |f s - f x| ≤ ω + (ω / δ) * |s - x| := fun s hs ↦ by
      have hb := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
        (convex_Ici (0 : ℝ)) hf_bdd hs hx hδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
      calc |f s - f x| ≤ (1 + |s - x| / δ) * ω := hb
        _ = ω + (ω / δ) * |s - x| := by ring
    have hadm_rhs := (durrmeyerAdmissible_const n ω).add (hadm_abs.const_mul (ω / δ))
    have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_f.sub hadm_fx).abs hadm_rhs hx hpt
    rw [boasBuckDurrmeyerOp_add B (durrmeyerAdmissible_const n ω) (hadm_abs.const_mul (ω / δ)) hx,
      boasBuckDurrmeyerOp_const_val B hn1 ω hx,
      boasBuckDurrmeyerOp_const_mul B (ω / δ) hadm_abs hx] at hmono
    have habs_le := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_f.sub hadm_fx) hx
    rw [boasBuckDurrmeyerOp_sub B hadm_f hadm_fx hx,
      boasBuckDurrmeyerOp_const_val B hn1 (f x) hx] at habs_le
    calc |boasBuckDurrmeyerOp B n f x - f x|
        ≤ ω + (ω / δ) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x := habs_le.trans hmono
      _ ≤ ω + (ω / δ) * δ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left habs_op_le (div_nonneg hω_nn hδ.le))
      _ = 2 * ω := by field_simp [hδ.ne']; ring

/-- Erratum counterexample for Section 3, Theorem 3.2, line 201 (`arXiv:2503.02243v1`): for the
constant function $f(s) = 1$, $\tilde{\mathcal{B}}_n(1; x) = 1$ on `canonicalBoasBuckSetup` while
$2\,\varpi(1; \sqrt{\tilde{\mathcal{B}}_n((s - x)^2; x)}) = 0$, refuting the printed inequality
$|\tilde{\mathcal{B}}_n(f; x)| \le 2\,\varpi(f; \sqrt{\tilde{\mathcal{B}}_n((s - x)^2; x)})$
which omitted $- f(x)$. -/
theorem erratum_theorem3_2_missing_sub_fx {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun _ : ℝ ↦ (1 : ℝ)) x = 1 ∧
      2 * Metric.modulusOfContinuityOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0)
        (Real.sqrt (boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - x) ^ 2) x)) =
        0 ∧
      ¬ (|boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun _ : ℝ ↦ (1 : ℝ)) x| ≤
        2 * Metric.modulusOfContinuityOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0)
          (Real.sqrt (boasBuckDurrmeyerOp canonicalBoasBuckSetup n
            (fun s : ℝ ↦ (s - x) ^ 2) x))) := by
  have hop := boasBuckDurrmeyerOp_one canonicalBoasBuckSetup hn hx
  have hmod :
      2 * Metric.modulusOfContinuityOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0)
        (Real.sqrt (boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - x) ^ 2) x)) =
        0 := by
    rw [Metric.modulusOfContinuityOn_const, mul_zero]
  refine ⟨hop, hmod, fun hle ↦ ?_⟩
  rw [hop, hmod, abs_one] at hle
  linarith

end Papers.arxiv_2503_02243
