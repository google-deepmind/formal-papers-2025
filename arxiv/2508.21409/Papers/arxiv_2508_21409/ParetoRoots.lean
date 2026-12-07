module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.ParetoSetup

/-!
# Inflection Point $\Phi(t)$ and Existence, Uniqueness, and Ordering of $t_c'' < t_c' < t_c$

Formalization of the root characterization, ordering (`\ref{e12}`–`\ref{e14}`), and
inflection-point representation (`\ref{e31}`, `\ref{e110}`–`\ref{e112}`) for the annealed Potts
model with Pareto vertex weights ($\tau \ge 4$, $q > 2$).

## Main declarations

* `deriv_deriv_paretoK_eq_paretoPhi`: identity
  $\mathcal{K}''(t) = -\frac{1}{2}(q - 1)(\tau - 2) t^{\tau - 3} \Phi(t)$ for $t > 0$ (`\ref{e31}`).
* `paretoTcDoublePrime_spec`, `paretoTcPrime_spec`, `paretoTc_spec`: existence, uniqueness, and
  positivity of $t_c''$, $t_c'$, and $t_c$.
* `paretoTcDoublePrime_lt_paretoTcPrime`, `paretoTcPrime_lt_paretoTc`: strict ordering
  $0 < t_c'' < t_c' < t_c$ (`\ref{e12}`–`\ref{e14}`).
* `deriv_deriv_paretoK_neg_iff`, `deriv_paretoK_neg_iff`, `paretoK_neg_iff`: sign characterizations
  of $\mathcal{K}''$, $\mathcal{K}'$, and $\mathcal{K}$ on $(0, \infty)$ (`\ref{e12}`–`\ref{e14}`).

## Source correspondence

* `2026juliArxiv.tex` (`arXiv:2508.21409v3`), Section 1
  (`\ref{e12}`–`\ref{e14}`), Section 3 (`\ref{e31}`), and Section 7 (`\ref{e110}`–`\ref{e112}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Sign and Tail Bounds for $a(x)$ and $\Phi(t)$ (`\ref{e31}`, `\ref{e110}`–`\ref{e112}`) -/

private lemma phiIntegrand_factor (q x : ℝ) :
    phiIntegrand q x = Real.exp x * ((q - 1) - Real.exp x) / (Real.exp x + q - 1) ^ 3 := by
  rw [phiIntegrand_def]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  rw [h2x]
  ring

/-- Sign of $a(x)$ for $0 \le x < \ln(q - 1)$ (`\ref{e112}`). -/
theorem phiIntegrand_pos {q x : ℝ} (hq : 2 < q) (hx : x < Real.log (q - 1)) :
    0 < phiIntegrand q x := by
  rw [phiIntegrand_factor]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hlt : Real.exp x < q - 1 := by
    simpa [Real.exp_log (by linarith : 0 < q - 1)] using Real.exp_lt_exp.mpr hx
  have hden : 0 < Real.exp x + q - 1 := by linarith
  exact div_pos (mul_pos hexp (by linarith)) (pow_pos hden 3)

/-- Vanishing of $a(x)$ at $x = \ln(q - 1)$ (`\ref{e112}`). -/
@[simp]
theorem phiIntegrand_log_sub_one {q : ℝ} (hq : 2 < q) :
    phiIntegrand q (Real.log (q - 1)) = 0 := by
  rw [phiIntegrand_factor, Real.exp_log (by linarith : 0 < q - 1)]
  simp

/-- Sign of $a(x)$ for $x > \ln(q - 1)$ (`\ref{e112}`). -/
theorem phiIntegrand_neg {q x : ℝ} (hq : 2 < q) (hx : Real.log (q - 1) < x) :
    phiIntegrand q x < 0 := by
  rw [phiIntegrand_factor]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hgt : q - 1 < Real.exp x := by
    simpa [Real.exp_log (by linarith : 0 < q - 1)] using Real.exp_lt_exp.mpr hx
  have hden : 0 < Real.exp x + q - 1 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hexp (by linarith)) (pow_pos hden 3)

/-- Exponential decay bound $|a(x)| \le e^{-x}$ for $q > 2$. -/
theorem abs_phiIntegrand_le_exp_neg {q x : ℝ} (hq : 2 < q) :
    |phiIntegrand q x| ≤ Real.exp (-x) := by
  rw [phiIntegrand_def]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hden : 0 < Real.exp x + q - 1 := by linarith
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  rw [abs_div, abs_of_pos (pow_pos hden 3)]
  have hnum : |(q - 1) * Real.exp x - Real.exp (2 * x)| ≤
      Real.exp x * (Real.exp x + q - 1) := by
    calc
      |(q - 1) * Real.exp x - Real.exp (2 * x)|
        ≤ |(q - 1) * Real.exp x| + |Real.exp (2 * x)| := abs_sub _ _
      _ = (q - 1) * Real.exp x + Real.exp x * Real.exp x := by
          rw [abs_of_pos (mul_pos (by linarith) hexp), abs_of_pos (Real.exp_pos _), h2x]
      _ = Real.exp x * (Real.exp x + q - 1) := by ring
  calc
    |(q - 1) * Real.exp x - Real.exp (2 * x)| / (Real.exp x + q - 1) ^ 3
      ≤ (Real.exp x * (Real.exp x + q - 1)) / (Real.exp x + q - 1) ^ 3 := by gcongr
    _ = Real.exp x / (Real.exp x + q - 1) ^ 2 := by
        have hden0 : Real.exp x + q - 1 ≠ 0 := hden.ne'
        field_simp
    _ ≤ Real.exp x / (Real.exp x) ^ 2 := by gcongr; linarith
    _ = Real.exp (-x) := by
        rw [Real.exp_neg, sq]
        have hexp0 : Real.exp x ≠ 0 := hexp.ne'
        field_simp

/-- Integrability of the $\Phi(t)$ integrand on $(t, \infty)$ for $\tau \ge 4$, $q > 2$, $t > 0$. -/
theorem integrableOn_paretoPhi {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    IntegrableOn (fun x ↦ x ^ (-τ + 3) * phiIntegrand q x) (Ioi t) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ t ^ (-τ + 3) * Real.exp (-x)) (Ioi t) :=
    (integrableOn_exp_neg_Ioi t).const_mul _
  have hmeas : Measurable (fun x : ℝ ↦ x ^ (-τ + 3) * phiIntegrand q x) := by
    simp only [phiIntegrand_def]
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hpow : x ^ (-τ + 3) ≤ t ^ (-τ + 3) :=
    Real.rpow_le_rpow_of_nonpos ht (le_of_lt (mem_Ioi.mp hx)) (by linarith)
  exact mul_le_mul hpow (abs_phiIntegrand_le_exp_neg hq) (abs_nonneg _)
    (Real.rpow_nonneg ht.le _)

/-- Tail bound $|\Phi(t)| \le t^{-\tau + 3} e^{-t}$ for $\tau \ge 4$, $q > 2$, $t > 0$. -/
theorem abs_paretoPhi_le {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    |paretoPhi τ q t| ≤ t ^ (-τ + 3) * Real.exp (-t) := by
  rw [paretoPhi_def]
  calc
    |∫ x in Ioi t, x ^ (-τ + 3) * phiIntegrand q x|
      = ‖∫ x in Ioi t, x ^ (-τ + 3) * phiIntegrand q x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Ioi t, ‖x ^ (-τ + 3) * phiIntegrand q x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi t, t ^ (-τ + 3) * Real.exp (-x) := by
        refine setIntegral_mono_on (integrableOn_paretoPhi hτ hq ht).norm
          ((integrableOn_exp_neg_Ioi t).const_mul _) measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        have hpow : x ^ (-τ + 3) ≤ t ^ (-τ + 3) :=
          Real.rpow_le_rpow_of_nonpos ht (le_of_lt (mem_Ioi.mp hx)) (by linarith)
        exact mul_le_mul hpow (abs_phiIntegrand_le_exp_neg hq) (abs_nonneg _)
          (Real.rpow_nonneg ht.le _)
    _ = t ^ (-τ + 3) * Real.exp (-t) := by
        rw [integral_const_mul, integral_exp_neg_Ioi]

/-- Derivative of $\Phi(t)$ for $t > 0$: $\Phi'(t) = -t^{-\tau + 3} a(t)$ (`\ref{e31}`). -/
theorem hasDerivAt_paretoPhi {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (paretoPhi τ q) (-(t ^ (-τ + 3) * phiIntegrand q t)) t := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-τ + 3) * phiIntegrand q x
  have ht2 : 0 < t / 2 := half_pos ht
  have hint_half : IntegrableOn g (Ioi (t / 2)) := integrableOn_paretoPhi hτ hq ht2
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact fun x hx ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (mem_Ioi.mp hx).ne')).continuousWithinAt
    · refine ContinuousOn.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro x _
        have hexp : 0 < Real.exp x := Real.exp_pos x
        exact pow_ne_zero 3 (by linarith)
  have heq : paretoPhi τ q =ᶠ[𝓝 t]
      fun x ↦ (∫ s in Ioi (t / 2), g s) - (∫ s in (t / 2)..x, g s) := by
    filter_upwards [Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < t + 1)] with x hx
    have hsplit : Ioi (t / 2) = Ioc (t / 2) x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx.1.le).symm
    have hint_all := hint_half
    rw [hsplit] at hint_all
    have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set subset_union_left) (hint_all.mono_set subset_union_right)
    rw [← hsplit] at hunion
    have h1 : ∫ s in Ioc (t / 2) x, g s = ∫ s in (t / 2)..x, g s :=
      (intervalIntegral.integral_of_le hx.1.le).symm
    rw [paretoPhi_def]
    dsimp only [g] at hunion ⊢
    linarith
  have hint_t : IntervalIntegrable g volume (t / 2) t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hint_half.mono_set (Ioc_subset_Ioi_self)
  have hcont_t : ContinuousAt g t := hg_cont.continuousAt (Ioi_mem_nhds ht)
  have hmeas_t : StronglyMeasurableAtFilter g (𝓝 t) := by
    refine ⟨Ioi (0 : ℝ), Ioi_mem_nhds ht, ?_⟩
    dsimp only [g]
    simp only [phiIntegrand_def]
    fun_prop
  have hd : HasDerivAt (fun x ↦ (∫ s in Ioi (t / 2), g s) - (∫ s in (t / 2)..x, g s))
      (0 - g t) t :=
    (hasDerivAt_const t _).sub
      (intervalIntegral.integral_hasDerivAt_right hint_t hmeas_t hcont_t)
  convert hd.congr_of_eventuallyEq heq using 1
  ring

/-! ### Connection Between $\mathcal{K}''(t)$ and $\Phi(t)$
(`\ref{e18}`, `\ref{e31}`, `\ref{e110}`) -/

private noncomputable def paretoK2Bracket (τ q t : ℝ) : ℝ :=
  t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
    (τ - 2) * (τ - 3) * paretoD τ q t

private lemma hasDerivAt_paretoK2Bracket {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (paretoK2Bracket τ q)
      (((τ - 2) / t) * paretoK2Bracket τ q t + t * phiIntegrand q t) t := by
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hden : Real.exp t + q - 1 ≠ 0 := by linarith
  have hden2 : (Real.exp t + q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hden_deriv : HasDerivAt (fun s ↦ Real.exp s + q - 1) (Real.exp t) t := by
    convert (Real.hasDerivAt_exp t).add_const (q - 1) using 1
    ext s
    ring
  have h1 : HasDerivAt (fun s ↦ s * Real.exp s / (Real.exp s + q - 1) ^ 2)
      (((1 * Real.exp t + t * Real.exp t) * (Real.exp t + q - 1) ^ 2 -
        (t * Real.exp t) * (2 * (Real.exp t + q - 1) ^ 1 * Real.exp t)) /
        ((Real.exp t + q - 1) ^ 2) ^ 2) t :=
    ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).div (hden_deriv.pow 2) hden2
  have h2 : HasDerivAt (fun s ↦ (τ - 3) / (Real.exp s + q - 1))
      (-((τ - 3) * Real.exp t / (Real.exp t + q - 1) ^ 2)) t := by
    have hd := (hden_deriv.inv hden).const_mul (τ - 3)
    convert hd using 1
    · ext s
      simp [div_eq_mul_inv]
    · ring
  have h3 : HasDerivAt (fun s ↦ (τ - 2) * (τ - 3) * paretoD τ q s)
      ((τ - 2) * (τ - 3) * (((τ - 2) / t) * paretoD τ q t -
        1 / (t * (Real.exp t + q - 1)))) t :=
    (hasDerivAt_paretoD (by linarith) hq ht).const_mul ((τ - 2) * (τ - 3))
  have htot := (h1.sub h2).add h3
  convert htot using 1
  · rfl
  · dsimp only [paretoK2Bracket]
    rw [phiIntegrand_def]
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [two_mul, Real.exp_add]
    have ht0 : t ≠ 0 := ht.ne'
    rw [h2t]
    field_simp
    ring

private lemma paretoK2Bracket_eq_neg_rpow_mul_paretoPhi {τ q t : ℝ}
    (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    paretoK2Bracket τ q t = -(t ^ (τ - 2) * paretoPhi τ q t) := by
  let diff : ℝ → ℝ := fun s ↦ paretoK2Bracket τ q s + s ^ (τ - 2) * paretoPhi τ q s
  let quot : ℝ → ℝ := fun s ↦ s ^ (-(τ - 2)) * diff s
  have hquot_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt quot 0 s := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hpow1 : HasDerivAt (fun x ↦ x ^ (τ - 2)) ((τ - 2) * s ^ (τ - 2 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
    have hdiff : HasDerivAt diff (((τ - 2) / s) * diff s) s := by
      have hd := (hasDerivAt_paretoK2Bracket hτ hq hs0).add
        (hpow1.mul (hasDerivAt_paretoPhi hτ hq hs0))
      convert hd using 1
      dsimp [diff]
      have hp1 : s ^ (τ - 2 - 1) * s = s ^ (τ - 2) := by
        calc
          s ^ (τ - 2 - 1) * s = s ^ (τ - 2 - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = s ^ (τ - 2) := by rw [← Real.rpow_add hs0]; congr 1; ring
      have hp2 : s ^ (τ - 2) * s ^ (-τ + 3) = s := by
        calc
          s ^ (τ - 2) * s ^ (-τ + 3) = s ^ ((τ - 2) + (-τ + 3)) :=
            (Real.rpow_add hs0 _ _).symm
          _ = s ^ (1 : ℝ) := by congr 1; ring
          _ = s := Real.rpow_one s
      symm
      calc
        ((τ - 2) / s) * paretoK2Bracket τ q s + s * phiIntegrand q s +
            ((τ - 2) * s ^ (τ - 2 - 1) * paretoPhi τ q s +
              s ^ (τ - 2) * -(s ^ (-τ + 3) * phiIntegrand q s))
          = ((τ - 2) / s) * paretoK2Bracket τ q s +
              ((τ - 2) / s) * (s ^ (τ - 2 - 1) * s) * paretoPhi τ q s +
              (s - s ^ (τ - 2) * s ^ (-τ + 3)) * phiIntegrand q s := by
            have hs_ne : s ≠ 0 := hs0.ne'
            field_simp
            ring
        _ = ((τ - 2) / s) * (paretoK2Bracket τ q s + s ^ (τ - 2) * paretoPhi τ q s) := by
            rw [hp1, hp2]
            ring
    have hpow2 : HasDerivAt (fun x ↦ x ^ (-(τ - 2))) ((-(τ - 2)) * s ^ (-(τ - 2) - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
    have hq_hd := hpow2.mul hdiff
    convert hq_hd using 1
    have hp3 : s ^ (-(τ - 2) - 1) * s = s ^ (-(τ - 2)) := by
      calc
        s ^ (-(τ - 2) - 1) * s = s ^ (-(τ - 2) - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(τ - 2)) := by rw [← Real.rpow_add hs0]; congr 1; ring
    have hs_ne : s ≠ 0 := hs0.ne'
    calc
      0 = -(τ - 2) / s * (s ^ (-(τ - 2) - 1) * s) * diff s +
          s ^ (-(τ - 2)) * (((τ - 2) / s) * diff s) := by
        rw [hp3]
        ring
      _ = -(τ - 2) * s ^ (-(τ - 2) - 1) * diff s +
          s ^ (-(τ - 2)) * (((τ - 2) / s) * diff s) := by
        field_simp
  have hquot_const : ∀ u ≥ t, quot u = quot t := by
    intro u hu
    have hdiff_on : ∀ x ∈ uIcc t u, HasDerivAt quot 0 x := by
      intro x hx
      rw [uIcc_of_le hu] at hx
      exact hquot_deriv x (lt_of_lt_of_le ht hx.1)
    have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on
      (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hint0
    exact sub_eq_zero.mp hint0.symm
  have hquot_tendsto : Tendsto quot atTop (𝓝 0) := by
    have hbound : ∀ᶠ u in atTop, |quot u| ≤
        u ^ (-(τ - 2)) * (u * Real.exp (-u) + (τ - 3) * Real.exp (-u) +
          (τ - 2) * (τ - 3) * (Real.exp (-u) / (τ - 2))) + u * Real.exp (-u) := by
      filter_upwards [eventually_gt_atTop (max t 1)] with u hu
      have hu1 : 1 < u := lt_of_le_of_lt (le_max_right t 1) hu
      have hu0 : 0 < u := by linarith
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hden : 0 < Real.exp u + q - 1 := by linarith
      have hle_den : Real.exp u ≤ Real.exp u + q - 1 := by linarith
      have hτ2_nonneg : 0 ≤ τ - 2 := by linarith
      have hτ3_nonneg : 0 ≤ τ - 3 := by linarith
      have hexp_τ2 : 0 < Real.exp u * (τ - 2) := mul_pos hexp (by linarith)
      have hterm1 : |u * Real.exp u / (Real.exp u + q - 1) ^ 2| ≤ u * Real.exp (-u) := by
        rw [abs_of_pos (div_pos (mul_pos hu0 hexp) (pow_pos hden 2))]
        calc
          u * Real.exp u / (Real.exp u + q - 1) ^ 2
            ≤ u * Real.exp u / (Real.exp u) ^ 2 := by gcongr
          _ = u * Real.exp (-u) := by
              rw [Real.exp_neg, sq]
              have hexp0 : Real.exp u ≠ 0 := hexp.ne'
              field_simp
      have hterm2 : |(τ - 3) / (Real.exp u + q - 1)| ≤ (τ - 3) * Real.exp (-u) := by
        rw [abs_of_pos (div_pos (by linarith) hden)]
        calc
          (τ - 3) / (Real.exp u + q - 1)
            ≤ (τ - 3) / Real.exp u := by gcongr
          _ = (τ - 3) * Real.exp (-u) := by rw [Real.exp_neg, div_eq_mul_inv]
      have hterm3 : |(τ - 2) * (τ - 3) * paretoD τ q u| ≤
          (τ - 2) * (τ - 3) * (Real.exp (-u) / (τ - 2)) := by
        have hd_pos := paretoD_pos (by linarith : 2 < τ) hq hu0.le
        have hpos_c : 0 < (τ - 2) * (τ - 3) := by
          have : 0 < τ - 2 := by linarith
          have : 0 < τ - 3 := by linarith
          positivity
        rw [abs_of_pos (mul_pos hpos_c hd_pos)]
        gcongr
        calc
          paretoD τ q u ≤ 1 / ((Real.exp u + q - 1) * (τ - 2)) :=
            (paretoD_lt_inv (by linarith : 2 < τ) hq hu0).le
          _ ≤ 1 / (Real.exp u * (τ - 2)) := by gcongr
          _ = Real.exp (-u) / (τ - 2) := by
              rw [Real.exp_neg]
              have hτ2 : τ - 2 ≠ 0 := by linarith
              field_simp
      have hterm4 : |u ^ (-(τ - 2)) * (u ^ (τ - 2) * paretoPhi τ q u)| ≤ u * Real.exp (-u) := by
        have hcancel : u ^ (-(τ - 2)) * u ^ (τ - 2) = 1 := by
          rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
        calc
          |u ^ (-(τ - 2)) * (u ^ (τ - 2) * paretoPhi τ q u)|
            = |(u ^ (-(τ - 2)) * u ^ (τ - 2)) * paretoPhi τ q u| := by ring_nf
          _ = |paretoPhi τ q u| := by rw [hcancel, one_mul]
          _ ≤ u ^ (-τ + 3) * Real.exp (-u) := abs_paretoPhi_le hτ hq hu0
          _ ≤ u ^ (1 : ℝ) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)) (Real.exp_nonneg _)
          _ = u * Real.exp (-u) := by rw [Real.rpow_one]
      dsimp [quot, diff, paretoK2Bracket]
      calc
        |u ^ (-(τ - 2)) * (u * Real.exp u / (Real.exp u + q - 1) ^ 2 -
            (τ - 3) / (Real.exp u + q - 1) + (τ - 2) * (τ - 3) * paretoD τ q u +
            u ^ (τ - 2) * paretoPhi τ q u)|
          = |u ^ (-(τ - 2)) * (u * Real.exp u / (Real.exp u + q - 1) ^ 2 -
              (τ - 3) / (Real.exp u + q - 1) + (τ - 2) * (τ - 3) * paretoD τ q u) +
              u ^ (-(τ - 2)) * (u ^ (τ - 2) * paretoPhi τ q u)| := by ring_nf
        _ ≤ |u ^ (-(τ - 2)) * (u * Real.exp u / (Real.exp u + q - 1) ^ 2 -
              (τ - 3) / (Real.exp u + q - 1) + (τ - 2) * (τ - 3) * paretoD τ q u)| +
              |u ^ (-(τ - 2)) * (u ^ (τ - 2) * paretoPhi τ q u)| := abs_add_le _ _
        _ = u ^ (-(τ - 2)) * |u * Real.exp u / (Real.exp u + q - 1) ^ 2 -
              (τ - 3) / (Real.exp u + q - 1) + (τ - 2) * (τ - 3) * paretoD τ q u| +
              |u ^ (-(τ - 2)) * (u ^ (τ - 2) * paretoPhi τ q u)| := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
        _ ≤ u ^ (-(τ - 2)) * (u * Real.exp (-u) + (τ - 3) * Real.exp (-u) +
              (τ - 2) * (τ - 3) * (Real.exp (-u) / (τ - 2))) + u * Real.exp (-u) := by
            have habs3 : |u * Real.exp u / (Real.exp u + q - 1) ^ 2 -
                (τ - 3) / (Real.exp u + q - 1) + (τ - 2) * (τ - 3) * paretoD τ q u| ≤
                |u * Real.exp u / (Real.exp u + q - 1) ^ 2| +
                  |(τ - 3) / (Real.exp u + q - 1)| + |(τ - 2) * (τ - 3) * paretoD τ q u| :=
              (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
            have hpow_nonneg : 0 ≤ u ^ (-(τ - 2)) := Real.rpow_nonneg hu0.le _
            nlinarith
    have hlim_rhs : Tendsto (fun u : ℝ ↦
        u ^ (-(τ - 2)) * (u * Real.exp (-u) + (τ - 3) * Real.exp (-u) +
          (τ - 2) * (τ - 3) * (Real.exp (-u) / (τ - 2))) + u * Real.exp (-u)) atTop (𝓝 0) := by
      have h_ue : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by simp
      have h_e : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have h_pow : Tendsto (fun u : ℝ ↦ u ^ (-(τ - 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < τ - 2)
      have h_mid : Tendsto (fun u : ℝ ↦ u * Real.exp (-u) + (τ - 3) * Real.exp (-u) +
          (τ - 2) * (τ - 3) * (Real.exp (-u) / (τ - 2))) atTop (𝓝 0) := by
        simpa using (h_ue.add (h_e.const_mul (τ - 3))).add
          ((h_e.div_const (τ - 2)).const_mul ((τ - 2) * (τ - 3)))
      simpa using (h_pow.mul h_mid).add h_ue
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · simpa [Real.norm_eq_abs] using hbound
  have hconst_tendsto : Tendsto (fun _ : ℝ ↦ quot t) atTop (𝓝 0) :=
    hquot_tendsto.congr'
      (by filter_upwards [eventually_ge_atTop t] with u hu; exact hquot_const u hu)
  have hquot_eq : quot t = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  dsimp [quot, diff] at hquot_eq
  have hpow_ne : t ^ (-(τ - 2)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hdiff0 : paretoK2Bracket τ q t + t ^ (τ - 2) * paretoPhi τ q t = 0 :=
    (mul_eq_zero.mp hquot_eq).resolve_left hpow_ne
  linarith

/-- Second derivative of $\mathcal{K}(t)$ expressed via $\Phi(t)$ (`\ref{e31}`, `\ref{e110}`):
$$\mathcal{K}''(t) = -\frac{1}{2}(q - 1)(\tau - 2) t^{\tau - 3} \Phi(t), \qquad t > 0.$$ -/
theorem hasDerivAt_deriv_paretoK_eq_paretoPhi {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (deriv (annealedK (paretoWeightMeasure τ) q))
      (-(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) * paretoPhi τ q t) t := by
  have hd := hasDerivAt_deriv_paretoK hτ hq ht
  change HasDerivAt (deriv (annealedK (paretoWeightMeasure τ) q))
    (((q - 1) * (τ - 2) / (2 * t)) * paretoK2Bracket τ q t) t at hd
  rw [paretoK2Bracket_eq_neg_rpow_mul_paretoPhi hτ hq ht] at hd
  convert hd using 1
  have hp : t ^ (τ - 2) = t ^ (τ - 3) * t := by
    calc
      t ^ (τ - 2) = t ^ ((τ - 3) + 1) := by congr 1; ring
      _ = t ^ (τ - 3) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
      _ = t ^ (τ - 3) * t := by rw [Real.rpow_one]
  have ht0 : t ≠ 0 := ht.ne'
  rw [hp]
  field_simp

/-! ### Existence, Uniqueness, and Ordering of $t_c'' < t_c' < t_c$ (`\ref{e12}`–`\ref{e14}`) -/

/-- For $t \ge \ln(q - 1)$, $\Phi(t) < 0$ (`\ref{sec4}`, `\ref{e112}`). -/
theorem paretoPhi_neg_of_ge_log {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q)
    (ht : Real.log (q - 1) ≤ t) :
    paretoPhi τ q t < 0 := by
  have hb_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht
  rw [paretoPhi_def, ← neg_pos, ← integral_neg]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi t ⊆ Function.support
        (fun x ↦ -(x ^ (-τ + 3) * phiIntegrand q x)) := by
      intro x hx
      have hxt : t < x := mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans ht_pos hxt
      have hneg : phiIntegrand q x < 0 := phiIntegrand_neg hq (lt_of_le_of_lt ht hxt)
      have hpos : 0 < -(x ^ (-τ + 3) * phiIntegrand q x) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx0 _) hneg)
      exact hpos.ne'
    calc
      (0 : ℝ≥0∞) < volume (Ioi t) := by simp
      _ ≤ volume (Function.support _ ∩ Ioi t) :=
          measure_mono (subset_inter hsub Subset.rfl)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hxt : t < x := mem_Ioi.mp hx
    have hx0 : 0 < x := lt_trans ht_pos hxt
    have hneg : phiIntegrand q x < 0 := phiIntegrand_neg hq (lt_of_le_of_lt ht hxt)
    dsimp only [Pi.zero_apply]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx0.le _) hneg.le)
  · exact (integrableOn_paretoPhi hτ hq ht_pos).neg

private lemma exists_paretoPhi_pos {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    ∃ t₀ ∈ Ioo (0 : ℝ) (Real.log (q - 1)), 0 < paretoPhi τ q t₀ := by
  let b : ℝ := Real.log (q - 1)
  have hb : 0 < b := Real.log_pos (by linarith)
  have hb2 : 0 < b / 2 := half_pos hb
  have ha_cont : ContinuousOn (phiIntegrand q) (Icc 0 (b / 2)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro x _
      have hexp : 0 < Real.exp x := Real.exp_pos x
      exact pow_ne_zero 3 (by linarith)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hb2.le) ha_cont
  let c₀ : ℝ := phiIntegrand q x₀
  have hc₀ : 0 < c₀ := phiIntegrand_pos hq (by linarith [hx₀_mem.2])
  let g : ℝ → ℝ := fun x ↦ x ^ (-τ + 3) * phiIntegrand q x
  have hlower : ∀ t ∈ Ioo (0 : ℝ) (b / 2),
      c₀ * (∫ x in (t : ℝ)..(b / 2), x ^ (-τ + 3)) + paretoPhi τ q (b / 2) ≤
        paretoPhi τ q t := by
    intro t ht
    have hsplit : Ioi t = Ioc t (b / 2) ∪ Ioi (b / 2) := (Ioc_union_Ioi_eq_Ioi ht.2.le).symm
    have hint_t : IntegrableOn g (Ioi t) := integrableOn_paretoPhi hτ hq ht.1
    rw [hsplit] at hint_t
    have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_t.mono_set subset_union_left) (hint_t.mono_set subset_union_right)
    rw [← hsplit] at hunion
    have hleft : c₀ * (∫ x in (t : ℝ)..(b / 2), x ^ (-τ + 3)) ≤ ∫ x in Ioc t (b / 2), g x := by
      rw [intervalIntegral.integral_of_le ht.2.le, ← integral_const_mul]
      have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-τ + 3)) (Ioc t (b / 2)) :=
        (ContinuousOn.integrableOn_Icc fun x hx ↦
          (Real.continuousAt_rpow_const _ _
            (Or.inl (lt_of_lt_of_le ht.1 hx.1).ne')).continuousWithinAt).mono_set
          Ioc_subset_Icc_self
      refine setIntegral_mono_on (hint_rpow.const_mul c₀)
        (hint_t.mono_set subset_union_left)
        measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := lt_trans ht.1 hx.1
      have hax : c₀ ≤ phiIntegrand q x := hx₀_min ⟨hx0.le, hx.2⟩
      dsimp [g]
      calc
        c₀ * x ^ (-τ + 3) ≤ phiIntegrand q x * x ^ (-τ + 3) :=
          mul_le_mul_of_nonneg_right hax (Real.rpow_nonneg hx0.le _)
        _ = x ^ (-τ + 3) * phiIntegrand q x := mul_comm _ _
    change ∫ x in Ioi t, g x = (∫ x in Ioc t (b / 2), g x) + paretoPhi τ q (b / 2) at hunion
    change c₀ * (∫ x in (t : ℝ)..(b / 2), x ^ (-τ + 3)) + paretoPhi τ q (b / 2) ≤
      ∫ x in Ioi t, g x
    linarith
  have htendsto : Tendsto (fun t : ℝ ↦ ∫ x in (t : ℝ)..(b / 2), x ^ (-τ + 3))
      (𝓝[>] 0) atTop := by
    rcases eq_or_lt_of_le hτ with rfl | hτ4
    · have hsimp : (fun t : ℝ ↦ ∫ x in (t : ℝ)..(b / 2), x ^ (-(4 : ℝ) + 3)) =ᶠ[𝓝[>] 0]
          fun t ↦ Real.log (b / 2) + Real.log t⁻¹ := by
        filter_upwards [Ioo_mem_nhdsGT hb2] with t ht
        have hpow : ∀ x : ℝ, x ^ (-(4 : ℝ) + 3) = x⁻¹ := fun x ↦ by
          have : -(4 : ℝ) + 3 = -1 := by norm_num
          rw [this, Real.rpow_neg_one]
        simp_rw [hpow]
        rw [integral_inv_of_pos ht.1 hb2, Real.log_div hb2.ne' ht.1.ne', Real.log_inv]
        ring
      rw [tendsto_congr' hsimp]
      exact tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (Real.log (b / 2))
        (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    · have hne : (-τ + 3 : ℝ) ≠ -1 := by linarith
      have heq : (fun t : ℝ ↦ ∫ x in (t : ℝ)..(b / 2), x ^ (-τ + 3)) =ᶠ[𝓝[>] 0]
          fun t ↦ ((b / 2) ^ (-τ + 4) - t ^ (-τ + 4)) / (-τ + 4) := by
        filter_upwards [Ioo_mem_nhdsGT hb2] with t ht
        rw [integral_rpow (Or.inr ⟨hne, notMem_uIcc_of_lt ht.1 hb2⟩)]
        have h1 : -τ + 3 + 1 = -τ + 4 := by ring
        rw [h1]
      rw [tendsto_congr' heq]
      have hpow_atTop : Tendsto (fun t : ℝ ↦ t ^ (-τ + 4)) (𝓝[>] 0) atTop := by
        have h1' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-τ + 4) = (t⁻¹) ^ (τ - 4) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.inv_rpow (mem_Ioi.mp ht).le, ← Real.rpow_neg (mem_Ioi.mp ht).le]
          congr 1
          ring
        rw [tendsto_congr' h1']
        exact (tendsto_rpow_atTop (by linarith : 0 < τ - 4)).comp tendsto_inv_nhdsGT_zero
      have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ((b / 2) ^ (-τ + 4) - t ^ (-τ + 4)) / (-τ + 4) =
          (t ^ (-τ + 4) - (b / 2) ^ (-τ + 4)) / (τ - 4) := by
        filter_upwards with t
        have h1 : -τ + 4 ≠ 0 := by linarith
        have h2 : τ - 4 ≠ 0 := by linarith
        field_simp
        ring
      rw [tendsto_congr' hrew]
      exact (hpow_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by linarith : 0 < τ - 4)
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < c₀ * (∫ x in (t : ℝ)..(b / 2), x ^ (-τ + 3)) + paretoPhi τ q (b / 2) :=
    ((htendsto.const_mul_atTop hc₀).atTop_add tendsto_const_nhds).eventually_gt_atTop 0
  obtain ⟨t₀, ht₀_gt, ht₀_mem⟩ := (hev_pos.and (Ioo_mem_nhdsGT hb2)).exists
  refine ⟨t₀, ⟨ht₀_mem.1, by linarith [ht₀_mem.2]⟩, ?_⟩
  exact lt_of_lt_of_le ht₀_gt (hlower t₀ ht₀_mem)

/-- Strict monotonicity (decreasing) of $\Phi(t)$ on $(0, \ln(q - 1)]$. -/
theorem paretoPhi_strictAntiOn {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    StrictAntiOn (paretoPhi τ q) (Ioc 0 (Real.log (q - 1))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.log (q - 1))) ?_ ?_
  · intro t ht
    exact (hasDerivAt_paretoPhi hτ hq ht.1).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_paretoPhi hτ hq ht.1).deriv]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (phiIntegrand_pos hq ht.2))

/-- Existence and uniqueness of the positive zero $t_c''$ of $\Phi(t)$ (`\ref{e14}`, `\ref{e31}`),
together with $0 < t_c'' < \ln(q - 1)$. -/
theorem paretoTcDoublePrime_spec {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoTcDoublePrime τ q ∧
      paretoPhi τ q (paretoTcDoublePrime τ q) = 0 ∧
      paretoTcDoublePrime τ q < Real.log (q - 1) ∧
      ∀ t : ℝ, 0 < t → paretoPhi τ q t = 0 → t = paretoTcDoublePrime τ q := by
  obtain ⟨t₀, ht₀_mem, ht₀_pos⟩ := exists_paretoPhi_pos hτ hq
  have hb_neg : paretoPhi τ q (Real.log (q - 1)) < 0 :=
    paretoPhi_neg_of_ge_log hτ hq le_rfl
  have hcont : ContinuousOn (paretoPhi τ q) (Icc t₀ (Real.log (q - 1))) := by
    intro t ht
    exact (hasDerivAt_paretoPhi hτ hq
      (lt_of_lt_of_le ht₀_mem.1 ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t_star, ht_mem, ht_zero⟩ := intermediate_value_Icc' ht₀_mem.2.le hcont
    ⟨hb_neg.le, ht₀_pos.le⟩
  have ht_pos : 0 < t_star := lt_of_lt_of_le ht₀_mem.1 ht_mem.1
  have ht_lt_b : t_star < Real.log (q - 1) := by
    refine lt_of_le_of_ne ht_mem.2 fun heq ↦ ?_
    rw [← heq, ht_zero] at hb_neg
    exact lt_irrefl 0 hb_neg
  have huniq : ∀ t : ℝ, 0 < t → paretoPhi τ q t = 0 → t = t_star := by
    intro t ht hphi
    have ht_lt : t < Real.log (q - 1) := by
      by_contra hge
      push Not at hge
      have hneg := paretoPhi_neg_of_ge_log hτ hq hge
      linarith
    exact (paretoPhi_strictAntiOn hτ hq).injOn ⟨ht, ht_lt.le⟩ ⟨ht_pos, ht_lt_b.le⟩
      (hphi.trans ht_zero.symm)
  have hex : ∃ t : ℝ, 0 < t ∧ paretoPhi τ q t = 0 := ⟨t_star, ht_pos, ht_zero⟩
  have hε := Classical.epsilon_spec hex
  have hε_eq : paretoTcDoublePrime τ q = t_star := huniq _ hε.1 hε.2
  refine ⟨hε.1, hε.2, hε_eq ▸ ht_lt_b, fun t ht hphi ↦ (huniq t ht hphi).trans hε_eq.symm⟩

/-- Sign characterization of $\Phi(t)$ for $t > 0$: $\Phi(t) > 0 \iff t < t_c''$. -/
theorem paretoPhi_pos_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    0 < paretoPhi τ q t ↔ t < paretoTcDoublePrime τ q := by
  obtain ⟨htc_pos, htc_zero, htc_lt_b, _⟩ := paretoTcDoublePrime_spec hτ hq
  constructor
  · intro hphi
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · by_cases htb : t ≤ Real.log (q - 1)
      · have hlt := (paretoPhi_strictAntiOn hτ hq) ⟨htc_pos, htc_lt_b.le⟩ ⟨ht, htb⟩ hgt
        linarith
      · push Not at htb
        have hneg := paretoPhi_neg_of_ge_log hτ hq htb.le
        linarith
  · intro hlt
    have htb : t ≤ Real.log (q - 1) := (lt_trans hlt htc_lt_b).le
    have hgt := (paretoPhi_strictAntiOn hτ hq) ⟨ht, htb⟩ ⟨htc_pos, htc_lt_b.le⟩ hlt
    linarith

/-- Sign characterization of $\Phi(t)$ for $t > 0$: $\Phi(t) < 0 \iff t_c'' < t$. -/
theorem paretoPhi_neg_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    paretoPhi τ q t < 0 ↔ paretoTcDoublePrime τ q < t := by
  obtain ⟨htc_pos, htc_zero, htc_lt_b, _⟩ := paretoTcDoublePrime_spec hτ hq
  constructor
  · intro hphi
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hpos := (paretoPhi_pos_iff hτ hq ht).mpr hlt
      linarith
  · intro hgt
    by_cases htb : t ≤ Real.log (q - 1)
    · have hlt := (paretoPhi_strictAntiOn hτ hq) ⟨htc_pos, htc_lt_b.le⟩ ⟨ht, htb⟩ hgt
      linarith
    · push Not at htb
      exact paretoPhi_neg_of_ge_log hτ hq htb.le

/-- Sign characterization of $\mathcal{K}''(t)$ (`\ref{e14}`):
$\mathcal{K}''(t) < 0 \iff t < t_c''$. -/
theorem deriv_deriv_paretoK_neg_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t < 0 ↔ t < paretoTcDoublePrime τ q := by
  rw [(hasDerivAt_deriv_paretoK_eq_paretoPhi hτ hq ht).deriv]
  have hfac : 0 < (1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) := by
    have : 0 < q - 1 := by linarith
    have : 0 < τ - 2 := by linarith
    have : 0 < t ^ (τ - 3) := Real.rpow_pos_of_pos ht _
    positivity
  have hneg : -(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) * paretoPhi τ q t =
      -(((1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3)) * paretoPhi τ q t) := by ring
  rw [hneg, neg_lt_zero, mul_pos_iff_of_pos_left hfac, paretoPhi_pos_iff hτ hq ht]

/-- Sign characterization of $\mathcal{K}''(t)$ (`\ref{e14}`):
$\mathcal{K}''(t) > 0 \iff t_c'' < t$. -/
theorem deriv_deriv_paretoK_pos_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    0 < deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t ↔ paretoTcDoublePrime τ q < t := by
  rw [(hasDerivAt_deriv_paretoK_eq_paretoPhi hτ hq ht).deriv]
  have hfac : 0 < (1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) := by
    have : 0 < q - 1 := by linarith
    have : 0 < τ - 2 := by linarith
    have : 0 < t ^ (τ - 3) := Real.rpow_pos_of_pos ht _
    positivity
  have hneg : -(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) * paretoPhi τ q t =
      (((1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3)) * (-paretoPhi τ q t)) := by ring
  rw [hneg, mul_pos_iff_of_pos_left hfac, neg_pos, paretoPhi_neg_iff hτ hq ht]

private noncomputable def paretoK1 (τ q t : ℝ) : ℝ :=
  (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp t + q - 1) +
    (τ - 2) * (τ - 3) * paretoD τ q t)

private lemma paretoK1_zero {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoK1 τ q 0 = 0 := by
  dsimp [paretoK1]
  rw [paretoD_zero (by linarith) hq, Real.exp_zero]
  have h1 : (1 : ℝ) + q - 1 = q := by ring
  have hq0 : q ≠ 0 := by linarith
  have hτ2 : τ - 2 ≠ 0 := by linarith
  rw [h1]
  field_simp
  ring

private lemma continuousOn_paretoD_Ici {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    ContinuousOn (paretoD τ q) (Ici (0 : ℝ)) := by
  have hcont : Continuous (fun t : ℝ ↦ ∫ w in Ioi (1 : ℝ),
      w ^ (-τ + 1) / (Real.exp (max t 0 * w) + q - 1)) := by
    refine continuous_of_dominated (bound := fun w ↦ (1 / (q - 1)) * w ^ (-(τ - 1))) ?_ ?_ ?_ ?_
    · intro t
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · intro t
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with w hw
      have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
      have hexp1 : 1 ≤ Real.exp (max t 0 * w) :=
        Real.one_le_exp (mul_nonneg (le_max_right t 0) hw0.le)
      have hden : q - 1 ≤ Real.exp (max t 0 * w) + q - 1 := by linarith
      have hq1 : 0 < q - 1 := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hw0.le _) (by linarith))]
      have hpow : w ^ (-τ + 1) = w ^ (-(τ - 1)) := by congr 1; ring
      rw [hpow, div_eq_mul_inv, mul_comm (1 / (q - 1))]
      gcongr
      simpa [one_div] using inv_anti₀ hq1 hden
    · exact (integrableOn_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one).const_mul _
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with w _
      refine Continuous.div continuous_const ?_ ?_
      · fun_prop
      · intro t
        have hexp : 0 < Real.exp (max t 0 * w) := Real.exp_pos _
        linarith
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  rw [paretoD_def]
  dsimp only
  rw [max_eq_left (mem_Ici.mp ht)]

private lemma continuousOn_paretoK1_Ici {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    ContinuousOn (paretoK1 τ q) (Ici (0 : ℝ)) := by
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.add (ContinuousOn.sub continuousOn_const ?_) ?_
  · refine ContinuousOn.div continuousOn_const ?_ ?_
    · fun_prop
    · intro t _
      have hexp : 0 < Real.exp t := Real.exp_pos t
      linarith
  · exact continuousOn_const.mul (continuousOn_paretoD_Ici hτ hq)

private lemma hasDerivAt_paretoK1 {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (paretoK1 τ q) (deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t) t := by
  have heq : paretoK1 τ q =ᶠ[𝓝 t] deriv (annealedK (paretoWeightMeasure τ) q) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_paretoK hτ hq hs).deriv.symm
  exact ((hasDerivAt_deriv_paretoK hτ hq ht).congr_of_eventuallyEq heq).congr_deriv
    (hasDerivAt_deriv_paretoK hτ hq ht).deriv.symm

/-- Existence and uniqueness of the positive zero $t_c'$ of $\mathcal{K}'$ (`\ref{e13}`),
together with $t_c'' < t_c'$. -/
theorem paretoTcPrime_spec {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoTcPrime τ q ∧
      deriv (annealedK (paretoWeightMeasure τ) q) (paretoTcPrime τ q) = 0 ∧
      paretoTcDoublePrime τ q < paretoTcPrime τ q ∧
      ∀ t : ℝ, 0 < t → deriv (annealedK (paretoWeightMeasure τ) q) t = 0 →
        t = paretoTcPrime τ q := by
  obtain ⟨ht2_pos, _, _, _⟩ := paretoTcDoublePrime_spec hτ hq
  have hanti : StrictAntiOn (paretoK1 τ q) (Icc 0 (paretoTcDoublePrime τ q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (paretoTcDoublePrime τ q))
      ((continuousOn_paretoK1_Ici hτ hq).mono Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_paretoK1 hτ hq ht.1).deriv]
    exact (deriv_deriv_paretoK_neg_iff hτ hq ht.1).mpr ht.2
  have hmono : StrictMonoOn (paretoK1 τ q) (Ici (paretoTcDoublePrime τ q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (paretoTcDoublePrime τ q))
      ((continuousOn_paretoK1_Ici hτ hq).mono (Ici_subset_Ici.mpr ht2_pos.le)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_paretoK1 hτ hq (lt_trans ht2_pos ht)).deriv]
    exact (deriv_deriv_paretoK_pos_iff hτ hq (lt_trans ht2_pos ht)).mpr ht
  have ht2_neg : paretoK1 τ q (paretoTcDoublePrime τ q) < 0 := by
    simpa [paretoK1_zero hτ hq] using hanti ⟨le_rfl, ht2_pos.le⟩ ⟨ht2_pos.le, le_rfl⟩ ht2_pos
  have hlim_pos : ∃ t_hi > paretoTcDoublePrime τ q, 0 < paretoK1 τ q t_hi := by
    have h_exp : Tendsto (fun t : ℝ ↦ (τ - 2) / (Real.exp t + q - 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    have h_low : ∀ᶠ t in atTop,
        (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp t + q - 1)) ≤ paretoK1 τ q t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hD := paretoD_pos (by linarith : 2 < τ) hq ht.le
      have hq1 : 0 < (1 / 2) * (q - 1) := by linarith
      have hτ23 : 0 ≤ (τ - 2) * (τ - 3) * paretoD τ q t := by
        have : 0 < τ - 2 := by linarith
        have : 0 < τ - 3 := by linarith
        positivity
      dsimp [paretoK1]
      nlinarith
    have h_lim : Tendsto (fun t : ℝ ↦ (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp t + q - 1)))
        atTop (𝓝 ((1 / 2) * (q - 1) * (1 / q))) := by
      simpa using (tendsto_const_nhds.sub h_exp).const_mul ((1 / 2) * (q - 1))
    have hpos_val : 0 < (1 / 2) * (q - 1) * (1 / q) := by
      have : 0 < q - 1 := by linarith
      have : 0 < q := by linarith
      positivity
    obtain ⟨t_hi, ht_hi_val, ht_hi_gt⟩ :=
      ((h_lim.eventually (Ioi_mem_nhds
        (by linarith : (1 / 2) * (q - 1) * (1 / q) / 2 < (1 / 2) * (q - 1) * (1 / q)))).and
        (eventually_gt_atTop (paretoTcDoublePrime τ q))).exists
    have h_ev := h_low.and (eventually_gt_atTop (max t_hi (paretoTcDoublePrime τ q)))
    obtain ⟨t_big, ht_big_low, ht_big_gt⟩ := h_ev.exists
    have ht_big_gt1 : t_hi < t_big := lt_of_le_of_lt (le_max_left _ _) ht_big_gt
    have ht_big_gt2 : paretoTcDoublePrime τ q < t_big := lt_of_le_of_lt (le_max_right _ _) ht_big_gt
    have h_mono_exp : (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp t_hi + q - 1)) ≤
        (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp t_big + q - 1)) := by
      have hexp1 : 0 < Real.exp t_hi + q - 1 := by linarith [Real.exp_pos t_hi]
      have hexp2 : Real.exp t_hi + q - 1 ≤ Real.exp t_big + q - 1 := by
        linarith [Real.exp_lt_exp.mpr ht_big_gt1]
      have hτ2 : 0 ≤ τ - 2 := by linarith
      have hq1 : 0 ≤ (1 / 2) * (q - 1) := by linarith
      gcongr
    exact ⟨t_big, ht_big_gt2, by linarith⟩
  obtain ⟨t_hi, ht_hi_gt, ht_hi_pos⟩ := hlim_pos
  obtain ⟨t_b, ht_b_mem, ht_b_zero⟩ := intermediate_value_Icc ht_hi_gt.le
    ((continuousOn_paretoK1_Ici hτ hq).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht2_pos.le)))
    ⟨ht2_neg.le, ht_hi_pos.le⟩
  have ht2_lt_tb : paretoTcDoublePrime τ q < t_b := by
    refine lt_of_le_of_ne ht_b_mem.1 fun heq ↦ ?_
    rw [heq, ht_b_zero] at ht2_neg
    exact lt_irrefl 0 ht2_neg
  have htb_pos : 0 < t_b := lt_trans ht2_pos ht2_lt_tb
  have htb_deriv : deriv (annealedK (paretoWeightMeasure τ) q) t_b = 0 := by
    rw [(hasDerivAt_paretoK hτ hq htb_pos).deriv]
    exact ht_b_zero
  have huniq : ∀ t : ℝ, 0 < t → deriv (annealedK (paretoWeightMeasure τ) q) t = 0 → t = t_b := by
    intro t ht hd
    have hk1 : paretoK1 τ q t = 0 := by
      rw [(hasDerivAt_paretoK hτ hq ht).deriv] at hd
      exact hd
    have hgt : paretoTcDoublePrime τ q < t := by
      by_contra hle
      push Not at hle
      have hlt := hanti ⟨le_rfl, ht2_pos.le⟩ ⟨ht.le, hle⟩ ht
      rw [paretoK1_zero hτ hq, hk1] at hlt
      exact lt_irrefl 0 hlt
    exact hmono.injOn hgt.le ht2_lt_tb.le (hk1.trans ht_b_zero.symm)
  have hex : ∃ t : ℝ, 0 < t ∧ deriv (annealedK (paretoWeightMeasure τ) q) t = 0 :=
    ⟨t_b, htb_pos, htb_deriv⟩
  have hε := Classical.epsilon_spec hex
  have hε_eq : paretoTcPrime τ q = t_b := huniq _ hε.1 hε.2
  refine ⟨hε.1, hε.2, hε_eq ▸ ht2_lt_tb, fun t ht hd ↦ (huniq t ht hd).trans hε_eq.symm⟩

/-- Strict ordering $t_c'' < t_c'$ (`\ref{e11}`, `\ref{e21}`). -/
theorem paretoTcDoublePrime_lt_paretoTcPrime {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTcDoublePrime τ q < paretoTcPrime τ q :=
  (paretoTcPrime_spec hτ hq).2.2.1

/-- Sign characterization of $\mathcal{K}'(t)$ (`\ref{e13}`):
$\mathcal{K}'(t) < 0 \iff t < t_c'$. -/
theorem deriv_paretoK_neg_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    deriv (annealedK (paretoWeightMeasure τ) q) t < 0 ↔ t < paretoTcPrime τ q := by
  obtain ⟨ht2_pos, _, _, _⟩ := paretoTcDoublePrime_spec hτ hq
  obtain ⟨ht1_pos, ht1_zero, ht2_lt_ht1, _⟩ := paretoTcPrime_spec hτ hq
  have hanti : StrictAntiOn (paretoK1 τ q) (Icc 0 (paretoTcDoublePrime τ q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (paretoTcDoublePrime τ q))
      ((continuousOn_paretoK1_Ici hτ hq).mono Icc_subset_Ici_self) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_paretoK1 hτ hq hs.1).deriv]
    exact (deriv_deriv_paretoK_neg_iff hτ hq hs.1).mpr hs.2
  have hmono : StrictMonoOn (paretoK1 τ q) (Ici (paretoTcDoublePrime τ q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (paretoTcDoublePrime τ q))
      ((continuousOn_paretoK1_Ici hτ hq).mono (Ici_subset_Ici.mpr ht2_pos.le)) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hasDerivAt_paretoK1 hτ hq (lt_trans ht2_pos hs)).deriv]
    exact (deriv_deriv_paretoK_pos_iff hτ hq (lt_trans ht2_pos hs)).mpr hs
  have hk1_t : deriv (annealedK (paretoWeightMeasure τ) q) t = paretoK1 τ q t :=
    (hasDerivAt_paretoK hτ hq ht).deriv
  have hk1_t1 : paretoK1 τ q (paretoTcPrime τ q) = 0 := by
    dsimp [paretoK1]
    rw [← (hasDerivAt_paretoK hτ hq ht1_pos).deriv]
    exact ht1_zero
  rw [hk1_t]
  constructor
  · intro hk
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hlt := hmono ht2_lt_ht1.le (le_trans ht2_lt_ht1.le hgt.le) hgt
      linarith
  · intro hlt
    by_cases hle : t ≤ paretoTcDoublePrime τ q
    · have h1 := hanti ⟨le_rfl, ht2_pos.le⟩ ⟨ht.le, hle⟩ ht
      linarith [paretoK1_zero hτ hq]
    · push Not at hle
      have h1 := hmono hle.le ht2_lt_ht1.le hlt
      linarith

/-- Sign characterization of $\mathcal{K}'(t)$ (`\ref{e13}`):
$\mathcal{K}'(t) > 0 \iff t_c' < t$. -/
theorem deriv_paretoK_pos_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    0 < deriv (annealedK (paretoWeightMeasure τ) q) t ↔ paretoTcPrime τ q < t := by
  obtain ⟨ht2_pos, _, _, _⟩ := paretoTcDoublePrime_spec hτ hq
  obtain ⟨ht1_pos, ht1_zero, ht2_lt_ht1, _⟩ := paretoTcPrime_spec hτ hq
  have hmono : StrictMonoOn (paretoK1 τ q) (Ici (paretoTcDoublePrime τ q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (paretoTcDoublePrime τ q))
      ((continuousOn_paretoK1_Ici hτ hq).mono (Ici_subset_Ici.mpr ht2_pos.le)) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hasDerivAt_paretoK1 hτ hq (lt_trans ht2_pos hs)).deriv]
    exact (deriv_deriv_paretoK_pos_iff hτ hq (lt_trans ht2_pos hs)).mpr hs
  have hk1_t : deriv (annealedK (paretoWeightMeasure τ) q) t = paretoK1 τ q t :=
    (hasDerivAt_paretoK hτ hq ht).deriv
  have hk1_t1 : paretoK1 τ q (paretoTcPrime τ q) = 0 := by
    dsimp [paretoK1]
    rw [← (hasDerivAt_paretoK hτ hq ht1_pos).deriv]
    exact ht1_zero
  rw [hk1_t]
  constructor
  · intro hk
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hneg := (deriv_paretoK_neg_iff hτ hq ht).mpr hlt
      rw [hk1_t] at hneg
      linarith
  · intro hgt
    have h1 := hmono ht2_lt_ht1.le (le_trans ht2_lt_ht1.le hgt.le) hgt
    linarith

private lemma continuousOn_paretoK_Ici {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    ContinuousOn (annealedK (paretoWeightMeasure τ) q) (Ici (0 : ℝ)) := by
  let R : ℝ → ℝ := fun t ↦ ((τ - 2) / (τ - 1)) * Real.log ((Real.exp t + q - 1) / q) +
    (1 / (τ - 1) - (q + 1) / (2 * q)) * t +
    ((τ - 2) * (τ - 3) / (2 * (τ - 1))) * t * (q - 1) * paretoD τ q t
  have hR_cont : ContinuousOn R (Ici (0 : ℝ)) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ by linarith
        fun_prop
      · intro t _
        have hexp : 0 < Real.exp t := Real.exp_pos t
        exact div_ne_zero (by linarith) (by linarith)
    · fun_prop
    · exact (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul
        (continuousOn_paretoD_Ici hτ hq))
  exact hR_cont.congr fun t ht ↦ paretoK_eq hτ hq (mem_Ici.mp ht)

/-- Existence and uniqueness of the critical root $t_c > 0$ of $\mathcal{K}$ (`\ref{e12}`),
together with $t_c' < t_c$. -/
theorem paretoTc_spec {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoTc τ q ∧
      annealedK (paretoWeightMeasure τ) q (paretoTc τ q) = 0 ∧
      paretoTcPrime τ q < paretoTc τ q ∧
      ∀ t : ℝ, 0 < t → annealedK (paretoWeightMeasure τ) q t = 0 → t = paretoTc τ q := by
  obtain ⟨ht1_pos, _, _, _⟩ := paretoTcPrime_spec hτ hq
  have hanti : StrictAntiOn (annealedK (paretoWeightMeasure τ) q) (Icc 0 (paretoTcPrime τ q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (paretoTcPrime τ q))
      ((continuousOn_paretoK_Ici hτ hq).mono Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact (deriv_paretoK_neg_iff hτ hq ht.1).mpr ht.2
  have hmono : StrictMonoOn (annealedK (paretoWeightMeasure τ) q) (Ici (paretoTcPrime τ q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (paretoTcPrime τ q))
      ((continuousOn_paretoK_Ici hτ hq).mono (Ici_subset_Ici.mpr ht1_pos.le)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    exact (deriv_paretoK_pos_iff hτ hq (lt_trans ht1_pos ht)).mpr ht
  have ht1_neg : annealedK (paretoWeightMeasure τ) q (paretoTcPrime τ q) < 0 := by
    simpa [annealedK_zero] using hanti ⟨le_rfl, ht1_pos.le⟩ ⟨ht1_pos.le, le_rfl⟩ ht1_pos
  have hlim_pos : ∃ t_hi > paretoTcPrime τ q, 0 < annealedK (paretoWeightMeasure τ) q t_hi := by
    have hlow : ∀ t > 0, ((q - 1) / (2 * q)) * t - ((τ - 2) / (τ - 1)) * Real.log q ≤
        annealedK (paretoWeightMeasure τ) q t := by
      intro t ht
      rw [paretoK_eq hτ hq ht.le]
      have hlog : t - Real.log q ≤ Real.log ((Real.exp t + q - 1) / q) := by
        rw [Real.log_div (by linarith [Real.exp_pos t]) (by linarith)]
        have hle : Real.exp t ≤ Real.exp t + q - 1 := by linarith
        have hlogt : t ≤ Real.log (Real.exp t + q - 1) := by
          calc
            t = Real.log (Real.exp t) := (Real.log_exp t).symm
            _ ≤ Real.log (Real.exp t + q - 1) := Real.log_le_log (Real.exp_pos t) hle
        linarith
      have hτ_pos : 0 ≤ (τ - 2) / (τ - 1) := by
        have : 0 < τ - 2 := by linarith
        have : 0 < τ - 1 := by linarith
        positivity
      have hD_nonneg : 0 ≤ ((τ - 2) * (τ - 3) / (2 * (τ - 1))) * t * (q - 1) * paretoD τ q t := by
        have hD := paretoD_pos (by linarith : 2 < τ) hq ht.le
        have : 0 < τ - 2 := by linarith
        have : 0 < τ - 3 := by linarith
        have : 0 < τ - 1 := by linarith
        have : 0 < q - 1 := by linarith
        positivity
      have halg : ((τ - 2) / (τ - 1)) * (t - Real.log q) +
          (1 / (τ - 1) - (q + 1) / (2 * q)) * t =
          ((q - 1) / (2 * q)) * t - ((τ - 2) / (τ - 1)) * Real.log q := by
        have hτ1 : τ - 1 ≠ 0 := by linarith
        have hq0 : q ≠ 0 := by linarith
        field_simp
        ring
      have hmul : ((τ - 2) / (τ - 1)) * (t - Real.log q) ≤
          ((τ - 2) / (τ - 1)) * Real.log ((Real.exp t + q - 1) / q) :=
        mul_le_mul_of_nonneg_left hlog hτ_pos
      linarith
    have hq1 : 0 < (q - 1) / (2 * q) := by
      have : 0 < q - 1 := by linarith
      have : 0 < q := by linarith
      positivity
    let t_hi : ℝ := max (paretoTcPrime τ q + 1)
      ((((τ - 2) / (τ - 1)) * Real.log q + 1) / ((q - 1) / (2 * q)))
    have ht_hi_gt1 : paretoTcPrime τ q < t_hi := by
      have h1 := le_max_left (paretoTcPrime τ q + 1)
        ((((τ - 2) / (τ - 1)) * Real.log q + 1) / ((q - 1) / (2 * q)))
      dsimp [t_hi]
      linarith
    have ht_hi_gt2 : (((τ - 2) / (τ - 1)) * Real.log q + 1) / ((q - 1) / (2 * q)) ≤ t_hi :=
      le_max_right _ _
    have ht_hi_pos : 0 < t_hi := lt_trans ht1_pos ht_hi_gt1
    refine ⟨t_hi, ht_hi_gt1, ?_⟩
    have hmul : ((τ - 2) / (τ - 1)) * Real.log q + 1 ≤ ((q - 1) / (2 * q)) * t_hi := by
      rwa [div_le_iff₀' hq1] at ht_hi_gt2
    linarith [hlow t_hi ht_hi_pos]
  obtain ⟨t_hi, ht_hi_gt, ht_hi_pos⟩ := hlim_pos
  obtain ⟨t_star, ht_mem, ht_zero⟩ := intermediate_value_Icc ht_hi_gt.le
    ((continuousOn_paretoK_Ici hτ hq).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht1_pos.le)))
    ⟨ht1_neg.le, ht_hi_pos.le⟩
  have ht1_lt_tstar : paretoTcPrime τ q < t_star := by
    refine lt_of_le_of_ne ht_mem.1 fun heq ↦ ?_
    rw [heq, ht_zero] at ht1_neg
    exact lt_irrefl 0 ht1_neg
  have htstar_pos : 0 < t_star := lt_trans ht1_pos ht1_lt_tstar
  have huniq : ∀ t : ℝ, 0 < t → annealedK (paretoWeightMeasure τ) q t = 0 → t = t_star := by
    intro t ht hK
    have hgt : paretoTcPrime τ q < t := by
      by_contra hle
      push Not at hle
      have hlt := hanti ⟨le_rfl, ht1_pos.le⟩ ⟨ht.le, hle⟩ ht
      rw [annealedK_zero, hK] at hlt
      exact lt_irrefl 0 hlt
    exact hmono.injOn hgt.le ht1_lt_tstar.le (hK.trans ht_zero.symm)
  have hex : ∃ t : ℝ, 0 < t ∧ annealedK (paretoWeightMeasure τ) q t = 0 :=
    ⟨t_star, htstar_pos, ht_zero⟩
  have hε := Classical.epsilon_spec hex
  have hε_eq : paretoTc τ q = t_star := huniq _ hε.1 hε.2
  refine ⟨hε.1, hε.2, hε_eq ▸ ht1_lt_tstar, fun t ht hK ↦ (huniq t ht hK).trans hε_eq.symm⟩

/-- Strict ordering $t_c' < t_c$ (`\ref{e11}`, `\ref{e21}`). -/
theorem paretoTcPrime_lt_paretoTc {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTcPrime τ q < paretoTc τ q :=
  (paretoTc_spec hτ hq).2.2.1

/-- Sign characterization of $\mathcal{K}(t)$ (`\ref{e12}`): $\mathcal{K}(t) < 0 \iff t < t_c$. -/
theorem paretoK_neg_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    annealedK (paretoWeightMeasure τ) q t < 0 ↔ t < paretoTc τ q := by
  obtain ⟨ht1_pos, _, _, _⟩ := paretoTcPrime_spec hτ hq
  obtain ⟨htc_pos, htc_zero, ht1_lt_htc, _⟩ := paretoTc_spec hτ hq
  have hanti : StrictAntiOn (annealedK (paretoWeightMeasure τ) q) (Icc 0 (paretoTcPrime τ q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (paretoTcPrime τ q))
      ((continuousOn_paretoK_Ici hτ hq).mono Icc_subset_Ici_self) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    exact (deriv_paretoK_neg_iff hτ hq hs.1).mpr hs.2
  have hmono : StrictMonoOn (annealedK (paretoWeightMeasure τ) q) (Ici (paretoTcPrime τ q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (paretoTcPrime τ q))
      ((continuousOn_paretoK_Ici hτ hq).mono (Ici_subset_Ici.mpr ht1_pos.le)) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    exact (deriv_paretoK_pos_iff hτ hq (lt_trans ht1_pos hs)).mpr hs
  constructor
  · intro hk
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hlt := hmono ht1_lt_htc.le (le_trans ht1_lt_htc.le hgt.le) hgt
      linarith
  · intro hlt
    by_cases hle : t ≤ paretoTcPrime τ q
    · have h1 := hanti ⟨le_rfl, ht1_pos.le⟩ ⟨ht.le, hle⟩ ht
      linarith [annealedK_zero (paretoWeightMeasure τ) q]
    · push Not at hle
      have h1 := hmono hle.le ht1_lt_htc.le hlt
      linarith

/-- Sign characterization of $\mathcal{K}(t)$ (`\ref{e12}`): $\mathcal{K}(t) > 0 \iff t_c < t$. -/
theorem paretoK_pos_iff {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    0 < annealedK (paretoWeightMeasure τ) q t ↔ paretoTc τ q < t := by
  obtain ⟨ht1_pos, _, _, _⟩ := paretoTcPrime_spec hτ hq
  obtain ⟨htc_pos, htc_zero, ht1_lt_htc, _⟩ := paretoTc_spec hτ hq
  have hmono : StrictMonoOn (annealedK (paretoWeightMeasure τ) q) (Ici (paretoTcPrime τ q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (paretoTcPrime τ q))
      ((continuousOn_paretoK_Ici hτ hq).mono (Ici_subset_Ici.mpr ht1_pos.le)) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    exact (deriv_paretoK_pos_iff hτ hq (lt_trans ht1_pos hs)).mpr hs
  constructor
  · intro hk
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hneg := (paretoK_neg_iff hτ hq ht).mpr hlt
      linarith
  · intro hgt
    have h1 := hmono ht1_lt_htc.le (le_trans ht1_lt_htc.le hgt.le) hgt
    linarith

/-- Positivity of $\mathcal{F}_0(t)$ for $t > 0$ in the Pareto case (`\ref{e88}`). -/
theorem paretoF0_pos {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 < t) :
    0 < annealedF0 (paretoWeightMeasure τ) q t := by
  rw [paretoF0_eq hτ hq ht.le]
  have hD := paretoD_lt_inv hτ hq ht
  have hq_pos : 0 < q := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hden : q < Real.exp t + q - 1 := by linarith
  have hmul : q * (τ - 2) * paretoD τ q t < 1 := by
    calc
      q * (τ - 2) * paretoD τ q t
        < q * (τ - 2) * (1 / ((Real.exp t + q - 1) * (τ - 2))) := by gcongr
      _ = q / (Real.exp t + q - 1) := by
          have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
          field_simp
      _ < 1 := (div_lt_one (by linarith)).mpr hden
  linarith

/-- Positivity of $\gamma_c$ and $\beta_c$ in the Pareto case (`\ref{sec1}`). -/
theorem paretoGammac_pos {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoGammac τ q := by
  have htc := (paretoTc_spec hτ hq).1
  exact div_pos htc (paretoF0_pos (by linarith) hq htc)

theorem paretoBetac_pos {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoBetac τ q :=
  Real.log_pos (by linarith [paretoGammac_pos hτ hq])

end Papers.arxiv_2508_21409
