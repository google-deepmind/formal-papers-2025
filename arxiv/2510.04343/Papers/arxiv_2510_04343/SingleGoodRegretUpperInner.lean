module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Optimality of Bundling Goods Beyond Finite Variance",
   arXiv:2510.04343 (v2), https://arxiv.org/abs/2510.04343v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04343.SingleGoodRegretInner

/-!
# Inner Supremum of Single-Good Absolute Regret under Upper-Bounded Mean–MAD Ambiguity

This module evaluates the inner worst-case single-good absolute regret
`sup_{P ∈ P(μ, d)} (OPT(P) - p * P(X ≥ p))` over the upper-bounded mean–MAD ambiguity set
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d` ( in Appendix C of van Eck,
Kleer, and van Leeuwaarden, `arXiv:2510.04343v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper_def`,
  `Papers.arxiv_2510_04343.bddAbove_singleGoodRegretUpper`,
  `Papers.arxiv_2510_04343.le_singleGoodMaxRegretUpper`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper_nonneg`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper_le_mean`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_le_singleGoodMaxRegretUpper`: worst-case absolute
  regret over upper-bounded mean–MAD ambiguity sets, uniform bounds, and monotonicity from the
  exact-MAD problem.
- `Papers.arxiv_2510_04343.sup_singleGoodRegretUpper_eq`: exact closed-form piecewise formula for
  `singleGoodMaxRegretUpper μ d p` when `0 < μ`, `0 < d < 2 * μ`, and `0 ≤ p`.
- `Papers.arxiv_2510_04343.sup_singleGoodRegretUpper_zero_mad`,
  `Papers.arxiv_2510_04343.erratum_sup_singleGoodRegretUpper_at_zero_mad`: exact `d = 0`
  evaluation and divergence from  at `p = μ`.
- `Papers.arxiv_2510_04343.erratum_lem_sup_ar2_scenario2c_dual`: counterexample showing why the
  Scenario 2c dual slope `(t - p) / (2 * (t - μ))` in Appendix C fails dual feasibility while
  `dual_bound_linear_upper` repairs the proof.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Appendix C: `singleGoodMaxRegretUpper`
    and `sup_singleGoodRegretUpper_eq`.

## Formalization Notes

1. At `d = 0`, the second and third branches (`p ∈ [μ - d / 2, μ]` and `p ∈ [μ, ∞)`) of
    both contain `p = μ` and evaluate to `μ`, whereas
   `ProbabilityTheory.meanMadUpperAmbiguitySet μ 0 = {Measure.dirac μ}` gives
   `singleGoodMaxRegretUpper μ 0 μ = 0` (`erratum_sup_singleGoodRegretUpper_at_zero_mad`).
2. In Scenario 2c (`μ - d / 2 ≤ p < μ < t ≤ τ₂`, `Main.tex` line 1260), the printed dual choice
   `λ₀ = 0, λ₁ = (t - p) / (2 * (t - μ)), λ₂ = 0` violates dual feasibility at `x = t` whenever
   `t > 2 * μ` and fails to attain `(t - p) * (μ / t)` (`erratum_lem_sup_ar2_scenario2c_dual`).
   Replacing `λ₁` by `(t - p) / t` via `dual_bound_linear_upper` yields the valid bound
   `(t - p) * (μ / t)`.
-/

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_04343

/-! ### Definition and Uniform Bounds -/

section Definition

/-- Worst-case single-good absolute regret `sup_{P ∈ P(μ, d)} (OPT(P) - p * P(X ≥ p))` over
the upper-bounded mean–MAD ambiguity set `ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
noncomputable def singleGoodMaxRegretUpper (μ d p : ℝ) : ℝ :=
  ⨆ P : ProbabilityTheory.meanMadUpperAmbiguitySet μ d,
    singleGoodOpt P.1 - p * P.1.real (Set.Ici p)

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper`. -/
lemma singleGoodMaxRegretUpper_def (μ d p : ℝ) :
    singleGoodMaxRegretUpper μ d p =
      ⨆ P : ProbabilityTheory.meanMadUpperAmbiguitySet μ d,
        singleGoodOpt P.1 - p * P.1.real (Set.Ici p) := by
  rfl

private lemma singleGoodRegret_le_mean_of_mem_upper {P : Measure ℝ} {μ d p : ℝ} (hp : 0 ≤ p)
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤ μ := by
  have hopt : singleGoodOpt P ≤ μ := singleGoodOpt_le_mean hP
  have hrev : 0 ≤ p * P.real (Set.Ici p) := mul_nonneg hp measureReal_nonneg
  linarith

/-- Upper boundedness of the range defining `singleGoodMaxRegretUpper`. -/
theorem bddAbove_singleGoodRegretUpper {μ d p : ℝ} (hp : 0 ≤ p) :
    BddAbove (Set.range fun P : ProbabilityTheory.meanMadUpperAmbiguitySet μ d ↦
      singleGoodOpt P.1 - p * P.1.real (Set.Ici p)) :=
  ⟨μ, Set.forall_mem_range.mpr fun P ↦ singleGoodRegret_le_mean_of_mem_upper hp P.2⟩

/-- Any `P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d` lower bounds
`singleGoodMaxRegretUpper μ d p` for `0 ≤ p`. -/
theorem le_singleGoodMaxRegretUpper {P : Measure ℝ} {μ d p : ℝ} (hp : 0 ≤ p)
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤ singleGoodMaxRegretUpper μ d p := by
  rw [singleGoodMaxRegretUpper_def]
  exact le_ciSup (bddAbove_singleGoodRegretUpper hp) ⟨P, hP⟩

/-- Nonnegativity of `singleGoodMaxRegretUpper μ d p` for `0 ≤ p`. -/
theorem singleGoodMaxRegretUpper_nonneg {μ d p : ℝ} (hp : 0 ≤ p) :
    0 ≤ singleGoodMaxRegretUpper μ d p := by
  rw [singleGoodMaxRegretUpper_def]
  refine Real.iSup_nonneg fun P ↦ ?_
  have hle := le_singleGoodOpt hp P.2
  linarith

/-- Trivial mean upper bound `singleGoodMaxRegretUpper μ d p ≤ μ` for `0 ≤ μ` and `0 ≤ p`. -/
theorem singleGoodMaxRegretUpper_le_mean {μ d p : ℝ} (hμ : 0 ≤ μ) (hp : 0 ≤ p) :
    singleGoodMaxRegretUpper μ d p ≤ μ := by
  rw [singleGoodMaxRegretUpper_def]
  exact Real.iSup_le (fun P ↦ singleGoodRegret_le_mean_of_mem_upper hp P.2) hμ

/-- Exact-MAD worst-case single-good regret is bounded above by the upper-bounded MAD version. -/
theorem singleGoodMaxRegret_le_singleGoodMaxRegretUpper {μ d p : ℝ} (hp : 0 ≤ p) :
    singleGoodMaxRegret μ d p ≤ singleGoodMaxRegretUpper μ d p := by
  rw [singleGoodMaxRegret_def]
  refine Real.iSup_le (fun P ↦ ?_) (singleGoodMaxRegretUpper_nonneg hp)
  exact le_singleGoodMaxRegretUpper hp
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d P.2)

end Definition

/-! ### Case-by-Case Upper and Lower Bounds -/

section CaseAnalysis

private lemma regret_upper_le_of_le_tau1 {P : Measure ℝ} {μ d p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hp₀ : 0 ≤ p) (hpτ : p ≤ μ - d / 2) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤
      max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ)) := by
  rcases hP with ⟨hprob, hInt, hnn, hmean, hmad⟩
  set d' : ℝ := ∫ x, |x - μ| ∂P
  have hd'₀ : 0 ≤ d' := integral_nonneg fun x ↦ abs_nonneg (x - μ)
  have hd'd : d' ≤ d := hmad
  have hd'2 : d' < 2 * μ := hd'd.trans_lt hd
  have hP' : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d' := ⟨hprob, hInt, hnn, hmean, rfl⟩
  have hpμ : p < μ := by linarith
  rcases eq_or_lt_of_le hd'₀ with hd'0 | hd'_pos
  · have hP0 : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ 0 := by rwa [← hd'0] at hP'
    have hdirac : P = Measure.dirac μ := ProbabilityTheory.eq_dirac_of_mem_meanMad_zero hP0
    have hIci : (Measure.dirac μ).real (Set.Ici p) = 1 := by
      rw [Measure.real_def, Measure.dirac_apply_of_mem (Set.mem_Ici.mpr hpμ.le)]
      simp
    rw [hdirac, singleGoodOpt_dirac hμ.le, hIci, mul_one]
    have hdp : 0 ≤ d * p / (2 * μ) := div_nonneg (mul_nonneg hd₀.le hp₀) (by positivity)
    exact (by linarith : μ - p ≤ μ - p + d * p / (2 * μ)).trans (le_max_right _ _)
  · have hreg : singleGoodOpt P - p * P.real (Set.Ici p) ≤ singleGoodMaxRegret μ d' p :=
      le_singleGoodMaxRegret hp₀ hP'
    have hpτ' : p ≤ μ - d' / 2 := by linarith
    rw [sup_singleGoodRegret_eq hμ hd'_pos hd'2 hp₀, ite_eq_left hpτ'] at hreg
    have hμp : 0 < μ - p := sub_pos.mpr hpμ
    have hleft : d' * p / (2 * (μ - p)) ≤ d * p / (2 * (μ - p)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd'd hp₀) (by positivity)
    have hright : μ - p + d' * p / (2 * μ) ≤ μ - p + d * p / (2 * μ) := by
      have hdiv : d' * p / (2 * μ) ≤ d * p / (2 * μ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd'd hp₀) (by positivity)
      linarith
    exact hreg.trans (max_le_max hleft hright)

private lemma linear_upper_le_rhs {μ d t p : ℝ}
    (hμ : 0 < μ) (hd : d < 2 * μ) (hp₀ : 0 ≤ p) (ht : 0 < t)
    (htτ₂ : t ≤ μ + d * μ / (2 * μ - d)) :
    (t - p) * (μ / t) ≤ μ - p + d * p / (2 * μ) := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  set τ₂ : ℝ := μ + d * μ / (2 * μ - d)
  have hτ₂_eq : τ₂ = 2 * μ ^ 2 / (2 * μ - d) := by
    rw [show τ₂ = μ + d * μ / (2 * μ - d) from rfl, add_div' _ _ _ h2μd.ne']
    ring
  have h1 : (t - p) * (μ / t) = μ - p * μ / t := by field_simp [ht.ne']
  have h2 : p * μ / τ₂ ≤ p * μ / t :=
    div_le_div_of_nonneg_left (mul_nonneg hp₀ hμ.le) ht htτ₂
  have h3 : μ - p * μ / τ₂ = μ - p + d * p / (2 * μ) := by
    rw [hτ₂_eq]
    field_simp [hμ.ne', h2μd.ne']
    ring
  linarith

private lemma div_sub_mu_le_rhs_of_le_mu_upper {μ d t p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hpμ : p ≤ μ)
    (htτ : μ + d * μ / (2 * μ - d) ≤ t) :
    d * (t - p) / (2 * (t - μ)) ≤ μ - p + d * p / (2 * μ) := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hτ : d * μ / (2 * μ - d) ≤ t - μ := by linarith
  have htμ : 0 < t - μ := (div_pos (mul_pos hd₀ hμ) h2μd).trans_le hτ
  have hmul : d * μ ≤ (2 * μ - d) * (t - μ) := by linarith [(div_le_iff₀ h2μd).mp hτ]
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hμ
  have h1 : μ * ((μ - p + d * p / (2 * μ)) * (2 * (t - μ))) =
      (2 * μ * (μ - p) + d * p) * (t - μ) := by
    calc
      μ * ((μ - p + d * p / (2 * μ)) * (2 * (t - μ))) =
          (2 * μ * (μ - p) + 2 * μ * (d * p / (2 * μ))) * (t - μ) := by ring
      _ = (2 * μ * (μ - p) + d * p) * (t - μ) := by rw [mul_div_cancel₀ _ (by positivity)]
  have h2 : (2 * μ * (μ - p) + d * p) * (t - μ) - μ * (d * (t - p)) =
      (μ - p) * ((2 * μ - d) * (t - μ) - d * μ) := by ring
  have hnn : 0 ≤ (μ - p) * ((2 * μ - d) * (t - μ) - d * μ) :=
    mul_nonneg (sub_nonneg.mpr hpμ) (sub_nonneg.mpr hmul)
  linarith

private lemma regret_upper_le_of_tau1_lt_le_mu {P : Measure ℝ} {μ d p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hτ₁p : μ - d / 2 < p) (hpμ : p ≤ μ) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤ max p (μ - p + d * p / (2 * μ)) := by
  set B := max p (μ - p + d * p / (2 * μ))
  suffices h : ∀ t : ℝ, 0 ≤ t → t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ B by
    rw [singleGoodOpt_def]
    have hopt : ⨆ t : {t : ℝ // 0 ≤ t}, t.1 * P.real (Set.Ici t.1) ≤ B + p * P.real (Set.Ici p) :=
      ciSup_le fun ⟨t, ht⟩ ↦ by linarith [h t ht]
    linarith
  intro t ht₀
  have hp₀ : 0 ≤ p := by linarith
  rcases le_or_gt t p with htp | hpt
  · exact dual_bound_const_of_le_upper hP ht₀ hp₀ (htp.trans (le_max_left _ _))
  · rcases le_or_gt t μ with htμ | hμt
    · refine dual_bound_const_of_ge_upper hP hpt.le hp₀ hpt.le ?_
      have hdp : 0 ≤ d * p / (2 * μ) := div_nonneg (mul_nonneg hd₀.le hp₀) (by positivity)
      exact (by linarith : t - p ≤ μ - p + d * p / (2 * μ)).trans (le_max_right _ _)
    · rcases le_or_gt t (μ + d * μ / (2 * μ - d)) with htτ₂ | hτ₂t
      · exact dual_bound_linear_upper hP hμ.le (hμ.trans hμt) hpt.le hp₀
          (sub_nonneg.mpr hpt.le)
          ((linear_upper_le_rhs hμ hd hp₀ (hμ.trans hμt) htτ₂).trans (le_max_right _ _))
      · exact dual_bound_right_kink_upper hP hpμ hμt hp₀ hpt.le
          ((div_sub_mu_le_rhs_of_le_mu_upper hμ hd₀ hd hpμ hτ₂t.le).trans (le_max_right _ _))

private lemma lower_twoPointUpper_near_p {μ d p : ℝ}
    (hμ : 0 < μ) (hd : d < 2 * μ) (hτ₁p : μ - d / 2 < p) (hpμ : p ≤ μ) :
    p ≤ singleGoodMaxRegretUpper μ d p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hτ₁ : 0 < μ - d / 2 := by linarith
  have hp_pos : 0 < p := hτ₁.trans hτ₁p
  set δ : ℝ := min (p / 2) (min ((p - (μ - d / 2)) / 2) (ε / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (div_pos (sub_pos.mpr hτ₁p) two_pos)
    (by positivity))
  have hδ_p : δ ≤ p / 2 := min_le_left _ _
  have hδ_τ₁ : δ ≤ (p - (μ - d / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_ε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set x : ℝ := p - δ
  have hx₀ : 0 ≤ x := by dsimp [x]; linarith
  have hxp : x < p := by dsimp [x]; linarith
  have hxμ : x < μ := hxp.trans_le hpμ
  have hmad_x : 2 * (μ - x) ≤ d := by dsimp [x]; linarith
  set y : ℝ := μ + 2 * p * (μ - x) / ε + 1
  have hμx : 0 < μ - x := sub_pos.mpr hxμ
  have hμy : μ < y := by
    dsimp [y]
    have hnn : 0 ≤ 2 * p * (μ - x) / ε := by positivity
    linarith
  have hyμ : 0 < y - μ := sub_pos.mpr hμy
  have hyx : 0 < y - x := sub_pos.mpr (hxμ.trans hμy)
  set w₁ : ℝ := (y - μ) / (y - x)
  set w₂ : ℝ := (μ - x) / (y - x)
  have hw₁ : 0 ≤ w₁ := div_nonneg hyμ.le hyx.le
  have hw₂ : 0 ≤ w₂ := div_nonneg hμx.le hyx.le
  have hsum : w₁ + w₂ + 0 = 1 := by dsimp [w₁, w₂]; field_simp [hyx.ne']; ring
  have hmean : w₁ * x + w₂ * y + 0 * y = μ := by dsimp [w₁, w₂]; field_simp [hyx.ne']; ring
  have hmad : w₁ * |x - μ| + w₂ * |y - μ| + 0 * |y - μ| ≤ d := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxμ.le), abs_of_nonneg hyμ.le, zero_mul, add_zero]
    have hmad_eq : w₁ * -(x - μ) + w₂ * (y - μ) = 2 * (y - μ) * (μ - x) / (y - x) := by
      dsimp [w₁, w₂]; field_simp [hyx.ne']; ring
    rw [hmad_eq, div_le_iff₀ hyx]
    have hle : 2 * (y - μ) * (μ - x) ≤ 2 * (μ - x) * (y - x) := by nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right hmad_x hyx.le)
  set P := threePointMeasure x y y w₁ w₂ 0
  have hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d :=
    mem_meanMadUpperAmbiguitySet_of_threePoint hx₀ (hμ.le.trans hμy.le) (hμ.le.trans hμy.le)
      hw₁ hw₂ le_rfl hsum hmean hmad
  have hIci_x : P.real (Set.Ici x) = 1 := by
    rw [threePointMeasure_real_Ici hw₁ hw₂ le_rfl hsum x]
    have hxy_le : x ≤ y := hxμ.le.trans hμy.le
    simp [hxy_le]
    linarith
  have hIci_p : P.real (Set.Ici p) = w₂ := by
    rw [threePointMeasure_real_Ici hw₁ hw₂ le_rfl hsum p]
    have hpx : ¬ p ≤ x := not_le.mpr hxp
    have hpy : p ≤ y := hpμ.trans hμy.le
    simp [hpx, hpy]
  have hopt : x ≤ singleGoodOpt P := by
    calc
      x = x * P.real (Set.Ici x) := by rw [hIci_x, mul_one]
      _ ≤ singleGoodOpt P := le_singleGoodOpt hx₀ hP
  have hrev : p * P.real (Set.Ici p) ≤ ε / 2 := by
    rw [hIci_p]
    dsimp [w₂]
    rw [mul_div_assoc', div_le_iff₀ hyx]
    have hy_ge : 2 * p * (μ - x) / ε ≤ y - μ := by dsimp [y]; linarith
    have h2p : 2 * p * (μ - x) = ε * (2 * p * (μ - x) / ε) := by field_simp [hε.ne']
    nlinarith
  have hreg := le_singleGoodMaxRegretUpper hp_pos.le hP
  linarith

end CaseAnalysis

/-! ### Main Upper-Bounded MAD Theorems and Errata -/

section MainTheorems

/-- Exact closed-form evaluation of the inner single-good worst-case absolute regret over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d` ( in Appendix C of
`arXiv:2510.04343v2`) for `0 < μ`, `0 < d < 2 * μ`, and `0 ≤ p`. -/
theorem sup_singleGoodRegretUpper_eq {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hp : 0 ≤ p) :
    singleGoodMaxRegretUpper μ d p =
      if p ≤ μ - d / 2 then
        max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ))
      else if p ≤ μ then
        max p (μ - p + d * p / (2 * μ))
      else
        μ := by
  have hne : Nonempty (ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :=
    ⟨⟨Measure.dirac μ, ProbabilityTheory.dirac_mem_meanMadUpperAmbiguitySet hμ.le hd₀.le⟩⟩
  split_ifs with h1 h2
  · refine le_antisymm ?_ ?_
    · rw [singleGoodMaxRegretUpper_def]
      exact ciSup_le fun P ↦ regret_upper_le_of_le_tau1 P.2 hμ hd₀ hd hp h1
    · calc
        max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ))
            = singleGoodMaxRegret μ d p := by
              rw [sup_singleGoodRegret_eq hμ hd₀ hd hp, ite_eq_left h1]
        _ ≤ singleGoodMaxRegretUpper μ d p :=
          singleGoodMaxRegret_le_singleGoodMaxRegretUpper hp
  · have hτ₁p : μ - d / 2 < p := lt_of_not_ge h1
    refine le_antisymm ?_ ?_
    · rw [singleGoodMaxRegretUpper_def]
      exact ciSup_le fun P ↦ regret_upper_le_of_tau1_lt_le_mu P.2 hμ hd₀ hd hτ₁p h2
    · refine max_le (lower_twoPointUpper_near_p hμ hd hτ₁p h2) ?_
      have hex : singleGoodMaxRegret μ d p =
          max (μ - d / 2) (μ - p + d * p / (2 * μ)) := by
        rw [sup_singleGoodRegret_eq hμ hd₀ hd hp, ite_eq_right h1, ite_eq_left h2]
      calc
        μ - p + d * p / (2 * μ) ≤ max (μ - d / 2) (μ - p + d * p / (2 * μ)) := le_max_right _ _
        _ = singleGoodMaxRegret μ d p := hex.symm
        _ ≤ singleGoodMaxRegretUpper μ d p :=
          singleGoodMaxRegret_le_singleGoodMaxRegretUpper hp
  · have hμp : μ < p := lt_of_not_ge h2
    refine le_antisymm (singleGoodMaxRegretUpper_le_mean hμ.le hp) ?_
    have hdirac : Measure.dirac μ ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d :=
      ProbabilityTheory.dirac_mem_meanMadUpperAmbiguitySet hμ.le hd₀.le
    have hIci : (Measure.dirac μ).real (Set.Ici p) = 0 := by
      rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Ici]
      have hnmem : μ ∉ Set.Ici p := hμp.not_ge
      simp [hnmem]
    calc
      μ = singleGoodOpt (Measure.dirac μ) - p * (Measure.dirac μ).real (Set.Ici p) := by
        rw [singleGoodOpt_dirac hμ.le, hIci, mul_zero, sub_zero]
      _ ≤ singleGoodMaxRegretUpper μ d p := le_singleGoodMaxRegretUpper hp hdirac

/-- Exact inner worst-case single-good regret over `ProbabilityTheory.meanMadUpperAmbiguitySet`
when the MAD upper bound vanishes (`d = 0`). -/
theorem sup_singleGoodRegretUpper_zero_mad {μ p : ℝ} (hμ : 0 < μ) (hp : 0 ≤ p) :
    singleGoodMaxRegretUpper μ 0 p = if p ≤ μ then μ - p else μ := by
  have hdirac : Measure.dirac μ ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ 0 :=
    ProbabilityTheory.dirac_mem_meanMadUpperAmbiguitySet hμ.le le_rfl
  have hval : singleGoodOpt (Measure.dirac μ) - p * (Measure.dirac μ).real (Set.Ici p) =
      if p ≤ μ then μ - p else μ := by
    rw [singleGoodOpt_dirac hμ.le]
    have hreal : (Measure.dirac μ).real (Set.Ici p) = if p ≤ μ then 1 else 0 := by
      rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Ici]
      split_ifs with h <;> simp [h]
    rw [hreal]
    split_ifs <;> ring
  refine le_antisymm ?_ ?_
  · rw [singleGoodMaxRegretUpper_def]
    have hne : Nonempty (ProbabilityTheory.meanMadUpperAmbiguitySet μ 0) :=
      ⟨⟨Measure.dirac μ, hdirac⟩⟩
    refine ciSup_le fun P ↦ ?_
    have hP_eq : P.1 = Measure.dirac μ := ProbabilityTheory.eq_dirac_of_mem_meanMadUpper_zero P.2
    rw [hP_eq, hval]
  · rw [← hval]
    exact le_singleGoodMaxRegretUpper hp hdirac

/-- Boundary erratum in  at `d = 0, p = μ`: the second and third branches
both evaluate to `μ`, whereas `ProbabilityTheory.meanMadUpperAmbiguitySet μ 0 = {Measure.dirac μ}`
gives `singleGoodMaxRegretUpper μ 0 μ = 0`. -/
theorem erratum_sup_singleGoodRegretUpper_at_zero_mad {μ : ℝ} (hμ : 0 < μ) :
    singleGoodMaxRegretUpper μ 0 μ = 0 ∧
      max μ (μ - μ + 0 * μ / (2 * μ)) ≠ singleGoodMaxRegretUpper μ 0 μ := by
  have hval : singleGoodMaxRegretUpper μ 0 μ = 0 := by
    rw [sup_singleGoodRegretUpper_zero_mad hμ hμ.le]
    simp
  refine ⟨hval, ?_⟩
  rw [hval]
  have hmax : max μ (μ - μ + 0 * μ / (2 * μ)) = μ := by simp [hμ.le]
  rw [hmax]
  exact hμ.ne'

/-- Interior Case 2 witness `(μ, d, p, t) = (1, 3 / 2, 1 / 2, 3)` for the Scenario 2c
dual-feasibility erratum in the proof of  (`Main.tex`, line 1260): the printed
slope `λ₁ = (t - p) / (2 * (t - μ)) = 5 / 8` satisfies `λ₁ * t < t - p` (`15 / 8 < 5 / 2`) and
`λ₁ * μ ≠ (t - p) * (μ / t)` (`5 / 8 ≠ 5 / 6`), whereas `dual_bound_linear_upper` uses
`λ₁ = (t - p) / t` to establish `(t - p) * (μ / t)`. -/
theorem erratum_lem_sup_ar2_scenario2c_dual :
    let μ : ℝ := 1
    let d : ℝ := 3 / 2
    let p : ℝ := 1 / 2
    let t : ℝ := 3
    let lam₁ : ℝ := (t - p) / (2 * (t - μ))
    (0 < μ ∧ 0 < d ∧ d < 2 * μ ∧
      μ - d / 2 ≤ p ∧ p < μ ∧ μ < t ∧ t ≤ μ + d * μ / (2 * μ - d)) ∧
      lam₁ = 5 / 8 ∧ lam₁ * t < t - p ∧ lam₁ * μ ≠ (t - p) * (μ / t) := by
  norm_num

end MainTheorems

end Papers.arxiv_2510_04343
