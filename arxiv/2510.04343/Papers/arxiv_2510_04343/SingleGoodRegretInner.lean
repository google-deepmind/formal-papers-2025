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

public import Papers.arxiv_2510_04343.SingleGoodDualEnvelope

/-!
# Inner Supremum of Single-Good Absolute Regret under Exact Mean–MAD Ambiguity

This module evaluates the inner worst-case single-good absolute regret
`sup_{P ∈ P(μ, d)} (OPT(P) - p * P(X ≥ p))` over the exact mean–MAD ambiguity set
`ProbabilityTheory.meanMadAmbiguitySet μ d` ( in Appendix B.2 of van Eck,
Kleer, and van Leeuwaarden, `arXiv:2510.04343v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_04343.singleGoodMaxRegret`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_def`,
  `Papers.arxiv_2510_04343.bddAbove_singleGoodRegret`,
  `Papers.arxiv_2510_04343.le_singleGoodMaxRegret`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_nonneg`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_le_mean`: worst-case absolute regret definition
  and uniform bounds.
- `Papers.arxiv_2510_04343.sup_singleGoodRegret_eq`: exact closed-form piecewise formula for
  `singleGoodMaxRegret μ d p` when `0 < μ`, `0 < d < 2 * μ`, and `0 ≤ p`.
- `Papers.arxiv_2510_04343.sup_singleGoodRegret_eq_paper_of_le`: specialization to `0 < d ≤ μ`
  recovering `\eqref{eq:sup_ar2}` verbatim.
- `Papers.arxiv_2510_04343.sup_singleGoodRegret_zero_mad`,
  `Papers.arxiv_2510_04343.erratum_sup_singleGoodRegret_at_zero_mad`: exact `d = 0` evaluation
  and divergence from `\eqref{eq:sup_ar2}` at `p = μ`.
- `Papers.arxiv_2510_04343.erratum_lem_sup_ar_case3_gap`,
  `Papers.arxiv_2510_04343.erratum_lem_sup_ar_at_witness`: exact characterization and witness
  for the Case 3 (`μ < d < 2 * μ`, `μ < p < d * μ / (2 * μ - d)`) discrepancy in
  `\eqref{eq:sup_ar2}`.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Appendix B.2 (, `\eqref{eq:sup_ar2}`): `sup_singleGoodRegret_eq` and
    `sup_singleGoodRegret_eq_paper_of_le`.

## Formalization Notes

1. In Case 3 (`μ ≤ p < τ₂`) of , `\eqref{eq:sup_ar2}` places
   `μ - p + d * p / (2 * μ)` in the second branch of the maximum. For `μ < d < 2 * μ`, Scenario 3e
   (`t > τ₂`) has `d * (t - p) / (2 * (t - μ))` strictly increasing toward `d / 2` rather than
   decreasing to `μ - p + d * p / (2 * μ)`, so the true second branch is `d / 2` (witnessed
   asymptotically by `twoPointRightMeasure μ d y` as `y → ∞`), which strictly exceeds the paper's
   expression whenever `μ < p < d * μ / (2 * μ - d)` (`erratum_lem_sup_ar_case3_gap`,
   `erratum_lem_sup_ar_at_witness`). When `0 < d ≤ μ`, `d / 2 ≤ (μ - d / 2) * (p / μ)` so the
   paper's formula holds (`sup_singleGoodRegret_eq_paper_of_le`).
2. At `d = 0`, `\eqref{eq:sup_ar2}` evaluates at `p = μ` to `μ`, whereas
   `ProbabilityTheory.meanMadAmbiguitySet μ 0 = {Measure.dirac μ}` gives
   `singleGoodMaxRegret μ 0 μ = 0` (`erratum_sup_singleGoodRegret_at_zero_mad`).
-/

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_04343

/-! ### Definition and Uniform Bounds -/

section Definition

/-- Worst-case single-good absolute regret `sup_{P ∈ P(μ, d)} (OPT(P) - p * P(X ≥ p))` over
the exact mean–MAD ambiguity set `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
noncomputable def singleGoodMaxRegret (μ d p : ℝ) : ℝ :=
  ⨆ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
    singleGoodOpt P.1 - p * P.1.real (Set.Ici p)

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodMaxRegret`. -/
lemma singleGoodMaxRegret_def (μ d p : ℝ) :
    singleGoodMaxRegret μ d p =
      ⨆ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        singleGoodOpt P.1 - p * P.1.real (Set.Ici p) := by
  rfl

private lemma singleGoodRegret_le_mean_of_mem {P : Measure ℝ} {μ d p : ℝ} (hp : 0 ≤ p)
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤ μ := by
  have hopt : singleGoodOpt P ≤ μ :=
    singleGoodOpt_le_mean
      (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
  have hrev : 0 ≤ p * P.real (Set.Ici p) := mul_nonneg hp measureReal_nonneg
  linarith

/-- Upper boundedness of the range defining `singleGoodMaxRegret`. -/
theorem bddAbove_singleGoodRegret {μ d p : ℝ} (hp : 0 ≤ p) :
    BddAbove (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet μ d ↦
      singleGoodOpt P.1 - p * P.1.real (Set.Ici p)) :=
  ⟨μ, Set.forall_mem_range.mpr fun P ↦ singleGoodRegret_le_mean_of_mem hp P.2⟩

/-- Any `P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d` lower bounds `singleGoodMaxRegret μ d p`
for `0 ≤ p`. -/
theorem le_singleGoodMaxRegret {P : Measure ℝ} {μ d p : ℝ} (hp : 0 ≤ p)
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤ singleGoodMaxRegret μ d p := by
  rw [singleGoodMaxRegret_def]
  exact le_ciSup (bddAbove_singleGoodRegret hp) ⟨P, hP⟩

/-- Nonnegativity of `singleGoodMaxRegret μ d p` for `0 ≤ p`. -/
theorem singleGoodMaxRegret_nonneg {μ d p : ℝ} (hp : 0 ≤ p) :
    0 ≤ singleGoodMaxRegret μ d p := by
  rw [singleGoodMaxRegret_def]
  refine Real.iSup_nonneg fun P ↦ ?_
  have hle := le_singleGoodOpt hp
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d P.2)
  linarith

/-- Trivial mean upper bound `singleGoodMaxRegret μ d p ≤ μ` for `0 ≤ μ` and `0 ≤ p`. -/
theorem singleGoodMaxRegret_le_mean {μ d p : ℝ} (hμ : 0 ≤ μ) (hp : 0 ≤ p) :
    singleGoodMaxRegret μ d p ≤ μ := by
  rw [singleGoodMaxRegret_def]
  exact Real.iSup_le (fun P ↦ singleGoodRegret_le_mean_of_mem hp P.2) hμ

end Definition

/-! ### Dual Upper Bounds Across All Scenarios -/

section DualUpperBounds

private lemma dual_bound_le_mu {P : Measure ℝ} {μ d t p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (ht₀ : 0 ≤ t) (htp : t ≤ p) (htμ : t ≤ μ) :
    t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ μ - d / 2 := by
  refine dual_envelope_piecewise_exact hP (vμ := μ) (βL := 1) (βR := 0) ?_ ?_ ?_
  · intro x hx _
    have hlin : μ + 1 * (x - μ) = x := by ring
    rw [hlin]
    by_cases htx : t ≤ x <;> by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · intro x hμx
    have htx : t ≤ x := htμ.trans hμx
    by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · linarith

private lemma dual_bound_case3c {P : Measure ℝ} {μ d t p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hμt : μ ≤ t) (htp : t ≤ p) :
    t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ (μ - d / 2) * (t / μ) := by
  have ht₀ : 0 ≤ t := hμ.le.trans hμt
  have hp₀ : 0 ≤ p := ht₀.trans htp
  refine dual_envelope_piecewise_exact hP (vμ := t) (βL := t / μ) (βR := 0) ?_ ?_ ?_
  · intro x hx hxμ
    have hlin : t + (t / μ) * (x - μ) = (t / μ) * x := by field_simp [hμ.ne']; ring
    rw [hlin]
    have hnn : 0 ≤ (t / μ) * x := mul_nonneg (div_nonneg ht₀ hμ.le) hx
    by_cases htx : t ≤ x
    · have hx_eq : x = μ := le_antisymm hxμ (hμt.trans htx)
      by_cases hpx : p ≤ x <;>
        simp only [Set.indicator_apply, Set.mem_Ici, htx, hpx, ↓reduceIte, mul_one, mul_zero,
          sub_zero]
      · rw [hx_eq, div_mul_cancel₀ _ hμ.ne']; linarith
      · rw [hx_eq, div_mul_cancel₀ _ hμ.ne']
    · by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · intro x _
    by_cases htx : t ≤ x <;> by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · have hid : t + ((0 - t / μ) / 2) * d = (μ - d / 2) * (t / μ) := by
      field_simp [hμ.ne']; ring
    linarith

private lemma dual_bound_case3d {P : Measure ℝ} {μ d t p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hμp : μ ≤ p) (hpt : p ≤ t) :
    t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ (t - p) * (1 - d / (2 * μ)) := by
  have hp₀ : 0 ≤ p := hμ.le.trans hμp
  have htp : 0 ≤ t - p := sub_nonneg.mpr hpt
  refine dual_envelope_piecewise_exact hP (vμ := t - p) (βL := (t - p) / μ) (βR := 0) ?_ ?_ ?_
  · intro x hx hxμ
    have hlin : (t - p) + ((t - p) / μ) * (x - μ) = ((t - p) / μ) * x := by
      field_simp [hμ.ne']; ring
    rw [hlin]
    have hnn : 0 ≤ ((t - p) / μ) * x := mul_nonneg (div_nonneg htp hμ.le) hx
    by_cases htx : t ≤ x
    · have hpx : p ≤ x := hpt.trans htx
      have hx_eq : x = μ := le_antisymm hxμ (hμp.trans hpx)
      simp only [Set.indicator_apply, Set.mem_Ici, htx, hpx, ↓reduceIte, mul_one]
      rw [hx_eq, div_mul_cancel₀ _ hμ.ne']
    · by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · intro x _
    by_cases htx : t ≤ x
    · have hpx : p ≤ x := hpt.trans htx
      simp [htx, hpx]
    · by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · have hid : (t - p) + ((0 - (t - p) / μ) / 2) * d = (t - p) * (1 - d / (2 * μ)) := by
      field_simp [hμ.ne']; ring
    linarith

private lemma dual_bound_case3e {P : Measure ℝ} {μ d t p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hμp : μ ≤ p) (hpt : p < t) :
    t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ d * (t - p) / (2 * (t - μ)) := by
  have hp₀ : 0 ≤ p := hμ.le.trans hμp
  have htμ : 0 < t - μ := sub_pos.mpr (hμp.trans_lt hpt)
  have htp : 0 ≤ t - p := sub_nonneg.mpr hpt.le
  refine dual_envelope_piecewise_exact hP (vμ := 0) (βL := 0) (βR := (t - p) / (t - μ)) ?_ ?_ ?_
  · intro x _ hxμ
    by_cases htx : t ≤ x
    · exfalso; linarith
    · by_cases hpx : p ≤ x <;> simp [htx, hpx]; linarith
  · intro x hμx
    have hnn : 0 ≤ ((t - p) / (t - μ)) * (x - μ) :=
      mul_nonneg (div_nonneg htp htμ.le) (sub_nonneg.mpr hμx)
    by_cases htx : t ≤ x
    · have hpx : p ≤ x := hpt.le.trans htx
      have hle : t - p ≤ ((t - p) / (t - μ)) * (x - μ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ htμ]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right htx μ) htp
      simp only [Set.indicator_apply, Set.mem_Ici, htx, hpx, ↓reduceIte, mul_one]
      linarith
    · by_cases hpx : p ≤ x <;> simp [htx, hpx] <;> linarith
  · have hid : 0 + (((t - p) / (t - μ) - 0) / 2) * d = d * (t - p) / (2 * (t - μ)) := by
      field_simp [htμ.ne']; ring
    linarith

private lemma tau2_sub_mul_one_sub_mad {μ d p : ℝ} (hμ : 0 < μ) (hd : d < 2 * μ) :
    ((μ + d * μ / (2 * μ - d)) - p) * (1 - d / (2 * μ)) = μ - p + d * p / (2 * μ) := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have h1 : 1 - d / (2 * μ) = (2 * μ - d) / (2 * μ) := by rw [sub_div' (by positivity)]; ring
  have h2 : μ + d * μ / (2 * μ - d) - p = ((μ - p) * (2 * μ - d) + d * μ) / (2 * μ - d) := by
    rw [add_comm μ, add_sub_assoc, div_add' _ _ _ h2μd.ne']; ring
  rw [h1, h2, div_mul_div_cancel₀ h2μd.ne']
  have h3 : ((μ - p) * (2 * μ - d) + d * μ) / (2 * μ) =
      (2 * μ * (μ - p) + d * p) / (2 * μ) := by ring
  rw [h3, add_div, mul_div_cancel_left₀ _ (by positivity)]

private lemma rhs_le_half_mad_of_mu_le {μ d p : ℝ} (hμ : 0 < μ) (hd : d < 2 * μ) (hμp : μ ≤ p) :
    μ - p + d * p / (2 * μ) ≤ d / 2 := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * μ)
  have h1 : 2 * μ * (μ - p + d * p / (2 * μ)) = 2 * μ * (μ - p) + d * p := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
  have h2 : 2 * μ * (d / 2) = μ * d := by ring
  rw [h1, h2]
  nlinarith

private lemma div_sub_mu_le_rhs_of_le_mu {μ d t p : ℝ}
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

private lemma div_sub_mu_le_half_mad_of_mu_le {μ d t p : ℝ}
    (hd₀ : 0 ≤ d) (hμp : μ ≤ p) (hpt : p < t) :
    d * (t - p) / (2 * (t - μ)) ≤ d / 2 := by
  have htμ : 0 < t - μ := sub_pos.mpr (hμp.trans_lt hpt)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma mid_exact_le_rhs {μ d t p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hp₀ : 0 ≤ p) (ht : 0 < t) (hpt : p ≤ t) (htμ : t ≤ μ) :
    (t - p) * (2 * μ - d) / (2 * t) ≤ μ - p + d * p / (2 * μ) := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hμ
  have h1 : μ * ((μ - p + d * p / (2 * μ)) * (2 * t)) = (2 * μ * (μ - p) + d * p) * t := by
    calc
      μ * ((μ - p + d * p / (2 * μ)) * (2 * t)) =
          (2 * μ * (μ - p) + 2 * μ * (d * p / (2 * μ))) * t := by ring
      _ = (2 * μ * (μ - p) + d * p) * t := by rw [mul_div_cancel₀ _ (by positivity)]
  have h2 : (2 * μ * (μ - p) + d * p) * t - μ * ((t - p) * (2 * μ - d)) =
      d * μ * (t - p) + 2 * μ * p * (μ - t) + d * p * t := by ring
  have ht1 : 0 ≤ d * μ * (t - p) := mul_nonneg (mul_nonneg hd₀.le hμ.le) (sub_nonneg.mpr hpt)
  have ht2 : 0 ≤ 2 * μ * p * (μ - t) :=
    mul_nonneg (mul_nonneg (by positivity) hp₀) (sub_nonneg.mpr htμ)
  have ht3 : 0 ≤ d * p * t := mul_nonneg (mul_nonneg hd₀.le hp₀) ht.le
  linarith

private lemma dual_bound_of_p_lt_le_mu {P : Measure ℝ} {μ d t p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hp₀ : 0 ≤ p) (hpμ : p ≤ μ) (hpt : p < t) :
    t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ μ - p + d * p / (2 * μ) := by
  rcases le_or_gt t (μ - d / 2) with htτ₁ | hτ₁t
  · refine dual_bound_const_of_ge_upper
      (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
      hpt.le hp₀ hpt.le ?_
    have hdp : 0 ≤ d * p / (2 * μ) := div_nonneg (mul_nonneg hd₀.le hp₀) (by positivity)
    linarith
  · have htpos : 0 < t := by linarith
    rcases le_or_gt t μ with htμ | hμt
    · refine dual_bound_mid_exact hP htpos htμ (Or.inl hpt.le) hp₀ (sub_nonneg.mpr hpt.le) ?_
      exact mid_exact_le_rhs hμ hd₀ hp₀ htpos hpt.le htμ
    · rcases le_or_gt t (μ + d * μ / (2 * μ - d)) with htτ₂ | hτ₂t
      · refine dual_bound_flat_right_exact hP hμ hpμ hμt.le hp₀ (sub_nonneg.mpr hpt.le) ?_
        have h1m : 0 ≤ 1 - d / (2 * μ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd.le)
        calc (t - p) * (1 - d / (2 * μ))
            ≤ ((μ + d * μ / (2 * μ - d)) - p) * (1 - d / (2 * μ)) :=
              mul_le_mul_of_nonneg_right (by linarith) h1m
          _ = μ - p + d * p / (2 * μ) := tau2_sub_mul_one_sub_mad hμ hd
      · exact dual_bound_right_kink hP hpμ hμt hp₀ hpt.le
          (div_sub_mu_le_rhs_of_le_mu hμ hd₀ hd hpμ hτ₂t.le)

private lemma regret_le_of_le_tau1 {P : Measure ℝ} {μ d p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hp₀ : 0 ≤ p) (hpτ : p ≤ μ - d / 2) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤
      max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ)) := by
  set B := max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ))
  suffices h : ∀ t : ℝ, 0 ≤ t → t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ B by
    rw [singleGoodOpt_def]
    have hopt : ⨆ t : {t : ℝ // 0 ≤ t}, t.1 * P.real (Set.Ici t.1) ≤ B + p * P.real (Set.Ici p) :=
      ciSup_le fun ⟨t, ht⟩ ↦ by linarith [h t ht]
    linarith
  intro t ht₀
  have hpμ : p < μ := by linarith
  rcases le_or_gt t p with htp | hpt
  · refine dual_bound_left_kink hP htp hpμ ht₀ hp₀ ?_
    have hid : t - p * (1 - d / (2 * (μ - p))) = t - p + d * p / (2 * (μ - p)) := by
      field_simp [(sub_pos.mpr hpμ).ne']; ring
    rw [hid]
    exact (by linarith : t - p + d * p / (2 * (μ - p)) ≤ d * p / (2 * (μ - p))).trans
      (le_max_left _ _)
  · exact (dual_bound_of_p_lt_le_mu hP hμ hd₀ hd hp₀ hpμ.le hpt).trans (le_max_right _ _)

private lemma regret_le_of_tau1_lt_le_mu {P : Measure ℝ} {μ d p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hτ₁p : μ - d / 2 < p) (hpμ : p ≤ μ) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤
      max (μ - d / 2) (μ - p + d * p / (2 * μ)) := by
  set B := max (μ - d / 2) (μ - p + d * p / (2 * μ))
  suffices h : ∀ t : ℝ, 0 ≤ t → t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ B by
    rw [singleGoodOpt_def]
    have hopt : ⨆ t : {t : ℝ // 0 ≤ t}, t.1 * P.real (Set.Ici t.1) ≤ B + p * P.real (Set.Ici p) :=
      ciSup_le fun ⟨t, ht⟩ ↦ by linarith [h t ht]
    linarith
  intro t ht₀
  have hp₀ : 0 ≤ p := by linarith
  rcases le_or_gt t p with htp | hpt
  · exact (dual_bound_le_mu hP ht₀ htp (htp.trans hpμ)).trans (le_max_left _ _)
  · exact (dual_bound_of_p_lt_le_mu hP hμ hd₀ hd hp₀ hpμ hpt).trans (le_max_right _ _)

private lemma regret_le_of_mu_lt_le_tau2 {P : Measure ℝ} {μ d p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hμp : μ < p) :
    singleGoodOpt P - p * P.real (Set.Ici p) ≤ max ((μ - d / 2) * (p / μ)) (d / 2) := by
  set B := max ((μ - d / 2) * (p / μ)) (d / 2)
  suffices h : ∀ t : ℝ, 0 ≤ t → t * P.real (Set.Ici t) - p * P.real (Set.Ici p) ≤ B by
    have hopt : singleGoodOpt P ≤ B + p * P.real (Set.Ici p) := by
      rw [singleGoodOpt_def]
      exact ciSup_le fun ⟨t, ht⟩ ↦ by linarith [h t ht]
    linarith
  intro t ht₀
  have hτ₁ : 0 < μ - d / 2 := by linarith
  rcases le_or_gt t μ with htμ | hμt
  · have h1 : μ - d / 2 ≤ (μ - d / 2) * (p / μ) :=
      le_mul_of_one_le_right hτ₁.le ((one_le_div hμ).mpr hμp.le)
    exact (dual_bound_le_mu hP ht₀ (htμ.trans hμp.le) htμ).trans (h1.trans (le_max_left _ _))
  · rcases le_or_gt t p with htp | hpt
    · have h1 : (μ - d / 2) * (t / μ) ≤ (μ - d / 2) * (p / μ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htp hμ.le) hτ₁.le
      exact (dual_bound_case3c hP hμ hμt.le htp).trans (h1.trans (le_max_left _ _))
    · rcases le_or_gt t (μ + d * μ / (2 * μ - d)) with htτ₂ | _
      · have h1m : 0 ≤ 1 - d / (2 * μ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd.le)
        refine (dual_bound_case3d hP hμ hμp.le hpt.le).trans ?_
        calc
          (t - p) * (1 - d / (2 * μ))
              ≤ ((μ + d * μ / (2 * μ - d)) - p) * (1 - d / (2 * μ)) :=
                mul_le_mul_of_nonneg_right (by linarith) h1m
          _ = μ - p + d * p / (2 * μ) := tau2_sub_mul_one_sub_mad hμ hd
          _ ≤ d / 2 := rhs_le_half_mad_of_mu_le hμ hd hμp.le
          _ ≤ B := le_max_right _ _
      · exact (dual_bound_case3e hP hμ hμp.le hpt).trans
          ((div_sub_mu_le_half_mad_of_mu_le hd₀.le hμp.le hpt).trans (le_max_right _ _))

end DualUpperBounds

/-! ### Primal Witness Lower Bounds -/

section PrimalLowerBounds

private lemma twoPointLeft_zero_facts {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    let P := twoPointLeftMeasure μ d 0
    let τ₂ := μ + d * μ / (2 * μ - d)
    P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d ∧
      P = ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * μ)) ∧
      μ - d / (2 * (d / (2 * μ))) = 0 ∧
      μ + d / (2 * (1 - d / (2 * μ))) = τ₂ ∧
      0 < τ₂ ∧
      τ₂ * (1 - d / (2 * μ)) ≤ singleGoodOpt P := by
  have hτ₁ : 0 < μ - d / 2 := by linarith
  have hP : twoPointLeftMeasure μ d 0 ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
    twoPointLeftMeasure_mem_meanMadAmbiguitySet hμ hd₀.le le_rfl hτ₁
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hτ₂ : 0 < μ + d * μ / (2 * μ - d) := hμ.trans (lt_add_of_pos_right μ
    (div_pos (mul_pos hd₀ hμ) h2μd))
  have hleft : μ - d / (2 * (d / (2 * μ))) = 0 := by field_simp [hμ.ne', hd₀.ne']; ring
  have hright : μ + d / (2 * (1 - d / (2 * μ))) = μ + d * μ / (2 * μ - d) := by
    have h1 : 1 - d / (2 * μ) = (2 * μ - d) / (2 * μ) := by rw [sub_div' (by positivity)]; ring
    rw [h1]
    have h2 : d / (2 * ((2 * μ - d) / (2 * μ))) = d * μ / (2 * μ - d) := by
      field_simp [hμ.ne', h2μd.ne']
    rw [h2]
  have hP_eq : twoPointLeftMeasure μ d 0 =
      ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * μ)) := by
    simp [twoPointLeftMeasure_def]
  have hα₀ : 0 ≤ d / (2 * μ) := div_nonneg hd₀.le (by positivity)
  have hα₁ : d / (2 * μ) ≤ 1 := (div_le_one (by positivity)).mpr hd.le
  have hIci : (twoPointLeftMeasure μ d 0).real (Set.Ici (μ + d * μ / (2 * μ - d))) =
      1 - d / (2 * μ) := by
    rw [hP_eq]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα₀ hα₁
      (by rw [hleft]; exact hτ₂) (by rw [hright])
  refine ⟨hP, hP_eq, hleft, hright, hτ₂, ?_⟩
  rw [← hIci]
  exact le_singleGoodOpt hτ₂.le
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)

private lemma lower_twoPointLeft_zero {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) (hpτ : p ≤ μ + d * μ / (2 * μ - d)) :
    μ - p + d * p / (2 * μ) ≤ singleGoodMaxRegret μ d p := by
  rcases twoPointLeft_zero_facts hμ hd₀ hd with ⟨hP, hP_eq, hleft, hright, _, hopt⟩
  set P := twoPointLeftMeasure μ d 0
  set α : ℝ := d / (2 * μ)
  have hα₀ : 0 ≤ α := div_nonneg hd₀.le (by positivity)
  have hα₁ : α ≤ 1 := (div_le_one (by positivity)).mpr hd.le
  have hrev_p : p * P.real (Set.Ici p) = p * (1 - α) := by
    rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · simp
    · rw [hP_eq, ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα₀ hα₁
        (by rw [hleft]; exact hp_pos) (by rw [hright]; exact hpτ)]
  have hval : (μ + d * μ / (2 * μ - d)) * (1 - α) - p * (1 - α) = μ - p + d * p / (2 * μ) := by
    simpa [α, sub_mul] using tau2_sub_mul_one_sub_mad hμ hd
  calc
    μ - p + d * p / (2 * μ) = (μ + d * μ / (2 * μ - d)) * (1 - α) - p * (1 - α) := hval.symm
    _ ≤ singleGoodOpt P - p * P.real (Set.Ici p) := by linarith [hopt, hrev_p]
    _ ≤ singleGoodMaxRegret μ d p := le_singleGoodMaxRegret hp₀ hP

private lemma lower_twoPointLeft_zero_gt_tau2 {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hτ₂p : μ + d * μ / (2 * μ - d) < p) :
    μ ≤ singleGoodMaxRegret μ d p := by
  rcases twoPointLeft_zero_facts hμ hd₀ hd with ⟨hP, hP_eq, _, hright, hτ₂, hopt⟩
  set P := twoPointLeftMeasure μ d 0
  have hα₀ : 0 ≤ d / (2 * μ) := div_nonneg hd₀.le (by positivity)
  have hα₁ : d / (2 * μ) ≤ 1 := (div_le_one (by positivity)).mpr hd.le
  have hIci_p : P.real (Set.Ici p) = 0 := by
    rw [hP_eq]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_gt hα₀ hα₁ hd₀.le
      (by rw [hright]; exact hτ₂p)
  have hmu_eq : (μ + d * μ / (2 * μ - d)) * (1 - d / (2 * μ)) = μ := by
    simpa using tau2_sub_mul_one_sub_mad (p := 0) hμ hd
  have hp₀ : 0 ≤ p := hτ₂.le.trans hτ₂p.le
  calc
    μ ≤ singleGoodOpt P - p * P.real (Set.Ici p) := by
      rw [hIci_p, mul_zero, sub_zero, ← hmu_eq]; exact hopt
    _ ≤ singleGoodMaxRegret μ d p := le_singleGoodMaxRegret hp₀ hP

private lemma twoPointLeft_regret_ge {μ d x p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d)
    (hx₀ : 0 ≤ x) (hxτ : x < μ - d / 2) (hxp : x < p) (hpμ : p ≤ μ) :
    x - p * (1 - d / (2 * (μ - x))) ≤ singleGoodMaxRegret μ d p := by
  set P := twoPointLeftMeasure μ d x
  have hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
    twoPointLeftMeasure_mem_meanMadAmbiguitySet hμ hd₀.le hx₀ hxτ
  set α : ℝ := d / (2 * (μ - x))
  have hP_eq : P = ProbabilityTheory.twoPointMeanMadMeasure μ d α := rfl
  have hμx : 0 < μ - x := by linarith
  have hα₀ : 0 ≤ α := div_nonneg hd₀.le (by positivity)
  have hα_lt : α < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hleft : μ - d / (2 * α) = x := by dsimp [α]; field_simp [hμx.ne', hd₀.ne']; ring
  have hright_gt : μ < μ + d / (2 * (1 - α)) :=
    lt_add_of_pos_right μ (div_pos hd₀ (mul_pos two_pos (sub_pos.mpr hα_lt)))
  have hIci_x : P.real (Set.Ici x) = 1 := by
    rw [hP_eq]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_le hα₀ hα_lt.le hd₀.le
      (by rw [hleft])
  have hIci_p : P.real (Set.Ici p) = 1 - α := by
    rw [hP_eq]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα₀ hα_lt.le
      (by rw [hleft]; exact hxp) (hpμ.trans hright_gt.le)
  have hopt : x ≤ singleGoodOpt P := by
    calc
      x = x * P.real (Set.Ici x) := by rw [hIci_x, mul_one]
      _ ≤ singleGoodOpt P :=
        le_singleGoodOpt hx₀
          (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
  have hp₀ : 0 ≤ p := hx₀.trans hxp.le
  calc
    x - p * (1 - d / (2 * (μ - x))) = x - p * P.real (Set.Ici p) := by rw [hIci_p]
    _ ≤ singleGoodOpt P - p * P.real (Set.Ici p) := by linarith
    _ ≤ singleGoodMaxRegret μ d p := le_singleGoodMaxRegret hp₀ hP

private lemma lower_twoPointLeft_near_p {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hp₀ : 0 ≤ p) (hpτ : p ≤ μ - d / 2) :
    d * p / (2 * (μ - p)) ≤ singleGoodMaxRegret μ d p := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · simpa using singleGoodMaxRegret_nonneg le_rfl
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpμ : p < μ := by linarith
  have hμp : 0 < μ - p := sub_pos.mpr hpμ
  set M : ℝ := d * p / (2 * (μ - p) ^ 2) + 2
  have hM : 0 < M := by positivity
  set δ : ℝ := min (p / 2) (ε / M)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε hM)
  have hMδ : M * δ ≤ ε := by
    calc
      M * δ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = ε := mul_div_cancel₀ ε hM.ne'
  set x : ℝ := p - δ
  have hx₀ : 0 ≤ x := by have : δ ≤ p / 2 := min_le_left _ _; dsimp [x]; linarith
  have hxτ : x < μ - d / 2 := by dsimp [x]; linarith
  have hxp : x < p := by dsimp [x]; linarith
  have hreg := twoPointLeft_regret_ge hμ hd₀ hx₀ hxτ hxp hpμ.le
  have hreg_eq : x - p * (1 - d / (2 * (μ - x))) = d * p / (2 * (μ - x)) - δ := by
    dsimp [x]; ring
  have hgap : d * p / (2 * (μ - p)) - d * p / (2 * (μ - x)) ≤
      d * p / (2 * (μ - p) ^ 2) * δ := by
    have hx' : μ - x = μ - p + δ := by dsimp [x]; ring
    have hsub : d * p / (2 * (μ - p)) - d * p / (2 * (μ - x)) =
        d * p * δ / (2 * (μ - p) * (μ - x)) := by
      rw [hx']
      field_simp [hμp.ne', (by linarith : μ - p + δ ≠ 0)]
      ring
    rw [hsub]
    have hden : 2 * (μ - p) ^ 2 ≤ 2 * (μ - p) * (μ - x) := by rw [hx']; nlinarith
    calc
      d * p * δ / (2 * (μ - p) * (μ - x)) ≤ d * p * δ / (2 * (μ - p) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = d * p / (2 * (μ - p) ^ 2) * δ := by ring
  have hM_le : d * p / (2 * (μ - p) ^ 2) * δ + δ ≤ M * δ := by dsimp [M]; nlinarith
  linarith

private lemma lower_twoPointLeft_near_tau1 {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hτ₁p : μ - d / 2 < p) (hpμ : p ≤ μ) :
    μ - d / 2 ≤ singleGoodMaxRegret μ d p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set τ₁ : ℝ := μ - d / 2
  have hτ₁ : 0 < τ₁ := by dsimp [τ₁]; linarith
  have hp₀ : 0 ≤ p := hτ₁.le.trans hτ₁p.le
  set M : ℝ := 1 + 2 * p / d
  have hM : 0 < M := by positivity
  set δ : ℝ := min (τ₁ / 2) (ε / M)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε hM)
  have hMδ : M * δ ≤ ε := by
    calc
      M * δ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = ε := mul_div_cancel₀ ε hM.ne'
  set x : ℝ := τ₁ - δ
  have hx₀ : 0 ≤ x := by have : δ ≤ τ₁ / 2 := min_le_left _ _; dsimp [x]; linarith
  have hxτ : x < μ - d / 2 := by dsimp [x, τ₁]; linarith
  have hxp : x < p := hxτ.trans hτ₁p
  have hreg := twoPointLeft_regret_ge hμ hd₀ hx₀ hxτ hxp hpμ
  have h1α : 1 - d / (2 * (μ - x)) = 2 * δ / (d + 2 * δ) := by
    have hμx_eq : 2 * (μ - x) = d + 2 * δ := by dsimp [x, τ₁]; ring
    rw [hμx_eq, sub_div' (by positivity)]
    ring
  have h1α_le : 1 - d / (2 * (μ - x)) ≤ 2 * δ / d := by
    rw [h1α]
    exact div_le_div_of_nonneg_left (by positivity) hd₀ (by linarith)
  have hp_le : p * (1 - d / (2 * (μ - x))) ≤ p * (2 * δ / d) :=
    mul_le_mul_of_nonneg_left h1α_le hp₀
  have hM_eq : δ + p * (2 * δ / d) = M * δ := by dsimp [M]; ring
  have hx_eq : x = τ₁ - δ := rfl
  linarith

private lemma lower_threePointRight_near_p {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hμp : μ < p) (hpτ : p ≤ μ + d * μ / (2 * μ - d)) :
    (μ - d / 2) * (p / μ) ≤ singleGoodMaxRegret μ d p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hp₀ : 0 ≤ p := hμ.le.trans hμp.le
  have hp_pos : 0 < p := hμ.trans hμp
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  set δ : ℝ := min ((p - μ) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδp : δ < p - μ := (min_le_left _ _).trans_lt (by linarith)
  have hδe : δ ≤ ε / 2 := min_le_right _ _
  set y : ℝ := p - δ
  have hμy : μ < y := by linarith
  have hyp : y < p := by linarith
  set τ₂ : ℝ := μ + d * μ / (2 * μ - d)
  set z : ℝ := τ₂ + 2 * p * μ / ε
  have hyτ : y < τ₂ := hyp.trans_le hpτ
  have hτz : τ₂ < z := lt_add_of_pos_right τ₂ (by positivity)
  have hyz : y < z := hyτ.trans hτz
  have hmid : 0 ≤ 2 * (z - μ) * (μ - 0) - d * (z - 0) := by
    have hzτ : d * μ / (2 * μ - d) ≤ z - μ := by linarith
    have hmul : d * μ ≤ (2 * μ - d) * (z - μ) := by linarith [(div_le_iff₀ h2μd).mp hzτ]
    linarith
  have hhigh : 0 ≤ d * (y - 0) - 2 * (y - μ) * (μ - 0) := by
    have hyτ' : y - μ ≤ d * μ / (2 * μ - d) := by linarith
    have hmul : (2 * μ - d) * (y - μ) ≤ d * μ := by linarith [(le_div_iff₀ h2μd).mp hyτ']
    linarith
  set P := threePointRightMeasure μ d 0 y z
  have hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
    threePointRightMeasure_mem_meanMadAmbiguitySet le_rfl hμ hμy.le hyz hmid hhigh hd₀.le
  set den : ℝ := 2 * (μ - 0) * (z - y)
  have hden : 0 < den := by dsimp [den]; positivity
  set w₁ : ℝ := d / (2 * (μ - 0))
  set w₂ : ℝ := (2 * (z - μ) * (μ - 0) - d * (z - 0)) / den
  set w₃ : ℝ := (d * (y - 0) - 2 * (y - μ) * (μ - 0)) / den
  have hw₁ : 0 ≤ w₁ := div_nonneg hd₀.le (by linarith)
  have hw₂ : 0 ≤ w₂ := div_nonneg hmid hden.le
  have hw₃ : 0 ≤ w₃ := div_nonneg hhigh hden.le
  have hsum : w₁ + w₂ + w₃ = 1 := by
    dsimp [w₁, w₂, w₃, den]
    field_simp [hμ.ne', (sub_pos.mpr hyz).ne']; ring
  have hP_eq : P = threePointMeasure 0 y z w₁ w₂ w₃ := rfl
  have hIci_y : P.real (Set.Ici y) = 1 - d / (2 * μ) := by
    rw [hP_eq, threePointMeasure_real_Ici hw₁ hw₂ hw₃ hsum y]
    have hy0 : ¬ y ≤ 0 := by linarith
    have hw1_eq : w₁ = d / (2 * μ) := by dsimp [w₁]; ring
    simp [hy0, hyz.le]; linarith
  have hIci_p : P.real (Set.Ici p) = w₃ := by
    rw [hP_eq, threePointMeasure_real_Ici hw₁ hw₂ hw₃ hsum p]
    have hp0 : ¬ p ≤ 0 := by linarith
    have hpy : ¬ p ≤ y := by linarith
    simp [hp0, hpy, hpτ.trans hτz.le]
  have hw₃_le : w₃ ≤ ε / (2 * p) := by
    have hnum : d * (y - 0) - 2 * (y - μ) * (μ - 0) ≤ 2 * μ ^ 2 := by
      have : 2 * μ ^ 2 - (d * (y - 0) - 2 * (y - μ) * (μ - 0)) = (2 * μ - d) * y := by ring
      nlinarith [mul_nonneg h2μd.le (hμ.le.trans hμy.le)]
    have hzy : 2 * p * μ / ε ≤ z - y := by linarith
    have hden_ge : 2 * μ * (2 * p * μ / ε) ≤ den := by dsimp [den]; nlinarith
    have hw₃_1 : w₃ ≤ 2 * μ ^ 2 / den := div_le_div_of_nonneg_right hnum hden.le
    have hw₃_2 : 2 * μ ^ 2 / den ≤ 2 * μ ^ 2 / (2 * μ * (2 * p * μ / ε)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have hw₃_3 : 2 * μ ^ 2 / (2 * μ * (2 * p * μ / ε)) = ε / (2 * p) := by
      field_simp [hμ.ne', hp_pos.ne', hε.ne']
    linarith
  have hrev_le : p * P.real (Set.Ici p) ≤ ε / 2 := by
    rw [hIci_p]
    calc p * w₃ ≤ p * (ε / (2 * p)) := mul_le_mul_of_nonneg_left hw₃_le hp₀
      _ = ε / 2 := by field_simp [hp_pos.ne']
  have hy_opt : y * (1 - d / (2 * μ)) ≤ singleGoodOpt P := by
    rw [← hIci_y]
    exact le_singleGoodOpt (hμ.le.trans hμy.le)
      (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
  have h1m_eq : (μ - d / 2) * (p / μ) = p * (1 - d / (2 * μ)) := by field_simp [hμ.ne']
  have h1m_le : 1 - d / (2 * μ) ≤ 1 := by
    have : 0 ≤ d / (2 * μ) := div_nonneg hd₀.le (by positivity)
    linarith
  have hδ_term : δ * (1 - d / (2 * μ)) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left h1m_le hδ.le).trans (by linarith)
  have hlow : (μ - d / 2) * (p / μ) ≤ y * (1 - d / (2 * μ)) + ε / 2 := by
    rw [h1m_eq]
    have : p * (1 - d / (2 * μ)) = y * (1 - d / (2 * μ)) + δ * (1 - d / (2 * μ)) := by
      dsimp [y]; ring
    linarith
  linarith [le_singleGoodMaxRegret hp₀ hP]

private lemma lower_twoPointRight_large {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hμp : μ < p) (hpτ : p ≤ μ + d * μ / (2 * μ - d)) :
    d / 2 ≤ singleGoodMaxRegret μ d p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hp₀ : 0 ≤ p := hμ.le.trans hμp.le
  set τ₂ : ℝ := μ + d * μ / (2 * μ - d)
  set y : ℝ := τ₂ + d * (p - μ) / (2 * ε) + 1
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hτy : τ₂ ≤ y := by
    have : 0 ≤ d * (p - μ) / (2 * ε) := by positivity
    linarith
  set P := twoPointRightMeasure μ d y
  have hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
    twoPointRightMeasure_mem_meanMadAmbiguitySet hμ hd₀.le hd hτy
  set α : ℝ := 1 - d / (2 * (y - μ))
  have hP_eq : P = ProbabilityTheory.twoPointMeanMadMeasure μ d α := rfl
  have hτμ : 0 < τ₂ - μ := by
    have : τ₂ - μ = d * μ / (2 * μ - d) := by dsimp [τ₂]; ring
    rw [this]; exact div_pos (mul_pos hd₀ hμ) h2μd
  have hyμ : 0 < y - μ := by linarith
  have hα_lt : α < 1 := sub_lt_self 1 (div_pos hd₀ (by positivity))
  have hα_pos : 0 < α := by
    have hlow : d / (2 * μ) ≤ α := by
      have : d * μ ≤ (y - μ) * (2 * μ - d) := (div_le_iff₀ h2μd).mp (by linarith)
      have hdiv : d / (2 * (y - μ)) ≤ 1 - d / (2 * μ) := by
        rw [sub_div' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    exact lt_of_lt_of_le (div_pos hd₀ (by positivity)) hlow
  have hleft : μ - d / (2 * α) < μ := sub_lt_self μ (div_pos hd₀ (by positivity))
  have hright : μ + d / (2 * (1 - α)) = y := by
    have h1α : 1 - α = d / (2 * (y - μ)) := by dsimp [α]; ring
    rw [h1α]; field_simp [hd₀.ne', hyμ.ne']; ring
  have hIci_y : P.real (Set.Ici y) = 1 - α := by
    rw [hP_eq]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα_pos.le hα_lt.le
      (hleft.trans (hμp.trans_le (hpτ.trans hτy))) (by rw [hright])
  have hIci_p : P.real (Set.Ici p) = 1 - α := by
    rw [hP_eq]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα_pos.le hα_lt.le
      (hleft.trans hμp) (by rw [hright]; exact hpτ.trans hτy)
  have hopt : y * (1 - α) ≤ singleGoodOpt P := by
    rw [← hIci_y]
    exact le_singleGoodOpt (by linarith : 0 ≤ y)
      (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
  have hval : y * (1 - α) - p * (1 - α) = d / 2 - d * (p - μ) / (2 * (y - μ)) := by
    have h1α : 1 - α = d / (2 * (y - μ)) := by dsimp [α]; ring
    rw [h1α]; field_simp [hyμ.ne']; ring
  have hgap : d * (p - μ) / (2 * (y - μ)) ≤ ε := by
    have hyμ_ge : d * (p - μ) / (2 * ε) ≤ y - μ := by linarith
    rw [div_le_iff₀ (by positivity)]
    have : d * (p - μ) = 2 * ε * (d * (p - μ) / (2 * ε)) := by field_simp [hε.ne']
    nlinarith
  have hreg_p : y * (1 - α) - p * (1 - α) ≤ singleGoodOpt P - p * P.real (Set.Ici p) := by
    rw [hIci_p]; linarith
  linarith [le_singleGoodMaxRegret hp₀ hP]

end PrimalLowerBounds

/-! ### Main Exact-MAD Theorems and Errata -/

section MainTheorems

/-- Exact closed-form evaluation of the inner single-good worst-case absolute regret over
`ProbabilityTheory.meanMadAmbiguitySet μ d` ( in Appendix B.2 of
`arXiv:2510.04343v2`) for `0 < μ`, `0 < d < 2 * μ`, and `0 ≤ p`.

When `μ < d < 2 * μ` and `μ < p ≤ μ + d * μ / (2 * μ - d)`, the second branch in the maximum
is `d / 2` (rather than `μ - p + d * p / (2 * μ)` printed in `\eqref{eq:sup_ar2}`); see
`sup_singleGoodRegret_eq_paper_of_le`, `erratum_lem_sup_ar_case3_gap`, and
`erratum_lem_sup_ar_at_witness`. -/
theorem sup_singleGoodRegret_eq {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) (hp : 0 ≤ p) :
    singleGoodMaxRegret μ d p =
      if p ≤ μ - d / 2 then
        max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ))
      else if p ≤ μ then
        max (μ - d / 2) (μ - p + d * p / (2 * μ))
      else if p ≤ μ + d * μ / (2 * μ - d) then
        max ((μ - d / 2) * (p / μ)) (d / 2)
      else
        μ := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hτ₂ : μ < μ + d * μ / (2 * μ - d) := lt_add_of_pos_right μ (div_pos (mul_pos hd₀ hμ) h2μd)
  have hne : (ProbabilityTheory.meanMadAmbiguitySet μ d).Nonempty :=
    (ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀.le, hd⟩
  have hne_type : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) := hne.to_subtype
  split_ifs with h1 h2 h3
  · refine le_antisymm ?_ ?_
    · rw [singleGoodMaxRegret_def]
      exact ciSup_le fun P ↦ regret_le_of_le_tau1 P.2 hμ hd₀ hd hp h1
    · exact max_le (lower_twoPointLeft_near_p hμ hd₀ hp h1)
        (lower_twoPointLeft_zero hμ hd₀ hd hp (h1.trans (by linarith)))
  · have hτ₁p : μ - d / 2 < p := lt_of_not_ge h1
    refine le_antisymm ?_ ?_
    · rw [singleGoodMaxRegret_def]
      exact ciSup_le fun P ↦ regret_le_of_tau1_lt_le_mu P.2 hμ hd₀ hd hτ₁p h2
    · exact max_le (lower_twoPointLeft_near_tau1 hμ hd₀ hd hτ₁p h2)
        (lower_twoPointLeft_zero hμ hd₀ hd hp (h2.trans hτ₂.le))
  · have hμp : μ < p := lt_of_not_ge h2
    refine le_antisymm ?_ ?_
    · rw [singleGoodMaxRegret_def]
      exact ciSup_le fun P ↦ regret_le_of_mu_lt_le_tau2 P.2 hμ hd₀ hd hμp
    · exact max_le (lower_threePointRight_near_p hμ hd₀ hd hμp h3)
        (lower_twoPointRight_large hμ hd₀ hd hμp h3)
  · have hτ₂p : μ + d * μ / (2 * μ - d) < p := lt_of_not_ge h3
    exact le_antisymm (singleGoodMaxRegret_le_mean hμ.le hp)
      (lower_twoPointLeft_zero_gt_tau2 hμ hd₀ hd hτ₂p)

/-- When `0 < d ≤ μ`, `sup_singleGoodRegret_eq` coincides verbatim with `\eqref{eq:sup_ar2}` in
 (`Main.tex`, Appendix B.2). -/
theorem sup_singleGoodRegret_eq_paper_of_le {μ d p : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d ≤ μ) (hp : 0 ≤ p) :
    singleGoodMaxRegret μ d p =
      if p ≤ μ - d / 2 then
        max (d * p / (2 * (μ - p))) (μ - p + d * p / (2 * μ))
      else if p ≤ μ then
        max (μ - d / 2) (μ - p + d * p / (2 * μ))
      else if p ≤ μ + d * μ / (2 * μ - d) then
        max ((μ - d / 2) * (p / μ)) (μ - p + d * p / (2 * μ))
      else
        μ := by
  have hd2 : d < 2 * μ := by linarith
  rw [sup_singleGoodRegret_eq hμ hd₀ hd2 hp]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · have hμp : μ < p := lt_of_not_ge h2
    have hτ₁ : 0 < μ - d / 2 := by linarith
    have hd_le_half : d / 2 ≤ μ - d / 2 := by linarith
    have hhalf_le : d / 2 ≤ (μ - d / 2) * (p / μ) :=
      hd_le_half.trans (le_mul_of_one_le_right hτ₁.le ((one_le_div hμ).mpr hμp.le))
    have hrhs_le : μ - p + d * p / (2 * μ) ≤ d / 2 :=
      rhs_le_half_mad_of_mu_le hμ hd2 hμp.le
    rw [max_eq_left hhalf_le, max_eq_left (hrhs_le.trans hhalf_le)]
  · rfl

/-- Exact inner worst-case single-good regret when the MAD vanishes (`d = 0`). -/
theorem sup_singleGoodRegret_zero_mad {μ p : ℝ} (hμ : 0 < μ) (hp : 0 ≤ p) :
    singleGoodMaxRegret μ 0 p = if p ≤ μ then μ - p else μ := by
  have hdirac : Measure.dirac μ ∈ ProbabilityTheory.meanMadAmbiguitySet μ 0 :=
    ProbabilityTheory.dirac_mem_meanMadAmbiguitySet hμ.le
  have hval : singleGoodOpt (Measure.dirac μ) - p * (Measure.dirac μ).real (Set.Ici p) =
      if p ≤ μ then μ - p else μ := by
    rw [singleGoodOpt_dirac hμ.le]
    have hreal : (Measure.dirac μ).real (Set.Ici p) = if p ≤ μ then 1 else 0 := by
      rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Ici]
      split_ifs with h <;> simp [h]
    rw [hreal]
    split_ifs <;> ring
  refine le_antisymm ?_ ?_
  · rw [singleGoodMaxRegret_def]
    have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ 0) := ⟨⟨Measure.dirac μ, hdirac⟩⟩
    refine ciSup_le fun P ↦ ?_
    have hP_eq : P.1 = Measure.dirac μ := ProbabilityTheory.eq_dirac_of_mem_meanMad_zero P.2
    rw [hP_eq, hval]
  · rw [← hval]
    exact le_singleGoodMaxRegret hp hdirac

/-- Boundary erratum in `\eqref{eq:sup_ar2}` at `d = 0, p = μ`: the paper's Case 2–4 formula
evaluates to `μ`, whereas `ProbabilityTheory.meanMadAmbiguitySet μ 0 = {Measure.dirac μ}` gives
`singleGoodMaxRegret μ 0 μ = 0`. -/
theorem erratum_sup_singleGoodRegret_at_zero_mad {μ : ℝ} (hμ : 0 < μ) :
    singleGoodMaxRegret μ 0 μ = 0 ∧
      (max (μ - (0 : ℝ) / 2) (μ - μ + 0 * μ / (2 * μ)) ≠ singleGoodMaxRegret μ 0 μ) := by
  have hval : singleGoodMaxRegret μ 0 μ = 0 := by
    rw [sup_singleGoodRegret_zero_mad hμ hμ.le]
    simp
  refine ⟨hval, ?_⟩
  rw [hval]
  have hmax : max (μ - (0 : ℝ) / 2) (μ - μ + 0 * μ / (2 * μ)) = μ := by simp [hμ.le]
  rw [hmax]
  exact hμ.ne'

/-- Exact characterization of the Case 3 gap in `\eqref{eq:sup_ar2}` (`Main.tex`, line 1009):
for `μ < d < 2 * μ` and `μ < p < μ + d * μ / (2 * μ - d)`, the printed formula strictly
underestimates `singleGoodMaxRegret μ d p` if and only if `p < d * μ / (2 * μ - d)`. -/
theorem erratum_lem_sup_ar_case3_gap {μ d p : ℝ} (hμ : 0 < μ) (hμd : μ < d) (hd : d < 2 * μ)
    (hμp : μ < p) (hpτ : p < μ + d * μ / (2 * μ - d)) :
    max ((μ - d / 2) * (p / μ)) (μ - p + d * p / (2 * μ)) < singleGoodMaxRegret μ d p ↔
      p < d * μ / (2 * μ - d) := by
  have hd₀ : 0 < d := hμ.trans hμd
  have hp₀ : 0 ≤ p := hμ.le.trans hμp.le
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  rw [sup_singleGoodRegret_eq hμ hd₀ hd hp₀]
  have hnot1 : ¬ p ≤ μ - d / 2 := by linarith
  have hnot2 : ¬ p ≤ μ := not_le.mpr hμp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
    ite_eq_left_iff.mpr (fun h ↦ absurd hpτ.le h)]
  have hbc : μ - p + d * p / (2 * μ) < d / 2 := by
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ 2 * μ)
    have h1 : 2 * μ * (μ - p + d * p / (2 * μ)) = 2 * μ * (μ - p) + d * p := by
      rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    have h2 : 2 * μ * (d / 2) = μ * d := by ring
    rw [h1, h2]
    nlinarith
  have hac_iff : (μ - d / 2) * (p / μ) < d / 2 ↔ p < d * μ / (2 * μ - d) := by
    have hid : (μ - d / 2) * (p / μ) = p * (2 * μ - d) / (2 * μ) := by field_simp [hμ.ne']
    rw [hid, div_lt_div_iff₀ (by positivity) two_pos, lt_div_iff₀ h2μd]
    constructor <;> intro h <;> linarith
  rw [← hac_iff]
  constructor
  · intro hlt
    by_contra hle
    have hca : d / 2 ≤ (μ - d / 2) * (p / μ) := not_lt.mp hle
    rw [max_eq_left hca, max_eq_left (hbc.le.trans hca)] at hlt
    exact lt_irrefl _ hlt
  · intro hac
    exact (max_lt hac hbc).trans_le (le_max_right _ _)

/-- Concrete witness `(μ, d, p) = (1, 3 / 2, 2)` for the Case 3 erratum in `\eqref{eq:sup_ar2}`:
`1 < 2 < 4 = τ₂` lies strictly in Case 3, where the paper's Case 3 expression evaluates to
`1 / 2` while `singleGoodMaxRegret 1 (3 / 2) 2 = 3 / 4`. -/
theorem erratum_lem_sup_ar_at_witness :
    (1 / 2 : ℝ) < singleGoodMaxRegret 1 (3 / 2) 2 ∧
      singleGoodMaxRegret 1 (3 / 2) 2 = 3 / 4 := by
  have heq : singleGoodMaxRegret 1 (3 / 2) 2 = 3 / 4 := by
    rw [sup_singleGoodRegret_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num

end MainTheorems

end Papers.arxiv_2510_04343
