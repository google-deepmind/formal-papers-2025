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
# Single-Good Worst-Case Expected Revenue

This module formalizes the inner worst-case expected revenue infimum and outer posted-price
optimization problem for selling a single good under mean–MAD ambiguity
`ProbabilityTheory.meanMadAmbiguitySet` from Section 7 of van Eck, Kleer, and van Leeuwaarden
(`arXiv:2510.04343v2`), reproducing the closed-form optimal price and value of Roos and den Hertog
(2019).

## Main declarations

- `Papers.arxiv_2510_04343.inf_singleGoodRev_eq`: closed-form inner infimum
  `⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)` for `0 < μ`,
  `0 ≤ d < 2 * μ`, and `0 ≤ p`.
- `Papers.arxiv_2510_04343.singleGoodOptRevValue`,
  `Papers.arxiv_2510_04343.singleGoodOptRevValue_def`,
  `Papers.arxiv_2510_04343.singleGoodOptRevValue_zero`: optimal worst-case single-good expected
  revenue value `μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2`.
- `Papers.arxiv_2510_04343.singleGoodOptRevPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptRevPrice_def`,
  `Papers.arxiv_2510_04343.singleGoodOptRevPrice_zero`: optimal single-good expected revenue
  posted price `μ * (1 - Real.sqrt (d / (2 * μ)))`.
- `Papers.arxiv_2510_04343.singleGoodOptRevValue_pos`,
  `Papers.arxiv_2510_04343.singleGoodOptRevPrice_pos`,
  `Papers.arxiv_2510_04343.singleGoodOptRevPrice_lt`: strict positivity and domain bounds
  `0 < singleGoodOptRevPrice μ d < μ - d / 2` (for `0 < d < 2 * μ`).
- `Papers.arxiv_2510_04343.inf_singleGoodRev_at_optPrice`,
  `Papers.arxiv_2510_04343.inf_singleGoodRev_lt_of_ne`,
  `Papers.arxiv_2510_04343.inf_singleGoodRev_le`,
  `Papers.arxiv_2510_04343.sup_inf_singleGoodRev_eq`,
  `Papers.arxiv_2510_04343.singleGoodOptRevPrice_isLeast`,
  `Papers.arxiv_2510_04343.singleGoodOptRevPrice_isGreatest`: attainment, strict suboptimality
  away from `singleGoodOptRevPrice`, outer supremum equality, and unique maximizer
  characterizations.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 7: single-good worst-case expected revenue optimal price
    `p^*_{rev} = μ (1 - \sqrt{d / (2μ)})` (Roos and den Hertog, 2019) and optimal guarantee.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_04343

/-! ### Inner Worst-Case Expected Revenue Infimum -/

section InnerInfimum

private lemma inf_singleGoodRev_eq_of_lt {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hp : 0 ≤ p) (hp_lt : p < μ - d / 2) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) =
      p * (1 - d / (2 * (μ - p))) := by
  have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) :=
    Set.nonempty_coe_sort.mpr
      ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀, hd⟩)
  have hbdd : BddBelow (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet μ d ↦
      p * P.1.real (Set.Ici p)) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦ mul_nonneg hp ENNReal.toReal_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · obtain ⟨P₀, hP₀⟩ := (ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀, hd⟩
      have hle := ciInf_le hbdd ⟨P₀, hP₀⟩
      simp only [zero_mul] at hle ⊢
      linarith
    · have hμp : 0 < μ - p := by linarith
      set δ : ℝ := min (p / 2) (ε * (μ - p) ^ 2 / (p * d + 1))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_le_p : δ ≤ p / 2 := min_le_left _ _
      have hδ_le_eps : δ ≤ ε * (μ - p) ^ 2 / (p * d + 1) := min_le_right _ _
      set x : ℝ := p - δ
      have hx_pos : 0 < x := by dsimp [x]; linarith
      have hx_lt : x < μ - d / 2 := by dsimp [x]; linarith
      have hμx : 0 < μ - x := by dsimp [x]; linarith
      set α : ℝ := d / (2 * (μ - x))
      have hα_low : d / (2 * μ) ≤ α := by
        rcases eq_or_lt_of_le hd₀ with rfl | _hd_pos
        · simp [α]
        · exact div_le_div_of_nonneg_left hd₀ (by positivity) (by linarith)
      have hα_high : α < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hα₀ : 0 ≤ α := (div_nonneg hd₀ (by positivity)).trans hα_low
      set Pδ := ProbabilityTheory.twoPointMeanMadMeasure μ d α
      have hPδ_mem : Pδ ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
        ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀ hα_low hα_high hμ
      have htail : Pδ.real (Set.Ici p) = 1 - α := by
        rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
        · have hα0 : α = 0 := by simp [α]
          dsimp [Pδ]
          rw [hα0, sub_zero]
          exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_le le_rfl zero_le_one le_rfl
            (by simpa using (show p ≤ μ by linarith))
        · have hα_pos : 0 < α := div_pos hd_pos (by positivity)
          have hleft : μ - d / (2 * α) < p := by
            have heq : μ - d / (2 * α) = x := by
              dsimp [α]
              field_simp [hd_pos.ne', hμx.ne']
              ring
            rw [heq]
            dsimp [x]
            linarith
          have hright : p ≤ μ + d / (2 * (1 - α)) := by
            have h1α : 0 < 1 - α := sub_pos.mpr hα_high
            have h2 : 0 ≤ d / (2 * (1 - α)) := div_nonneg hd₀ (by positivity)
            linarith
          exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le
            hα₀ hα_high.le hleft hright
      have hdiff : p * (1 - α) - p * (1 - d / (2 * (μ - p))) ≤ ε := by
        have hid : p * (1 - α) - p * (1 - d / (2 * (μ - p))) =
            p * d * δ / (2 * (μ - p) * (μ - p + δ)) := by
          dsimp [α, x]
          have hμpδ : μ - (p - δ) = μ - p + δ := by ring
          rw [hμpδ]
          field_simp [hμp.ne', (show μ - p + δ ≠ 0 by positivity)]
          ring
        rw [hid]
        have hden : 2 * (μ - p) ^ 2 ≤ 2 * (μ - p) * (μ - p + δ) := by nlinarith
        have hnum : p * d * δ ≤ (p * d + 1) * δ := by nlinarith
        have hden2 : (μ - p) ^ 2 ≤ 2 * (μ - p) ^ 2 := by nlinarith [sq_nonneg (μ - p)]
        calc
          p * d * δ / (2 * (μ - p) * (μ - p + δ))
              ≤ p * d * δ / (2 * (μ - p) ^ 2) := by
                rcases eq_or_lt_of_le (mul_nonneg hp_pos.le hd₀) with hpd0 | hpd_pos
                · simp [← hpd0]
                · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ ≤ (p * d + 1) * δ / (μ - p) ^ 2 :=
                div_le_div₀ (by positivity) hnum (by positivity) hden2
          _ ≤ ε := by
                rw [div_le_iff₀ (by positivity)]
                have h1 : δ * (p * d + 1) ≤ ε * (μ - p) ^ 2 :=
                  (le_div_iff₀ (by positivity)).mp hδ_le_eps
                linarith
      have hci := ciInf_le hbdd ⟨Pδ, hPδ_mem⟩
      dsimp only at hci
      rw [htail] at hci
      linarith
  · refine le_ciInf fun P ↦ ?_
    have hpμ : p < μ := by linarith
    have htail := one_sub_div_le_measureReal_Ici_of_mem_meanMadUpper
      (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d P.2) hpμ
    exact mul_le_mul_of_nonneg_left htail hp

private lemma inf_singleGoodRev_eq_of_ge {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hp : 0 ≤ p) (hp_ge : μ - d / 2 ≤ p) (hne0 : ¬ (d = 0 ∧ p = μ)) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) = 0 := by
  have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) :=
    Set.nonempty_coe_sort.mpr
      ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀, hd⟩)
  have hbdd : BddBelow (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet μ d ↦
      p * P.1.real (Set.Ici p)) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦ mul_nonneg hp ENNReal.toReal_nonneg⟩
  refine le_antisymm ?_ (le_ciInf fun P ↦ mul_nonneg hp ENNReal.toReal_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · have hp_gt : μ < p := lt_of_le_of_ne (by simpa using hp_ge) (fun h ↦ hne0 ⟨rfl, h.symm⟩)
    have hdirac : Measure.dirac μ ∈ ProbabilityTheory.meanMadAmbiguitySet μ 0 :=
      ProbabilityTheory.dirac_mem_meanMadAmbiguitySet hμ.le
    have hci := ciInf_le hbdd ⟨Measure.dirac μ, hdirac⟩
    have hzero : (Measure.dirac μ).real (Set.Ici p) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
        Set.indicator_of_notMem (not_le.mpr hp_gt)]
      simp
    dsimp only at hci
    rw [hzero, mul_zero] at hci
    exact hci.trans hε.le
  · have hpμd : 0 < p - μ + d := by linarith
    set β : ℝ := min ((1 - d / (2 * μ)) / 2) (min (d / (4 * (p - μ + d))) (ε / (p + 1)))
    have h1dμ : 0 < 1 - d / (2 * μ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hd)
    have hβ_pos : 0 < β := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hβ_lt : β < 1 - d / (2 * μ) :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self h1dμ)
    have hβ_d : β ≤ d / (4 * (p - μ + d)) := (min_le_right _ _).trans (min_le_left _ _)
    have hβ_eps : β ≤ ε / (p + 1) := (min_le_right _ _).trans (min_le_right _ _)
    set α : ℝ := 1 - β
    have hα_low : d / (2 * μ) ≤ α := by dsimp [α]; linarith
    have hα_high : α < 1 := by dsimp [α]; linarith
    have hα₀ : 0 ≤ α := (div_nonneg hd₀ (by positivity)).trans hα_low
    set Pα := ProbabilityTheory.twoPointMeanMadMeasure μ d α
    have hPα_mem : Pα ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
      ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀ hα_low hα_high hμ
    have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hd_pos (by positivity)) hα_low
    have hleft : μ - d / (2 * α) < p := by
      have hlt : d / 2 < d / (2 * α) :=
        div_lt_div_of_pos_left hd_pos (by positivity) (by linarith)
      linarith
    have hright : p ≤ μ + d / (2 * (1 - α)) := by
      have h1α : 1 - α = β := by dsimp [α]; ring
      rw [h1α]
      have hle1 : 2 * (p - μ + d) ≤ d / (2 * β) := by
        rw [le_div_iff₀ (by positivity)]
        have hle0 : β * (4 * (p - μ + d)) ≤ d := (le_div_iff₀ (by positivity)).mp hβ_d
        linarith
      linarith
    have htail : Pα.real (Set.Ici p) = 1 - α :=
      ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le
        hα₀ hα_high.le hleft hright
    have h1α : 1 - α = β := by dsimp [α]; ring
    have hci := ciInf_le hbdd ⟨Pα, hPα_mem⟩
    dsimp only at hci
    rw [htail, h1α] at hci
    calc
      (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p))
          ≤ p * β := hci
      _ ≤ p * (ε / (p + 1)) := mul_le_mul_of_nonneg_left hβ_eps hp
      _ ≤ (p + 1) * (ε / (p + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by positivity))
      _ = ε := by field_simp [show p + 1 ≠ 0 by positivity]

/-- Worst-case single-good expected revenue inner infimum over
`ProbabilityTheory.meanMadAmbiguitySet μ d`: for `0 < μ`, `0 ≤ d < 2 * μ`, and `0 ≤ p`,
`⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)` equals
`if p < μ - d / 2 then p * (1 - d / (2 * (μ - p))) else if d = 0 ∧ p = μ then μ else 0`. -/
theorem inf_singleGoodRev_eq {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ)
    (hp : 0 ≤ p) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) =
      if p < μ - d / 2 then p * (1 - d / (2 * (μ - p)))
      else if d = 0 ∧ p = μ then μ else 0 := by
  split_ifs with hp_lt hd0
  · exact inf_singleGoodRev_eq_of_lt hμ hd₀ hd hp hp_lt
  · rcases hd0 with ⟨rfl, rfl⟩
    have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet p 0) :=
      Set.nonempty_coe_sort.mpr
        ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨le_rfl, hd⟩)
    have hbdd : BddBelow (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet p 0 ↦
        p * P.1.real (Set.Ici p)) :=
      ⟨0, Set.forall_mem_range.mpr fun P ↦ mul_nonneg hp ENNReal.toReal_nonneg⟩
    have hdirac : Measure.dirac p ∈ ProbabilityTheory.meanMadAmbiguitySet p 0 :=
      ProbabilityTheory.dirac_mem_meanMadAmbiguitySet hμ.le
    refine le_antisymm ?_ ?_
    · have hci := ciInf_le hbdd ⟨Measure.dirac p, hdirac⟩
      simpa using hci
    · refine le_ciInf fun P ↦ ?_
      rw [ProbabilityTheory.eq_dirac_of_mem_meanMad_zero P.2]
      simp
  · exact inf_singleGoodRev_eq_of_ge hμ hd₀ hd hp (not_lt.mp hp_lt) hd0

end InnerInfimum

/-! ### Outer Single-Good Expected Revenue Optimization -/

section OuterRevenue

/-- Optimal worst-case expected revenue for selling a single good under mean–MAD ambiguity
`ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
noncomputable def singleGoodOptRevValue (μ d : ℝ) : ℝ :=
  μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptRevValue`. -/
lemma singleGoodOptRevValue_def (μ d : ℝ) :
    singleGoodOptRevValue μ d = μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 :=
  rfl

/-- Boundary value of `singleGoodOptRevValue` at `d = 0`. -/
lemma singleGoodOptRevValue_zero (μ : ℝ) :
    singleGoodOptRevValue μ 0 = μ := by
  simp [singleGoodOptRevValue_def]

/-- Optimal posted price maximizing worst-case expected revenue for selling a single good under
mean–MAD ambiguity `ProbabilityTheory.meanMadAmbiguitySet μ d` (Roos and den Hertog, 2019). -/
noncomputable def singleGoodOptRevPrice (μ d : ℝ) : ℝ :=
  μ * (1 - Real.sqrt (d / (2 * μ)))

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptRevPrice`. -/
lemma singleGoodOptRevPrice_def (μ d : ℝ) :
    singleGoodOptRevPrice μ d = μ * (1 - Real.sqrt (d / (2 * μ))) :=
  rfl

/-- Boundary value of `singleGoodOptRevPrice` at `d = 0`. -/
lemma singleGoodOptRevPrice_zero (μ : ℝ) :
    singleGoodOptRevPrice μ 0 = μ := by
  simp [singleGoodOptRevPrice_def]

/-- Strict positivity of `singleGoodOptRevValue μ d` for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOptRevValue_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    0 < singleGoodOptRevValue μ d := by
  have hq_nn : 0 ≤ d / (2 * μ) := div_nonneg hd₀ (by positivity)
  have hq_lt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd
  have hs_lt : Real.sqrt (d / (2 * μ)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_nn hq_lt
  rw [singleGoodOptRevValue_def]
  exact mul_pos hμ (sq_pos_of_pos (sub_pos.mpr hs_lt))

/-- Strict positivity of `singleGoodOptRevPrice μ d` for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOptRevPrice_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    0 < singleGoodOptRevPrice μ d := by
  have hq_nn : 0 ≤ d / (2 * μ) := div_nonneg hd₀ (by positivity)
  have hq_lt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd
  have hs_lt : Real.sqrt (d / (2 * μ)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_nn hq_lt
  rw [singleGoodOptRevPrice_def]
  exact mul_pos hμ (sub_pos.mpr hs_lt)

/-- Strict upper bound `singleGoodOptRevPrice μ d < μ - d / 2` for `0 < μ` and `0 < d < 2 * μ`. -/
theorem singleGoodOptRevPrice_lt {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    singleGoodOptRevPrice μ d < μ - d / 2 := by
  set q : ℝ := d / (2 * μ)
  have hq_pos : 0 < q := div_pos hd₀ (by positivity)
  have hq_lt : q < 1 := (div_lt_one (by positivity)).mpr hd
  have hq_sq : q ^ 2 < q := by nlinarith
  have hq_sqrt : q < Real.sqrt q := Real.lt_sqrt_of_sq_lt hq_sq
  have hmul : μ * q < μ * Real.sqrt q := mul_lt_mul_of_pos_left hq_sqrt hμ
  have hμq : μ * q = d / 2 := by
    dsimp [q]
    field_simp [hμ.ne']
  rw [singleGoodOptRevPrice_def]
  linarith

/-- Attainment of `singleGoodOptRevValue μ d` at `p = singleGoodOptRevPrice μ d` for `0 < μ`
and `0 ≤ d < 2 * μ`. -/
theorem inf_singleGoodRev_at_optPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      singleGoodOptRevPrice μ d * P.1.real (Set.Ici (singleGoodOptRevPrice μ d))) =
      singleGoodOptRevValue μ d := by
  have hp_pos : 0 < singleGoodOptRevPrice μ d := singleGoodOptRevPrice_pos hμ hd₀ hd
  rw [inf_singleGoodRev_eq hμ hd₀ hd hp_pos.le]
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rw [singleGoodOptRevPrice_zero, singleGoodOptRevValue_zero]
    simp
  · have hp_lt : singleGoodOptRevPrice μ d < μ - d / 2 :=
      singleGoodOptRevPrice_lt hμ hd_pos hd
    rw [ite_eq_left hp_lt, singleGoodOptRevPrice_def, singleGoodOptRevValue_def]
    set s : ℝ := Real.sqrt (d / (2 * μ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hd_pos (by positivity))
    have hs_sq : s ^ 2 = d / (2 * μ) := Real.sq_sqrt (div_nonneg hd₀ (by positivity))
    have hd_eq : d = 2 * μ * s ^ 2 := by
      rw [hs_sq]
      field_simp [hμ.ne']
    have hμp : μ - μ * (1 - s) = μ * s := by ring
    rw [hμp, hd_eq]
    field_simp [hμ.ne', hs_pos.ne']

/-- Strict suboptimality of every nonnegative price `p ≠ singleGoodOptRevPrice μ d` for the
worst-case single-good expected revenue objective (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem inf_singleGoodRev_lt_of_ne {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) (hne : p ≠ singleGoodOptRevPrice μ d) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) <
      singleGoodOptRevValue μ d := by
  have hval_pos : 0 < singleGoodOptRevValue μ d := singleGoodOptRevValue_pos hμ hd₀ hd
  rw [inf_singleGoodRev_eq hμ hd₀ hd hp₀]
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rw [singleGoodOptRevPrice_zero] at hne
    rw [singleGoodOptRevValue_zero]
    by_cases hp_lt : p < μ
    · have hp_lt' : p < μ - 0 / 2 := by simpa using hp_lt
      rw [ite_eq_left hp_lt']
      simpa using hp_lt
    · have hp_lt' : ¬ (p < μ - 0 / 2) := by simpa using hp_lt
      rw [ite_eq_right hp_lt', ite_eq_right (fun h ↦ hne h.2)]
      exact hμ
  · by_cases hp_lt : p < μ - d / 2
    · rw [ite_eq_left hp_lt, singleGoodOptRevValue_def]
      set u : ℝ := μ - p
      have hu_pos : 0 < u := by dsimp [u]; linarith
      set s : ℝ := Real.sqrt (d / (2 * μ))
      set uStar : ℝ := μ * s
      have hu_ne : u ≠ uStar := by
        intro heq
        apply hne
        rw [singleGoodOptRevPrice_def]
        dsimp [u, uStar] at heq
        linarith
      have hs_sq : s ^ 2 = d / (2 * μ) := Real.sq_sqrt (div_nonneg hd₀ (by positivity))
      have huStar_sq : uStar ^ 2 = μ * d / 2 := by
        dsimp [uStar]
        rw [mul_pow, hs_sq]
        field_simp [hμ.ne']
      have hp_eq : p = μ - u := by dsimp [u]; ring
      have hdiff : μ * (1 - s) ^ 2 - p * (1 - d / (2 * u)) = (u - uStar) ^ 2 / u := by
        have hμs : μ * (1 - s) ^ 2 = (μ - uStar) ^ 2 / μ := by
          dsimp [uStar]
          field_simp [hμ.ne']
        rw [hp_eq, hμs]
        field_simp [hμ.ne', hu_pos.ne']
        have h2uStar : 2 * uStar ^ 2 = μ * d := by linarith
        have hpoly : (μ - uStar) ^ 2 * (2 * u) - (μ - u) * (2 * u - d) * μ =
            (u - uStar) ^ 2 * (2 * μ) := by
          calc
            (μ - uStar) ^ 2 * (2 * u) - (μ - u) * (2 * u - d) * μ
                = (u - uStar) ^ 2 * (2 * μ) + (u - μ) * (2 * uStar ^ 2 - μ * d) := by ring
            _ = (u - uStar) ^ 2 * (2 * μ) := by rw [h2uStar]; ring
        linarith [hpoly]
      have hpos : 0 < (u - uStar) ^ 2 / u :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)) hu_pos
      linarith
    · rw [ite_eq_right hp_lt, ite_eq_right (fun h ↦ hd_pos.ne' h.1)]
      exact hval_pos

/-- Upper bound `inf_{P ∈ meanMadAmbiguitySet μ d} p * P(X ≥ p) ≤ singleGoodOptRevValue μ d`
for every `p ≥ 0` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem inf_singleGoodRev_le {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) ≤
      singleGoodOptRevValue μ d := by
  rcases eq_or_ne p (singleGoodOptRevPrice μ d) with rfl | hne
  · exact (inf_singleGoodRev_at_optPrice hμ hd₀ hd).le
  · exact (inf_singleGoodRev_lt_of_ne hμ hd₀ hd hp₀ hne).le

/-- Optimal worst-case single-good expected revenue over nonnegative posted prices for `0 < μ`
and `0 ≤ d < 2 * μ`. -/
theorem sup_inf_singleGoodRev_eq {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    (⨆ p : {p : ℝ // 0 ≤ p},
      ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p.1 * P.1.real (Set.Ici p.1)) =
      singleGoodOptRevValue μ d := by
  refine le_antisymm (ciSup_le fun ⟨p, hp⟩ ↦ inf_singleGoodRev_le hμ hd₀ hd hp) ?_
  have hbdd : BddAbove (Set.range fun p : {p : ℝ // 0 ≤ p} ↦
      ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p.1 * P.1.real (Set.Ici p.1)) :=
    ⟨singleGoodOptRevValue μ d, Set.forall_mem_range.mpr fun ⟨p, hp⟩ ↦
      inf_singleGoodRev_le hμ hd₀ hd hp⟩
  have hp_nn : 0 ≤ singleGoodOptRevPrice μ d := (singleGoodOptRevPrice_pos hμ hd₀ hd).le
  have hle := le_ciSup hbdd ⟨singleGoodOptRevPrice μ d, hp_nn⟩
  dsimp only at hle
  rwa [inf_singleGoodRev_at_optPrice hμ hd₀ hd] at hle

/-- `singleGoodOptRevPrice μ d` is the least (and unique) nonnegative posted price attaining the
optimal worst-case single-good expected revenue for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOptRevPrice_isLeast {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    IsLeast {p : ℝ | 0 ≤ p ∧
      (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) =
        ⨆ q : {q : ℝ // 0 ≤ q},
          ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, q.1 * P.1.real (Set.Ici q.1)}
      (singleGoodOptRevPrice μ d) := by
  have hp_nn : 0 ≤ singleGoodOptRevPrice μ d := (singleGoodOptRevPrice_pos hμ hd₀ hd).le
  refine ⟨⟨hp_nn, ?_⟩, fun p ⟨hp₀, hpeq⟩ ↦ ?_⟩
  · rw [inf_singleGoodRev_at_optPrice hμ hd₀ hd, sup_inf_singleGoodRev_eq hμ hd₀ hd]
  · rw [sup_inf_singleGoodRev_eq hμ hd₀ hd] at hpeq
    by_contra hlt
    have hne : p ≠ singleGoodOptRevPrice μ d := fun heq ↦ hlt heq.ge
    exact (inf_singleGoodRev_lt_of_ne hμ hd₀ hd hp₀ hne).ne hpeq

/-- `singleGoodOptRevPrice μ d` is the greatest (and unique) nonnegative posted price attaining
the optimal worst-case single-good expected revenue for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOptRevPrice_isGreatest {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    IsGreatest {p : ℝ | 0 ≤ p ∧
      (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, p * P.1.real (Set.Ici p)) =
        ⨆ q : {q : ℝ // 0 ≤ q},
          ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, q.1 * P.1.real (Set.Ici q.1)}
      (singleGoodOptRevPrice μ d) := by
  have hp_nn : 0 ≤ singleGoodOptRevPrice μ d := (singleGoodOptRevPrice_pos hμ hd₀ hd).le
  refine ⟨⟨hp_nn, ?_⟩, fun p ⟨hp₀, hpeq⟩ ↦ ?_⟩
  · rw [inf_singleGoodRev_at_optPrice hμ hd₀ hd, sup_inf_singleGoodRev_eq hμ hd₀ hd]
  · rw [sup_inf_singleGoodRev_eq hμ hd₀ hd] at hpeq
    by_contra hgt
    have hne : p ≠ singleGoodOptRevPrice μ d := fun heq ↦ hgt heq.le
    exact (inf_singleGoodRev_lt_of_ne hμ hd₀ hd hp₀ hne).ne hpeq

end OuterRevenue

end Papers.arxiv_2510_04343
